module

import Lean
import LeanQbe.T.Native.Std3GuardElab

/-!
Single-session compiled `.olean` axiom and `isUnsafe` auditor (`audit_axioms`).

Reads a manifest with `GROUP <name> [STD3 | TIER1_ATTEST_OBS]` headers followed by
`<Module> <Const>` lines, loads each group's `.olean` closure via
`importModules (loadExts := true) (trustLevel := 0)`, and audits every headline constant:
1. Default / `--strict-std3` (Tier 0): `Lean.collectAxioms` must lie strictly in `std3`
   (`propext`, `Classical.choice`, `Quot.sound`); rejects any `TIER1_ATTEST_OBS` group.
2. `--allow-attest-obs` (Tier 1 opt-in): refuses Tier-0 namespaces (`LeanQbe*`, `Kraken*`,
   `Main*`, etc.) and verifies every non-`std3` axiom has the exact `LeanQbeAttest`-emitted
   `CodeImage.Returns` (module-pinned `byteSem`) or `interpFlatNatResult` observation shape
   with a pure `<= std3` type closure.
3. Iterative O(V + E) purity DFS verifies `!isUnsafe`, `!isMarkedMeta`, no `partial`/opaque,
   and no non-`Init` `@[extern]`/`@[implemented_by]`/`@[csimp]`.
4. `--fingerprints`: prints `SIG <mod> <const> <typeHashHex> <binders>` per verified theorem.
5. `--check-binders <claims.json>`: fail-closed `axioms` validation (`"std3"` or non-Tier-0
   `"attest_obs"` only) plus elaborated `MetaM` forbidden-hypothesis checks.
-/

set_option autoImplicit false

open Lean
open LeanQbe.T.Native.Std3Guard (
  allowedStd3Axioms
  classifySpecialImpl
  isImpureInitDecl
  isPanicLeaf
  isPartialPanicSiteName
  isPureInitStubModule
  isTrustedMetaName
  isTrustedOpaqueName
)

private def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous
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
      let pushE (s : Array Name) (e : Expr) : Array Name :=
        e.foldConsts s fun d acc =>
          if axClean.contains d || seen.contains d then acc else acc.push d
      match kEnv.find? c with
      | some ci =>
        let (nonStd3, unresolved) :=
          if ci.isAxiom then
            if (qEnv.getModuleIdxFor? c).isSome && isOrigStub (Lean.getOriginalConstKind? qEnv c)
            then (nonStd3, unresolved.push c)
            else if allowedStd3Axioms.contains c then (nonStd3, unresolved)
            else (nonStd3.push c, unresolved)
          else (nonStd3, unresolved)
        let stk := match ci with
          | .quotInfo _ => stk
          | .inductInfo v =>
            v.ctors.foldl (init := pushE stk v.type) fun s d =>
              if axClean.contains d || seen.contains d then s else s.push d
          | _ =>
            let s1 := pushE stk ci.type
            match ci.value? (allowOpaque := true) with | some v => pushE s1 v | none => s1
        collectAxiomsGo qEnv kEnv axClean stk seen nonStd3 unresolved
      | none => collectAxiomsGo qEnv kEnv axClean stk seen nonStd3 unresolved

@[noinline] private def collectAxiomsCached (env : Environment) (axClean : Std.HashSet Name)
    (c : Name) : Std.HashSet Name × Array Name × Array Name :=
  let qEnv := env.setExporting false
  let (seen, ns, unr) := collectAxiomsGo qEnv qEnv.checked.get axClean #[c] {} #[] #[]
  let (ns, unr) := (ns.qsort Name.lt, unr.qsort Name.lt)
  let axC' := if ns.isEmpty && unr.isEmpty then seen.fold (·.insert ·) axClean else axClean
  (axC', ns, unr)

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))
private def u64HexGo : Nat → Nat → String → String
  | 0, _, acc => acc
  | k + 1, x, acc => u64HexGo k (x / 16) (String.singleton (hexChar (x % 16)) ++ acc)
private def u64Hex (v : UInt64) : String := u64HexGo 16 v.toNat ""
private def allIdxGo (n i : Nat) (f : Nat → Bool) : Bool :=
  if _ : i < n then if f i then allIdxGo n (i + 1) f else false else true
termination_by n - i
private def allIdx (n : Nat) (f : Nat → Bool) : Bool := allIdxGo n 0 f
private def countForallBinders : Expr → Nat
  | .forallE _ _ body _ => 1 + countForallBinders body | _ => 0
private def sigFingerprintLine (env : Environment) (modNm resolvedNm : Name) : String :=
  match env.find? resolvedNm with
  | some ci => s!"SIG {modNm} {resolvedNm} {u64Hex ci.type.hash} {countForallBinders ci.type}"
  | none => s!"SIG {modNm} {resolvedNm} missing 0"
private def getModuleName? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)

private initialize sysLibRef : IO.Ref (Option (System.FilePath × String)) ← IO.mkRef none
private initialize checkedKEnvRef : IO.Ref (Option (Std.HashSet Name × Kernel.Environment)) ←
  IO.mkRef none
private initialize sealedKEnvRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}
private initialize replayedDeclsRef : IO.Ref (Std.HashMap Name ConstantInfo) ← IO.mkRef {}
private initialize modPubCacheRef : IO.Ref (Std.HashMap Name (Std.HashMap Name ConstantInfo)) ←
  IO.mkRef {}
private initialize kernelVerifiedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}
private initialize irVerifiedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}

private initialize cleanCompileEnvRef : IO.Ref (Option (Array Name × Environment)) ← IO.mkRef none

private def clearGlobalAuditCaches : IO Unit := do
  checkedKEnvRef.set none; sealedKEnvRef.set {}; replayedDeclsRef.set {}
  modPubCacheRef.set {}; kernelVerifiedRef.set {}; irVerifiedRef.set {}
  cleanCompileEnvRef.set none

private def isStrModName : Name → Bool
  | .anonymous => true
  | .str p s =>
    !s.isEmpty && s != "." && s != ".." && !s.contains '/' && !s.contains '\\' && isStrModName p
  | .num _ _ => false
private def getSysLibInfo : IO (System.FilePath × String) := do
  if let some info ← sysLibRef.get then return info
  let sysLib ← IO.FS.realPath (← Lean.getLibDir (← Lean.findSysroot))
  let sep := System.FilePath.pathSeparator.toString
  let s := sysLib.toString
  let info := (sysLib, if s.endsWith sep then s else s ++ sep)
  sysLibRef.set (some info); return info
private def buildModIdxMapGo (modNames : Array Name) (i : Nat) (acc : Std.HashMap Name Nat) :
    Std.HashMap Name Nat :=
  if h : i < modNames.size then buildModIdxMapGo modNames (i + 1) (acc.insert modNames[i] i)
  else acc
termination_by modNames.size - i
private def buildModIdxMap (modNames : Array Name) : Std.HashMap Name Nat :=
  buildModIdxMapGo modNames 0 {}

private partial def checkStdClosureMod (cand : Std.HashSet Name) (idxMap : Std.HashMap Name Nat)
    (modData : Array ModuleData) (m : Name) (memo : Std.HashMap Name Bool)
    (vis : Std.HashSet Name) : Bool × Std.HashMap Name Bool :=
  match memo[m]? with
  | some ok => (ok, memo)
  | none =>
    if !cand.contains m then
      (false, memo.insert m false)
    else if vis.contains m then
      (true, memo)
    else
      match idxMap[m]? with
      | none => (false, memo.insert m false)
      | some i =>
        if h : i < modData.size then
          let vis' := vis.insert m
          let (allOk, memo') := modData[i].imports.foldl (init := (true, memo)) fun (ok, mm) d =>
            if !ok then (false, mm)
            else checkStdClosureMod cand idxMap modData d.module mm vis'
          (allOk, memo'.insert m allOk)
        else
          (false, memo.insert m false)

@[noinline] private def collectTrustedStdlibMods (env : Environment) : IO (Std.HashSet Name) := do
  let (sysLib, sysLibPfx) ← getSysLibInfo
  let sp ← Lean.searchPathRef.get
  let modNames := env.header.moduleNames
  let cand ← modNames.foldlM (init := ({} : Std.HashSet Name)) fun acc m => do
    let r := m.getRoot
    if (r == `Init || r == `Std || r == `Lean) && isStrModName m then
      let sysOlean := Lean.modToFilePath sysLib m "olean"
      if ← sysOlean.pathExists then
        match ← sp.findWithExt "olean" m with
        | some found =>
          if ← found.pathExists then
            let ok ← try
              let rp ← IO.FS.realPath found
              pure (rp.toString.startsWith sysLibPfx)
            catch _ => pure false
            pure (if ok then acc.insert m else acc)
          else pure acc
        | none => pure acc
      else pure acc
    else pure acc
  let idxMap := buildModIdxMap modNames
  let modData := env.header.moduleData
  let (_, memo) := cand.fold (init := (true, ({} : Std.HashMap Name Bool))) fun (_, mm) m =>
    checkStdClosureMod cand idxMap modData m mm {}
  return cand.fold (init := ({} : Std.HashSet Name)) fun acc m =>
    if memo[m]? == some true then acc.insert m else acc

private partial def collectModClosure (idxMap : Std.HashMap Name Nat)
    (modData : Array ModuleData) (trustedStd : Std.HashSet Name) (stk : Array Name)
    (mods : Std.HashSet Name) : Std.HashSet Name :=
  match stk.back? with
  | none => mods
  | some m =>
    let stk := stk.pop
    if mods.contains m || !trustedStd.contains m then
      collectModClosure idxMap modData trustedStd stk mods
    else
      let mods := mods.insert m
      let stk := match idxMap[m]? with
        | some i =>
          if h : i < modData.size then
            modData[i].imports.foldl (init := stk) fun a d =>
              if mods.contains d.module || !trustedStd.contains d.module then a
              else a.push d.module
          else stk
        | none => stk
      collectModClosure idxMap modData trustedStd stk mods

private def collectInitModules (env : Environment) (trustedStd : Std.HashSet Name) :
    Std.HashSet Name :=
  if !trustedStd.contains `Init then {}
  else collectModClosure (buildModIdxMap env.header.moduleNames) env.header.moduleData
    trustedStd #[`Init] {}

private def isInitModule (initMods : Std.HashSet Name) (env : Environment) (c : Name) : Bool :=
  (getModuleName? env c).any initMods.contains

private def isOpaqueDecl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .opaqueInfo _) || Lean.getOriginalConstKind? env c == some .opaque

private def isTrustedOpaque (initMods : Std.HashSet Name) (env : Environment) (alsoWF : Bool)
    (c : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && (Lean.Compiler.getImplementedBy? env c).isNone &&
    isTrustedOpaqueName initMods.contains (getModuleName? env) alsoWF
      (env.contains (c ++ `_unsafe_rec)) (Lean.isExtern env c) c

private def isAllowedNonCtorImpl (initMods : Std.HashSet Name) (env : Environment)
    (isPriv : Bool) (c imp : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpaqueDecl env c ci && !Lean.isExtern env c && !Lean.isExtern env imp &&
    (Lean.Compiler.getImplementedBy? env imp).isNone &&
    match classifySpecialImpl initMods.contains (getModuleName? env) c imp with
    | 1 => true
    | 2 => match env.find? imp with
      | some impCi => isTrustedOpaque initMods env true imp impCi
      | none => !isPriv
    | 3 => match env.find? imp with
      | some (.defnInfo impVal) =>
        impVal.levelParams == ci.levelParams && impVal.type == ci.type
      | _ => false
    | _ => false

private def isTrustedInitDef (initMods : Std.HashSet Name) (env : Environment) (c : Name)
    (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isImpureInitDecl c && isInitModule initMods env c &&
    (!isOpaqueDecl env c ci || isTrustedOpaque initMods env false c ci)

private def isTrustedInitImplLoop (initMods : Std.HashSet Name) (env : Environment) :
    Nat → Std.HashSet Name → Name → Bool
  | 0, _, _ => false
  | fuel + 1, seen, cur =>
    if seen.contains cur || !isInitModule initMods env cur || isImpureInitDecl cur then
      false
    else
      match env.find? cur with
      | none => false
      | some curCi =>
        if isOpaqueDecl env cur curCi && !isTrustedOpaque initMods env false cur curCi then
          false
        else
          match Lean.Compiler.getImplementedBy? env cur with
          | some nxt => isTrustedInitImplLoop initMods env fuel (seen.insert cur) nxt
          | none => true

private def isTrustedInitImplementedBy (initMods : Std.HashSet Name) (env : Environment)
    (c impName : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpaqueDecl env c ci && !isImpureInitDecl c &&
    isInitModule initMods env c &&
    isTrustedInitImplLoop initMods env 32 (({} : Std.HashSet Name).insert c) impName

private def peelNLams : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .lam _ _ b _ => peelNLams k b
  | _, _ => none

@[noinline] private def isGenuineCtorIdxImpl (env : Environment) (c impName : Name)
    (ci : ConstantInfo) : Bool :=
  match c with
  | .str indName "ctorIdx" =>
    match env.find? indName, ci with
    | some (.inductInfo iv), .defnInfo cv =>
      let mIdx := env.getModuleIdxFor? indName
      if impName != Name.str c "_impl" || iv.isUnsafe || iv.numCtors == 1 ||
          cv.safety != .safe || Lean.isExtern env c || !Lean.isProtected env c ||
          !Lean.isProtected env impName || env.getModuleIdxFor? c != mIdx ||
          env.getModuleIdxFor? impName != mIdx || cv.levelParams != iv.levelParams then
        false
      else
        let arity := iv.numParams + iv.numIndices + 1
        match peelNLams arity cv.value with
        | none => false
        | some cBody =>
          let (fn, args, altsStart) := (cBody.getAppFn, cBody.getAppArgs, arity + 1)
          let headOk :=
            fn == Expr.const (mkCasesOnName indName)
              (Level.one :: iv.levelParams.map Level.param) &&
            args.size == altsStart + iv.numCtors &&
            args[iv.numParams + 1 + iv.numIndices]! == Expr.bvar 0
          let argsOk := headOk &&
            allIdx iv.numParams (fun j =>
              args[j]! == Expr.bvar (iv.numIndices + iv.numParams - j)) &&
            allIdx iv.numIndices (fun k =>
              args[iv.numParams + 1 + k]! == Expr.bvar (iv.numIndices - k)) &&
            allIdx iv.numCtors fun i =>
              match iv.ctors[i]?.bind env.find? with
              | some (.ctorInfo cv') =>
                peelNLams cv'.numFields args[altsStart + i]! == some (.lit (.natVal i))
              | _ => false
          if !argsOk then
            false
          else
            match env.find? impName with
            | some (.defnInfo impVal) =>
              if Lean.isExtern env impName ||
                  (Lean.Compiler.getImplementedBy? env impName).isSome ||
                  impVal.levelParams != iv.levelParams || impVal.type != cv.type ||
                  impVal.safety != .unsafe || impVal.hints != .opaque then
                false
              else
                match peelNLams arity impVal.value with
                | some (.app (.app (.const tagFn [_]) indTy) (.bvar 0)) =>
                  tagFn == ``getObjTagNat && indTy.getAppFn.constName? == some indName
                | _ => false
            | _ => false
    | _, _ => false
  | _ => false

private def hasUnboundLevelParam (allowed : List Name) (e : Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)

private def isTrustedMeta (env : Environment) (isRoot : Bool) (c : Name) (ci : ConstantInfo) :
    Bool :=
  isTrustedMetaName (getModuleName? env) isRoot ci.isUnsafe (ci.type == .const ``Lean.Syntax []) c

private def isPartialPanicSite (initMods : Std.HashSet Name) (env : Environment) (c : Name) :
    Bool :=
  isPartialPanicSiteName initMods.contains (getModuleName? env) c

private abbrev AuditCSimpMap := Std.HashMap Name (Array Lean.Compiler.CSimp.Entry)

private def pushCSimpEntry (out : AuditCSimpMap) (e : Lean.Compiler.CSimp.Entry) :
    AuditCSimpMap :=
  let arr := out[e.fromDeclName]?.getD #[]
  if arr.any (·.thmName == e.thmName) then out else out.insert e.fromDeclName (arr.push e)

private def collectAllCSimp (env : Environment) : AuditCSimpMap :=
  let n := env.header.moduleNames.size
  let csExt := Lean.Compiler.CSimp.ext.ext.getState env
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
  | [] => stk
  | d :: ds => pushUnvisitedList vis (if vis.contains d then stk else stk.push d) ds
private def pushUsedConsts (vis : Std.HashSet Name) (stk : Array Name) (e : Expr)
    (skipPanic : Bool := false) : Array Name :=
  e.foldConsts stk fun d s =>
    if (skipPanic && isPanicLeaf d) || vis.contains d then s else s.push d
private def isTrustedStdlibMod (trustedStd : Std.HashSet Name) (env : Environment) (c : Name) :
    Bool := (getModuleName? env c).any trustedStd.contains

private def findEqDefName? (env : Environment) (c : Name) : Option Name :=
  let pub := c ++ `eq_def
  if env.contains pub then some pub
  else (getModuleName? env c).bind fun m =>
    let priv := ((Name.mkSimple "_private" ++ m).num 0) ++ pub
    if env.contains priv then some priv else none

private def isValidUnsafeRecPair (env : Environment) (c ur : Name) (ci uci : ConstantInfo) :
    Bool :=
  match ci, uci with
  | .defnInfo dv, .defnInfo uv =>
    dv.safety == .safe && uv.safety == .partial && uv.hints == .opaque &&
    env.getModuleIdxFor? ur == env.getModuleIdxFor? c &&
    uv.levelParams == dv.levelParams && uv.type == dv.type &&
    uv.all == dv.all.map (· ++ `_unsafe_rec) && !Lean.isExtern env ur &&
    (Lean.Compiler.getImplementedBy? env ur).isNone && !Lean.isMarkedMeta env ur &&
    !uv.value.hasFVar && !uv.value.hasMVar && !uv.value.hasLevelMVar &&
    !hasUnboundLevelParam uv.levelParams uv.value &&
    ((Lean.Elab.Structural.eqnInfoExt.find? env c).isSome ||
      (Lean.Elab.WF.eqnInfoExt.find? env c).isSome)
  | _, _ => false

private def hasForgedLcnfWithoutFdecl (env : Environment) (c : Name) : Bool :=
  !(IR.findEnvDecl env c matches some (.fdecl ..)) && !Lean.isExtern env c &&
    (Lean.Compiler.getImplementedBy? env c).isNone &&
    ((Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.baseExt c).isSome ||
      (Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt c).isSome ||
      (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt c).isSome)

private structure PurityStepAcc where
  stk : Array Name
  errs : Array String
  needsPriv : Bool
  allowedImp : Std.HashSet Name
  nonStdDecls : Std.HashMap Name ConstantInfo
  irRoots : Array Name
  axClean : Std.HashSet Name := {}
  hasCsimpErr : Bool := false

private def checkPurityNode (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (kernelVerified : Std.HashSet Name) (csimpMap : AuditCSimpMap) (isPriv : Bool)
    (root c : Name) (vis : Std.HashSet Name) (acc : PurityStepAcc) : PurityStepAcc :=
  match env.find? c with
  | none =>
    let errs :=
      if Lean.isMarkedMeta env c then acc.errs.push s!"meta decl {c} (from {root})" else acc.errs
    if !isPriv then
      { acc with errs, needsPriv := true }
    else
      { acc with errs := errs.push s!"unknown / missing decl {c} (from {root})" }
  | some ci =>
    let nonStdDecls :=
      if !isTrustedStdlibMod trustedStd env c && !kernelVerified.contains c then
        acc.nonStdDecls.insert c ci
      else acc.nonStdDecls
    let irRoots :=
      if (ci matches .defnInfo _ | .opaqueInfo _) && !isInitModule initMods env c then
        acc.irRoots.push c
      else acc.irRoots
    let errs :=
      if Lean.isMarkedMeta env c && !isTrustedMeta env (c == root) c ci then
        acc.errs.push s!"meta decl {c} (from {root})"
      else acc.errs
    let errs := if ci.isUnsafe then errs.push s!"unsafe decl {c} (from {root})" else errs
    let errs :=
      if c == root &&
          (hasUnboundLevelParam ci.levelParams ci.type ||
            (ci.value? (allowOpaque := true)).any (hasUnboundLevelParam ci.levelParams)) then
        errs.push s!"unbound Level.param in {c}"
      else errs
    let isPartialDef : Bool := match ci with | .defnInfo v => v.safety == .partial | _ => false
    let isOp := isOpaqueDecl env c ci
    let origKind := Lean.getOriginalConstKind? env c
    let isDefStub := ci.isAxiom && origKind == some .defn
    let isThmStub := ci.isAxiom && origKind == some .thm
    let (errs, needsPriv) :=
      if isPartialDef then
        (errs.push s!"partial decl {c} (from {root})", acc.needsPriv)
      else if isOp then
        if (ci.isAxiom && !isInitModule initMods env c) ||
            !isTrustedOpaque initMods env true c ci then
          (errs.push s!"partial/opaque decl {c} (from {root})", acc.needsPriv)
        else (errs, acc.needsPriv)
      else if isDefStub then
        let initStubOk := !isImpureInitDecl c &&
          (getModuleName? env c).any fun m => initMods.contains m && isPureInitStubModule m
        if !initStubOk then
          if !isPriv && !isInitModule initMods env c then (errs, true)
          else (errs.push s!"unexposed/impure def stub {c} (from {root})", acc.needsPriv)
        else (errs, acc.needsPriv)
      else if isThmStub then
        let initThmOk := !isImpureInitDecl c && isInitModule initMods env c
        if !initThmOk then
          if !isPriv then (errs, true)
          else (errs.push s!"unexposed/impure thm stub {c} (from {root})", acc.needsPriv)
        else (errs, acc.needsPriv)
      else if isImpureInitDecl c && !Lean.isExtern env c &&
          (Lean.Compiler.getImplementedBy? env c).isNone then
        (errs.push s!"impure Init decl {c} (from {root})", acc.needsPriv)
      else (errs, acc.needsPriv)
    let (errs, needsPriv, allowedImp) :=
      match Lean.Compiler.getImplementedBy? env c with
      | none => (errs, needsPriv, acc.allowedImp)
      | some impName =>
        let impOk := isTrustedInitImplementedBy initMods env c impName ci ||
          isGenuineCtorIdxImpl env c impName ci ||
          isAllowedNonCtorImpl initMods env isPriv c impName ci
        if impOk then (errs, needsPriv, acc.allowedImp.insert impName)
        else if !isPriv && (c matches .str _ "ctorIdx") && impName == Name.str c "_impl" then
          (errs, true, acc.allowedImp)
        else
          (errs.push s!"@[implemented_by {impName}] on {c} (from {root})",
            needsPriv, acc.allowedImp)
    let errs :=
      if Lean.isExtern env c && !isTrustedInitDef initMods env c ci then
        errs.push s!"@[extern] decl {c} (from {root})"
      else errs
    let isTrustStd := isTrustedStdlibMod trustedStd env c
    let errs :=
      if !isTrustStd && hasForgedLcnfWithoutFdecl env c then
        errs.push s!"forged LCNF baseExt/monoExt entry without .fdecl for {c} (from {root})"
      else errs
    let ur := c ++ `_unsafe_rec
    let (stk, errs) := match env.find? ur with
      | none => (acc.stk, errs)
      | some uci =>
        if isTrustStd then
          if env.getModuleIdxFor? ur == env.getModuleIdxFor? c then (acc.stk, errs)
          else (acc.stk, errs.push s!"shadowing _unsafe_rec decl {ur} on {c} (from {root})")
        else if isValidUnsafeRecPair env c ur ci uci then
          let skipP := isPartialPanicSite initMods env c
          let stk1 := match uci with
            | .defnInfo uv => uv.value.foldConsts acc.stk fun d s =>
                if (skipP && isPanicLeaf d) || uv.all.contains d || vis.contains d then s
                else s.push d
            | _ => acc.stk
          let stk2 := if (Lean.Elab.WF.eqnInfoExt.find? env c).isSome then
              match findEqDefName? env c with
              | some eqNm => if vis.contains eqNm then stk1 else stk1.push eqNm
              | none => stk1
            else stk1
          (stk2, errs)
        else if !isOp then
          (acc.stk, errs.push s!"shadowing _unsafe_rec decl {ur} on {c} (from {root})")
        else (acc.stk, errs)
    let (stk, errs, hasCsimpErr, axClean) :=
      (csimpMap[c]?.getD #[]).foldl (init := (stk, errs, acc.hasCsimpErr, acc.axClean))
        fun (s, es, csErr, axC) ent =>
          let csimpOk := isInitModule initMods env c &&
            isInitModule initMods env ent.thmName &&
            isInitModule initMods env ent.toDeclName &&
            !isImpureInitDecl ent.toDeclName
          let (es, csErr) :=
            if !csimpOk then
              (es.push s!"@[csimp] {c} -> {ent.toDeclName} via {ent.thmName} (from {root})", true)
            else (es, csErr)
          let (axC, csNonStd, csUnr) := collectAxiomsCached env axC ent.thmName
          let (es, csErr) :=
            csNonStd.foldl (init := (es, csErr)) fun (es2, _) ax =>
              (es2.push s!"disallowed @[csimp] axiom {ax} via {ent.thmName} (from {root})", true)
          let (es, csErr) :=
            csUnr.foldl (init := (es, csErr)) fun (es2, _) u =>
              (es2.push s!"unresolved @[csimp] constant {u} via {ent.thmName} (from {root})", true)
          let s := if vis.contains ent.thmName then s else s.push ent.thmName
          let s := if vis.contains ent.toDeclName then s else s.push ent.toDeclName
          (s, es, csErr, axC)
    let stk := pushUsedConsts vis stk ci.type
    let skipPanic := isPartialPanicSite initMods env c
    let stk :=
      match ci.value? (allowOpaque := true) with
      | some val =>
        let stk := pushUsedConsts vis stk val skipPanic
        match ci with
        | .defnInfo dv => pushUnvisitedList vis stk dv.all
        | _ => stk
      | none =>
        match ci with
        | .inductInfo v => pushUnvisitedList vis (pushUnvisitedList vis stk v.all) v.ctors
        | .ctorInfo v => if vis.contains v.induct then stk else stk.push v.induct
        | .recInfo v => pushUnvisitedList vis stk v.all
        | _ => stk
    { stk, errs, needsPriv, allowedImp, nonStdDecls, irRoots, axClean, hasCsimpErr }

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
    else
      let gd := declGroupRep decls d
      if gd == g then
        if isIndFam then (cyc?, seen, edges) else (some g, seen, edges)
      else if seen.contains gd then (cyc?, seen, edges)
      else (none, seen.insert gd, edges.push gd)

private partial def cycleDfsGo (adj : Std.HashMap Name (Array Name))
    (stk : Array (Name × Bool)) (col : Std.HashMap Name UInt8) :
    Option Name × Std.HashMap Name UInt8 :=
  match stk.back? with
  | none => (none, col)
  | some (n, done) =>
    let stk := stk.pop
    if done then
      cycleDfsGo adj stk (col.insert n 2)
    else
      match col[n]? with
      | some 2 => cycleDfsGo adj stk col
      | some _ => (some n, col)
      | none =>
        let col := col.insert n 1
        let stk := stk.push (n, true)
        let stk := (adj[n]?.getD #[]).foldl (init := stk) fun s d =>
          if col[d]? == some 2 then s else s.push (d, false)
        cycleDfsGo adj stk col

private def hasDeclCycle (decls : Std.HashMap Name ConstantInfo) : Option Name :=
  let (selfCyc, adj) := decls.fold (init := (none, ({} : Std.HashMap Name (Array Name))))
    fun (cyc?, adj) n ci =>
      if cyc?.isSome then (cyc?, adj)
      else
        let g := declGroupRep decls n
        let isInd := isIndFamilyInfo ci
        let cur := adj[g]?.getD #[]
        let seen0 := cur.foldl (init := ({} : Std.HashSet Name)) fun s x => s.insert x
        let st1 := addNodeEdges decls g isInd ci.type (none, seen0, cur)
        let st2 := match ci.value? (allowOpaque := true) with
          | some v => addNodeEdges decls g isInd v st1
          | none => st1
        (st2.1, adj.insert g st2.2.2)
  match selfCyc with
  | some c => some c
  | none =>
    (adj.fold (init := (none, ({} : Std.HashMap Name UInt8))) fun (found, col) root _ =>
      if found.isSome || col[root]?.isSome then (found, col)
      else cycleDfsGo adj #[(root, false)] col).1

private def checkInductFamilyReplayable (toReplay : Std.HashMap Name ConstantInfo) (c : Name)
    (iv : InductiveVal) : Bool :=
  iv.all.contains c &&
    iv.all.all fun a =>
      match toReplay[a]? with
      | some (.inductInfo ivA) =>
        ivA.ctors.all fun ct =>
          match toReplay[ct]? with
          | some (.ctorInfo _) => true
          | _ => false
      | _ => false

private def checkPreReplayDecl (env : Environment) (toReplay : Std.HashMap Name ConstantInfo)
    (c : Name) (ci : ConstantInfo) : Option String :=
  let isPart := match ci with | .defnInfo v => v.safety == .partial | _ => false
  if ci.isUnsafe || isPart then
    none
  else if ci.levelParams.eraseDups.length != ci.levelParams.length then
    some s!"duplicate level params in {c}"
  else if ci.type.hasFVar || ci.type.hasMVar || ci.type.hasLevelMVar ||
      hasUnboundLevelParam ci.levelParams ci.type then
    some s!"non-closed type in {c}"
  else
    let valBad := (ci.value? (allowOpaque := true)).any fun val =>
      val.hasFVar || val.hasMVar || val.hasLevelMVar || hasUnboundLevelParam ci.levelParams val
    if valBad then
      some s!"non-closed value in {c}"
    else
      match ci with
      | .thmInfo _ =>
        match Kernel.check env {} ci.type with
        | .error _ => some s!"kernel type-check failed on type of {c}"
        | .ok tyS =>
          match Kernel.whnf env {} tyS with
          | .ok (.sort l) =>
            if l.normalize != .zero then some s!"theorem {c} type is not Prop" else none
          | _ => some s!"type of {c} is not a Sort"
      | .inductInfo iv =>
        if checkInductFamilyReplayable toReplay c iv then none
        else some s!"malformed inductive family {c}"
      | _ => none

private def collectStdRoots (env : Environment) (trustedStd : Std.HashSet Name) : Array Name :=
  let idxMap := buildModIdxMap env.header.moduleNames
  let modData := env.header.moduleData
  let importedByStd := trustedStd.fold (init := ({} : Std.HashSet Name)) fun acc m =>
    match idxMap[m]? with
    | some i =>
      if h : i < modData.size then
        modData[i].imports.foldl (init := acc) fun s d =>
          if trustedStd.contains d.module then s.insert d.module else s
      else acc
    | none => acc
  let roots := trustedStd.fold (init := (#[] : Array Name)) fun acc m =>
    if importedByStd.contains m then acc else acc.push m
  roots.qsort Name.quickLt

private def collectUsedStdMods (env : Environment) (trustedStd : Std.HashSet Name)
    (decls : Std.HashMap Name ConstantInfo) : Std.HashSet Name := Id.run do
  let mut used : Std.HashSet Name := {}
  if trustedStd.contains `Init.Prelude then used := used.insert `Init.Prelude
  for sp in #[``String.ofList, ``Char.ofNat] do
    if let some m := getModuleName? env sp then
      if trustedStd.contains m then used := used.insert m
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
  let usedStd := collectUsedStdMods env trustedStd decls
  let cached? ← checkedKEnvRef.get
  if let some (loadedStd, kEnv) := cached? then
    if usedStd.all loadedStd.contains then return (loadedStd, kEnv, false)
  let seeds : Std.HashSet Name := match cached? with
    | some (loadedStd, _) => loadedStd.fold (init := usedStd) fun s m => s.insert m
    | none => usedStd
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
            match pubMap[c]? with
            | some pci =>
              if pci.isAxiom && !pci.isUnsafe && pci.name == ci.name &&
                  pci.levelParams == ci.levelParams && pci.type == ci.type then some pci
              else none
            | none => none
          else none
        match pubStub? with
        | some pci =>
          buildPubDeclsGo modDecls pubMap stk seen (pubDecls.insert c pci) (sealed.insert c)
        | none =>
          let stk := (ci.value? (allowOpaque := true)).elim stk fun v =>
            v.foldConsts stk fun d s => addN s d
          let stk := match ci with
            | .defnInfo v => v.all.foldl addN stk
            | .inductInfo v => (v.all ++ v.ctors).foldl addN stk
            | .ctorInfo v => addN stk v.induct
            | .recInfo v => v.all.foldl addN stk
            | _ => stk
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
    else
      let eff := eff.insert g (gBase[g]?.getD 0)
      let stk := (gAdj[g]?.getD #[]).foldl (init := stk.push (g, true)) fun s d =>
        if eff.contains d then s else s.push (d, false)
      computeGroupEffGo gBase gAdj stk eff

private def verifyModJobsIO (jobs : Array (Kernel.Environment × Std.HashMap Name ConstantInfo)) :
    IO Unit := do
  if jobs.isEmpty then return
  let sorted := jobs.qsort fun a b => a.2.size > b.2.size
  let runW (w numW : Nat) : IO (Option String) := do
    for h : j in [:sorted.size] do
      if j % numW != w then continue
      let (kSnap, modDecls) := sorted[j]
      try let _ ← Kernel.Environment.replay modDecls kSnap
      catch e => return some (toString e)
    return none
  let numW := min 4 sorted.size
  if numW <= 1 then
    if let some err ← runW 0 1 then throw <| .userError err
    return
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
    let seen0 := cur.foldl (init := ({} : Std.HashSet Name)) (·.insert ·)
    let addE (st : Std.HashSet Name × Array Name) (e : Expr) := e.foldConsts st fun d (sn, ar) =>
      if !toReplay.contains d then (sn, ar)
      else let gd := declGroupRep toReplay d
        if gd == g || sn.contains gd then (sn, ar) else (sn.insert gd, ar.push gd)
    let st1 := addE (seen0, cur) ci.type
    gAdj := gAdj.insert g ((ci.value? (allowOpaque := true)).elim st1 (addE st1)).2
  let mut gEff : Std.HashMap Name Nat := {}
  for (g, _) in gBase do
    if !gEff.contains g then gEff := computeGroupEffGo gBase gAdj #[(g, false)] gEff
  let modOf (c : Name) : Nat := gEff[declGroupRep toReplay c]?.getD (rawModOf c)
  let mut (bumpedMods, usedOutside) : Std.HashSet Nat × Std.HashSet Name := ({}, {})
  let mut byMod : Std.HashMap Nat (Std.HashMap Name ConstantInfo) := {}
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
    let modDecls := byMod[mIdx]!
    let isCons := trackImpAll && impAllCons.contains mIdx
    let baseK := if isCons then kImpAll else kPub
    let canSeal := mIdx < numMods && !bumpedMods.contains mIdx &&
      (modData[mIdx]?.any (·.isModule))
    let mut pubRes? : Option (Kernel.Environment × Std.HashMap Name ConstantInfo ×
        Std.HashSet Name) := none
    if canSeal then
      let pubMap ← getModulePubMap modNames[mIdx]!
      let seeds := modDecls.fold (init := (#[] : Array Name)) fun a c _ =>
        if !Lean.isPrivateName c || usedOutside.contains c then a.push c else a
      let (pubDecls, sealed) := buildPubDeclsGo modDecls pubMap seeds {} {} {}
      if !sealed.isEmpty then
        pubRes? ← try
          let k1 ← Kernel.Environment.replay pubDecls kPub
          pure (some (k1, pubDecls, sealed))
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
      let neededLater := hasLater &&
        modDecls.fold (init := false) fun b c _ => b || usedOutside.contains c
      if !isCons then kPub := kMod
      else if neededLater || !hasLater then
        kPub ← try Kernel.Environment.replay modDecls kPub catch _ => pure kMod
      if trackImpAll && mIdx < maxImpCons then
        kImpAll ← if isCons then pure kMod else Kernel.Environment.replay modDecls kImpAll
  verifyModJobsIO modJobs
  return (kPub, newSealed)

private abbrev KReplayCommit :=
  Std.HashSet Name × Kernel.Environment × Array Name × Std.HashSet Name ×
    Std.HashMap Name ConstantInfo × Bool

private def replayNonStdDeclsIO (env : Environment) (trustedStd : Std.HashSet Name)
    (nonStdDecls : Std.HashMap Name ConstantInfo) (root : Name)
    (sealUnexposed : Bool := false) : IO (Except (Array String) KReplayCommit) := do
  let (loadedStd, kEnv, expanded) ← getOrInitCheckedKEnv env trustedStd nonStdDecls
  let sealedK ← if expanded then pure {} else sealedKEnvRef.get
  let workDecls ← if expanded then do
      let prev ← replayedDeclsRef.get
      pure (prev.fold (init := nonStdDecls) fun m k v => if m.contains k then m else m.insert k v)
    else pure nonStdDecls
  let (toReplay, preErrs, added) := workDecls.fold
    (init := (({} : Std.HashMap Name ConstantInfo), (#[] : Array String), (#[] : Array Name)))
    fun (rep, es, ns) c ci =>
      match kEnv.find? c with
      | some ci' =>
        match ci, ci' with
        | .ctorInfo info, .ctorInfo info' =>
          if info == info' then (rep, es, ns.push c)
          else (rep, es.push s!"invalid constructor {c} (from {root})", ns)
        | .recInfo info, .recInfo info' =>
          if info == info' then (rep, es, ns.push c)
          else (rep, es.push s!"invalid recursor {c} (from {root})", ns)
        | _, _ =>
          let valEq := ci.value? (allowOpaque := true) == ci'.value? (allowOpaque := true) ||
            (sealedK.contains c && ci'.isAxiom)
          if ci.levelParams == ci'.levelParams && ci.type == ci'.type && valEq then
            (rep, es, ns.push c)
          else
            (rep, es.push s!"constant mismatch for {c} (from {root})", ns)
      | none => (rep.insert c ci, es, ns.push c)
  let preErrs := toReplay.fold (init := preErrs) fun es c ci =>
    match checkPreReplayDecl env toReplay c ci with
    | some err => es.push s!"{err} (from {root})"
    | none => es
  if !preErrs.isEmpty then return .error preErrs
  if toReplay.isEmpty then return .ok (loadedStd, kEnv, added, {}, workDecls, expanded)
  try
    let (kEnv', newSealed) ← replayByModuleIO env trustedStd toReplay kEnv sealUnexposed
    return .ok (loadedStd, kEnv', added, newSealed, workDecls, expanded)
  catch e =>
    let msg := toString e
    let suffix :=
      if (msg.splitOn "not a proposition").length > 1 && (msg.splitOn "not Prop").length <= 1 then
        " (not Prop)"
      else ""
    return .error #[s!"kernel replay failed for {root}: {msg}{suffix}"]

private partial def collectIRCallsGo (stk : Array IR.FnBody) (out : Array Name) : Array Name :=
  match stk.back? with
  | none => out
  | some b =>
    let stk := stk.pop
    match b with
    | .vdecl _ _ (.fap f _) n | .vdecl _ _ (.pap f _) n =>
      let out := if out.contains f then out else out.push f
      collectIRCallsGo (stk.push n) out
    | .jdecl _ _ v n => collectIRCallsGo ((stk.push n).push v) out
    | .vdecl _ _ _ n | .set _ _ _ n | .setTag _ _ n | .uset _ _ _ n
    | .sset _ _ _ _ _ n | .inc _ _ _ _ n | .dec _ _ _ _ n | .del _ n =>
      collectIRCallsGo (stk.push n) out
    | .case _ _ _ alts =>
      let stk := alts.foldl (init := stk) fun s a => s.push a.body
      collectIRCallsGo stk out
    | _ => collectIRCallsGo stk out

private def collectIRCalls (body : IR.FnBody) : Array Name := collectIRCallsGo #[body] #[]
private def irOwnerOf (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (env.find? n).isSome then n else irOwnerOf env p
  | n => n
private def irNormTy : IR.IRType → IR.IRType | .object => .tobject | t => t
private def irNormParams (xs : Array IR.Param) : Array IR.Param :=
  xs.map fun p => { p with ty := irNormTy p.ty }
private def addArgU (s : Std.HashSet Nat) : IR.Arg → Std.HashSet Nat
  | .var v => s.insert v.idx | .erased => s
private def addArgsU (s : Std.HashSet Nat) (xs : Array IR.Arg) : Std.HashSet Nat :=
  xs.foldl addArgU s
private def addExprU (s : Std.HashSet Nat) : IR.Expr → Std.HashSet Nat
  | .ctor _ ys | .fap _ ys | .pap _ ys => addArgsU s ys
  | .reuse x _ _ ys | .ap x ys => addArgsU (s.insert x.idx) ys
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x =>
    s.insert x.idx
  | .lit _ => s

private partial def irStripAuxGo (env : Environment) (b : IR.FnBody) :
    IR.FnBody × Array Name × Std.HashSet Nat :=
  let (stmts, term) := b.flatten
  let (term', aux0, u0) : IR.FnBody × Array Name × Std.HashSet Nat := match term with
    | .case t v vt as =>
      let (as', aa, uu) := as.foldl
        (init := ((#[] : Array IR.Alt), (#[] : Array Name), ({} : Std.HashSet Nat).insert v.idx))
        fun (r, a, u) x =>
          let (b', ab, ub) := irStripAuxGo env x.body
          (r.push (x.setBody b'), a ++ ab, ub.fold (init := u) fun s y => s.insert y)
      (.case t v (irNormTy vt) as', aa, uu)
    | .ret y => (term, #[], addArgU {} y)
    | .jmp _ ys => (term, #[], addArgsU {} ys)
    | _ => (term, #[], {})
  Id.run do
    let mut k := term'
    let mut aux := aux0
    let mut u := u0
    let mut idx := stmts.size
    while idx > 0 do
      idx := idx - 1
      match stmts[idx]! with
      | .inc .. | .dec .. => pure ()
      | .vdecl v t e _ =>
        let isDeadDrop := !u.contains v.idx && match e with
          | .lit _ => true
          | .fap f _ => f == ``Array.mkEmpty || f == ``Array.emptyWithCapacity
          | _ => false
        if !isDeadDrop then
          let (e', aux') : IR.Expr × Array Name := match e with
            | .fap f xs =>
              let f' := match f with
                | .str b "_redArg" => if (env.find? b).isSome then b else f
                | _ => f
              if (env.find? f').isSome then (.fap f' (xs.filter (· != .erased)), aux)
              else (.fap `_a xs, aux.push f)
            | .pap f xs =>
              if (env.find? f).isSome then (e, aux)
              else (.pap `_a xs, aux.push f)
            | _ => (e, aux)
          k := .vdecl v (irNormTy t) e' k
          aux := aux'
          u := addExprU u e'
      | .jdecl j p v _ =>
        let (v', av, uv) := irStripAuxGo env v
        k := .jdecl j (irNormParams p) v' k
        aux := av ++ aux
        u := uv.fold (init := u) fun s x => s.insert x
      | .set x i y _ =>
        k := .set x i y k
        u := addArgU (u.insert x.idx) y
      | .uset x i y _ =>
        k := .uset x i y k
        u := (u.insert x.idx).insert y.idx
      | .sset x i o y t _ =>
        k := .sset x i o y t k
        u := (u.insert x.idx).insert y.idx
      | .setTag x i _ =>
        k := .setTag x i k
        u := u.insert x.idx
      | .del x _ =>
        k := .del x k
        u := u.insert x.idx
      | _ => pure ()
    return (k, aux, u)

private def irStripAux (env : Environment) (b : IR.FnBody) : IR.FnBody × Array Name :=
  let (b', a, _) := irStripAuxGo env b
  (b', a)

private abbrev JmpLog := Std.HashMap (Nat × Nat) (Array (Array IR.Arg × Array IR.Arg))

private def renIRArg (ρ : IR.IndexRenaming) : IR.Arg → IR.Arg
  | .var v => .var ⟨ρ.getD v.idx v.idx⟩
  | .erased => .erased

private partial def findJpPerm (p0 p1 : Array IR.Param)
    (sites : Array (Array IR.Arg × Array IR.Arg))
    (tryBody : IR.IndexRenaming → Option JmpLog) (ρ : IR.IndexRenaming)
    (i : Nat) (used : Array Bool) (fuel : Nat) : Option JmpLog × Nat :=
  if fuel == 0 then (none, 0)
  else if h : i < p0.size then
    let rec loop (j : Nat) (rem : Nat) : Option JmpLog × Nat :=
      if rem == 0 then (none, 0)
      else if hj : j < p1.size then
        if !used[j]! && p0[i].ty == p1[j].ty &&
            sites.all (fun (a0, a1) => a0[i]! == a1[j]!) then
          let ρ' := IR.addVarRename ρ p0[i].x.idx p1[j].x.idx
          let (res?, rem') := findJpPerm p0 p1 sites tryBody ρ' (i + 1) (used.set! j true) rem
          if res?.isSome then (res?, rem') else loop (j + 1) rem'
        else
          loop (j + 1) rem
      else (none, rem)
    loop 0 fuel
  else
    (tryBody ρ, fuel - 1)

private partial def irBodyEq (ρ0 : IR.IndexRenaming) (jMap : Std.HashMap Nat Nat)
    (jmps0 : JmpLog) (b0_init b1_init : IR.FnBody) : Option JmpLog := Id.run do
  let mut ρ := ρ0
  let mut b0 := b0_init
  let mut b1 := b1_init
  while true do
    match b0, b1 with
    | .vdecl x0 t0 v0 k0, .vdecl x1 t1 v1 k1 =>
      if !(t0 == t1 && IR.aeqv ρ v0 v1) then return none
      ρ := IR.addVarRename ρ x0.idx x1.idx
      b0 := k0; b1 := k1
    | .set x0 i0 y0 k0, .set x1 i1 y1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && IR.aeqv ρ y0 y1) then return none
      b0 := k0; b1 := k1
    | .uset x0 i0 y0 k0, .uset x1 i1 y1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && IR.aeqv ρ y0 y1) then return none
      b0 := k0; b1 := k1
    | .sset x0 i0 o0 y0 t0 k0, .sset x1 i1 o1 y1 t1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && o0 == o1 && IR.aeqv ρ y0 y1 && t0 == t1) then
        return none
      b0 := k0; b1 := k1
    | .setTag x0 i0 k0, .setTag x1 i1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1) then return none
      b0 := k0; b1 := k1
    | .del x0 k0, .del x1 k1 =>
      if !(IR.aeqv ρ x0 x1) then return none
      b0 := k0; b1 := k1
    | .jdecl j0 p0 v0 k0, .jdecl j1 p1 v1 k1 =>
      if p0.size != p1.size then return none
      let jMap' := jMap.insert j0.idx j1.idx
      let some jmps1 := irBodyEq ρ jMap' jmps0 k0 k1 | return none
      let sites := jmps1[(j0.idx, j1.idx)]?.getD #[]
      let jmps2 := jmps1.erase (j0.idx, j1.idx)
      let tryV (ρv : IR.IndexRenaming) : Option JmpLog := irBodyEq ρv jMap jmps2 v0 v1
      let idOk := allIdx p0.size (fun i => p0[i]!.ty == p1[i]!.ty) &&
        sites.all fun (a0, a1) => a0 == a1
      if idOk then
        let mut ρId := ρ
        for i in [:p0.size] do
          ρId := IR.addVarRename ρId p0[i]!.x.idx p1[i]!.x.idx
        if let some r := tryV ρId then return some r
      return (findJpPerm p0 p1 sites tryV ρ 0 (Array.replicate p1.size false) 32).1
    | .case n0 x0 _ alts0, .case n1 x1 _ alts1 =>
      if !(n0 == n1 && IR.aeqv ρ x0 x1 && alts0.size == alts1.size) then return none
      let mut jmps := jmps0
      for i in [:alts0.size] do
        match alts0[i]!, alts1[i]! with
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
      let ys0' := ys0.map (renIRArg ρ)
      let cur := jmps0[(j0.idx, j1.idx)]?.getD #[]
      return some (jmps0.insert (j0.idx, j1.idx) (cur.push (ys0', ys1)))
    | .ret y0, .ret y1 =>
      return if IR.aeqv ρ y0 y1 then some jmps0 else none
    | .unreachable, .unreachable =>
      return some jmps0
    | _, _ => return none
  return none

private partial def irSubgraphEqGo (env : Environment) (newMap : Std.HashMap Name IR.Decl)
    (stk : Array (Name × Name)) (vis : Std.HashSet (Name × Name)) : Bool :=
  match stk.back? with
  | none => true
  | some (n0, n1) =>
    let stk := stk.pop
    if vis.contains (n0, n1) then
      irSubgraphEqGo env newMap stk vis
    else
      let vis := vis.insert (n0, n1)
      let d1? := match newMap[n1]? with | some d => some d | none => IR.findEnvDecl env n1
      match IR.findEnvDecl env n0, d1? with
      | some (.fdecl _ x0 t0 b0 _), some (.fdecl _ x1 t1 b1 _) =>
        match if irNormTy t0 == irNormTy t1 then
            IR.addParamsRename ∅ (irNormParams x0) (irNormParams x1) else none with
        | none => false
        | some ρ =>
          let (b0', a0) := irStripAux env b0
          let (b1', a1) := irStripAux env b1
          if a0.size != a1.size || (irBodyEq ρ {} {} b0' b1').isNone then false
          else
            let (ok, stk') := (a0.zip a1).foldl (init := (true, stk)) fun (ok, s) (f0, f1) =>
              if !ok then (false, s)
              else if newMap.contains f1 then (true, s.push (f0, f1))
              else if f0 == f1 then (true, s)
              else (false, s)
            if !ok then false else irSubgraphEqGo env newMap stk' vis
      | some (.extern _ x0 t0 e0), some (.extern _ x1 t1 e1) =>
        if irNormTy t0 != irNormTy t1 ||
            (IR.addParamsRename ∅ (irNormParams x0) (irNormParams x1)).isNone ||
            e0.entries != e1.entries then false
        else irSubgraphEqGo env newMap stk vis
      | _, _ => false

private def irDeclTopEq (env : Environment) (newMap : Std.HashMap Name IR.Decl) (c : Name) :
    Bool :=
  let cands := #[c, c ++ `_boxed, c ++ `_redArg, c ++ `_redArg ++ `_boxed]
  let roots := cands.filter fun r => r == c || (IR.findEnvDecl env r).isSome
  irSubgraphEqGo env newMap (roots.map fun r => (r, r)) {}

private def filterNonStdExtToFdecl {α β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (nameOf : α → Name) (env : Environment)
    (trustedStd : Std.HashSet Name) (acc : Environment) : Environment :=
  let (modNames, ee) := (env.header.moduleNames, ext.toEnvExtension)
  let s := ee.getState (asyncMode := .sync) acc
  let es := s.importedEntries.mapIdx fun i a =>
    if (modNames[i]?).any trustedStd.contains then a
    else a.filter fun x => IR.findEnvDecl env (nameOf x) matches some (.fdecl ..)
  ee.setState (asyncMode := .sync) (log := .unlogged) acc { s with importedEntries := es }

private def getOrMkCleanCompileEnv (env : Environment) (trustedStd initMods : Std.HashSet Name) :
    IO Environment := do
  let modNames := env.header.moduleNames
  if let some (cachedMods, ce) ← cleanCompileEnvRef.get then
    if cachedMods == modNames then return ce
  let (csExt, ee) := (Lean.Compiler.CSimp.ext.ext, Lean.Compiler.CSimp.ext.ext.toEnvExtension)
  let s := ee.getState (asyncMode := .sync) env
  let es := s.importedEntries.mapIdx fun i a =>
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
  let env1c := filterNonStdExtToFdecl Lean.Compiler.LCNF.baseExt (·.name) env trustedStd env1b
  let env1d := filterNonStdExtToFdecl Lean.Compiler.LCNF.monoExt (·.name) env trustedStd env1c
  let env1e := filterNonStdExtToFdecl Lean.Compiler.LCNF.impureSigExt (·.name) env trustedStd env1d
  let env2 := closedTermCacheExt.setState env1e {}
  let env3 := Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState env2 ([], {})
  let ce := Lean.Compiler.LCNF.impureExt.setState env3 {}
  cleanCompileEnvRef.set (some (modNames, ce)); return ce

private def isRecompilableDef (env : Environment) (trustedStd : Std.HashSet Name) (c : Name) :
    Option DefinitionVal :=
  if isTrustedStdlibMod trustedStd env c || Lean.isExtern env c ||
      (Lean.Compiler.getImplementedBy? env c).isSome then
    none
  else
    match env.find? c with
    | some (.defnInfo dv) =>
      if dv.safety == .safe && (IR.findEnvDecl env c matches some (.fdecl ..)) then some dv
      else none
    | _ => none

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
    let decls ← declNames.mapM Lean.Compiler.LCNF.toDecl
    let decls := Lean.Compiler.LCNF.markRecDecls decls
    let mgr := Lean.Compiler.LCNF.builtinPassManager
    let decls ← runLcnfPasses .pure .pure mgr.basePasses decls
    let decls ← runLcnfPasses .pure .pure mgr.monoPasses decls
    let sccs ← Lean.Compiler.LCNF.splitScc decls
    let mut out : Array IR.Decl := #[]
    for scc in sccs do
      let scc ← runLcnfPasses .pure .impure mgr.monoPassesNoLambda scc
      let irDs ← Lean.Compiler.LCNF.withPhase .impure do
        let scc ← runLcnfPasses .impure .impure mgr.impurePasses scc
        IR.toIR scc
      out := out ++ irDs
    return out

private def isCompilerAuxSuffix (s : String) : Bool :=
  s == "_redArg" || s == "_boxed" || s.startsWith "_lam_" || s.startsWith "_closed_" ||
  s.startsWith "_spec_" || s.startsWith "_elam_" || s.startsWith "_boxed_const_"

private def nameHasAtOrDot : Name → Bool
  | .str p s => s == "_at_" || s.contains '.' || nameHasAtOrDot p
  | .num p _ => nameHasAtOrDot p
  | .anonymous => false

private def isCompilerAuxOf (a n : Name) : Bool :=
  if n == a then true
  else if a.isPrefixOf n then
    let rec firstAfter : Name → Option String
      | .str p s => if p == a then some s else firstAfter p
      | .num p _ => firstAfter p
      | .anonymous => none
    (firstAfter n).any isCompilerAuxSuffix
  else if nameHasAtOrDot n then
    (n.toString.splitOn s!"._at_.{a}.").length > 1
  else
    false

private def isOwnAuxName (roots : List Name) (n : Name) : Bool :=
  roots.any (isCompilerAuxOf · n)

private def stripExtModAux {α β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (nameOf : α → Name) (e : Environment)
    (modIdx : ModuleIdx) (roots : List Name) : Environment :=
  let ee := ext.toEnvExtension
  let s := ee.getState (asyncMode := .sync) e
  let i := modIdx.toNat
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
  | .extern e0, .extern e1 => e0 == e1
  | _, _ => false

private def compileLcnfPhaseToIR (env : Environment) (isBase : Bool)
    (ds : Array (Lean.Compiler.LCNF.Decl .pure)) (opts : Options) :
    IO (Std.HashMap Name IR.Decl) := do
  let ctx : Core.Context := { fileName := "<audit-lcnf>", fileMap := default, options := opts }
  let (irDs, _) ← (Core.CoreM.toIO (ctx := ctx) (s := { env })) <|
      Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
    let ds ← Lean.Compiler.LCNF.cleanup ds
    let mgr := Lean.Compiler.LCNF.builtinPassManager
    let sccs ← if isBase then
        let d1 ← runLcnfPasses .pure .pure (#[Lean.Compiler.LCNF.toMono] ++ mgr.monoPasses) ds
        Lean.Compiler.LCNF.splitScc d1
      else
        ds.forM (·.saveMono)
        Lean.Compiler.LCNF.splitScc ds
    let monoTail := if isBase then mgr.monoPassesNoLambda
      else #[Lean.Compiler.LCNF.extractClosed, Lean.Compiler.LCNF.toImpure]
    let mut out : Array IR.Decl := #[]
    for scc in sccs do
      let scc ← runLcnfPasses .pure .impure monoTail scc
      let chunk ← Lean.Compiler.LCNF.withPhase .impure do
        IR.toIR (← runLcnfPasses .impure .impure mgr.impurePasses scc)
      out := out ++ chunk
    return out
  return irDs.foldl (init := ({} : Std.HashMap Name IR.Decl)) fun acc d => acc.insert d.name d

private def checkStoredLcnf (env cleanEnv e1 : Environment) (newMap : Std.HashMap Name IR.Decl)
    (recompDecls : List Name) (opts : Options) : IO Bool := do
  let cands := recompDecls.flatMap fun a =>
    if (IR.findEnvDecl env (a ++ `_redArg)).isSome then [a, a ++ `_redArg] else [a]
  for a in cands do
    if let some s0 := Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt a then
      let sigOk := match newMap[a]? with
        | some (.fdecl _ xs _ _ _) => s0.params.size == xs.size | _ => false
      if !sigOk then return false
  let stripExact (ext : Lean.Compiler.LCNF.DeclExt .pure) (e : Environment) : Environment :=
    match recompDecls.head?.bind env.getModuleIdxFor? with
    | none => e
    | some mIdx =>
      let (ee, i) := (ext.toEnvExtension, mIdx.toNat)
      let s := ee.getState (asyncMode := .sync) e
      if h : i < s.importedEntries.size then
        let flt := s.importedEntries[i].filter fun x => !cands.contains x.name
        ee.setState (asyncMode := .sync) (log := .unlogged) e
          { s with importedEntries := s.importedEntries.set i flt }
      else e
  let chkPhase (isBase : Bool) (ext : Lean.Compiler.LCNF.DeclExt .pure) : IO Bool := do
    let stored := cands.filterMap fun a => (Lean.Compiler.LCNF.getDeclCore? env ext a).map (a, ·)
    if stored.isEmpty then return true
    let st1 := ext.getState e1
    if stored.all fun (a, d0) => (st1.find? a).any (lcnfDeclAlphaEq d0 ·) then return true
    let runEnv := if isBase then stripExact Lean.Compiler.LCNF.monoExt
      (stripExact Lean.Compiler.LCNF.baseExt cleanEnv) else cleanEnv
    let irM ← compileLcnfPhaseToIR runEnv isBase (stored.toArray.map (·.2)) opts
    return stored.all fun (a, _) => irM.contains a && irDeclTopEq env irM a
  if !(← chkPhase true Lean.Compiler.LCNF.baseExt) then return false
  chkPhase false Lean.Compiler.LCNF.monoExt

private def verifyUnsafeRecOne (env : Environment) (c : Name) (dv uv : DefinitionVal) :
    IO (Except String Bool) := do
  let uSubst := uv.value.replace fun
    | .const n us => (Lean.Compiler.isUnsafeRecName? n).bind fun b =>
        if dv.all.contains b then some (mkConst b us) else none
    | _ => none
  let ctx : Core.Context := { fileName := "<audit-ur>", fileMap := default, maxHeartbeats := 0 }
  try
    let (ok, _) ← (Core.CoreM.toIO (ctx := ctx) (s := { env })) <| withAtLeastMaxRecDepth 8192 <|
      Meta.MetaM.run' do
        let us := dv.levelParams.map Level.param
        let cConst := mkConst c us
        let trivialLoop ← Meta.lambdaTelescope uSubst fun xs body =>
          Meta.withLocalDeclD `f dv.type fun f => do
            let b' := body.replace fun e => if e == cConst then some f else none
            Meta.isDefEq (mkAppN f xs) b'
        if trivialLoop then return false
        let checkEqThm (curEnv : Environment) (eqNm : Name) : MetaM Bool := do
          let some (.thmInfo tv) := curEnv.find? eqNm | return false
          if tv.levelParams != dv.levelParams then return false
          let (_, ns, unr) := collectAxiomsCached curEnv {} eqNm
          if !ns.isEmpty || !unr.isEmpty then return false
          let kOk := match Kernel.check curEnv {} tv.value with
            | .ok kt => (Kernel.isDefEq curEnv {} kt tv.type).toOption == some true
            | .error _ => false
          if !kOk then return false
          Meta.forallTelescope tv.type fun xs eqBody =>
            match eqBody.eq? with
            | some (_, lhs, rhs) =>
              pure (lhs == mkAppN cConst xs) <&&> Meta.isDefEq rhs (mkAppN uSubst xs)
            | none => pure false
        if let some wi := Lean.Elab.WF.eqnInfoExt.find? env c then
          let wfOk := ((env.find? wi.declNameNonRec).bind (·.value? true)).any fun v =>
            let cs := v.getUsedConstants
            cs.contains ``WellFounded.fix || cs.contains ``WellFounded.Nat.fix
          if !wfOk then return false
          match findEqDefName? env c with
          | some eqNm => return ← checkEqThm env eqNm | none => return false
        if (Lean.Elab.Structural.eqnInfoExt.find? env c).isSome then
          if let some eqNm := findEqDefName? env c then
            if ← checkEqThm env eqNm then return true
          if let some eqNm ← Meta.getUnfoldEqnFor? (nonRec := false) c then
            return ← checkEqThm (← getEnv) eqNm
        return false
    return .ok ok
  catch e => return .error (toString e)

private def compileAndCheckOne (env cleanEnv : Environment) (trustedStd : Std.HashSet Name)
    (dv : DefinitionVal) (c : Name) : IO (Except String Bool) := do
  let allDecls := normAllDecls c dv
  let recompDecls := allDecls.filter fun a => (isRecompilableDef env trustedStd a).isSome
  let workEnv := match env.getModuleIdxFor? c with
    | some mIdx =>
      let e1 := stripExtModAux Lean.Compiler.LCNF.impureSigExt (·.name) cleanEnv mIdx allDecls
      let e2 := stripExtModAux Lean.Compiler.LCNF.monoExt (·.name) e1 mIdx allDecls
      stripExtModAux Lean.Compiler.LCNF.baseExt (·.name) e2 mIdx allDecls
    | none => cleanEnv
  let runIn (e : Environment) (opts : Options) :
      IO (Option (Std.HashMap Name IR.Decl × Environment)) := do
    let ctx : Core.Context := { fileName := "<audit-ir>", fileMap := default, options := opts }
    let (ds?, st') ← (Core.CoreM.toIO (ctx := ctx) (s := { env := e })) <|
        withAtLeastMaxRecDepth 8192 do
      -- Recompile `recompDecls` (incl. `T.ctor.elim`); fail closed on `[macro_inline]`/matchers.
      if !(← recompDecls.allM (shouldRecompileFdecl e ·)) then return none
      return some (← compileToIRDirect allDecls.toArray recompDecls)
    return ds?.map fun ds =>
      (ds.foldl (init := ({} : Std.HashMap Name IR.Decl)) fun acc d => acc.insert d.name d, st'.env)
  let checkMap (newMap : Std.HashMap Name IR.Decl) (e1 : Environment) (opts : Options) :
      IO Bool := do
    if !(newMap.contains c &&
        recompDecls.all fun a => newMap.contains a && irDeclTopEq env newMap a) then
      return false
    checkStoredLcnf env cleanEnv e1 newMap recompDecls opts
  try
    match ← runIn workEnv {} with
    | none => return .ok false
    | some (m1, e1) =>
      if ← checkMap m1 e1 {} then return .ok true
      let opts2 := Lean.Compiler.LCNF.compiler.small.set {} 0
      if let some (m2, e2) ← runIn workEnv opts2 then
        if ← checkMap m2 e2 opts2 then return .ok true
      return .ok false
  catch e => return .error (toString e)

@[noinline] private def verifyIRRecompileIO (env : Environment)
    (trustedStd initMods : Std.HashSet Name) (irRoots : Array Name) (root : Name)
    (irVerified : Std.HashSet Name) : IO (Array String × Array Name) := do
  let mut seen := irVerified
  let mut todo : Array (Name × DefinitionVal) := #[]
  let mut urTodo : Array (Name × DefinitionVal × DefinitionVal) := #[]
  for c in irRoots do
    if seen.contains c then continue
    let isStd := isTrustedStdlibMod trustedStd env c
    if !isStd then
      if let (some (.defnInfo dv), some (.defnInfo uv)) :=
          (env.find? c, env.find? (c ++ `_unsafe_rec)) then
        urTodo := urTodo.push (c, dv, uv)
    if let some dv := isRecompilableDef env trustedStd c then
      seen := seen.insert c; todo := todo.push (c, dv)
    else if !isStd && (env.find? (c ++ `_unsafe_rec)).isSome then
      seen := seen.insert c
  if todo.isEmpty && urTodo.isEmpty then return (#[], #[])
  let cleanEnv ← if todo.isEmpty then pure env else getOrMkCleanCompileEnv env trustedStd initMods
  let runSlice (worker numW : Nat) : IO (Array String × Array Name × Std.HashSet Name) := do
    let mut (errs, added, urBad) : Array String × Array Name × Std.HashSet Name := (#[], #[], {})
    for j in [:urTodo.size] do
      if j % numW != worker then continue
      let (c, dv, uv) := urTodo[j]!
      match ← verifyUnsafeRecOne env c dv uv with
      | .ok true =>
        if (isRecompilableDef env trustedStd c).isNone then added := added.push c
      | .ok false =>
        urBad := urBad.insert c
        errs := errs.push s!"shadowing _unsafe_rec mismatch for {c} (from {root})"
      | .error msg =>
        urBad := urBad.insert c
        errs := errs.push s!"shadowing _unsafe_rec check failed for {c}: {msg} (from {root})"
    for j in [:todo.size] do
      if j % numW != worker then continue
      let (c, dv) := todo[j]!
      match ← compileAndCheckOne env cleanEnv trustedStd dv c with
      | .ok true => added := added.push c
      | .ok false => errs := errs.push s!"@[csimp] baked IR mismatch for {c} (from {root})"
      | .error msg =>
        errs := errs.push s!"@[csimp] baked IR recompilation failed for {c}: {msg} (from {root})"
    return (errs, added, urBad)
  let numW := min 4 (max todo.size urTodo.size)
  let (errs, added0, urBad) ← if numW <= 1 then runSlice 0 1 else do
    let mut tasks := #[]
    for w in [:numW] do tasks := tasks.push (← IO.asTask (runSlice w numW))
    let mut (es, ad, ub) : Array String × Array Name × Std.HashSet Name := (#[], #[], {})
    for tk in tasks do
      let (e1, a1, u1) ← IO.ofExcept tk.get
      es := es ++ e1; ad := ad ++ a1; ub := u1.fold (·.insert ·) ub
    pure (es, ad, ub)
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
    else
      let vis := vis.insert c
      let acc := checkPurityNode env trustedStd initMods kernelVerified csimpMap
        isPriv root c vis acc
      purityDfsGo env trustedStd initMods kernelVerified csimpMap isPriv root vis acc

private partial def scanIRFastGo (env : Environment) (initMods : Std.HashSet Name)
    (isPriv : Bool) (root origC : Name) (vis allowedImp : Std.HashSet Name)
    (stk : Array Name) (irVis : Std.HashSet Name) (errs : Array String) :
    Std.HashSet Name × Array String :=
  match stk.back? with
  | none => (irVis, errs)
  | some f =>
    let stk := stk.pop
    if irVis.contains f then
      scanIRFastGo env initMods isPriv root origC vis allowedImp stk irVis errs
    else
      let irVis := irVis.insert f
      let isOkIRCallee (cal : Name) : Bool :=
        isInitModule initMods env cal || allowedImp.contains cal || vis.contains cal ||
          match cal with
          | .str b "_impl" | .str b "_override" =>
            Lean.Compiler.getImplementedBy? env b == some cal && vis.contains b &&
              (env.find? b).any fun bci =>
                isGenuineCtorIdxImpl env b cal bci ||
                isAllowedNonCtorImpl initMods env isPriv b cal bci
          | _ => false
      let (stk, errs) := match IR.findEnvDecl env f with
        | some (.fdecl _ _ _ body _) =>
          (collectIRCalls body).foldl (init := (stk, errs)) fun (s, es) cal =>
            if (env.find? cal).isSome then
              if !isOkIRCallee cal then
                (s, es.push
                  s!"@[csimp] baked IR call {origC} -> {cal} outside kernel closure (from {root})")
              else (s, es)
            else if !irVis.contains cal && !isInitModule initMods env (irOwnerOf env cal) then
              (s.push cal, es)
            else (s, es)
        | some (.extern _ _ _ _) =>
          if f != origC && !isOkIRCallee (irOwnerOf env f) then
            (stk, errs.push
              s!"@[csimp] baked IR extern {origC} -> {f} outside kernel closure (from {root})")
          else (stk, errs)
        | none => (stk, errs)
      scanIRFastGo env initMods isPriv root origC vis allowedImp stk irVis errs

private def commitKReplay (kCommit? : Option KReplayCommit) : IO Unit := do
  if let some (loadedStd, kEnv', kAdded, newSealed, workDecls, expanded) := kCommit? then
    checkedKEnvRef.set (some (loadedStd, kEnv'))
    if expanded then sealedKEnvRef.set newSealed
    else if !newSealed.isEmpty then sealedKEnvRef.modify (newSealed.fold (·.insert ·) ·)
    if expanded then kernelVerifiedRef.set (kAdded.foldl (·.insert ·) {})
    else kernelVerifiedRef.modify fun s => kAdded.foldl (·.insert ·) s
    replayedDeclsRef.modify fun m =>
      workDecls.fold (init := m) fun acc k v => if acc.contains k then acc else acc.insert k v

private def runReplayAndIRIO (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (nonStdDecls : Std.HashMap Name ConstantInfo) (irRoots : Array Name)
    (root : Name) (sealUnexposed allowCommit : Bool) (errs0 : Array String) (errsBefore : Nat) :
    IO (Array String) := do
  let mut errs := errs0
  let mut kCommit? := none
  if let some cyc := hasDeclCycle nonStdDecls then
    errs := errs.push s!"cyclic declaration {cyc} (from {root})"
  else if errs.size == errsBefore && !nonStdDecls.isEmpty then
    match ← replayNonStdDeclsIO env trustedStd nonStdDecls root sealUnexposed with
    | .ok kc => kCommit? := some kc
    | .error kErrs => errs := errs ++ kErrs
  if allowCommit && errs.size == errsBefore then commitKReplay kCommit?
  if errs.size == errsBefore && !irRoots.isEmpty then
    let (irErrs, added) ← verifyIRRecompileIO env trustedStd initMods irRoots root
      (← irVerifiedRef.get)
    errs := errs ++ irErrs
    if allowCommit && !added.isEmpty then
      irVerifiedRef.modify fun s => added.foldl (·.insert ·) s
  return errs

/-- Iterative O(V + E) purity, kernel-replay, and IR-recompilation audit across reachable
    constants: checks `isUnsafe`, `isMarkedMeta`, `partial`/opaque, `@[extern]`,
    `@[implemented_by]`, `@[csimp]`, full kernel replay (including inductives, ctors, recursors,
    and cycles), fast IR call scan, and isolated IR recompilation with subgraph comparison. -/
@[noinline] private def checkPurityIO (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv : Bool) (root : Name)
    (visited axClean : Std.HashSet Name) (errors : Array String)
    (sealUnexposed : Bool := false) :
    IO (Std.HashSet Name × Std.HashSet Name × Array String × Bool) := do
  let errsBefore := errors.size
  let initAcc : PurityStepAcc := {
    stk := #[root], errs := errors, needsPriv := false,
    allowedImp := {}, nonStdDecls := {}, irRoots := #[], axClean := axClean }
  let (vis', acc) := purityDfsGo env trustedStd initMods (← kernelVerifiedRef.get) csimpMap
    isPriv root visited initAcc
  if allowDeferPriv && acc.needsPriv then return (visited, acc.axClean, errors, true)
  let (_, errsFast) := acc.irRoots.foldl (init := (({} : Std.HashSet Name), acc.errs))
    fun (iv, es) origC =>
      scanIRFastGo env initMods isPriv root origC vis' acc.allowedImp #[origC] iv es
  let errs ← runReplayAndIRIO env trustedStd initMods acc.nonStdDecls acc.irRoots root
    sealUnexposed (!acc.needsPriv && !acc.hasCsimpErr) errsFast errsBefore
  if errs.size == errsBefore && !acc.needsPriv && !acc.hasCsimpErr then
    return (vis', acc.axClean, errs, false)
  else return (visited, acc.axClean, errs, acc.needsPriv)

private def resolveAuditName (env : Environment) (modNm constNm : Name) : Option Name :=
  let qualNm := modNm ++ constNm
  if modNm != Name.anonymous && (env.find? qualNm).isSome then some qualNm
  else if (env.find? constNm).isSome then some constNm
  else
    let privPfx := (Name.mkSimple "_private" ++ modNm).num 0
    let (privQualNm, privNm) := (privPfx ++ qualNm, privPfx ++ constNm)
    if modNm != Name.anonymous && (env.find? privQualNm).isSome then some privQualNm
    else if (env.find? privNm).isSome then some privNm else none
private inductive AuditTier | std3 | attestObs deriving BEq, Inhabited
private inductive ObsKind | native | interp
private def tier0ExactRoots : Array String := #[
  "LeanQbe", "LeanQbeAmd64", "LeanQbeArm64", "LeanQbeBootstrap0",
  "LeanQbeBedrock2", "LeanQbeXed", "LeanQbeTest", "LeanQbeBootstrap0Test",
  "Claims", "Kraken", "KrakenAArch64", "KrakenRISCV",
  "KrakenRunnerX64", "KrakenRunnerAArch64", "KrakenRunnerRISCV",
  "Att2Intel", "Bedrock2C", "scripts" ]
private def isTier0Module (mod : Name) : Bool :=
  match mod.getRoot with
  | .str .anonymous rawRoot =>
    let s1 := if rawRoot.startsWith "«" then (rawRoot.drop 1).toString else rawRoot
    let rootStr := if s1.endsWith "»" then (s1.dropEnd 1).toString else s1
    tier0ExactRoots.contains rootStr || rootStr.startsWith "LeanQbeClaims" ||
      rootStr.startsWith "Main"
  | _ => false
private def privModOf? (c : Name) : Option Name :=
  match Lean.privatePrefix? c with | some (.num p 0) => go p | _ => none
where go : Name → Option Name
  | .str p s =>
    if p == Lean.privateHeader then some (.str .anonymous s) else (go p).map (.str · s)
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
private def amd64ByteSemConst : Name := `LeanQbe.T.Amd64.Native.byteSem
private def amd64ByteSemMod : Name := `LeanQbe.T.Amd64.Native.ByteSem
private def arm64ByteSemConst : Name := `LeanQbe.T.Arm64.Native.byteSem
private def arm64ByteSemMod : Name := `LeanQbe.T.Arm64.Native.ByteSem
private def codeImageReturnsConst : Name := `LeanQbe.T.Native.CodeImage.Returns
private def nativeSpecMod : Name := `LeanQbe.T.Native.Spec
private def interpCallResultConst : Name := `LeanQbe.T.Native.InterpCallResult
private def interpCallResultOkConst : Name := `LeanQbe.T.Native.InterpCallResult.ok
private def nativeInterpVMMod : Name := `LeanQbe.T.Native.InterpVM
private def interpFlatNatResultConst : Name := `LeanQbe.T.Native.interpFlatNatResult
private def nativeInterpCodecMod : Name := `LeanQbe.T.Native.InterpCodec
private def isPinnedNativeByteSem (env : Environment) (pinE : Expr) : Bool :=
  match pinE.consumeMData with
  | .const pinNm [] =>
    (pinNm == amd64ByteSemConst && getModuleName? env pinNm == some amd64ByteSemMod) ||
    (pinNm == arm64ByteSemConst && getModuleName? env pinNm == some arm64ByteSemMod)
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
    if seen.contains c then
      scanObsTypeClosureGo qEnv initMods stk seen extraMods missing
    else
      let seen := seen.insert c
      match qEnv.find? c with
      | none =>
        let missing := if missing.contains c then missing else missing.push c
        let extraMods := match privModOf? c with
          | some pm => pushModUnique extraMods pm
          | none => extraMods
        scanObsTypeClosureGo qEnv initMods stk seen extraMods missing
      | some ci =>
        let origKind := Lean.getOriginalConstKind? qEnv c
        let isDefOrThmStub := ci.isAxiom && (origKind == some .defn || origKind == some .thm)
        let extraMods :=
          if isDefOrThmStub then
            let initStubOk := !isImpureInitDecl c &&
              ((origKind == some .thm && isInitModule initMods qEnv c) ||
               (getModuleName? qEnv c).any fun m => initMods.contains m && isPureInitStubModule m)
            if !initStubOk && !isInitModule initMods qEnv c then
              match getModuleName? qEnv c with
              | some dm => pushModUnique extraMods dm
              | none => extraMods
            else extraMods
          else extraMods
        let stk := pushUsedConsts seen stk ci.type
        let stk := match ci.value? (allowOpaque := true) with
          | some val => pushUsedConsts seen stk val
          | none => stk
        scanObsTypeClosureGo qEnv initMods stk seen extraMods missing

private def scanObsTypeClosureMods (qEnv : Environment) (initMods : Std.HashSet Name)
    (roots : Array Name) : Array Name × Array Name :=
  scanObsTypeClosureGo qEnv initMods roots {} #[] #[]
private def isKernelStringLit (qEnv : Environment) (fnE : Expr) : Bool :=
  match fnE.consumeMData with
  | .lit (.strVal _) => true
  | e => match Kernel.whnf qEnv {} e with
    | .ok v => (v.consumeMData matches .lit (.strVal _)) | .error _ => false
private structure ObsVerifyState where
  (vis verifiedVis axClean obsNative obsInterp : Std.HashSet Name := {})
  (pendingRoots extraMods : Array Name := #[]) (pendingIrRoots : Array Name := #[])
  (pendingNonStd : Std.HashMap Name ConstantInfo := {}) (errs : Array String := #[])
  (needsPriv : Bool := false) (verifiedObs : Std.HashMap Name ObsKind := {})
private def recordObsKind (st : ObsVerifyState) (ax : Name) : ObsKind → ObsVerifyState
  | .native => { st with verifiedObs := st.verifiedObs.insert ax .native,
                         obsNative := st.obsNative.insert ax }
  | .interp => { st with verifiedObs := st.verifiedObs.insert ax .interp,
                         obsInterp := st.obsInterp.insert ax }
private def isTier0ObsAxiom (qEnv : Environment) (ax : Name) : Bool :=
  let userNm := Lean.privateToUserName ax
  isTier0Module ax || (privModOf? ax).any isTier0Module ||
    (getModuleName? qEnv ax).any isTier0Module ||
    (userNm.getPrefix.getPrefix != Name.anonymous && isTier0Module userNm)
private def checkObsProp (qEnv : Environment) (ty : Expr) : Bool :=
  match Kernel.check qEnv {} ty with
  | .ok (.sort .zero) => true
  | .ok kty => ((Kernel.whnf qEnv {} kty) matches .ok (.sort .zero))
  | .error _ => false

private def checkObsShape (qEnv : Environment) (obsKind : ObsKind) (ax thmLabel : String)
    (ty : Expr) : Option (Bool × String) :=
  let tyClean := ty.consumeMData
  let head := tyClean.getAppFn.consumeMData
  let args := tyClean.getAppArgs
  match obsKind with
  | .native =>
    let shapeOk := head == .const codeImageReturnsConst [] &&
      getModuleName? qEnv codeImageReturnsConst == some nativeSpecMod && args.size == 6
    if !shapeOk then
      some (false, s!"forged/malformed _native_obs type in {ax}: " ++
        s!"expected CodeImage.Returns (from {thmLabel})")
    else if !isPinnedNativeByteSem qEnv args[1]! then
      some (false, s!"unpinned or spoofed byteSem in {ax} (from {thmLabel})")
    else if !isKernelStringLit qEnv args[2]! then
      some (true, s!"non-literal entry symbol in _native_obs {ax} (from {thmLabel})")
    else none
  | .interp =>
    let eqHeadOk := match head with
      | .const ``Eq [u] => u.normalize == Level.one
      | _ => false
    if !eqHeadOk || args.size != 3 then
      some (false, s!"forged/malformed _interp_obs type in {ax}: " ++
        s!"expected Eq at Level 1 (from {thmLabel})")
    else
      let eqTyE := args[0]!.consumeMData
      let lhsE := args[1]!.consumeMData
      let rhsE := args[2]!.consumeMData
      let (lhsHead, lhsArgs) := (lhsE.getAppFn.consumeMData, lhsE.getAppArgs)
      let (rhsHead, rhsArgs) := (rhsE.getAppFn.consumeMData, rhsE.getAppArgs)
      let interpShapeOk :=
        eqTyE == .const interpCallResultConst [] &&
        getModuleName? qEnv interpCallResultConst == some nativeInterpVMMod &&
        lhsHead == .const interpFlatNatResultConst [] &&
        getModuleName? qEnv interpFlatNatResultConst == some nativeInterpCodecMod &&
        lhsArgs.size == 5 &&
        rhsHead == .const interpCallResultOkConst [] &&
        getModuleName? qEnv interpCallResultOkConst == some nativeInterpVMMod &&
        rhsArgs.size == 1
      if !interpShapeOk then
        some (false, s!"forged/malformed _interp_obs equation in {ax} (from {thmLabel})")
      else if !isKernelStringLit qEnv lhsArgs[1]! then
        some (true, s!"non-literal entry symbol in _interp_obs {ax} (from {thmLabel})")
      else none

private def tagObsErrs (ax : Name) (thmLabel : String) (errs : Array String) (i : Nat)
    (out : Array String) : Array String :=
  if h : i < errs.size then
    let out' := out.push s!"observation axiom {ax} type impurity: {errs[i]} (from {thmLabel})"
    tagObsErrs ax thmLabel errs (i + 1) out'
  else out
termination_by errs.size - i

private def verifyAttestObsAxiomType (qEnv : Environment) (trustedStd initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv hasNewMod : Bool)
    (obsKind : ObsKind) (thmLabel : String) (ax : Name) (typeRoots : Array Name)
    (st0 st : ObsVerifyState) : IO ObsVerifyState := do
  let errsBefore := st.errs.size
  let stAfter ← typeRoots.foldlM (init := st) fun acc c => do
    let (axC1, nonStd3, unresolved) := collectAxiomsCached qEnv acc.axClean c
    let errs1 := nonStd3.foldl (init := acc.errs) fun es cax =>
      es.push (s!"observation axiom {ax} type depends on non-std3 axiom " ++
        s!"{cax} via {c} (from {thmLabel})")
    let errs1 := unresolved.foldl (init := errs1) fun es u =>
      es.push (s!"observation axiom {ax} type depends on unresolved constant " ++
        s!"{u} via {c} (from {thmLabel})")
    let (vVis', axC2, errs', np) ← checkPurityIO qEnv trustedStd initMods csimpMap
      isPriv allowDeferPriv c acc.verifiedVis axC1 errs1 false
    let vis' := vVis'.fold (init := acc.vis) fun s n => s.insert n
    let tagged := tagObsErrs ax thmLabel errs' errs1.size errs1
    pure { acc with
      vis := vis', verifiedVis := vVis', axClean := axC2,
      errs := tagged, needsPriv := acc.needsPriv || np }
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
  let origKind := Lean.getOriginalConstKind? qEnv ax
  let badDecl := !ci.isAxiom || isOpaqueDecl qEnv ax ci || origKind == some .defn ||
    origKind == some .thm || ci.isUnsafe || Lean.isMarkedMeta qEnv ax || !ci.levelParams.isEmpty
  let ty := ci.type
  if badDecl then return fail st0 s!"invalid observation axiom declaration {ax} (from {thmLabel})"
  if ty.hasFVar || ty.hasMVar || ty.hasLevelMVar || ty.hasLevelParam then
    return fail st0 s!"non-closed observation axiom type in {ax} (from {thmLabel})"
  let typeRoots := ty.getUsedConstants
  let (discoveredMods, missingConsts) := scanObsTypeClosureMods qEnv initMods typeRoots
  let (extraMods, hasNewMod) := discoveredMods.foldl (init := (st0.extraMods, false))
    fun (ms, added) m => if ms.contains m then (ms, added) else (pushModUnique ms m, true)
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
  | some (deferrable, msg) =>
    if deferrable && allowDeferPriv && (!isPriv || hasNewMod) then
      return { st with needsPriv := true }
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
  let st1 ← nonStd3.foldlM (init := { st0 with axClean := axC1 }) fun st ax => do
    match tier with
    | .std3 => pure { st with errs := st.errs.push s!"disallowed axiom {ax} (from {thmLabel})" }
    | .attestObs =>
      verifyAttestObsAxiom qEnv trustedStd initMods csimpMap isPriv allowDeferPriv thmLabel ax st
  let st1 := unresolved.foldl (init := st1) fun st u =>
    { st with errs := st.errs.push s!"unresolved constant {u} in axiom closure (from {thmLabel})" }
  let kVerified ← kernelVerifiedRef.get
  let errsBefore := st1.errs.size
  let initAcc : PurityStepAcc := {
    stk := #[resolvedNm], errs := st1.errs, needsPriv := false,
    allowedImp := {}, nonStdDecls := {}, irRoots := #[], axClean := st1.axClean
  }
  let (vis', acc) := purityDfsGo qEnv trustedStd initMods kVerified csimpMap isPriv resolvedNm
    st1.vis initAcc
  if allowDeferPriv && acc.needsPriv then
    return { st1 with axClean := acc.axClean, needsPriv := true }
  let (_, errsFast) := acc.irRoots.foldl (init := (({} : Std.HashSet Name), acc.errs))
    fun (iv, es) origC =>
      scanIRFastGo qEnv initMods isPriv resolvedNm origC vis' acc.allowedImp #[origC] iv es
  if errsFast.size == errsBefore && !acc.needsPriv && !acc.hasCsimpErr then
    let pendingNonStd := acc.nonStdDecls.fold (init := st1.pendingNonStd) fun m k v =>
      if m.contains k then m else m.insert k v
    return { st1 with
      vis := vis', axClean := acc.axClean, errs := errsFast,
      pendingRoots := st1.pendingRoots.push resolvedNm,
      pendingNonStd := pendingNonStd,
      pendingIrRoots := st1.pendingIrRoots ++ acc.irRoots }
  else
    return { st1 with
      axClean := acc.axClean, errs := errsFast,
      needsPriv := st1.needsPriv || acc.needsPriv }

private def flushPendingReplayAndIR (qEnv : Environment) (trustedStd initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv : Bool) (st : ObsVerifyState) :
    IO ObsVerifyState := do
  if st.pendingRoots.isEmpty || (allowDeferPriv && st.needsPriv) then return st
  let batchErrs ← runReplayAndIRIO qEnv trustedStd initMods st.pendingNonStd st.pendingIrRoots
    st.pendingRoots[0]! true true #[] 0
  if batchErrs.isEmpty then
    return { st with
      verifiedVis := st.vis, pendingRoots := #[], pendingNonStd := {}, pendingIrRoots := #[] }
  if st.pendingRoots.size == 1 then
    return { st with
      vis := st.verifiedVis, errs := st.errs ++ batchErrs,
      pendingRoots := #[], pendingNonStd := {}, pendingIrRoots := #[] }
  let errsBeforeFb := st.errs.size
  let mut (vCur, axCur, errsCur, npCur) := (st.verifiedVis, st.axClean, st.errs, st.needsPriv)
  for r in st.pendingRoots do
    let (v', ax', es', np) ← checkPurityIO qEnv trustedStd initMods csimpMap
      isPriv allowDeferPriv r vCur axCur errsCur false
    vCur := v'; axCur := ax'; errsCur := es'; npCur := npCur || np
  if errsCur.size == errsBeforeFb then errsCur := errsCur ++ batchErrs
  return { st with
    vis := vCur, verifiedVis := vCur, axClean := axCur, errs := errsCur, needsPriv := npCur,
    pendingRoots := #[], pendingNonStd := {}, pendingIrRoots := #[] }

@[noinline] private def runAuditEntries (env : Environment) (isPriv allowDeferPriv : Bool)
    (grp : String) (tier : AuditTier) (entries : Array (Name × Name)) (printFp : Bool)
    (extraModsInit : Array Name := #[]) : IO AuditPassResult := do
  let qEnv := if isPriv then env.setExporting false else env
  let trustedStd ← collectTrustedStdlibMods qEnv
  let initMods := collectInitModules qEnv trustedStd
  let csimpMap := collectAllCSimp qEnv
  let mut st : ObsVerifyState := { extraMods := extraModsInit }
  let mut checked := 0
  let mut missing := false
  for (modNm, nm) in entries do
    if tier == .attestObs && isTier0Module modNm then
      st := { st with
        errs := st.errs.push
          s!"Tier-0 module '{modNm}' is forbidden in Tier-1 attest_obs audit (theorem {nm})" }
      continue
    match resolveAuditName qEnv modNm nm with
    | none =>
      IO.eprintln s!"FAIL [{grp}] missing constant: {nm}"
      missing := true
    | some resolvedNm =>
      if printFp then
        IO.println (sigFingerprintLine qEnv modNm resolvedNm)
      if tier == .attestObs &&
          (isTier0Module resolvedNm || (getModuleName? qEnv resolvedNm).any isTier0Module) then
        st := { st with
          errs := st.errs.push
            s!"Tier-0 declaration '{resolvedNm}' is forbidden in Tier-1 attest_obs audit" }
      else
        st ← auditResolvedConst qEnv trustedStd initMods csimpMap isPriv allowDeferPriv
          tier nm.toString resolvedNm st
      checked := checked + 1
  st ← flushPendingReplayAndIR qEnv trustedStd initMods csimpMap isPriv allowDeferPriv st
  return { checked, errs := st.errs, visSize := st.vis.size, obsNativeCount := st.obsNative.size,
           obsInterpCount := st.obsInterp.size, missing, needsPriv := st.needsPriv,
           extraMods := st.extraMods }

private def buildPrivImports (baseMods extraMods : Array Name) (useImportAll : Bool) :
    Array Import :=
  let pushImps (acc : Std.HashSet Name × Array Import) (impAll : Bool) (mods : Array Name) :=
    mods.foldl (init := acc) fun (seen, out) m =>
      if seen.contains m then (seen, out)
      else (seen.insert m, out.push { module := m, importAll := impAll })
  let acc1 := pushImps ({}, #[]) useImportAll baseMods
  (pushImps acc1 true extraMods).2

private partial def runWithPrivRetryGo (mods : Array Name)
    (step : Environment → Bool → Bool → Array Name → IO AuditPassResult)
    (loadedExtra : Array Name) (round : Nat) (useImportAll : Bool) : IO AuditPassResult := do
  unsafe enableInitializersExecution
  let (res, nextExtra?) ← do
    let env ← importModules (buildPrivImports mods loadedExtra useImportAll) {}
      (trustLevel := 0) (loadExts := true) (level := .private)
    let isFirst := round == 0
    let allowDefer := round < 2
    let res ← step env allowDefer isFirst loadedExtra
    if res.needsPriv && round < 2 then
      if res.extraMods.any (!loadedExtra.contains ·) then
        clearGlobalAuditCaches
        pure (res, some res.extraMods)
      else
        clearGlobalAuditCaches
        let resFinal ← step env false false loadedExtra
        pure (resFinal, none)
    else
      pure (res, none)
  match nextExtra? with
  | some newExtra => runWithPrivRetryGo mods step newExtra (round + 1) true
  | none => return res

private def runWithPrivRetry (mods : Array Name) (useImportAllInit : Bool)
    (step : Environment → Bool → Bool → Array Name → IO AuditPassResult) : IO AuditPassResult :=
  runWithPrivRetryGo mods step #[] 0 useImportAllInit

private def checkTier0NamespaceGuard (grp : String) (tier : AuditTier)
    (entries : Array (Name × Name)) : IO Bool := do
  if tier != .attestObs then return false
  let mut bad := false
  for (modNm, nm) in entries do
    if isTier0Module modNm then
      IO.eprintln (s!"FAIL [{grp}] Tier-0 module '{modNm}' is forbidden in Tier-1 " ++
        s!"attest_obs group (entry {nm})")
      bad := true
  return bad

private def auditEnv (grp : String) (tier : AuditTier) (mods : Array Name)
    (entries : Array (Name × Name)) (printFp : Bool := false) : IO (Nat × Bool) := do
  if ← checkTier0NamespaceGuard grp tier entries then
    IO.println
      s!"audit_axioms [{grp}]: 0 theorems checked (obs_native=0, obs_interp=0, visited=0, bad=1)"
    return (0, true)
  let res ← runWithPrivRetry mods (tier == .attestObs) fun env allowDefer isFirst extra =>
    runAuditEntries env true allowDefer grp tier entries (printFp && isFirst) extra
  clearGlobalAuditCaches
  let mut failed := res.missing
  for e in res.errs do IO.eprintln s!"FAIL [{grp}] {e}"; failed := true
  let msg := s!"audit_axioms [{grp}]: {res.checked} theorems checked"
  match tier with
  | .std3 => IO.println s!"{msg} (visited={res.visSize}, bad={res.errs.size})"
  | .attestObs =>
    IO.println (s!"{msg} (obs_native={res.obsNativeCount}, obs_interp={res.obsInterpCount}, " ++
      s!"visited={res.visSize}, bad={res.errs.size})")
  return (res.checked, failed)

private def parseTotalFromOutput (out : String) : Nat :=
  let prefix_ := "audit_axioms: TOTAL "
  (out.splitOn "\n").foldl (init := 0) fun acc ln =>
    if ln.startsWith prefix_ then
      (((ln.drop prefix_.length).toString.splitOn " ").head? >>= String.toNat?).getD acc
    else acc

private def retryPerModuleSubproc (grp : String) (mods : Array Name)
    (mkArgs : Name → Array String) (err : IO.Error) : IO (Nat × Bool) := do
  if mods.size <= 1 then
    IO.eprintln s!"FAIL [{grp}] importModules failed: {err}"; return (0, true)
  IO.println s!"NOTE [{grp}]: batch import failed ({err}); retrying per-module"
  let exe ← IO.appPath
  let mut (total, anyFail) := (0, false)
  for m in mods do
    let res ← IO.Process.output { cmd := exe.toString, args := mkArgs m }
    if !res.stdout.isEmpty then IO.print res.stdout
    if !res.stderr.isEmpty then IO.eprint res.stderr
    total := total + parseTotalFromOutput res.stdout
    if res.exitCode != 0 then anyFail := true
  return (total, anyFail)

private def auditGroup (manifestPath : String) (allowAttestObs : Bool) (grp : String)
    (tier : AuditTier) (entries : Array (Name × Name)) (printFp : Bool := false) :
    IO (Nat × Bool) := do
  if entries.isEmpty then return (0, false)
  if ← checkTier0NamespaceGuard grp tier entries then
    IO.println
      s!"audit_axioms [{grp}]: 0 theorems checked (obs_native=0, obs_interp=0, visited=0, bad=1)"
    return (0, true)
  let mut (modSeen, mods) : Std.HashSet Name × Array Name := ({}, #[])
  for (m, _) in entries do
    if !modSeen.contains m then modSeen := modSeen.insert m; mods := mods.push m
  try auditEnv grp tier mods entries printFp
  catch e =>
    let modFlag := if printFp then "--module-fp" else "--module"
    let pfxArgs : Array String := if allowAttestObs then #["--allow-attest-obs"] else #[]
    retryPerModuleSubproc grp mods (fun m => pfxArgs ++ #[modFlag, grp, m.toString, manifestPath]) e

private structure ManifestGroup where
  (name : String) (tier : AuditTier) (entries : Array (Name × Name)) deriving Inhabited
private def parseGroupHeaderTier (lineNo : Nat) (grp : String) (tag? : Option String)
    (allowAttestObs : Bool) : Except String AuditTier :=
  match tag? with
  | none => .ok (if allowAttestObs then .attestObs else .std3)
  | some "STD3" | some "TIER0_STD3" => .ok .std3
  | some "TIER1_ATTEST_OBS" =>
    if allowAttestObs then .ok .attestObs
    else .error
      s!"line {lineNo}: GROUP '{grp}' requests TIER1_ATTEST_OBS without --allow-attest-obs"
  | some other => .error s!"line {lineNo}: GROUP '{grp}' has unknown tier tag '{other}'"

private def parseManifest (content : String) (allowAttestObs : Bool) :
    Except String (Array ManifestGroup) := Id.run do
  let mut groups : Array ManifestGroup := #[]
  let mut curName : Option String := none
  let mut curTier : AuditTier := if allowAttestObs then .attestObs else .std3
  let mut curEntries : Array (Name × Name) := #[]
  let mut lineNo := 0
  for raw in content.splitOn "\n" do
    lineNo := lineNo + 1
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    let parts := (line.splitOn " ").filter (!·.isEmpty)
    if parts[0]? == some "GROUP" then
      if let some g := curName then
        groups := groups.push { name := g, tier := curTier, entries := curEntries }
      if parts.length < 2 then return .error s!"line {lineNo}: GROUP missing name"
      if parts.length > 3 then return .error s!"line {lineNo}: malformed GROUP header `{line}`"
      match parseGroupHeaderTier lineNo parts[1]! parts[2]? allowAttestObs with
      | .ok tier => curName := some parts[1]!; curTier := tier; curEntries := #[]
      | .error e => return .error e
    else
      if parts.length != 2 then return .error s!"line {lineNo}: malformed entry `{line}`"
      if curName.isNone then return .error s!"line {lineNo}: entry before GROUP header"
      curEntries := curEntries.push (parseName parts[0]!, parseName parts[1]!)
  if let some g := curName then
    groups := groups.push { name := g, tier := curTier, entries := curEntries }
  return .ok groups

private def childStdio : IO.Process.StdioConfig :=
  { stdin := .null, stdout := .piped, stderr := .piped }

private def runArgBatchesParallel (argBatches : Array (Array String)) (maxJobs : Nat) :
    IO (Nat × Bool) := do
  let exe ← IO.appPath
  let mut (total, failed, idx) := (0, false, 0)
  while idx < argBatches.size do
    let endIdx := min argBatches.size (idx + maxJobs)
    let mut children : Array (IO.Process.Child childStdio) := #[]
    for j in [idx:endIdx] do
      children := children.push (← IO.Process.spawn {
        toStdioConfig := childStdio, cmd := exe.toString, args := argBatches[j]! })
    for child in children do
      let errTask ← IO.asTask child.stderr.readToEnd
      let stdout ← child.stdout.readToEnd
      let stderr ← IO.ofExcept errTask.get
      let rc ← child.wait
      if !stdout.isEmpty then
        for ln in stdout.splitOn "\n" do
          if !ln.isEmpty && !ln.startsWith "audit_axioms: TOTAL " then IO.println ln
      if !stderr.isEmpty then IO.eprint stderr
      total := total + parseTotalFromOutput stdout
      if rc != 0 then failed := true
    idx := endIdx
  return (total, failed)

private def runGroupsParallel (manifestPath : String) (allowAttestObs : Bool)
    (groups : Array ManifestGroup) (printFp : Bool := false) : IO (Nat × Bool) :=
  let grpFlag := if printFp then "--group-fp" else "--group"
  let pfxArgs : Array String := if allowAttestObs then #["--allow-attest-obs"] else #[]
  runArgBatchesParallel (groups.map fun g => pfxArgs ++ #[grpFlag, g.name, manifestPath]) 6

/-! ## Elaborated Binder-Type Audit (`--check-binders <claims_manifest.json>`) -/

private structure ClaimSpec where
  (id status arch fileStr axiomsKind : String) (fileMod mod : Name)
  (theorems : Array Name) (forbidHyps : Array String) (genericCompiler : Bool)
private def inferClaimArch (modStr : String) : String :=
  if (modStr.splitOn "Arm64").length > 1 || (modStr.splitOn "AArch64").length > 1 then "arm64"
  else if (modStr.splitOn "X64").length > 1 || (modStr.splitOn "Amd64").length > 1 ||
      (modStr.splitOn "Bootstrap0").length > 1 then "x64"
  else "generic"
private def getOptJson {α : Type} [FromJson α] (j : Json) (k : String) (dflt : α) : α :=
  match j.getObjValAs? α k with | .ok v => v | .error _ => dflt
private def normalizeRelPath (raw : String) : Option String :=
  let s := (raw.trimAscii.toString.splitOn "\\").foldl
    (fun a p => if a.isEmpty then p else a ++ "/" ++ p) ""
  if s.isEmpty || s.startsWith "/" then none
  else
    let res? := (s.splitOn "/").foldlM (init := (#[] : Array String)) fun stk seg =>
      if seg.isEmpty || seg == "." then some stk
      else if seg == ".." then if stk.isEmpty then none else some stk.pop
      else some (stk.push seg)
    res?.bind fun stk => if stk.isEmpty then none else some (String.intercalate "/" stk.toList)
private def deriveModuleFromFile (fileStr : String) : String :=
  if fileStr.endsWith ".lean" then
    String.intercalate "." ((fileStr.dropEnd 5).toString.splitOn "/")
  else ""
private def isCoreOrTier0Mod (m : Name) : Bool :=
  m == Name.anonymous || isTier0Module m ||
    m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean
private def tier1PkgPrefixes : Array String :=
  #["native/", "attest/", "bv_decide_qbe/", "sundance_tactic/", "tier1/", "bench/grind_checkers/"]
private def tier1SrcSubdirs : Array String := #["Test/", "field/"]
private def validModulesForClaimFile (rawFile : String) : Array Name := Id.run do
  let some norm := normalizeRelPath rawFile | return #[]
  if !norm.endsWith ".lean" then return #[]
  let direct := parseName (deriveModuleFromFile norm)
  if direct == Name.anonymous then return #[]
  if isTier0Module direct then return #[direct]
  let mut out : Array Name := #[direct]
  let pushSafe (arr : Array Name) (subPath : String) : Array Name :=
    let cand := parseName (deriveModuleFromFile subPath)
    if isCoreOrTier0Mod cand || arr.contains cand then arr else arr.push cand
  for pfx in tier1PkgPrefixes do
    if norm.startsWith pfx then
      let sub := (norm.drop pfx.length).toString; out := pushSafe out sub
      for sd in tier1SrcSubdirs do
        if sub.startsWith sd then out := pushSafe out (sub.drop sd.length).toString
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
  let (fileStr, rawModStr) := (← getOptTrimStrField item id "file" "",
    ← getOptTrimStrField item id "module" "")
  let derivedFileModStr := deriveModuleFromFile ((normalizeRelPath fileStr).getD fileStr)
  let modStr := if rawModStr.isEmpty then derivedFileModStr else rawModStr
  let archRaw := getOptJson item "arch" ""
  let arch := if archRaw == "x64" || archRaw == "arm64" || archRaw == "generic" then archRaw
    else if archRaw == "core" then "generic" else inferClaimArch modStr
  let axiomsKind ← getOptTrimStrField item id "axioms" "std3"
  return {
    id, status, arch, fileStr, fileMod := parseName derivedFileModStr, mod := parseName modStr,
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
      let (redTy, whnfTy) := (← Meta.withTransparency .reducible (Meta.whnf bty), ← Meta.whnf bty)
      for e in #[bty, redTy, whnfTy] do
        for c in e.getUsedConstants do
          if !seen.contains c then seen := seen.insert c; out := out.push c
    return out
private def strictLandedForbidden : Array String :=
  #["ModuleOk", "PModuleOk", "HModuleOk", "LinkedCert", "LinkedCertScc", "XedDb.Wf"]

private def checkClaimBinders (env : Environment) (claim : ClaimSpec) (resolvedNm : Name) :
    IO (Array String) := do
  let some ci := env.find? resolvedNm | return #[s!"missing constant {resolvedNm}"]
  let ctx : Core.Context := { fileName := "<audit-binders>", fileMap := default }
  let (binderConsts, _) ← (Core.CoreM.toIO (ctx := ctx) (s := { env })) <| Meta.MetaM.run' <|
    collectBinderConsts ci.type
  let mut errs : Array String := #[]
  if claim.status == "landed" then
    for fh in claim.forbidHyps do
      if binderConsts.any (constMatchesPattern · fh) then
        errs := errs.push
          s!"claim '{claim.id}' ({resolvedNm}): landed theorem carries forbidden binder '{fh}'"
    if !claim.genericCompiler then
      for fh in strictLandedForbidden do
        if binderConsts.any (constMatchesPattern · fh) then
          errs := errs.push
            s!"claim '{claim.id}' ({resolvedNm}): landed non-generic theorem carries '{fh}'"
      let hasWfOrNodup := binderConsts.any fun c => constMatchesPattern c "Fn.Wf" ||
        constMatchesPattern c "Func.Wf" || constMatchesPattern c "Module.namesNodup" ||
        constMatchesPattern c "Fn.callsOk"
      let hasWpOrAcyc := binderConsts.any fun c =>
        constMatchesPattern c "Func.wp" || constMatchesPattern c "Module.checkAcyclic"
      if hasWfOrNodup && hasWpOrAcyc then
        errs := errs.push
          s!"claim '{claim.id}' ({resolvedNm}): landed theorem carries unfolded ModuleOk"
  return errs
private def validateClaimSpec (c : ClaimSpec) : Array String := Id.run do
  let mut errs : Array String := #[]
  if c.mod == Name.anonymous then errs := errs.push s!"claim '{c.id}': missing module"
  if c.axiomsKind == "std3" then pure ()
  else if c.axiomsKind == "attest_obs" then
    if isTier0Module c.mod || isTier0Module c.fileMod then
      let badMod := if isTier0Module c.mod then c.mod else c.fileMod
      errs := errs.push
        s!"claim '{c.id}' ({badMod}): axioms='attest_obs' is forbidden on Tier-0 module '{badMod}'"
  else errs := errs.push (s!"claim '{c.id}' ({c.mod}): invalid axioms kind " ++
    s!"'{c.axiomsKind}' (expected 'std3' or 'attest_obs')")
  if !c.fileStr.isEmpty then
    let validMods := validModulesForClaimFile c.fileStr
    if validMods.isEmpty then
      errs := errs.push s!"claim '{c.id}': invalid 'file' path '{c.fileStr}'"
    else if c.mod != Name.anonymous && !validMods.contains c.mod then
      errs := errs.push s!"claim '{c.id}': module '{c.mod}' does not match file '{c.fileStr}'"
  return errs

private def bindersSummaryLabel (claims : Array ClaimSpec) : String :=
  if claims.any (·.axiomsKind == "attest_obs") then "binders + std3/attest_obs"
  else "binders + std3"

@[noinline] private def runClaimsPass (groupClaims : Array ClaimSpec) (env : Environment)
    (isPriv allowDefer emitFp : Bool) (extraInit : Array Name := #[]) : IO AuditPassResult := do
  let qEnv := if isPriv then env.setExporting false else env
  let trustedStd ← collectTrustedStdlibMods qEnv
  let initMods := collectInitModules qEnv trustedStd
  let csimpMap := collectAllCSimp qEnv
  let mut st : ObsVerifyState := { extraMods := extraInit }
  let mut checked := 0
  for c in groupClaims do
    for ve in validateClaimSpec c do
      st := { st with errs := st.errs.push ve }
    for thm in c.theorems do
      match resolveAuditName qEnv c.mod thm with
      | none =>
        let missMsg := s!"claim '{c.id}' ({c.mod}): missing theorem {thm}"
        st := { st with errs := st.errs.push missMsg }
      | some resolvedNm =>
        if emitFp then IO.println (sigFingerprintLine qEnv c.mod resolvedNm)
        if c.axiomsKind == "std3" then
          st ← auditResolvedConst qEnv trustedStd initMods csimpMap isPriv allowDefer
            .std3 resolvedNm.toString resolvedNm st
        else if c.axiomsKind == "attest_obs" then
          if isTier0Module c.mod || isTier0Module c.fileMod || isTier0Module resolvedNm ||
              (getModuleName? qEnv resolvedNm).any isTier0Module then
            let t0Msg := s!"claim '{c.id}' ({resolvedNm}): " ++
              "axioms='attest_obs' is forbidden on Tier-0 declaration"
            st := { st with errs := st.errs.push t0Msg }
          else
            st ← auditResolvedConst qEnv trustedStd initMods csimpMap isPriv allowDefer
              .attestObs s!"{c.id}:{resolvedNm}" resolvedNm st
        else
          st := { st with
            errs := st.errs.push
              s!"claim '{c.id}' ({c.mod}): invalid axioms kind '{c.axiomsKind}'" }
        let bErrs ← checkClaimBinders qEnv c resolvedNm
        for be in bErrs do
          st := { st with errs := st.errs.push be }
        checked := checked + 1
  st ← flushPendingReplayAndIR qEnv trustedStd initMods csimpMap isPriv allowDefer st
  return { checked, errs := st.errs, visSize := st.vis.size, obsNativeCount := st.obsNative.size,
           obsInterpCount := st.obsInterp.size, missing := false, needsPriv := st.needsPriv,
           extraMods := st.extraMods }

private def auditClaimsGroup (jsonPath grp : String) (claims : Array ClaimSpec) :
    IO (Nat × Bool) := do
  let groupClaims := claims.filter (·.arch == grp)
  if groupClaims.isEmpty then return (0, false)
  let mut preErrs : Array String := #[]
  for c in groupClaims do preErrs := preErrs ++ validateClaimSpec c
  if !preErrs.isEmpty then
    for e in preErrs do IO.eprintln s!"FAIL [{grp}] {e}"
    IO.println s!"audit_axioms --check-binders [{grp}]: 0 theorems checked (bad={preErrs.size})"
    return (0, true)
  let hasAttestObs := groupClaims.any (·.axiomsKind == "attest_obs")
  let mut (modSeen, mods) : Std.HashSet Name × Array Name := ({}, #[])
  for c in groupClaims do
    if !modSeen.contains c.mod then modSeen := modSeen.insert c.mod; mods := mods.push c.mod
  try
    let res ← runWithPrivRetry mods hasAttestObs fun env allowDefer isFirst extra =>
      runClaimsPass groupClaims env true allowDefer isFirst extra
    clearGlobalAuditCaches
    for e in res.errs do IO.eprintln s!"FAIL [{grp}] {e}"
    IO.println
      s!"audit_axioms --check-binders [{grp}]: {res.checked} theorems checked (bad={res.errs.size})"
    return (res.checked, !res.errs.isEmpty)
  catch e =>
    retryPerModuleSubproc grp mods
      (fun m => #["--check-binders-module", grp, m.toString, jsonPath]) e

private def runCheckBindersAll (jsonPath : String) : IO UInt32 := do
  match parseClaimsJson (← IO.FS.readFile jsonPath) with
  | .error err => IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"; return 2
  | .ok claims =>
    let mut schemaErrs : Array String := #[]
    for c in claims do schemaErrs := schemaErrs ++ validateClaimSpec c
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
    IO.println s!"audit_axioms: TOTAL {total} theorems verified ({bindersSummaryLabel claims})"
    return 0

private def manifestSummaryLabel (allowAttestObs : Bool) : String :=
  if allowAttestObs then "0 unsafe, <= std3 + attest_obs" else "0 unsafe, <= std3"
private def runManifestMode (manifestPath : String) (allowAttestObs printFp : Bool) :
    IO UInt32 := do
  match parseManifest (← IO.FS.readFile manifestPath) allowAttestObs with
  | .error err => IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"; return 2
  | .ok groups =>
    let (total, failed) ← if groups.size <= 1 then do
        initSearchPath (← findSysroot)
        match groups[0]? with
        | none => pure (0, false)
        | some g => auditGroup manifestPath allowAttestObs g.name g.tier g.entries printFp
      else runGroupsParallel manifestPath allowAttestObs groups printFp
    if failed then IO.eprintln s!"audit_axioms: FAILED (checked {total} theorems)"; return 1
    IO.println
      s!"audit_axioms: TOTAL {total} theorems verified ({manifestSummaryLabel allowAttestObs})"
    return 0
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
        let modName := parseName targetMod
        auditEnv s!"{targetGrp}:{targetMod}" g.tier #[modName]
          (g.entries.filter (·.1 == modName)) printFp
    if failed then return 1
    IO.println
      s!"audit_axioms: TOTAL {cnt} theorems verified ({manifestSummaryLabel allowAttestObs})"
    return 0
private def usageMsg : String :=
  "Usage: audit_axioms [--strict-std3 | --allow-attest-obs] [--fingerprints] <manifest>" ++
    " | audit_axioms --check-binders <claims.json>"
private def conflictTierMsg : String :=
  "conflicting flags: --strict-std3 and --allow-attest-obs cannot be combined"
private def stripTierFlags :
    List String → Bool → Bool → Bool → Except String (Bool × Bool × List String)
  | "--strict-std3" :: rest, _, allowObs, fp =>
    if allowObs then .error conflictTierMsg else stripTierFlags rest true false fp
  | "--allow-attest-obs" :: rest, strict, _, fp =>
    if strict then .error conflictTierMsg else stripTierFlags rest false true fp
  | "--fingerprints" :: rest, strict, allowObs, _ => stripTierFlags rest strict allowObs true
  | args, _, allowObs, fp => .ok (allowObs, fp, args)
private def runCheckBindersSubset (jsonPath targetGrp : String)
    (modFilter? : Option Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match parseClaimsJson (← IO.FS.readFile jsonPath) with
  | .error err => IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"; return 2
  | .ok claims =>
    let subClaims := claims.filter fun c =>
      c.arch == targetGrp && (modFilter?.elim true (c.mod == ·))
    let (cnt, failed) ← auditClaimsGroup jsonPath targetGrp subClaims
    if failed then return 1
    IO.println s!"audit_axioms: TOTAL {cnt} theorems verified ({bindersSummaryLabel subClaims})"
    return 0

public def main (args : List String) : IO UInt32 := do
  match stripTierFlags args false false false with
  | .error msg => IO.eprintln s!"FAIL: {msg}\n{usageMsg}"; return 2
  | .ok (allowObs, fp, rest) =>
    match rest with
    | ["--group", grp, p] => runManifestTarget grp none p allowObs fp
    | ["--group-fp", grp, p] => runManifestTarget grp none p allowObs true
    | ["--module", grp, m, p] => runManifestTarget grp (some m) p allowObs fp
    | ["--module-fp", grp, m, p] => runManifestTarget grp (some m) p allowObs true
    | ["--check-binders", p] =>
      if allowObs || fp then IO.eprintln usageMsg; return 2
      runCheckBindersAll p
    | ["--check-binders-group", grp, p] =>
      if allowObs || fp then IO.eprintln usageMsg; return 2
      runCheckBindersSubset p grp none
    | ["--check-binders-module", grp, m, p] =>
      if allowObs || fp then IO.eprintln usageMsg; return 2
      runCheckBindersSubset p grp (some (parseName m))
    | [p] =>
      if p.startsWith "-" then IO.eprintln usageMsg; return 2
      runManifestMode p allowObs fp
    | _ => IO.eprintln usageMsg; return 2
