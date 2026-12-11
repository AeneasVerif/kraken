module

public meta import Lean

/-!
# Reusable `std3`-Only Environment Checker Core (`Std3GuardElab`)

Pure Lean metaprogramming guard (`0` `@[extern]`, `0` custom axioms, `<= std3`) enforcing that a
proof term `h : T` or declared constant is closed and valid in a `std3`-only Lean kernel
environment (`{propext, Classical.choice, Quot.sound}`) BEFORE native code execution or claim
publication. User-facing tactic/command syntax (`assert_std3`, `#assert_std3`) lives in
`LeanQbe.T.Native.Std3GuardSyntax` (re-exported by `LeanQbe.T.Native.Std3Guard`).

Also exports the canonical pure `Init`-typed TCB purity-allowlist functions in `public section`
(backed by phase-polymorphic `local macro` bodies) so `scripts/AuditAxioms.lean` imports them
directly in compiled non-meta code with zero policy duplication.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native.Std3Guard
open Lean (Name)

local macro "allowedStd3Axioms%" : term => `(#[``propext, ``Classical.choice, ``Quot.sound])

local macro "isPureInitStubModule%" : term => `(fun (m : Name) => let s := m.toString
  #[`Init.Prelude, `Init.Core, `Init.WFComputable, `Init.WFExtrinsicFix, `Init.Control.Basic,
    `Init.Control.Id, `Init.Control.Option, `Init.Control.Except, `Init.Control.State,
    `Init.Control.Reader].contains m ||
    s.startsWith "Init.Data." || s.startsWith "Init.Grind." || s.startsWith "Init.Control.Lawful")

local macro "isImpureInitDecl%" : term => `(fun (c : Name) =>
  #[``dbgTrace, ``dbgSleep, ``dbgStackTrace, ``dbgTraceVal, ``dbgTraceIfShared, ``panicCore,
    ``withIsExclusive, ``withIsExclusiveUnsafe, ``Lean.Order.fix].contains c ||
    #[`ShareCommon, `IO, `ST, `EIO, `BaseIO, `Task].contains c.getRoot)

local macro "isPanicLeaf%" : term => `(fun (d : Name) =>
  #[``panicCore, ``panic, ``panicWithPos, ``panicWithPosWithDecl].contains d)

local macro "isPartialPanicSiteName%" : term => `(fun (inInit : Name → Bool)
    (modOf? : Name → Option Name) (c : Name) =>
  let isBang := match c with
    | .str (.str _ p) "_f" | .str (.str _ p) "_sunfold" => p.endsWith "!"
    | .str _ s => s.endsWith "!" | _ => false
  (modOf? c).any fun m => let ms := m.toString
    (inInit m && (#[``List.get!Internal, .str ``List.get!Internal "_f", ``outOfBounds,
      ``String.Slice.Pos.sliceOrPanic].contains c ||
      ((m == `Init.GetElem || ms.startsWith "Init.Data.") && isBang))) ||
    ((ms.startsWith "Std.Data." || ms.startsWith "Std.Internal.List.") && isBang) ||
    (m == `Kraken.Layout && c == `Kraken.unresolvedLabel))

local macro "isTrustedMetaName%" : term => `(fun (modOf? : Name → Option Name)
    (isRoot isUns isStx : Bool) (c : Name) => !isRoot && !isUns &&
  ((isStx && match c with | .str _ s => s == "_autoParam" || s.startsWith "_auto_" | _ => false)
    || (#[`gimmickId, `gimmick, `gimmickInv].contains c && modOf? c == some `Kraken.Tactics)))

local macro "isTrustedOpaqueName%" : term => `(fun (inInit : Name → Bool)
    (modOf? : Name → Option Name) (alsoWF hasUnsRec ext : Bool) (c : Name) =>
  let mkP (m d : Name) := ((Name.mkSimple "_private" ++ m).num 0) ++ d
  (alsoWF && !ext && modOf? c == some `Init.WFExtrinsicFix && inInit `Init.WFExtrinsicFix &&
    #[mkP `Init.WFExtrinsicFix `WellFounded.opaqueFix,
      mkP `Init.WFExtrinsicFix `WellFounded.opaqueFix₂, ``WellFounded.opaqueFix₃].contains c) ||
  (!hasUnsRec && if !ext then
    (c == `Kraken.unresolvedLabel && modOf? c == some `Kraken.Layout) ||
    (c == ``Lean.opaqueId && (modOf? c).any inInit) ||
    (c == mkP `Init.Data.Iterators.Basic `Std.Internal.idOpaque &&
      modOf? c == some `Init.Data.Iterators.Basic && inInit `Init.Data.Iterators.Basic)
  else (modOf? c).any fun m => inInit m && match m with
    | `Init.Prelude => #[``mixHash, ``mixHash32, ``String.hash,
        ``System.Platform.getNumBits].contains c
    | `Init.Data.ByteArray.Basic => c == ``ByteArray.hash
    | `Init.Data.String.Bootstrap => #[`String.Internal, `Substring.Raw.Internal,
        `String.Pos.Raw.Internal].contains
        (match (c : Name) with | .str p _ | .num p _ => p | .anonymous => .anonymous)
    | _ => false))

local macro "classifySpecialImpl%" : term => `(fun (inInit : Name → Bool)
    (modOf? : Name → Option Name) (c imp : Name) =>
  let mkP (m d : Name) := ((Name.mkSimple "_private" ++ m).num 0) ++ d
  let (wfMod, bvMod) := (`Init.WFExtrinsicFix, `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic)
  let bvTgts : Array Name := #[
    `BVExpr.var, `BVExpr.const, `BVExpr.extract, `BVExpr.bin, `BVExpr.un, `BVExpr.append,
    `BVExpr.replicate, `BVExpr.shiftLeft, `BVExpr.shiftRight, `BVExpr.arithShiftRight,
    `BVExpr.casesOn, `BVLogicalExpr.literal, `BVLogicalExpr.const, `BVLogicalExpr.not,
    `BVLogicalExpr.gate, `BVLogicalExpr.ite, `BVLogicalExpr.casesOn].map (`Std.Tactic.BVDecide ++ ·)
  if c == ``List.attachWith && imp == mkP `Init.Data.List.Attach `List.attachWithImpl &&
      inInit `Init.Data.List.Attach && #[c, imp].all (modOf? · == some `Init.Data.List.Attach)
  then (1 : UInt8)
  else if inInit wfMod && modOf? c == some wfMod && modOf? imp == some wfMod &&
      #[(``WellFounded.extrinsicFix, mkP wfMod `WellFounded.opaqueFix),
        (``WellFounded.extrinsicFix₂, mkP wfMod `WellFounded.opaqueFix₂),
        (``WellFounded.extrinsicFix₃, ``WellFounded.opaqueFix₃)].contains (c, imp) then 2
  else if bvTgts.contains c && imp == Name.str c "_override" &&
      modOf? c == some bvMod && modOf? imp == some bvMod then 3 else 0)

public section
def allowedStd3Axioms : Array Name := allowedStd3Axioms%
def isPureInitStubModule := isPureInitStubModule%
def isImpureInitDecl := isImpureInitDecl%
def isPanicLeaf := isPanicLeaf%
def isPartialPanicSiteName := isPartialPanicSiteName%
def isTrustedMetaName := isTrustedMetaName%
def isTrustedOpaqueName := isTrustedOpaqueName%
def classifySpecialImpl := classifySpecialImpl%
end

public meta section
open Lean Meta Std

/-- Configuration controlling `@[extern]` / `@[implemented_by]` strictness. -/
structure Std3Config where allowInitRuntime : Bool := true deriving Repr, BEq, Inhabited

/-- Structured audit report produced by `auditExprStd3` and `auditDeclStd3`. -/
structure Std3Report where
  (axioms disallowedAxioms unsafeDecls externDecls : Array Name := #[])
  implementedByDecls : Array (Name × Name) := #[]
  csimpDecls : Array (Name × Name × Name) := #[]
  (metaDecls opaqueOrStubDecls missingDecls : Array Name := #[])
  fvarNames : Array String := #[]
  (hasMVar hasLevelMVar hasLevelParam : Bool := false)
  kernelError? : Option String := none
  violations : Array String := #[]
  deriving Repr, Inhabited

/-- Return `true` iff the report recorded zero violations. -/
def Std3Report.isOk (r : Std3Report) : Bool := r.violations.isEmpty

/-- Format all violations in `r` into a crisp multi-line diagnostic message. -/
def Std3Report.formatErrors (label : String) (r : Std3Report) : String :=
  r.violations.foldl (init := s!"std3 guard failed for {label} ({r.violations.size} violation(s)):")
    fun acc v => acc ++ "\n  - " ++ v

private def modOf? (e : Environment) (c : Name) :=
  (e.getModuleIdxFor? c).bind (e.header.moduleNames[·]?)

private def collectImportClosure (env : Environment) (root : Name) : HashSet Name := Id.run do
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let some rootIdx := modNames.idxOf? root | return {}
  let mut idxMap : HashMap Name Nat := {}
  for i in [:modNames.size] do idxMap := idxMap.insert modNames[i]! i
  let mut mods : HashSet Name := {}; let mut stk : Array Name := #[modNames[rootIdx]!]
  while !stk.isEmpty do
    let m := stk.back!; stk := stk.pop
    if !mods.contains m then
      mods := mods.insert m
      if let some i := idxMap[m]? then if h : i < modData.size then
        for d in modData[i].imports do if !mods.contains d.module then stk := stk.push d.module
  return mods

private def isInitMod (s : HashSet Name) (e : Environment) (c : Name) := (modOf? e c).any s.contains

private abbrev PrivCSimp := HashMap Name (Array Lean.Compiler.CSimp.Entry)
private abbrev PrivData := Environment × PrivCSimp
private abbrev NodeRes := Nat × Environment × Kernel.Environment × PrivCSimp × ConstantInfo
private abbrev VisSet := HashSet (Nat × Name)

private def addCSimp (m : PrivCSimp) (ent : ScopedEnvExtension.Entry Compiler.CSimp.Entry) :
    PrivCSimp :=
  let e := match ent with | .global x | .scoped _ x => x
  let arr := m[e.fromDeclName]?.getD #[]
  if arr.any (·.thmName == e.thmName) then m else m.insert e.fromDeclName (arr.push e)

private def collectModCSimp (env : Environment) : PrivCSimp := Id.run do
  let mut out : PrivCSimp := {}
  for i in [:env.header.moduleNames.size] do
    for ent in Lean.Compiler.CSimp.ext.ext.getModuleEntries env i do out := addCSimp out ent
  return out

private initialize baseCache :
    Mutex (Option ((Name × Array Name) × HashSet Name × PrivCSimp)) ← Mutex.new none

private def getBaseData (env : Environment) : IO (HashSet Name × PrivCSimp) :=
  baseCache.atomically do
    let key := (env.header.mainModule, env.header.moduleNames)
    if let some (ck, bd) ← get then if ck == key then return bd
    let bd := (collectImportClosure env `Init, collectModCSimp env); set (some (key, bd))
    return bd

private initialize privCache : Mutex (List System.FilePath × Array PrivData) ← Mutex.new ([], #[])

private def syncPrivPool : AtomicT (List System.FilePath × Array PrivData) IO
    (List System.FilePath × Array PrivData) := do
  if (← Lean.searchPathRef.get).isEmpty then (Lean.findSysroot >>= Lean.initSearchPath : IO Unit)
  let sp ← Lean.searchPathRef.get; let (cSp, pool) ← get
  if cSp == sp then return (sp, pool) else set (sp, (#[] : Array PrivData)); return (sp, #[])

private def getPrivPool := privCache.atomically syncPrivPool

private def loadPrivEnvFor (modName : Name) : IO (Option (Nat × PrivData × Array PrivData)) :=
  privCache.atomically do
    let (sp, pool) ← syncPrivPool
    for h : i in [:pool.size] do
      if pool[i].1.header.moduleNames.contains modName then return some (i + 1, pool[i], pool)
    let some env ← (try
        some <$> importModules #[{ module := modName }] {} (loadExts := false) (level := .private)
      catch _ => pure none) | return none
    let pd : PrivData := (env, collectModCSimp env); let pool' := pool.push pd
    set (sp, pool'); return some (pool'.size, pd, pool')

private def privModOf? (c : Name) : Option Name :=
  match Lean.privatePrefix? c with | some (.num p 0) => go p | _ => none
where go : Name → Option Name
  | .str p s => if p == Lean.privateHeader then some (.str .anonymous s) else (go p).map (.str · s)
  | _ => none

private def isDefStubIn (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  ci.isAxiom && Lean.getOriginalConstKind? env c == some .defn

private def isThmStubIn (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  ci.isAxiom && Lean.getOriginalConstKind? env c == some .thm

private def isPureInitStub (inits : HashSet Name) (e : Environment) (cfg : Std3Config) (c : Name) :=
  cfg.allowInitRuntime && !isImpureInitDecl% c &&
    (modOf? e c).any fun m => inits.contains m && isPureInitStubModule% m

private def resolveNode (cfg : Std3Config) (env : Environment) (inits : HashSet Name)
    (privs : Array PrivData) (envIdx : Nat) (c : Name) : IO (Array PrivData × Option NodeRes) := do
  let mkP idx (pd : PrivData) ci : NodeRes := (idx, pd.1, pd.1.checked.get, pd.2, ci)
  if envIdx > 0 then return (privs, privs[envIdx - 1]?.bind fun pd =>
    (pd.1.checked.get.find? c).map (mkP envIdx pd))
  if let some ci := env.checked.get.find? c then
    if ((isDefStubIn env c ci && !isPureInitStub inits env cfg c) || isThmStubIn env c ci) &&
        !isInitMod inits env c then
      if let some m := modOf? env c then if let some (pI, pd, ps) ← loadPrivEnvFor m then
        return (ps, some ((pd.1.checked.get.find? c).elim
          (0, env, env.checked.get, {}, ci) (mkP pI pd)))
    return (privs, some (0, env, env.checked.get, {}, ci))
  if let some m := privModOf? c then if env.header.moduleNames.contains m then
    if let some (pIdx, pd, privs') ← loadPrivEnvFor m then
      return (privs', (pd.1.checked.get.find? c).map (mkP pIdx pd))
  return (privs, none)

private def isOpaqueDecl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .opaqueInfo _) || Lean.getOriginalConstKind? env c == some .opaque

private def isTrustedOpaque (s : HashSet Name) (e : Environment) (wf : Bool) (c : Name)
    (ci : ConstantInfo) := !ci.isUnsafe && (Compiler.getImplementedBy? e c).isNone &&
  isTrustedOpaqueName% s.contains (modOf? e) wf (e.contains (c ++ `_unsafe_rec)) (isExtern e c) c

private def isTrustedInitDef (inits : HashSet Name) (e : Environment) (cfg : Std3Config)
    (c : Name) (ci : ConstantInfo) : Bool := cfg.allowInitRuntime && !ci.isUnsafe &&
  !isImpureInitDecl% c && isInitMod inits e c &&
  (!isOpaqueDecl e c ci || isTrustedOpaque inits e false c ci)

private def isTrustedInitImplementedBy (inits : HashSet Name) (pe : Environment)
    (ce : Kernel.Environment) (cfg : Std3Config) (c imp : Name) (ci : ConstantInfo) := Id.run do
  if !cfg.allowInitRuntime || ci.isUnsafe || isOpaqueDecl pe c ci ||
      isImpureInitDecl% c || !isInitMod inits pe c then return false
  let mut cur := imp; let mut seen : HashSet Name := ({} : HashSet Name).insert c
  for _ in [:32] do
    if seen.contains cur || !isInitMod inits pe cur || isImpureInitDecl% cur then return false
    seen := seen.insert cur
    let some curCi := ce.find? cur | return false
    if isOpaqueDecl pe cur curCi && !isTrustedOpaque inits pe false cur curCi then return false
    match Compiler.getImplementedBy? pe cur with | some n => cur := n | none => return true
  return false

private def pushU (a : Array Name) (n : Name) : Array Name := if a.contains n then a else a.push n

private def collectFVarLabels (lctx : LocalContext) (e : Expr) : Array String :=
  (Lean.collectFVars {} e).fvarIds.foldl (init := #[]) fun out fid =>
    let lbl := (lctx.find? fid).elim s!"<fvar {fid.name}>" fun d => s!"{d.userName} ({fid.name})"
    if out.contains lbl then out else out.push lbl

private def peelNLams : Nat → Expr → Option Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelNLams k b | _, _ => none

private def isGenuineCtorIdxImpl (pe : Environment) (ce : Kernel.Environment) (c impName : Name)
    (ci : ConstantInfo) : Bool := Id.run do
  let .str indName "ctorIdx" := c | return false
  let (some (.inductInfo iv), .defnInfo cv) := (ce.find? indName, ci) | return false
  let mIdx := pe.getModuleIdxFor? indName
  if impName != .str c "_impl" || iv.isUnsafe || iv.numCtors == 1 || cv.safety != .safe ||
      Lean.isExtern pe c || !Lean.isProtected pe c || !Lean.isProtected pe impName ||
      pe.getModuleIdxFor? c != mIdx || pe.getModuleIdxFor? impName != mIdx ||
      cv.levelParams != iv.levelParams then return false
  let arity := iv.numParams + iv.numIndices + 1
  let some cBody := peelNLams arity cv.value | return false
  let (fn, args, altsStart) := (cBody.getAppFn, cBody.getAppArgs, arity + 1)
  unless fn == Expr.const (mkCasesOnName indName) (Level.one :: iv.levelParams.map Level.param) &&
      args.size == altsStart + iv.numCtors &&
      args[iv.numParams + 1 + iv.numIndices]! == Expr.bvar 0 do return false
  for j in [:iv.numParams] do
    unless args[j]! == Expr.bvar (iv.numIndices + iv.numParams - j) do return false
  for k in [:iv.numIndices] do
    unless args[iv.numParams + 1 + k]! == Expr.bvar (iv.numIndices - k) do return false
  for i in [:iv.numCtors] do
    let some (.ctorInfo cv') := iv.ctors[i]?.bind ce.find? | return false
    unless peelNLams cv'.numFields args[altsStart + i]! == some (.lit (.natVal i)) do return false
  let some (.defnInfo impVal) := ce.find? impName | return false
  if Lean.isExtern pe impName || (Compiler.getImplementedBy? pe impName).isSome ||
      impVal.levelParams != iv.levelParams || impVal.type != cv.type ||
      impVal.safety != .unsafe || impVal.hints != .opaque then return false
  let some (.app (.app (.const tagFn [_]) indTy) (.bvar 0)) := peelNLams arity impVal.value
    | return false
  return tagFn == ``getObjTagNat && indTy.getAppFn.constName? == some indName

private def isAllowedExtraImpl (inits : HashSet Name) (pe : Environment) (ce : Kernel.Environment)
    (cfg : Std3Config) (c imp : Name) (ci : ConstantInfo) : Bool :=
  isGenuineCtorIdxImpl pe ce c imp ci || (cfg.allowInitRuntime && !ci.isUnsafe &&
    !isOpaqueDecl pe c ci && !Lean.isExtern pe c && !Lean.isExtern pe imp &&
    (Compiler.getImplementedBy? pe imp).isNone &&
    match classifySpecialImpl% inits.contains (modOf? pe) c imp with
    | 1 => true
    | 2 => (ce.find? imp).any (!ConstantInfo.isUnsafe ·)
    | 3 => match ce.find? imp with
      | some (.defnInfo v) => v.levelParams == ci.levelParams && v.type == ci.type | _ => false
    | _ => false)

private abbrev AuditEnvM := ReaderT Environment Id
private instance : MonadEnv AuditEnvM where getEnv := read; modifyEnv _ := pure ()

private def scanConstantClosure (roots : Array Name) (cfg : Std3Config)
    (visitedInit : VisSet := {}) : CoreM (Std3Report × Array (Nat × Name)) := withoutExporting do
  let privateEnv := (← getEnv).setExporting false; let mut privs := (← getPrivPool).2
  let (initMods, modCSimp) ← getBaseData privateEnv
  let csimpMap := (Compiler.CSimp.ext.getState privateEnv).map
  let locCSimp := (Compiler.CSimp.ext.ext.getState privateEnv).newEntries.foldl addCSimp {}
  let mut allAxioms : HashSet Name := {}
  let mut visited : VisSet := roots.foldl (init := visitedInit) fun s r =>
    if Lean.isMarkedMeta privateEnv r || (Lean.privatePrefix? r).isSome then s.erase (0, r) else s
  let mut newImp : Array (Nat × Name) := #[]
  let recImp (a : Array (Nat × Name)) (idx : Nat) (n : Name) :=
    if (idx > 0 || (privateEnv.getModuleIdxFor? n).isSome) && !visitedInit.contains (idx, n) then
      a.push (idx, n)
    else a
  let mut stack : Array (Nat × Name) := roots.map (0, ·); let mut scan : Std3Report := {}
  while !stack.isEmpty do
    let (envIdx, c) := stack.back!; stack := stack.pop
    if visited.contains (envIdx, c) then continue
    visited := visited.insert (envIdx, c); newImp := recImp newImp envIdx c
    let (privs', resolved?) ← resolveNode cfg privateEnv initMods privs envIdx c; privs := privs'
    match resolved? with
    | none =>
      if Lean.isMarkedMeta privateEnv c ||
          (envIdx > 0 && (privs[envIdx - 1]?).any (Lean.isMarkedMeta ·.1 c)) then
        scan := { scan with metaDecls := pushU scan.metaDecls c }
      scan := { scan with missingDecls := pushU scan.missingDecls c }
    | some (curIdx, curEnv, curChecked, curCSimp, ci) =>
      if curIdx != envIdx then
        if visited.contains (curIdx, c) && !roots.contains c then continue
        visited := visited.insert (curIdx, c); newImp := recImp newImp curIdx c
      let isThmStub := isThmStubIn curEnv c ci
      if (curIdx == 0 && (privateEnv.find? c).isSome) || isThmStub then
        let axEnv := if curIdx == 0 then privateEnv else curEnv
        for ax in Id.run ((Lean.collectAxioms c : AuditEnvM (Array Name)).run axEnv) do
          allAxioms := allAxioms.insert ax
      if Lean.isMarkedMeta curEnv c && !isTrustedMetaName% (modOf? curEnv)
          (roots.contains c) ci.isUnsafe (ci.type == .const ``Lean.Syntax []) c then
        scan := { scan with metaDecls := pushU scan.metaDecls c }
      if ci.isUnsafe then scan := { scan with unsafeDecls := pushU scan.unsafeDecls c }
      let isPartialDef := match ci with | .defnInfo v => v.safety == .partial | _ => false
      let (isOp, isDefStub) := (isOpaqueDecl curEnv c ci, isDefStubIn curEnv c ci)
      if ci.isAxiom && !isOp && !isDefStub && !isThmStub then allAxioms := allAxioms.insert c
      let badOp := isPartialDef ||
        (isOp && !(cfg.allowInitRuntime && isTrustedOpaque initMods curEnv true c ci)) ||
        (isDefStub && !isPureInitStub initMods curEnv cfg c) ||
        (isThmStub && (isImpureInitDecl% c || !isInitMod initMods curEnv c)) ||
        (!isOp && !isDefStub && !isThmStub && isImpureInitDecl% c && !Lean.isExtern curEnv c &&
          (Compiler.getImplementedBy? curEnv c).isNone)
      if badOp then scan := { scan with opaqueOrStubDecls := pushU scan.opaqueOrStubDecls c }
      if let some impName := Compiler.getImplementedBy? curEnv c then
        if !(isTrustedInitImplementedBy initMods curEnv curChecked cfg c impName ci ||
            isAllowedExtraImpl initMods curEnv curChecked cfg c impName ci) &&
            !scan.implementedByDecls.contains (c, impName) then
          scan := { scan with implementedByDecls := scan.implementedByDecls.push (c, impName) }
      if Lean.isExtern curEnv c && !isTrustedInitDef initMods curEnv cfg c ci then
        scan := { scan with externDecls := pushU scan.externDecls c }
      let csimpHits := #[modCSimp, curCSimp, locCSimp].foldl
        (init := (csimpMap.find? c).elim #[] (#[·])) fun h m => (m[c]?.getD #[]).foldl
          (fun a p => if a.any (·.thmName == p.thmName) then a else a.push p) h
      let pushK (s : Array (Nat × Name)) i d := if visited.contains (i, d) then s else s.push (i, d)
      for e in csimpHits do
        let tI := if curIdx > 0 && (curChecked.find? e.thmName).isNone then 0 else curIdx
        let dI := if curIdx > 0 && (curChecked.find? e.toDeclName).isNone then 0 else curIdx
        let isInitAt i := isInitMod initMods (if i == 0 then privateEnv else curEnv)
        let csimpOk := cfg.allowInitRuntime && isInitMod initMods curEnv c &&
          isInitAt tI e.thmName && isInitAt dI e.toDeclName && !isImpureInitDecl% e.toDeclName
        if !csimpOk && !scan.csimpDecls.contains (c, e.toDeclName, e.thmName) then
          scan := { scan with csimpDecls := scan.csimpDecls.push (c, e.toDeclName, e.thmName) }
        stack := pushK (pushK stack tI e.thmName) dI e.toDeclName
      stack := ci.type.foldConsts stack (fun d s => pushK s curIdx d)
      let skipP := cfg.allowInitRuntime &&
        isPartialPanicSiteName% initMods.contains (modOf? curEnv) c
      match ci.value? (allowOpaque := true) with
      | some val => stack := val.foldConsts stack fun d s =>
          if skipP && isPanicLeaf% d then s else pushK s curIdx d
      | none => match ci with
        | .inductInfo v => for d in v.all ++ v.ctors do stack := pushK stack curIdx d
        | .ctorInfo v => stack := pushK stack curIdx v.induct
        | .recInfo v => for d in v.all do stack := pushK stack curIdx d
        | _ => pure ()
  let axs := allAxioms.toArray.qsort Name.lt; let bad := axs.filter (!allowedStd3Axioms%.contains ·)
  return ({ scan with axioms := axs, disallowedAxioms := bad }, newImp)

private def mkReport (r : Std3Report) (fvarNames : Array String)
    (hasMVar hasLevelMVar hasLevelParam : Bool) (kernelError? : Option String) : Std3Report :=
  let vs := Id.run do
    let mut vs : Array String := if fvarNames.isEmpty then #[] else
      #[s!"local hypothesis / section variable (FVar): {", ".intercalate fvarNames.toList}"]
    for (b, m) in #[(hasMVar, "unresolved expression metavariable (MVar)"),
        (hasLevelMVar, "unresolved universe level metavariable (LevelMVar)"),
        (hasLevelParam, "unbound universe level parameter (Level.param)")] do
      if b then vs := vs.push m
    let add xs p a := xs.foldl (fun v x => v.push s!"{p}{x}") a
    for (xs, p) in #[(r.missingDecls, "unknown / unchecked constant: "),
      (r.disallowedAxioms, "disallowed axiom outside std3: "),
      (r.unsafeDecls, "unsafe declaration in transitive closure: "),
      (r.metaDecls, "meta declaration in transitive closure: "),
      (r.opaqueOrStubDecls, "partial / opaque / unexposed declaration in transitive closure: ")] do
      vs := add xs p vs
    for (c, imp) in r.implementedByDecls do
      vs := vs.push s!"@[implemented_by {imp}] override in transitive closure: {c}"
    for (c, toD, thm) in r.csimpDecls do
      vs := vs.push s!"@[csimp] override {c} -> {toD} (via {thm}) in transitive closure"
    vs := add r.externDecls "@[extern] declaration in transitive closure: " vs
    return kernelError?.elim vs fun kerr => vs.push s!"kernel type-check failed: {kerr}"
  { r with fvarNames, hasMVar, hasLevelMVar, hasLevelParam, kernelError?, violations := vs }

private def fmtKEx (x : Kernel.Exception) : CoreM String := do
  (x.toMessageData (← getOptions)).toString

private def hasUnboundLevelParam (allowed : List Name) (e : Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)

private def checkKernelVal (env : Environment) (e : Expr) (exp? : Option Expr := none)
    (vTag := "") (mismatch := "kernel-inferred type is not defeq to expected type") :
    CoreM (Option Expr × Option String) := do
  match Kernel.check env {} e with
  | .error ex => return (none, some s!"{vTag}{← fmtKEx ex}")
  | .ok kty =>
    let some exp := exp? | return (some kty, none)
    match Kernel.check env {} exp with
    | .error ex => return (some kty, some s!"expected type invalid: {← fmtKEx ex}")
    | .ok _ => match Kernel.isDefEq env {} kty exp with
      | .error ex => return (some kty, some (← fmtKEx ex))
      | .ok ok => return (some kty, if ok then none else some mismatch)

private def isAllowedTrustLevel (t : UInt32) : Bool := t == 0 || t == 1024 || t == 1025

private def kernelTrustRep? (env : Environment) : CoreM (Option Std3Report) := do
  let err? := if Lean.debug.skipKernelTC.get (← getOptions) then
      some "debug.skipKernelTC is enabled"
    else if !isAllowedTrustLevel env.header.trustLevel then
      some s!"unexpected environment trustLevel ({env.header.trustLevel})"
    else none
  return err?.map fun e => { kernelError? := some e, violations := #[s!"kernel trust failed: {e}"] }

private def auditExprStd3Core (h : Expr) (expectedType? : Option Expr := none)
    (cfg : Std3Config := {}) (visitedInit : VisSet := {}) :
    MetaM (Std3Report × Array (Nat × Name)) := do
  let privateEnv := (← getEnv).setExporting false
  if let some rep ← kernelTrustRep? privateEnv then return (rep, #[])
  let h ← instantiateMVars h; let expectedType? ← expectedType?.mapM instantiateMVars
  let elabTy? ← try some <$> (inferType h >>= instantiateMVars) catch _ => pure none
  let lctx ← getLCtx; let mut fvars := collectFVarLabels lctx h
  let mut (hasMVar, hasLevelMVar, hasLevelParam) := (h.hasMVar, h.hasLevelMVar, h.hasLevelParam)
  for e? in [elabTy?, expectedType?] do if let some e := e? then
    for lbl in collectFVarLabels lctx e do if !fvars.contains lbl then fvars := fvars.push lbl
    hasMVar := hasMVar || e.hasMVar; hasLevelMVar := hasLevelMVar || e.hasLevelMVar
    hasLevelParam := hasLevelParam || e.hasLevelParam
  let mut (kernelErr?, kernelTy?) : Option String × Option Expr := (none, none)
  if fvars.isEmpty && !hasMVar && !hasLevelMVar && !hasLevelParam then
    let (kt?, ke?) ← checkKernelVal privateEnv h expectedType?
    kernelTy? := kt?; kernelErr? := ke?
    if let some kty := kt? then hasLevelParam := hasLevelParam || kty.hasLevelParam
  let roots := #[elabTy?, kernelTy?, expectedType?].foldl (init := h.getUsedConstants) fun r t? =>
    t?.elim r (r ++ ·.getUsedConstants)
  let (scan, newImp) ← scanConstantClosure roots cfg visitedInit
  return (mkReport scan fvars hasMVar hasLevelMVar hasLevelParam kernelErr?, newImp)

/-- Audit an arbitrary term `h` (and its type, plus optional `expectedType?`) against `std3`. -/
def auditExprStd3 (h : Expr) (expectedType? : Option Expr := none)
    (cfg : Std3Config := {}) : MetaM Std3Report := (·.1) <$> auditExprStd3Core h expectedType? cfg

/-- Core `MetaM` guard: verify that `h` is closed, kernel-valid, and `std3`-only. -/
def ensureStd3Closed (h : Expr) (cfg : Std3Config := {}) : MetaM Unit := do
  let r ← auditExprStd3 h none cfg; unless r.isOk do throwError "{r.formatErrors "expression"}"

/-- Like `ensureStd3Closed`, also checking (`Kernel.isDefEq`) that `h` has `expectedType`. -/
def ensureStd3ClosedOfType (h expectedType : Expr) (cfg : Std3Config := {}) : MetaM Unit := do
  let r ← auditExprStd3 h (some expectedType) cfg
  unless r.isOk do throwError "{r.formatErrors "typed expression"}"

/-- Fingerprint of an imported environment with zero local compiler overrides. -/
abbrev ImportStamp := Name × Array Name × Nat × List System.FilePath

private def localOverrides (pe : Environment) : Nat × Nat × Nat × Nat :=
  ((Compiler.implementedByAttr.ext.getState pe).1.length, (externAttr.ext.getState pe).1.length,
   (Compiler.CSimp.ext.ext.getState pe).newEntries.length,
   (Compiler.CSimp.ext.getState pe).map.map₂.foldl (init := 0) fun n _ _ => n + 1)

private def stampOf (env : Environment) : IO (Environment × Option ImportStamp) := do
  let pe := env.setExporting false; let ov := localOverrides pe
  let nI := pe.header.moduleData.foldl (fun n m => n + m.constants.size) 0
  let ik := (pe.header.mainModule, pe.header.moduleNames, nI, (← getPrivPool).1)
  let ok := ov == (0, 0, 0, 0) && isAllowedTrustLevel pe.header.trustLevel
  return (pe, if ok then some ik else none)

/-- Return `some` imported-environment stamp iff `env` has zero local compiler overrides. -/
def importStamp? (env : Environment) : IO (Option ImportStamp) := (·.2) <$> stampOf env

private initialize impCache : Mutex (Option (ImportStamp × Std3Config × VisSet)) ← Mutex.new none

private def impCacheFor (ik : ImportStamp) (cfg : Std3Config) :
    Option (ImportStamp × Std3Config × VisSet) → VisSet
  | some (k0, c0, v) => if k0 == ik && c0 == cfg then v else {} | none => {}

private def getImpInit (ik? : Option ImportStamp) (cfg : Std3Config) : IO VisSet :=
  ik?.elim (pure {}) fun ik => impCache.atomically (impCacheFor ik cfg <$> get)

private def putImpSeen (ik? : Option ImportStamp) (cfg : Std3Config)
    (newImp : Array (Nat × Name)) : IO VisSet :=
  ik?.elim (pure {}) fun ik => impCache.atomically do
    let merged := newImp.foldl (init := impCacheFor ik cfg (← get)) (·.insert ·)
    set (some (ik, cfg, merged)); return merged

/-- Opaque witness of imported constants already verified `std3`-clean (locals always re-walked). -/
structure Std3Session where private mk ::
  private cfg : Std3Config := {}
  private stamp : Option ImportStamp := none
  private seen : VisSet := {} deriving Inhabited

/-- Like `ensureStd3ClosedOfType`, reusing cached imported-only closure cleanly. -/
def ensureStd3ClosedOfTypeIn (sess : Std3Session) (h expectedType : Expr)
    (cfg : Std3Config := {}) : MetaM Std3Session := do
  let (_, ik?) ← stampOf (← getEnv)
  let init ← if !sess.seen.isEmpty && sess.cfg == cfg && ik?.isSome && sess.stamp == ik? then
      pure sess.seen
    else getImpInit ik? cfg
  let (rep, newImp) ← auditExprStd3Core h (some expectedType) cfg init
  unless rep.isOk do throwError "{rep.formatErrors "typed expression"}"
  let impSeen ← if newImp.isEmpty then pure init else putImpSeen ik? cfg newImp
  return { cfg, stamp := ik?, seen := if ik?.isSome then impSeen else {} }

private def auditDeclStd3Core (d : Name) (cfg : Std3Config := {})
    (visitedInit : VisSet := {}) : CoreM (Std3Report × Array (Nat × Name)) := do
  let pe := (← getEnv).setExporting false
  if let some rep ← kernelTrustRep? pe then return (rep, #[])
  let some ci := pe.checked.get.find? d | return ({
    missingDecls := #[d], violations := #[s!"unknown declaration: {d}"] }, #[])
  let mut (hasFV, hasMV, hasLMV) := (ci.type.hasFVar, ci.type.hasMVar, ci.type.hasLevelMVar)
  let mut (hasLP, kErr?) := (hasUnboundLevelParam ci.levelParams ci.type, none)
  if let some v := ci.value? (allowOpaque := true) then
    hasFV := hasFV || v.hasFVar; hasMV := hasMV || v.hasMVar; hasLMV := hasLMV || v.hasLevelMVar
    hasLP := hasLP || hasUnboundLevelParam ci.levelParams v
  let fvars := if hasFV then #["<fvar in declaration>"] else #[]
  if !hasFV && !hasMV && !hasLMV && !hasLP then
    match Kernel.check pe {} ci.type with
    | .error ex => kErr? := some s!"type invalid: {← fmtKEx ex}"
    | .ok _ => if let some val := ci.value? (allowOpaque := true) then
      kErr? := (← checkKernelVal pe val (some ci.type) "value invalid: "
        "declaration value type not defeq to declared type").2
  let (scan, newImp) ← scanConstantClosure #[d] cfg visitedInit
  return (mkReport scan fvars hasMV hasLMV hasLP kErr?, newImp)

/-- Audit a declared constant `declName` in the current environment against `std3`. -/
def auditDeclStd3 (d : Name) (c : Std3Config := {}) := (·.1) <$> auditDeclStd3Core d c

/-- Core `CoreM` guard: verify declared constant `declName` is valid in a `std3`-only env. -/
def checkDeclStd3 (declName : Name) (cfg : Std3Config := {}) : CoreM Unit := do
  let (_, ik?) ← stampOf (← getEnv); let init ← getImpInit ik? cfg
  let (rep, newImp) ← auditDeclStd3Core declName cfg init
  unless rep.isOk do throwError "{rep.formatErrors s!"declaration `{declName}`"}"
  if !newImp.isEmpty then discard <| putImpSeen ik? cfg newImp

end

end LeanQbe.T.Native.Std3Guard
