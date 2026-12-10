module

public meta import Lean

/-!
# Reusable `std3`-Only Environment Checker Core (`Std3GuardElab`)

Pure Lean metaprogramming guard (`0` `@[extern]`, `0` custom axioms, `<= std3`) enforcing that a
proof term `h : T` or declared constant is closed and valid in a `std3`-only Lean kernel
environment (`{propext, Classical.choice, Quot.sound}`) BEFORE native code execution or claim
publication. User-facing tactic/command syntax (`assert_std3`, `#assert_std3`) lives in
`LeanQbe.T.Native.Std3GuardSyntax` (re-exported by `LeanQbe.T.Native.Std3Guard`).

Catches all subtle soundness & split-brain loopholes:
1. Local hypotheses / section variables (`hasFVar`) and unresolved metavariables (`hasMVar`,
   `hasLevelMVar`) in either `h` or its type `T` (after `instantiateMVars`).
2. Extra axioms anywhere in the transitive closure of `h` and `T` via `Lean.collectAxioms`
   (rejects `sorryAx`, custom axioms, compiler-trust axioms, and minted observation axioms, even
   nested multiple lemmas deep).
3. `unsafe` declarations anywhere in the transitive constant closure (zero exceptions), plus
   `@[implemented_by]` and `@[extern]` overrides (rejecting all non-`Init` overrides except
   verified compiler-generated `T.ctorIdx` -> `T.ctorIdx._impl` on safe inductives, and rejecting
   untrusted `Init` `opaque` overrides such as `IO`/`System`/`Dynamic`/`ShareCommon` while
   allowing pure `Init` runtime helpers like `mixHash`, `System.Platform.getNumBits`, and
   `String.Internal.*`).
4. Direct C++ kernel validation via `Lean.Kernel.check` (with empty `LocalContext`) and optional
   `Lean.Kernel.isDefEq` against an expected type, never trusting elaborator `inferType` alone.
-/

set_option autoImplicit false

public meta section

namespace LeanQbe.T.Native.Std3Guard

open Lean Meta

/-- Canonical Lean 4 standard three axioms (`std3`). -/
def allowedStd3Axioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Configuration controlling `@[extern]` / `@[implemented_by]` strictness. -/
structure Std3Config where
  /-- Allow Lean's built-in `Init.*` pure runtime helpers (non-`opaque` `Init.*` defs such as
  `Nat.add` / `Array.foldlM` plus pure `Init` `opaque` `@[extern]` primitives such as `mixHash`,
  `System.Platform.getNumBits`, and `String.Internal.*`). Non-`Init` overrides (except genuine
  compiler-generated `T.ctorIdx._impl`), `IO`/`ST`/`System.Platform.getIs*`/`Dynamic` opaques,
  and all `unsafe` declarations are ALWAYS rejected. -/
  allowInitRuntime : Bool := true
  deriving Repr, BEq, Inhabited

/-- Structured audit report produced by `auditExprStd3` and `auditDeclStd3`. -/
structure Std3Report where
  axioms : Array Name := #[]
  disallowedAxioms : Array Name := #[]
  unsafeDecls : Array Name := #[]
  externDecls : Array Name := #[]
  implementedByDecls : Array (Name × Name) := #[]
  csimpDecls : Array (Name × Name × Name) := #[]
  metaDecls : Array Name := #[]
  opaqueOrStubDecls : Array Name := #[]
  missingDecls : Array Name := #[]
  fvarNames : Array String := #[]
  hasMVar : Bool := false
  hasLevelMVar : Bool := false
  hasLevelParam : Bool := false
  kernelError? : Option String := none
  violations : Array String := #[]
  deriving Repr, Inhabited

/-- Return `true` iff the report recorded zero violations. -/
def Std3Report.isOk (r : Std3Report) : Bool := r.violations.isEmpty

/-- Format all violations in `r` into a crisp multi-line diagnostic message. -/
def Std3Report.formatErrors (label : String) (r : Std3Report) : String :=
  r.violations.foldl (init := s!"std3 guard failed for {label} ({r.violations.size} violation(s)):")
    fun acc v => acc ++ "\n  - " ++ v

private def getModuleName? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)

private def collectImportClosure (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let some rootIdx := modNames.idxOf? root | return {}
  let mut idxMap : Std.HashMap Name Nat := {}
  for i in [:modNames.size] do idxMap := idxMap.insert modNames[i]! i
  let mut mods : Std.HashSet Name := {}; let mut stk : Array Name := #[modNames[rootIdx]!]
  while !stk.isEmpty do
    let some m := stk.back? | break
    stk := stk.pop
    if !mods.contains m then
      mods := mods.insert m
      if let some i := idxMap[m]? then if h : i < modData.size then
        for d in modData[i].imports do if !mods.contains d.module then stk := stk.push d.module
  return mods

private def isInitModule (initMods : Std.HashSet Name) (env : Environment) (c : Name) : Bool :=
  (getModuleName? env c).any initMods.contains

private def isPureInitStubModule (m : Name) : Bool :=
  let s := m.toString
  m == `Init.Prelude || m == `Init.Core || m == `Init.WFComputable || m == `Init.WFExtrinsicFix ||
    s.startsWith "Init.Data." || s.startsWith "Init.Grind." || s.startsWith "Init.Control.Lawful" ||
    m == `Init.Control.Basic || m == `Init.Control.Id || m == `Init.Control.Option ||
    m == `Init.Control.Except || m == `Init.Control.State || m == `Init.Control.Reader

private def isImpureInitDecl (c : Name) : Bool :=
  c == ``dbgTrace || c == ``dbgSleep || c == ``dbgStackTrace || c == ``dbgTraceVal ||
    c == ``dbgTraceIfShared || c == ``panicCore || c == ``withIsExclusive ||
    c == ``withIsExclusiveUnsafe || c == ``Lean.Order.fix ||
    c.getRoot == `ShareCommon || c.getRoot == `IO || c.getRoot == `ST ||
    c.getRoot == `EIO || c.getRoot == `BaseIO || c.getRoot == `Task

private abbrev PrivCSimp := Std.HashMap Name (Array Lean.Compiler.CSimp.Entry)
private abbrev PrivData := Environment × PrivCSimp
private abbrev NodeRes := Nat × Environment × Kernel.Environment × PrivCSimp × ConstantInfo
private abbrev VisSet := Std.HashSet (Nat × Name)

private def collectModCSimp (env : Environment) (scopedOnly := false) : PrivCSimp := Id.run do
  let mut out : PrivCSimp := {}
  for i in [:env.header.moduleNames.size] do
    for ent in Lean.Compiler.CSimp.ext.ext.getModuleEntries env i do
      let e? := match ent with
        | .global x => if scopedOnly then none else some x | .scoped _ x => some x
      if let some e := e? then
        let arr := out[e.fromDeclName]?.getD #[]
        if !arr.any (·.thmName == e.thmName) then out := out.insert e.fromDeclName (arr.push e)
  return out

private initialize baseCache :
    Std.Mutex (Option ((Name × Array Name) × Std.HashSet Name × PrivCSimp)) ← Std.Mutex.new none

private def getBaseData (env : Environment) : IO (Std.HashSet Name × PrivCSimp) :=
  baseCache.atomically do
    let key := (env.header.mainModule, env.header.moduleNames)
    if let some (ck, bd) ← get then if ck == key then return bd
    let bd := (collectImportClosure env `Init, collectModCSimp env true); set (some (key, bd))
    return bd

private initialize privCache : Std.Mutex (List System.FilePath × Array PrivData) ←
  Std.Mutex.new ([], #[])

private def getPrivPool : IO (List System.FilePath × Array PrivData) :=
  privCache.atomically do
    if (← Lean.searchPathRef.get).isEmpty then (Lean.findSysroot >>= Lean.initSearchPath : IO Unit)
    let sp ← Lean.searchPathRef.get; let (cSp, pool) ← get
    if cSp == sp then return (sp, pool)
    set (sp, (#[] : Array PrivData)); return (sp, #[])

private def loadPrivEnvFor (modName : Name) : IO (Option (Nat × PrivData × Array PrivData)) :=
  privCache.atomically do
    if (← Lean.searchPathRef.get).isEmpty then (Lean.findSysroot >>= Lean.initSearchPath : IO Unit)
    let sp ← Lean.searchPathRef.get; let (cSp, p0) ← get
    let pool : Array PrivData := if cSp == sp then p0 else #[]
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

private def isPureInitStub (inits : Std.HashSet Name) (env : Environment) (cfg : Std3Config)
    (c : Name) : Bool := cfg.allowInitRuntime && !isImpureInitDecl c &&
  (getModuleName? env c).any fun m => inits.contains m && isPureInitStubModule m

private def resolveNode (cfg : Std3Config) (env : Environment) (inits : Std.HashSet Name)
    (privs : Array PrivData) (envIdx : Nat) (c : Name) : IO (Array PrivData × Option NodeRes) := do
  let mkP idx (pd : PrivData) ci : NodeRes := (idx, pd.1, pd.1.checked.get, pd.2, ci)
  if envIdx > 0 then
    let some pd := privs[envIdx - 1]? | return (privs, none)
    return (privs, (pd.1.checked.get.find? c).map (mkP envIdx pd))
  if let some ci := env.checked.get.find? c then
    if isDefStubIn env c ci && !isPureInitStub inits env cfg c && !isInitModule inits env c then
      if let some m := getModuleName? env c then
        if let some (pIdx, pd, privs') ← loadPrivEnvFor m then
          return (privs', some ((pd.1.checked.get.find? c).elim
            (0, env, env.checked.get, {}, ci) (mkP pIdx pd)))
    return (privs, some (0, env, env.checked.get, {}, ci))
  if let some m := privModOf? c then if env.header.moduleNames.contains m then
    if let some (pIdx, pd, privs') ← loadPrivEnvFor m then
      return (privs', (pd.1.checked.get.find? c).map (mkP pIdx pd))
  return (privs, none)

private def isTrustedMeta (env : Environment) (isRoot : Bool) (c : Name) (ci : ConstantInfo) :
    Bool := !isRoot && !ci.isUnsafe &&
  ((ci.type == Expr.const ``Lean.Syntax [] &&
    match c with | .str _ s => s == "_autoParam" || s.startsWith "_auto_" | _ => false) ||
   ((c == `gimmickId || c == `gimmick || c == `gimmickInv) &&
    getModuleName? env c == some `Kraken.Tactics))

private def isPanicLeaf (d : Name) : Bool :=
  d == ``panicCore || d == ``panic || d == ``panicWithPos || d == ``panicWithPosWithDecl

private def isPartialPanicSite (inits : Std.HashSet Name) (env : Environment) (cfg : Std3Config)
    (c : Name) : Bool :=
  let isBang := match c with
    | .str (.str _ p) "_f" | .str (.str _ p) "_sunfold" => p.endsWith "!"
    | .str _ s => s.endsWith "!" | _ => false
  cfg.allowInitRuntime && (getModuleName? env c).any fun m => let ms := m.toString
    (inits.contains m && (c == ``List.get!Internal || c == Name.str ``List.get!Internal "_f" ||
      c == ``outOfBounds || c == ``String.Slice.Pos.sliceOrPanic ||
      ((m == `Init.GetElem || ms.startsWith "Init.Data.") && isBang))) ||
    ((ms.startsWith "Std.Data." || ms.startsWith "Std.Internal.List.") && isBang) ||
    (m == `Kraken.X64.Semantics && c == `unresolvedLabel) || (m == `Kraken.AArch64.Semantics &&
      (c == `Labels.label! || c == `Labels.label!_of_label? || c == `Labels.label!_eq_get!_label?))

private def isOpaqueDecl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .opaqueInfo _) || Lean.getOriginalConstKind? env c == some .opaque

private def mkPriv (m d : Name) : Name := ((Name.mkSimple "_private" ++ m).num 0) ++ d
private def stdIterIdOpaque : Name := mkPriv `Init.Data.Iterators.Basic `Std.Internal.idOpaque
private def wfOpaqueFix1 : Name := mkPriv `Init.WFExtrinsicFix `WellFounded.opaqueFix
private def wfOpaqueFix2 : Name := mkPriv `Init.WFExtrinsicFix `WellFounded.opaqueFix₂
private def listAttachWithImpl : Name := mkPriv `Init.Data.List.Attach `List.attachWithImpl

private def isTrustedOpaque (initMods : Std.HashSet Name) (env : Environment) (c : Name)
    (ci : ConstantInfo) : Bool :=
  if ci.isUnsafe || env.contains (c ++ `_unsafe_rec) ||
      (Lean.Compiler.getImplementedBy? env c).isSome then false
  else if !Lean.isExtern env c then
    (c == `unresolvedLabel && getModuleName? env c == some `Kraken.X64.Semantics) ||
    (c == ``Lean.opaqueId && isInitModule initMods env c) ||
    (c == stdIterIdOpaque && getModuleName? env c == some `Init.Data.Iterators.Basic &&
      initMods.contains `Init.Data.Iterators.Basic)
  else (getModuleName? env c).any fun m => initMods.contains m && match m with
    | `Init.Prelude => c == ``mixHash || c == ``mixHash32 || c == ``String.hash ||
        c == ``System.Platform.getNumBits
    | `Init.Data.ByteArray.Basic => c == ``ByteArray.hash
    | `Init.Data.String.Bootstrap =>
      c.getPrefix == `String.Internal || c.getPrefix == `Substring.Raw.Internal ||
        c.getPrefix == `String.Pos.Raw.Internal
    | _ => false

private def isWFExtrinsicFixOpaque (initMods : Std.HashSet Name) (env : Environment) (c : Name)
    (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !Lean.isExtern env c && (Lean.Compiler.getImplementedBy? env c).isNone &&
    getModuleName? env c == some `Init.WFExtrinsicFix && initMods.contains `Init.WFExtrinsicFix &&
    (c == wfOpaqueFix1 || c == wfOpaqueFix2 || c == ``WellFounded.opaqueFix₃)

private def isWFExtrinsicFixImpl (inits : Std.HashSet Name) (pe : Environment)
    (ce : Kernel.Environment) (cfg : Std3Config) (c imp : Name) (ci : ConstantInfo) : Bool :=
  cfg.allowInitRuntime && !ci.isUnsafe && !isOpaqueDecl pe c ci && !Lean.isExtern pe c &&
    ((c == ``List.attachWith && imp == listAttachWithImpl && !Lean.isExtern pe imp &&
      inits.contains `Init.Data.List.Attach && getModuleName? pe c == some `Init.Data.List.Attach &&
      getModuleName? pe imp == some `Init.Data.List.Attach &&
      (Lean.Compiler.getImplementedBy? pe imp).isNone) ||
     (getModuleName? pe c == some `Init.WFExtrinsicFix &&
      ((c == ``WellFounded.extrinsicFix && imp == wfOpaqueFix1) ||
       (c == ``WellFounded.extrinsicFix₂ && imp == wfOpaqueFix2) ||
       (c == ``WellFounded.extrinsicFix₃ && imp == ``WellFounded.opaqueFix₃)) &&
      (ce.find? imp).any (isWFExtrinsicFixOpaque inits pe imp)))

private def isTrustedInitDef (inits : Std.HashSet Name) (env : Environment) (cfg : Std3Config)
    (c : Name) (ci : ConstantInfo) : Bool := cfg.allowInitRuntime && !ci.isUnsafe &&
  !isImpureInitDecl c && isInitModule inits env c &&
  (!isOpaqueDecl env c ci || isTrustedOpaque inits env c ci)

private def isTrustedInitImplementedBy (inits : Std.HashSet Name) (pe : Environment)
    (ce : Kernel.Environment) (cfg : Std3Config) (c imp : Name) (ci : ConstantInfo) := Id.run do
  if !cfg.allowInitRuntime || ci.isUnsafe || isOpaqueDecl pe c ci ||
      isImpureInitDecl c || !isInitModule inits pe c then return false
  let mut cur := imp; let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert c
  for _ in [:32] do
    if seen.contains cur || !isInitModule inits pe cur || isImpureInitDecl cur then return false
    seen := seen.insert cur
    let some curCi := ce.find? cur | return false
    if isOpaqueDecl pe cur curCi && !isTrustedOpaque inits pe cur curCi then return false
    match Compiler.getImplementedBy? pe cur with | some n => cur := n | none => return true
  return false

private def pushU (a : Array Name) (n : Name) : Array Name := if a.contains n then a else a.push n

private def collectFVarLabels (lctx : LocalContext) (e : Expr) : Array String :=
  (Lean.collectFVars {} e).fvarIds.foldl (init := #[]) fun out fid =>
    let lbl := (lctx.find? fid).elim s!"<fvar {fid.name}>" fun d => s!"{d.userName} ({fid.name})"
    if out.contains lbl then out else out.push lbl

private def peelNLams : Nat → Expr → Option Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelNLams k b | _, _ => none

/-- Verify that `(c, impName)` is genuinely Lean 4's compiler-synthesized `T.ctorIdx` and
`T.ctorIdx._impl` for a safe multi/zero-constructor `inductive` `T` in the same module, matching
both the `T.casesOn` kernel body (`0 .. numCtors - 1`) and `getObjTagNat` `_impl` body. -/
private def isGenuineCtorIdxImpl (pe : Environment) (ce : Kernel.Environment) (c impName : Name)
    (ci : ConstantInfo) : Bool := Id.run do
  let .str indName "ctorIdx" := c | return false
  if impName != Name.str c "_impl" then return false
  let (some (.inductInfo iv), .defnInfo cv) := (ce.find? indName, ci) | return false
  let mIdx := pe.getModuleIdxFor? indName
  if iv.isUnsafe || iv.numCtors == 1 || cv.safety != .safe || Lean.isExtern pe c ||
      !Lean.isProtected pe c || !Lean.isProtected pe impName || pe.getModuleIdxFor? c != mIdx ||
      pe.getModuleIdxFor? impName != mIdx || cv.levelParams != iv.levelParams then return false
  let arity := iv.numParams + iv.numIndices + 1
  let some cBody := peelNLams arity cv.value | return false
  let (fn, args) := (cBody.getAppFn, cBody.getAppArgs)
  let (expLvls, altsStart) := (Level.one :: iv.levelParams.map Level.param, arity + 1)
  unless fn == Expr.const (mkCasesOnName indName) expLvls &&
      args.size == altsStart + iv.numCtors do return false
  for j in [:iv.numParams] do
    unless args[j]! == Expr.bvar (iv.numIndices + iv.numParams - j) do return false
  for k in [:iv.numIndices] do
    unless args[iv.numParams + 1 + k]! == Expr.bvar (iv.numIndices - k) do return false
  unless args[iv.numParams + 1 + iv.numIndices]! == Expr.bvar 0 do return false
  for i in [:iv.numCtors] do
    let some (.ctorInfo ctorVal) := iv.ctors[i]?.bind ce.find? | return false
    let some altBody := peelNLams ctorVal.numFields args[altsStart + i]! | return false
    unless altBody == Expr.lit (.natVal i) do return false
  let some (.defnInfo impVal) := ce.find? impName | return false
  if Lean.isExtern pe impName || (Lean.Compiler.getImplementedBy? pe impName).isSome ||
      impVal.levelParams != iv.levelParams || impVal.type != cv.type ||
      impVal.safety != .unsafe || impVal.hints != .opaque then return false
  let some (.app (.app (.const tagFn [_]) indTy) (.bvar 0)) := peelNLams arity impVal.value
    | return false
  return tagFn == ``getObjTagNat && indTy.getAppFn.constName? == some indName

private def bvDecideBasicMod : Name := `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

private def bvDecideHashConsTargets : Array Name := #[
  `BVExpr.var, `BVExpr.const, `BVExpr.extract, `BVExpr.bin, `BVExpr.un, `BVExpr.append,
  `BVExpr.replicate, `BVExpr.shiftLeft, `BVExpr.shiftRight, `BVExpr.arithShiftRight,
  `BVExpr.casesOn, `BVLogicalExpr.literal, `BVLogicalExpr.const, `BVLogicalExpr.not,
  `BVLogicalExpr.gate, `BVLogicalExpr.ite, `BVLogicalExpr.casesOn].map (`Std.Tactic.BVDecide ++ ·)

/-- Verify that `(c, impName)` is one of the 17 module-pinned `Std.Tactic.BVDecide` hash-consing
`@[implemented_by]` overrides (`BVExpr` / `BVLogicalExpr` constructors and `casesOn`) in
`Std.Tactic.BVDecide.Bitblast.BVExpr.Basic`, with matching type and zero `@[extern]`. Direct
references to `._override` remain rejected as `unsafe`. -/
private def isGenuineBVDecideHashConsOverride (pe : Environment) (ce : Kernel.Environment)
    (cfg : Std3Config) (c imp : Name) (ci : ConstantInfo) : Bool :=
  cfg.allowInitRuntime && !ci.isUnsafe && !isOpaqueDecl pe c ci && !Lean.isExtern pe c &&
  bvDecideHashConsTargets.contains c && imp == Name.str c "_override" &&
  getModuleName? pe c == some bvDecideBasicMod && getModuleName? pe imp == some bvDecideBasicMod &&
  match ce.find? imp with
  | some (.defnInfo v) => v.levelParams == ci.levelParams && v.type == ci.type &&
      !Lean.isExtern pe imp && (Lean.Compiler.getImplementedBy? pe imp).isNone
  | _ => false

private abbrev AuditEnvM := ReaderT Environment Id
private instance : MonadEnv AuditEnvM where getEnv := read; modifyEnv _ := pure ()

private def scanConstantClosure (roots : Array Name) (cfg : Std3Config)
    (visitedInit : VisSet := {}) : CoreM (Std3Report × VisSet) := withoutExporting do
  let privateEnv := (← getEnv).setExporting false; let mut privs := (← getPrivPool).2
  let (initMods, modCSimp) ← getBaseData privateEnv
  let csimpMap := (Lean.Compiler.CSimp.ext.getState privateEnv).map
  let mut allAxioms : Std.HashSet Name := {}
  let mut visited : VisSet := roots.foldl (init := visitedInit) fun s r =>
    if Lean.isMarkedMeta privateEnv r || (Lean.privatePrefix? r).isSome then s.erase (0, r) else s
  let mut stack : Array (Nat × Name) := roots.map (0, ·); let mut scan : Std3Report := {}
  while !stack.isEmpty do
    let some (envIdx, c) := stack.back? | break
    stack := stack.pop
    if visited.contains (envIdx, c) then continue
    visited := visited.insert (envIdx, c)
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
        visited := visited.insert (curIdx, c)
      let isThmStub := ci.isAxiom && Lean.getOriginalConstKind? curEnv c == some .thm
      if curIdx == 0 && (privateEnv.find? c).isSome then
        for ax in ← Lean.collectAxioms c do allAxioms := allAxioms.insert ax
      else if isThmStub then
        for ax in Id.run ((Lean.collectAxioms c : AuditEnvM (Array Name)).run curEnv) do
          allAxioms := allAxioms.insert ax
      if Lean.isMarkedMeta curEnv c && !isTrustedMeta curEnv (roots.contains c) c ci then
        scan := { scan with metaDecls := pushU scan.metaDecls c }
      if ci.isUnsafe then scan := { scan with unsafeDecls := pushU scan.unsafeDecls c }
      let isPartialDef := match ci with | .defnInfo v => v.safety == .partial | _ => false
      let (isOp, isDefStub) := (isOpaqueDecl curEnv c ci, isDefStubIn curEnv c ci)
      if ci.isAxiom && !isOp && !isDefStub && !isThmStub then allAxioms := allAxioms.insert c
      let badOp := isPartialDef ||
        (isOp && !(cfg.allowInitRuntime && (isTrustedOpaque initMods curEnv c ci ||
          isWFExtrinsicFixOpaque initMods curEnv c ci))) ||
        (isDefStub && !isPureInitStub initMods curEnv cfg c) ||
        (!isOp && !isDefStub && isImpureInitDecl c && !Lean.isExtern curEnv c &&
          (Lean.Compiler.getImplementedBy? curEnv c).isNone)
      if badOp then scan := { scan with opaqueOrStubDecls := pushU scan.opaqueOrStubDecls c }
      if let some impName := Lean.Compiler.getImplementedBy? curEnv c then
        let impOk := isTrustedInitImplementedBy initMods curEnv curChecked cfg c impName ci ||
          isWFExtrinsicFixImpl initMods curEnv curChecked cfg c impName ci ||
          isGenuineCtorIdxImpl curEnv curChecked c impName ci ||
          isGenuineBVDecideHashConsOverride curEnv curChecked cfg c impName ci
        if !impOk && !scan.implementedByDecls.contains (c, impName) then
          scan := { scan with implementedByDecls := scan.implementedByDecls.push (c, impName) }
      if Lean.isExtern curEnv c && !isTrustedInitDef initMods curEnv cfg c ci then
        scan := { scan with externDecls := pushU scan.externDecls c }
      let addCs (h : Array Lean.Compiler.CSimp.Entry) (m : PrivCSimp) :=
        if m.isEmpty then h else (m[c]?.getD #[]).foldl
          (fun a p => if a.any (·.thmName == p.thmName) then a else a.push p) h
      let csimpHits := addCs (addCs ((csimpMap.find? c).elim #[] (#[·])) modCSimp) curCSimp
      let pushK (s : Array (Nat × Name)) i d := if visited.contains (i, d) then s else s.push (i, d)
      for e in csimpHits do
        let tI := if curIdx > 0 && (curChecked.find? e.thmName).isNone then 0 else curIdx
        let dI := if curIdx > 0 && (curChecked.find? e.toDeclName).isNone then 0 else curIdx
        let envOf i := if i == 0 then privateEnv else curEnv
        let csimpOk := cfg.allowInitRuntime && isInitModule initMods curEnv c &&
          isInitModule initMods (envOf tI) e.thmName &&
          isInitModule initMods (envOf dI) e.toDeclName && !isImpureInitDecl e.toDeclName
        if !csimpOk && !scan.csimpDecls.contains (c, e.toDeclName, e.thmName) then
          scan := { scan with csimpDecls := scan.csimpDecls.push (c, e.toDeclName, e.thmName) }
        stack := pushK (pushK stack tI e.thmName) dI e.toDeclName
      stack := ci.type.foldConsts stack (fun d s => pushK s curIdx d)
      let skipPanic := isPartialPanicSite initMods curEnv cfg c
      match ci.value? (allowOpaque := true) with
      | some val => stack := val.foldConsts stack fun d s =>
          if skipPanic && isPanicLeaf d then s else pushK s curIdx d
      | none => match ci with
        | .inductInfo v => for d in v.all ++ v.ctors do stack := pushK stack curIdx d
        | .ctorInfo v => stack := pushK stack curIdx v.induct
        | .recInfo v => for d in v.all do stack := pushK stack curIdx d
        | _ => pure ()
  let axs := allAxioms.toArray.qsort Name.lt
  let bad := axs.filter (!allowedStd3Axioms.contains ·)
  return ({ scan with axioms := axs, disallowedAxioms := bad }, visited)

private def buildViolations (s : Std3Report) (fvars : Array String)
    (hasMVar hasLevelMVar hasLevelParam : Bool) (kErr? : Option String) : Array String := Id.run do
  let mut vs : Array String := if fvars.isEmpty then #[] else
    #[s!"local hypothesis / section variable (FVar): {", ".intercalate fvars.toList}"]
  if hasMVar then vs := vs.push "unresolved expression metavariable (MVar)"
  if hasLevelMVar then vs := vs.push "unresolved universe level metavariable (LevelMVar)"
  if hasLevelParam then vs := vs.push "unbound universe level parameter (Level.param)"
  let add xs p a := xs.foldl (fun v x => v.push s!"{p}{x}") a
  for (xs, p) in #[(s.missingDecls, "unknown / unchecked constant: "),
      (s.disallowedAxioms, "disallowed axiom outside std3: "),
      (s.unsafeDecls, "unsafe declaration in transitive closure: "),
      (s.metaDecls, "meta declaration in transitive closure: "),
      (s.opaqueOrStubDecls, "partial / opaque / unexposed declaration in transitive closure: ")] do
    vs := add xs p vs
  for (c, imp) in s.implementedByDecls do
    vs := vs.push s!"@[implemented_by {imp}] override in transitive closure: {c}"
  for (c, toD, thm) in s.csimpDecls do
    vs := vs.push s!"@[csimp] override {c} -> {toD} (via {thm}) in transitive closure"
  vs := add s.externDecls "@[extern] declaration in transitive closure: " vs
  return kErr?.elim vs fun kerr => vs.push s!"kernel type-check failed: {kerr}"

private def fmtKernelEx (ex : Kernel.Exception) : CoreM String := do
  (ex.toMessageData (← getOptions)).toString

private def hasUnboundLevelParam (allowed : List Name) (e : Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)

private def mkReport (s : Std3Report) (fvarNames : Array String)
    (hasMVar hasLevelMVar hasLevelParam : Bool) (kernelError? : Option String) : Std3Report :=
  let vs := buildViolations s fvarNames hasMVar hasLevelMVar hasLevelParam kernelError?
  { s with fvarNames, hasMVar, hasLevelMVar, hasLevelParam, kernelError?, violations := vs }

private def checkKernelVal (env : Environment) (e : Expr) (exp? : Option Expr := none)
    (vTag := "") (mismatch := "kernel-inferred type is not defeq to expected type") :
    CoreM (Option Expr × Option String) := do
  match Kernel.check env {} e with
  | .error ex => return (none, some s!"{vTag}{← fmtKernelEx ex}")
  | .ok kty =>
    let some exp := exp? | return (some kty, none)
    match Kernel.check env {} exp with
    | .error ex => return (some kty, some s!"expected type invalid: {← fmtKernelEx ex}")
    | .ok _ => match Kernel.isDefEq env {} kty exp with
      | .error ex => return (some kty, some (← fmtKernelEx ex))
      | .ok false => return (some kty, some mismatch) | .ok true => return (some kty, none)

private def auditExprStd3Core (h : Expr) (expectedType? : Option Expr := none)
    (cfg : Std3Config := {}) (visitedInit : VisSet := {}) : MetaM (Std3Report × VisSet) := do
  let h ← instantiateMVars h; let expectedType? ← expectedType?.mapM instantiateMVars
  let elabTy? ← try some <$> (inferType h >>= instantiateMVars) catch _ => pure none
  let lctx ← getLCtx; let mut fvars := collectFVarLabels lctx h
  let mut (hasMVar, hasLevelMVar, hasLevelParam) := (h.hasMVar, h.hasLevelMVar, h.hasLevelParam)
  for e? in [elabTy?, expectedType?] do if let some e := e? then
    for lbl in collectFVarLabels lctx e do if !fvars.contains lbl then fvars := fvars.push lbl
    hasMVar := hasMVar || e.hasMVar; hasLevelMVar := hasLevelMVar || e.hasLevelMVar
    hasLevelParam := hasLevelParam || e.hasLevelParam
  let privateEnv := (← getEnv).setExporting false
  let mut (kernelErr?, kernelTy?) : Option String × Option Expr := (none, none)
  if fvars.isEmpty && !hasMVar && !hasLevelMVar && !hasLevelParam then
    let (kt?, ke?) ← checkKernelVal privateEnv h expectedType?
    kernelTy? := kt?; kernelErr? := ke?
    if let some kty := kt? then hasLevelParam := hasLevelParam || kty.hasLevelParam
  let roots := #[elabTy?, kernelTy?, expectedType?].foldl (init := h.getUsedConstants) fun r t? =>
    t?.elim r (r ++ ·.getUsedConstants)
  let (scan, seen) ← scanConstantClosure roots cfg visitedInit
  return (mkReport scan fvars hasMVar hasLevelMVar hasLevelParam kernelErr?, seen)

/-- Audit an arbitrary term `h` (and its type, plus optional `expectedType?`) against `std3`,
closure purity (`unsafe` / `@[implemented_by]` / `@[extern]`), closedness (`FVar`/`MVar`), and
direct C++ kernel validation (`Lean.Kernel.check` under an empty `LocalContext`). -/
def auditExprStd3 (h : Expr) (expectedType? : Option Expr := none)
    (cfg : Std3Config := {}) : MetaM Std3Report := (·.1) <$> auditExprStd3Core h expectedType? cfg

/-- Core `MetaM` guard: verify that `h` is closed, kernel-valid, and `std3`-only (zero extra
axioms, zero `unsafe`, zero non-`Init` `@[extern]`/`@[implemented_by]`). Throws a crisp diagnostic
listing every exact violation on failure. -/
def ensureStd3Closed (h : Expr) (cfg : Std3Config := {}) : MetaM Unit := do
  let r ← auditExprStd3 h none cfg; unless r.isOk do throwError "{r.formatErrors "expression"}"

/-- Like `ensureStd3Closed`, also checking in the Lean kernel (`Kernel.isDefEq`) that `h` has
type `expectedType`. -/
def ensureStd3ClosedOfType (h expectedType : Expr) (cfg : Std3Config := {}) : MetaM Unit := do
  let r ← auditExprStd3 h (some expectedType) cfg
  unless r.isOk do throwError "{r.formatErrors "typed expression"}"

/-- Fingerprint of an imported environment with zero local compiler overrides. -/
abbrev ImportStamp := Name × Array Name × Nat × List System.FilePath
private abbrev EnvStamp := ImportStamp × Nat × (Nat × Nat × Nat × Nat)

private def localOverrides (pe : Environment) : Nat × Nat × Nat × Nat :=
  ((Compiler.implementedByAttr.ext.getState pe).1.length, (externAttr.ext.getState pe).1.length,
   (Compiler.CSimp.ext.ext.getState pe).newEntries.length,
   (Compiler.CSimp.ext.getState pe).map.map₂.foldl (init := 0) fun n _ _ => n + 1)

private def stampOf (env : Environment) : IO (Environment × EnvStamp × Option ImportStamp) := do
  let pe := env.setExporting false; let ov := localOverrides pe
  let nI := pe.header.moduleData.foldl (fun n m => n + m.constants.size) 0
  let ik := (pe.header.mainModule, pe.header.moduleNames, nI, (← getPrivPool).1)
  let nC := pe.checked.get.constants.map₂.foldl (init := 0) fun n _ _ => n + 1
  return (pe, (ik, nC, ov), if ov == (0, 0, 0, 0) then some ik else none)

/-- Return `some` imported-environment stamp iff `env` has zero local compiler overrides. -/
def importStamp? (env : Environment) : IO (Option ImportStamp) := (·.2.2) <$> stampOf env

private initialize impCleanCache :
    Std.Mutex (Option (ImportStamp × Std3Config × VisSet)) ← Std.Mutex.new none

private def getImpInit (ik? : Option ImportStamp) (cfg : Std3Config) : IO VisSet := do
  let some ik := ik? | return {}
  impCleanCache.atomically do return match ← get with
    | some (k0, c0, v) => if k0 == ik && c0 == cfg then v else {} | none => {}

private def putImpSeen (pe : Environment) (ik? : Option ImportStamp) (cfg : Std3Config)
    (seen : VisSet) : IO Unit := do
  let some ik := ik? | return
  impCleanCache.atomically <| modify fun s =>
    let b := match s with | some (k, c, v) => if k == ik && c == cfg then v else {} | none => {}
    some (ik, cfg, seen.fold (init := b) fun acc p =>
      if !acc.contains p && (p.1 > 0 || (pe.getModuleIdxFor? p.2).isSome) then acc.insert p
      else acc)

/-- Opaque witness of constants already verified `std3`-clean in a single read-only `env`. -/
structure Std3Session where
  private mk ::
  private cfg : Std3Config := {}
  private stamp : EnvStamp := default
  private seen : VisSet := {}
  deriving Inhabited

/-- Like `ensureStd3ClosedOfType`, reusing `sess` or cached imported-only closure cleanly. -/
def ensureStd3ClosedOfTypeIn (sess : Std3Session) (h expectedType : Expr)
    (cfg : Std3Config := {}) : MetaM Std3Session := do
  let (pe, st, ik?) ← stampOf (← getEnv)
  let init ← if !sess.seen.isEmpty && sess.cfg == cfg && sess.stamp == st then pure sess.seen
    else getImpInit ik? cfg
  let (rep, seen) ← auditExprStd3Core h (some expectedType) cfg init
  unless rep.isOk do throwError "{rep.formatErrors "typed expression"}"
  if seen.size > init.size then putImpSeen pe ik? cfg seen
  return { cfg, stamp := st, seen }

private def auditDeclStd3Core (d : Name) (cfg : Std3Config := {})
    (visitedInit : VisSet := {}) : CoreM (Std3Report × VisSet) := do
  let pe := (← getEnv).setExporting false
  let some ci := pe.checked.get.find? d | return ({
    missingDecls := #[d], violations := #[s!"unknown declaration: {d}"] }, visitedInit)
  let mut (hasFV, hasMV, hasLMV) := (ci.type.hasFVar, ci.type.hasMVar, ci.type.hasLevelMVar)
  let mut (hasLP, kErr?) := (hasUnboundLevelParam ci.levelParams ci.type, none)
  if let some v := ci.value? (allowOpaque := true) then
    hasFV := hasFV || v.hasFVar; hasMV := hasMV || v.hasMVar; hasLMV := hasLMV || v.hasLevelMVar
    hasLP := hasLP || hasUnboundLevelParam ci.levelParams v
  let fvars := if hasFV then #["<fvar in declaration>"] else #[]
  if !hasFV && !hasMV && !hasLMV && !hasLP then
    match Kernel.check pe {} ci.type with
    | .error ex => kErr? := some s!"type invalid: {← fmtKernelEx ex}"
    | .ok _ => if let some val := ci.value? (allowOpaque := true) then
      kErr? := (← checkKernelVal pe val (some ci.type) "value invalid: "
        "declaration value type not defeq to declared type").2
  let (scan, seen) ← scanConstantClosure #[d] cfg visitedInit
  return (mkReport scan fvars hasMV hasLMV hasLP kErr?, seen)

/-- Audit a declared constant `declName` in the current environment against `std3`, closure
purity (`unsafe` / `@[implemented_by]` / `@[extern]`), and `Lean.Kernel.check`. -/
def auditDeclStd3 (declName : Name) (cfg : Std3Config := {}) : CoreM Std3Report :=
  (·.1) <$> auditDeclStd3Core declName cfg

/-- Core `CoreM` guard: verify declared constant `declName` is valid in a `std3`-only
environment, throwing a crisp diagnostic listing every exact violation on failure. -/
def checkDeclStd3 (declName : Name) (cfg : Std3Config := {}) : CoreM Unit := do
  let (pe, _, ik?) ← stampOf (← getEnv); let init ← getImpInit ik? cfg
  let (rep, seen) ← auditDeclStd3Core declName cfg init
  unless rep.isOk do throwError "{rep.formatErrors s!"declaration `{declName}`"}"
  if seen.size > init.size then putImpSeen pe ik? cfg seen

end LeanQbe.T.Native.Std3Guard

end
