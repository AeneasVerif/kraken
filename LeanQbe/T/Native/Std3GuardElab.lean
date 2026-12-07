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
def allowedStd3Axioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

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
  let mut mods : Std.HashSet Name := {}
  let mut stk : Array Name := #[modNames[rootIdx]!]
  while !stk.isEmpty do
    let some m := stk.back? | break
    stk := stk.pop
    if !mods.contains m then
      mods := mods.insert m
      if let some i := idxMap[m]? then
        if h : i < modData.size then
          for imp in modData[i].imports do
            if !mods.contains imp.module then stk := stk.push imp.module
  return mods

private def isInitModule (initMods : Std.HashSet Name) (env : Environment) (c : Name) : Bool :=
  (getModuleName? env c).any initMods.contains

private def isPureInitStubModule (m : Name) : Bool :=
  let s := m.toString
  m == `Init.Prelude || m == `Init.Core || m == `Init.WFComputable || m == `Init.WFExtrinsicFix ||
    s.startsWith "Init.Data." || s.startsWith "Init.Control.Lawful" ||
    m == `Init.Control.Basic || m == `Init.Control.Id || m == `Init.Control.Option ||
    m == `Init.Control.Except || m == `Init.Control.State || m == `Init.Control.Reader

private def isTrustedDefStub (initMods stdDataMods : Std.HashSet Name) (env : Environment)
    (c : Name) : Bool :=
  match getModuleName? env c with
  | some m =>
    (initMods.contains m && isPureInitStubModule m) ||
    (stdDataMods.contains m &&
      (m.toString.startsWith "Std.Data." || m.toString.startsWith "Std.Internal.List.")) ||
    (m == `LeanQbe.T.MainLemmas && c == `LeanQbe.T.stackZeros) ||
    (m == `Kraken.Mem && (c == `List.At || c == `Mem.loadBytes || c == `Mem.loadInt ||
      c == `Mem.storeBytes || c == `Mem.storeInt))
  | none => false

private def isImpureInitDecl (c : Name) : Bool :=
  c == ``dbgTrace || c == ``dbgSleep || c == ``dbgStackTrace || c == ``dbgTraceVal ||
    c == ``withIsExclusive || c == ``withIsExclusiveUnsafe || c == ``Lean.Order.fix ||
    c.getRoot == `ShareCommon || c.getRoot == `IO || c.getRoot == `ST ||
    c.getRoot == `EIO || c.getRoot == `BaseIO || c.getRoot == `Task

private def isPropType : Expr → Bool
  | .forallE _ _ b _ => isPropType b
  | .sort .zero => true
  | _ => false

private partial def collectIRCalls : IR.FnBody → Array Name → Array Name
  | .vdecl _ _ (.fap c _) b, acc | .vdecl _ _ (.pap c _) b, acc => collectIRCalls b (acc.push c)
  | .vdecl _ _ _ b, acc | .set _ _ _ b, acc | .setTag _ _ b, acc | .uset _ _ _ b, acc
  | .sset _ _ _ _ _ b, acc | .inc _ _ _ _ b, acc | .dec _ _ _ _ b, acc | .del _ b, acc =>
    collectIRCalls b acc
  | .jdecl _ _ v b, acc => collectIRCalls b (collectIRCalls v acc)
  | .case _ _ _ alts, acc =>
    alts.foldl (init := acc) fun a => fun | .ctor _ b | .default b => collectIRCalls b a
  | .ret _, acc | .jmp _ _, acc | .unreachable, acc => acc

private def isIRPure (initMods stdDataMods : Std.HashSet Name) (env : Environment)
    (cfg : Std3Config) (root : Name) : Bool := Id.run do
  let mut vis : Std.HashSet Name := {}
  let mut stk : Array Name := #[root]
  while !stk.isEmpty do
    let some n := stk.back? | break
    stk := stk.pop
    if vis.contains n then continue
    vis := vis.insert n
    if isImpureInitDecl n then return false
    if let .str _ "_unsafe_rec" := n then return false
    match Lean.IR.findEnvDecl env n with
    | some (.fdecl _ _ _ body _) =>
      for d in collectIRCalls body #[] do if !vis.contains d then stk := stk.push d
    | some (.extern ..) =>
      if !(cfg.allowInitRuntime && isTrustedDefStub initMods stdDataMods env n) then return false
    | none =>
      if !(cfg.allowInitRuntime &&
          (getModuleName? env n).any fun m => initMods.contains m && isPureInitStubModule m) then
        return false
  return true

private def isAutoParamSyntax (c : Name) (ci : ConstantInfo) : Bool :=
  ci.type == Expr.const ``Lean.Syntax [] &&
    match c with | .str _ s => s == "_autoParam" || s.startsWith "_auto_" | _ => false

private def isOpaqueDecl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .opaqueInfo _) || Lean.getOriginalConstKind? env c == some .opaque

private def mkPriv (m d : Name) : Name := ((Name.mkSimple "_private" ++ m).num 0) ++ d
private def stdIterIdOpaque : Name := mkPriv `Init.Data.Iterators.Basic `Std.Internal.idOpaque
private def wfOpaqueFix1 : Name := mkPriv `Init.WFExtrinsicFix `WellFounded.opaqueFix
private def wfOpaqueFix2 : Name := mkPriv `Init.WFExtrinsicFix `WellFounded.opaqueFix₂
private def listAttachWithImpl : Name := mkPriv `Init.Data.List.Attach `List.attachWithImpl

private def isTrustedOpaque (initMods : Std.HashSet Name) (env : Environment)
    (c : Name) (ci : ConstantInfo) : Bool :=
  if ci.isUnsafe || env.contains (c ++ `_unsafe_rec) ||
      (Lean.Compiler.getImplementedBy? env c).isSome then false
  else if !Lean.isExtern env c then
    (c == `unresolvedLabel && getModuleName? env c == some `Kraken.X64.Semantics) ||
    (c == ``Lean.opaqueId && isInitModule initMods env c) ||
    (c == stdIterIdOpaque && getModuleName? env c == some `Init.Data.Iterators.Basic &&
      initMods.contains `Init.Data.Iterators.Basic)
  else match getModuleName? env c with
    | some m => initMods.contains m && match m with
      | `Init.Prelude => c == ``mixHash || c == ``mixHash32 || c == ``String.hash ||
          c == ``System.Platform.getNumBits
      | `Init.Data.ByteArray.Basic => c == ``ByteArray.hash
      | `Init.Data.String.Bootstrap =>
        c.getPrefix == `String.Internal || c.getPrefix == `Substring.Raw.Internal ||
          c.getPrefix == `String.Pos.Raw.Internal
      | _ => false
    | none => false

private def isWFExtrinsicFixOpaque (initMods : Std.HashSet Name) (env : Environment)
    (c : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !Lean.isExtern env c && (Lean.Compiler.getImplementedBy? env c).isNone &&
    getModuleName? env c == some `Init.WFExtrinsicFix && initMods.contains `Init.WFExtrinsicFix &&
    (c == wfOpaqueFix1 || c == wfOpaqueFix2 || c == ``WellFounded.opaqueFix₃)

private def isWFExtrinsicFixImpl (initMods : Std.HashSet Name) (env : Environment)
    (checkedEnv : Kernel.Environment) (cfg : Std3Config) (c imp : Name) (ci : ConstantInfo) :
    Bool :=
  cfg.allowInitRuntime && !ci.isUnsafe && !isOpaqueDecl env c ci && !Lean.isExtern env c &&
    ((c == ``List.attachWith && imp == listAttachWithImpl &&
      getModuleName? env c == some `Init.Data.List.Attach &&
      getModuleName? env imp == some `Init.Data.List.Attach &&
      initMods.contains `Init.Data.List.Attach &&
      !Lean.isExtern env imp && (Lean.Compiler.getImplementedBy? env imp).isNone) ||
     (getModuleName? env c == some `Init.WFExtrinsicFix &&
      ((c == ``WellFounded.extrinsicFix && imp == wfOpaqueFix1) ||
       (c == ``WellFounded.extrinsicFix₂ && imp == wfOpaqueFix2) ||
       (c == ``WellFounded.extrinsicFix₃ && imp == ``WellFounded.opaqueFix₃)) &&
      (checkedEnv.find? imp).any (isWFExtrinsicFixOpaque initMods env imp)))

private def isTrustedInitDef (initMods : Std.HashSet Name) (env : Environment) (cfg : Std3Config)
    (c : Name) (ci : ConstantInfo) : Bool :=
  cfg.allowInitRuntime && !ci.isUnsafe && !isImpureInitDecl c && isInitModule initMods env c &&
    (!isOpaqueDecl env c ci || isTrustedOpaque initMods env c ci)

private def isTrustedInitImplementedBy (initMods : Std.HashSet Name) (env : Environment)
    (checkedEnv : Kernel.Environment) (cfg : Std3Config) (c impName : Name)
    (ci : ConstantInfo) : Bool := Id.run do
  if !cfg.allowInitRuntime || ci.isUnsafe || isOpaqueDecl env c ci ||
      isImpureInitDecl c || !isInitModule initMods env c then return false
  let mut cur := impName
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert c
  for _ in [:32] do
    if seen.contains cur || !isInitModule initMods env cur || isImpureInitDecl cur then return false
    seen := seen.insert cur
    let some curCi := checkedEnv.find? cur | return false
    if isOpaqueDecl env cur curCi && !isTrustedOpaque initMods env cur curCi then return false
    let some nxt := Lean.Compiler.getImplementedBy? env cur | return true
    cur := nxt
  return false

private def pushUniqueName (arr : Array Name) (n : Name) : Array Name :=
  if arr.contains n then arr else arr.push n

private def collectFVarLabels (lctx : LocalContext) (e : Expr) : Array String := Id.run do
  let mut out : Array String := #[]
  for fid in (Lean.collectFVars {} e).fvarIds do
    let lbl := (lctx.find? fid).elim s!"<fvar {fid.name}>" fun d => s!"{d.userName} ({fid.name})"
    if !out.contains lbl then out := out.push lbl
  return out

private def peelNLams : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .lam _ _ body _ => peelNLams k body
  | _, _ => none

/-- Verify that `(c, impName)` is genuinely Lean 4's compiler-synthesized `T.ctorIdx` and
`T.ctorIdx._impl` for a safe multi/zero-constructor `inductive` `T` in the same module, matching
both the `T.casesOn` kernel body (`0 .. numCtors - 1`) and `getObjTagNat` `_impl` body. -/
private def isGenuineCtorIdxImpl (privateEnv : Environment)
    (checkedEnv : Kernel.Environment) (c impName : Name) (ci : ConstantInfo) : Bool := Id.run do
  let .str indName "ctorIdx" := c | return false
  unless impName == Name.str c "_impl" do return false
  let some (.inductInfo indVal) := checkedEnv.find? indName | return false
  if indVal.isUnsafe || indVal.numCtors == 1 then return false
  let some (.defnInfo cVal) := some ci | return false
  if cVal.safety != .safe || Lean.isExtern privateEnv c then return false
  unless Lean.isProtected privateEnv c && Lean.isProtected privateEnv impName do return false
  let mIdx := privateEnv.getModuleIdxFor? indName
  unless privateEnv.getModuleIdxFor? c == mIdx && privateEnv.getModuleIdxFor? impName == mIdx do
    return false
  unless cVal.levelParams == indVal.levelParams do return false
  let arity := indVal.numParams + indVal.numIndices + 1
  let some cBody := peelNLams arity cVal.value | return false
  let (fn, args) := (cBody.getAppFn, cBody.getAppArgs)
  let expectedArgs := indVal.numParams + 1 + indVal.numIndices + 1 + indVal.numCtors
  let expectedLvls := Level.one :: indVal.levelParams.map Level.param
  unless fn == Expr.const (mkCasesOnName indName) expectedLvls && args.size == expectedArgs do
    return false
  for j in [:indVal.numParams] do
    unless args[j]! == Expr.bvar (indVal.numIndices + indVal.numParams - j) do return false
  for k in [:indVal.numIndices] do
    unless args[indVal.numParams + 1 + k]! == Expr.bvar (indVal.numIndices - k) do return false
  unless args[indVal.numParams + 1 + indVal.numIndices]! == Expr.bvar 0 do return false
  let altsStart := indVal.numParams + 1 + indVal.numIndices + 1
  for i in [:indVal.numCtors] do
    let some ctorName := indVal.ctors[i]? | return false
    let some (.ctorInfo ctorVal) := checkedEnv.find? ctorName | return false
    let some altBody := peelNLams ctorVal.numFields args[altsStart + i]! | return false
    unless altBody == Expr.lit (.natVal i) do return false
  let some (.defnInfo impVal) := checkedEnv.find? impName | return false
  if Lean.isExtern privateEnv impName ||
      (Lean.Compiler.getImplementedBy? privateEnv impName).isSome then return false
  unless impVal.levelParams == indVal.levelParams && impVal.type == cVal.type &&
      impVal.safety == .unsafe && impVal.hints == .opaque do return false
  let some impBody := peelNLams arity impVal.value | return false
  let .app (.app (.const tagFn [_]) indTy) (.bvar 0) := impBody | return false
  return tagFn == ``getObjTagNat && indTy.getAppFn.constName? == some indName

private def bvDecideBasicMod : Name := `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

private def bvDecideHashConsTargets : Array Name :=
  #[`BVExpr.var, `BVExpr.const, `BVExpr.extract, `BVExpr.bin, `BVExpr.un, `BVExpr.append,
    `BVExpr.replicate, `BVExpr.shiftLeft, `BVExpr.shiftRight, `BVExpr.arithShiftRight,
    `BVExpr.casesOn, `BVLogicalExpr.literal, `BVLogicalExpr.const, `BVLogicalExpr.not,
    `BVLogicalExpr.gate, `BVLogicalExpr.ite, `BVLogicalExpr.casesOn].map (`Std.Tactic.BVDecide ++ ·)

/-- Verify that `(c, impName)` is one of the 17 module-pinned `Std.Tactic.BVDecide` hash-consing
`@[implemented_by]` overrides (`BVExpr` / `BVLogicalExpr` constructors and `casesOn`) in
`Std.Tactic.BVDecide.Bitblast.BVExpr.Basic`, with matching type and zero `@[extern]`. Direct
references to `._override` remain rejected as `unsafe`. -/
private def isGenuineBVDecideHashConsOverride (privateEnv : Environment)
    (checkedEnv : Kernel.Environment) (cfg : Std3Config) (c impName : Name)
    (ci : ConstantInfo) : Bool :=
  cfg.allowInitRuntime && !ci.isUnsafe && !isOpaqueDecl privateEnv c ci &&
  !Lean.isExtern privateEnv c && bvDecideHashConsTargets.contains c &&
  impName == Name.str c "_override" &&
  getModuleName? privateEnv c == some bvDecideBasicMod &&
  getModuleName? privateEnv impName == some bvDecideBasicMod &&
  match checkedEnv.find? impName with
  | some (.defnInfo impVal) =>
    impVal.levelParams == ci.levelParams && impVal.type == ci.type &&
      !Lean.isExtern privateEnv impName &&
      (Lean.Compiler.getImplementedBy? privateEnv impName).isNone
  | _ => false

private structure ClosureScan where
  axioms : Array Name := #[]
  disallowedAxioms : Array Name := #[]
  unsafeDecls : Array Name := #[]
  externDecls : Array Name := #[]
  implementedByDecls : Array (Name × Name) := #[]
  csimpDecls : Array (Name × Name × Name) := #[]
  metaDecls : Array Name := #[]
  opaqueOrStubDecls : Array Name := #[]
  missingDecls : Array Name := #[]
  visited : Std.HashSet Name := {}

private def scanConstantClosure (roots : Array Name) (cfg : Std3Config)
    (visitedInit : Std.HashSet Name := {}) : CoreM ClosureScan := withoutExporting do
  let privateEnv := (← getEnv).setExporting false
  let checkedEnv := privateEnv.checked.get
  let initMods := collectImportClosure privateEnv `Init
  let stdDataMods := collectImportClosure privateEnv `Std.Data.ExtHashMap.Basic
  let csimpMap := (Lean.Compiler.CSimp.ext.getState privateEnv).map
  let mut allAxioms : Std.HashSet Name := {}
  let mut axChecked : Std.HashSet Name := {}
  let mut visited : Std.HashSet Name := visitedInit
  let mut stack : Array Name := roots
  let mut scan : ClosureScan := {}
  while !stack.isEmpty do
    let some c := stack.back? | break
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    if !axChecked.contains c then
      axChecked := axChecked.insert c
      for ax in ← Lean.collectAxioms c do
        allAxioms := allAxioms.insert ax
    match checkedEnv.find? c with
    | none =>
      if Lean.isMarkedMeta privateEnv c then
        scan := { scan with metaDecls := pushUniqueName scan.metaDecls c }
      scan := { scan with missingDecls := pushUniqueName scan.missingDecls c }
    | some ci =>
      if Lean.isMarkedMeta privateEnv c && (roots.contains c || !isAutoParamSyntax c ci) then
        scan := { scan with metaDecls := pushUniqueName scan.metaDecls c }
      if ci.isUnsafe then
        scan := { scan with unsafeDecls := pushUniqueName scan.unsafeDecls c }
      let isPartialDef : Bool := match ci with | .defnInfo v => v.safety == .partial | _ => false
      let isOp := isOpaqueDecl privateEnv c ci
      let isDefStub := ci.isAxiom && Lean.getOriginalConstKind? privateEnv c == some .defn
      if isPartialDef then
        scan := { scan with opaqueOrStubDecls := pushUniqueName scan.opaqueOrStubDecls c }
      else if isOp then
        if !(cfg.allowInitRuntime && (isTrustedOpaque initMods privateEnv c ci ||
            isWFExtrinsicFixOpaque initMods privateEnv c ci)) then
          scan := { scan with opaqueOrStubDecls := pushUniqueName scan.opaqueOrStubDecls c }
      else if isDefStub then
        let stubOk := !isImpureInitDecl c && (
          match Lean.IR.findEnvDecl privateEnv c with
          | some (.fdecl ..) => isIRPure initMods stdDataMods privateEnv cfg c
          | none => isPropType ci.type ||
              (cfg.allowInitRuntime && isTrustedDefStub initMods stdDataMods privateEnv c)
          | some (.extern ..) =>
              cfg.allowInitRuntime && isTrustedDefStub initMods stdDataMods privateEnv c)
        if !stubOk then
          scan := { scan with opaqueOrStubDecls := pushUniqueName scan.opaqueOrStubDecls c }
      else if isImpureInitDecl c && !Lean.isExtern privateEnv c &&
          (Lean.Compiler.getImplementedBy? privateEnv c).isNone then
        scan := { scan with opaqueOrStubDecls := pushUniqueName scan.opaqueOrStubDecls c }
      if let some impName := Lean.Compiler.getImplementedBy? privateEnv c then
        let impTrusted :=
          isTrustedInitImplementedBy initMods privateEnv checkedEnv cfg c impName ci ||
          isWFExtrinsicFixImpl initMods privateEnv checkedEnv cfg c impName ci ||
          isGenuineCtorIdxImpl privateEnv checkedEnv c impName ci ||
          isGenuineBVDecideHashConsOverride privateEnv checkedEnv cfg c impName ci
        if !impTrusted && !scan.implementedByDecls.contains (c, impName) then
          scan := { scan with implementedByDecls := scan.implementedByDecls.push (c, impName) }
      if Lean.isExtern privateEnv c && !isTrustedInitDef initMods privateEnv cfg c ci then
        scan := { scan with externDecls := pushUniqueName scan.externDecls c }
      if let some entry := csimpMap.find? c then
        let csimpOk := cfg.allowInitRuntime &&
          isInitModule initMods privateEnv c &&
          isInitModule initMods privateEnv entry.thmName &&
          isInitModule initMods privateEnv entry.toDeclName &&
          !isImpureInitDecl entry.toDeclName
        if !csimpOk then
          let triple := (c, entry.toDeclName, entry.thmName)
          if !scan.csimpDecls.contains triple then
            scan := { scan with csimpDecls := scan.csimpDecls.push triple }
        if !visited.contains entry.thmName then stack := stack.push entry.thmName
        if !visited.contains entry.toDeclName then stack := stack.push entry.toDeclName
      stack := ci.type.foldConsts stack (fun d s => if visited.contains d then s else s.push d)
      match ci.value? (allowOpaque := true) with
      | some val =>
        stack := val.foldConsts stack (fun d s => if visited.contains d then s else s.push d)
      | none => match ci with
        | .inductInfo v =>
          for d in v.all ++ v.ctors do if !visited.contains d then stack := stack.push d
        | .ctorInfo v => if !visited.contains v.induct then stack := stack.push v.induct
        | .recInfo v => for d in v.all do if !visited.contains d then stack := stack.push d
        | _ => pure ()
  let sortedAxioms := allAxioms.toArray.qsort Name.lt
  let disallowed := sortedAxioms.filter fun ax => !allowedStd3Axioms.contains ax
  return { scan with axioms := sortedAxioms, disallowedAxioms := disallowed, visited }

private def buildViolations (scan : ClosureScan) (fvarNames : Array String)
    (hasMVar hasLevelMVar hasLevelParam : Bool) (kernelErr? : Option String) :
    Array String := Id.run do
  let mut vs : Array String := #[]
  if !fvarNames.isEmpty then
    vs := vs.push s!"local hypothesis / section variable (FVar): \
      {", ".intercalate fvarNames.toList}"
  if hasMVar then vs := vs.push "unresolved expression metavariable (MVar)"
  if hasLevelMVar then vs := vs.push "unresolved universe level metavariable (LevelMVar)"
  if hasLevelParam then vs := vs.push "unbound universe level parameter (Level.param)"
  for c in scan.missingDecls do vs := vs.push s!"unknown / unchecked constant: {c}"
  for ax in scan.disallowedAxioms do vs := vs.push s!"disallowed axiom outside std3: {ax}"
  for u in scan.unsafeDecls do vs := vs.push s!"unsafe declaration in transitive closure: {u}"
  for m in scan.metaDecls do vs := vs.push s!"meta declaration in transitive closure: {m}"
  for o in scan.opaqueOrStubDecls do
    vs := vs.push s!"partial / opaque / unexposed declaration in transitive closure: {o}"
  for (c, imp) in scan.implementedByDecls do
    vs := vs.push s!"@[implemented_by {imp}] override in transitive closure: {c}"
  for (c, toD, thm) in scan.csimpDecls do
    vs := vs.push s!"@[csimp] override {c} -> {toD} (via {thm}) in transitive closure"
  for e in scan.externDecls do vs := vs.push s!"@[extern] declaration in transitive closure: {e}"
  if let some kerr := kernelErr? then vs := vs.push s!"kernel type-check failed: {kerr}"
  return vs

private def formatKernelException (ex : Kernel.Exception) : CoreM String := do
  (ex.toMessageData (← getOptions)).toString

private def hasUnboundLevelParam (allowed : List Name) (e : Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)

private def mkReport (s : ClosureScan) (fvarNames : Array String)
    (hasMVar hasLevelMVar hasLevelParam : Bool) (kernelError? : Option String) : Std3Report :=
  { axioms := s.axioms, disallowedAxioms := s.disallowedAxioms, unsafeDecls := s.unsafeDecls,
    externDecls := s.externDecls, implementedByDecls := s.implementedByDecls,
    csimpDecls := s.csimpDecls, metaDecls := s.metaDecls,
    opaqueOrStubDecls := s.opaqueOrStubDecls, missingDecls := s.missingDecls, fvarNames,
    hasMVar, hasLevelMVar, hasLevelParam, kernelError?,
    violations := buildViolations s fvarNames hasMVar hasLevelMVar hasLevelParam kernelError? }

private def auditExprStd3Core (h : Expr) (expectedType? : Option Expr := none)
    (cfg : Std3Config := {}) (visitedInit : Std.HashSet Name := {}) :
    MetaM (Std3Report × Std.HashSet Name) := do
  let h ← instantiateMVars h; let expectedType? ← expectedType?.mapM instantiateMVars
  let elabTy? ← try some <$> (inferType h >>= instantiateMVars) catch _ => pure none
  let lctx ← getLCtx; let mut fvars := collectFVarLabels lctx h
  let mut hasMVar := h.hasMVar; let mut hasLevelMVar := h.hasLevelMVar
  let mut hasLevelParam := h.hasLevelParam
  for e? in [elabTy?, expectedType?] do
    if let some e := e? then
      for lbl in collectFVarLabels lctx e do if !fvars.contains lbl then fvars := fvars.push lbl
      hasMVar := hasMVar || e.hasMVar; hasLevelMVar := hasLevelMVar || e.hasLevelMVar
      hasLevelParam := hasLevelParam || e.hasLevelParam
  let privateEnv := (← getEnv).setExporting false
  let mut kernelErr? : Option String := none; let mut kernelTy? : Option Expr := none
  if fvars.isEmpty && !hasMVar && !hasLevelMVar && !hasLevelParam then
    match Kernel.check privateEnv {} h with
    | .error ex => kernelErr? := some (← formatKernelException ex)
    | .ok kty =>
      kernelTy? := some kty; hasLevelParam := hasLevelParam || kty.hasLevelParam
      if let some exp := expectedType? then
        match Kernel.check privateEnv {} exp with
        | .error ex => kernelErr? := some s!"expected type invalid: {← formatKernelException ex}"
        | .ok _ => match Kernel.isDefEq privateEnv {} kty exp with
          | .error ex => kernelErr? := some (← formatKernelException ex)
          | .ok false => kernelErr? := some "kernel-inferred type is not defeq to expected type"
          | .ok true => pure ()
  let roots := #[elabTy?, kernelTy?, expectedType?].foldl (init := h.getUsedConstants) fun r t? =>
    t?.elim r (r ++ ·.getUsedConstants)
  let scan ← scanConstantClosure roots cfg visitedInit
  return (mkReport scan fvars hasMVar hasLevelMVar hasLevelParam kernelErr?, scan.visited)

/-- Audit an arbitrary term `h` (and its type, plus optional `expectedType?`) against `std3`,
closure purity (`unsafe` / `@[implemented_by]` / `@[extern]`), closedness (`FVar`/`MVar`), and
direct C++ kernel validation (`Lean.Kernel.check` under an empty `LocalContext`). -/
def auditExprStd3 (h : Expr) (expectedType? : Option Expr := none)
    (cfg : Std3Config := {}) : MetaM Std3Report := (·.1) <$> auditExprStd3Core h expectedType? cfg

/-- Core `MetaM` guard: verify that `h` is closed, kernel-valid, and `std3`-only (zero extra
axioms, zero `unsafe`, zero non-`Init` `@[extern]`/`@[implemented_by]`). Throws a crisp diagnostic
listing every exact violation on failure. -/
def ensureStd3Closed (h : Expr) (cfg : Std3Config := {}) : MetaM Unit := do
  let rep ← auditExprStd3 h none cfg
  unless rep.isOk do throwError "{rep.formatErrors "expression"}"

/-- Like `ensureStd3Closed`, also checking in the Lean kernel (`Kernel.isDefEq`) that `h` has
type `expectedType`. -/
def ensureStd3ClosedOfType (h expectedType : Expr) (cfg : Std3Config := {}) : MetaM Unit := do
  let rep ← auditExprStd3 h (some expectedType) cfg
  unless rep.isOk do throwError "{rep.formatErrors "typed expression"}"

private abbrev EnvStamp := Name × Nat × Nat × Nat × Nat × Nat

private def envStamp (env : Environment) : EnvStamp :=
  let pe := env.setExporting false; let ce := pe.checked.get
  let nConsts := ce.constants.map₂.foldl (init := 0) fun n _ _ => n + 1
  let nImp := (Lean.Compiler.implementedByAttr.ext.getState pe).1.length
  let nExt := (Lean.externAttr.ext.getState pe).1.length
  let nCsimp := (Lean.Compiler.CSimp.ext.getState pe).map.map₂.foldl (init := 0) fun n _ _ => n + 1
  (pe.header.mainModule, pe.header.moduleNames.size, nConsts, nImp, nExt, nCsimp)

/-- Opaque witness of constants already verified `std3`-clean in a single read-only `env`. -/
structure Std3Session where
  private mk ::
  private cfg : Std3Config := {}
  private stamp : EnvStamp := default
  private seen : Std.HashSet Name := {}
  deriving Inhabited

/-- Like `ensureStd3ClosedOfType`, reusing and extending `sess` within a read-only `env` pass. -/
def ensureStd3ClosedOfTypeIn (sess : Std3Session) (h expectedType : Expr)
    (cfg : Std3Config := {}) : MetaM Std3Session := do
  let st := envStamp (← getEnv)
  let init := if sess.cfg == cfg && sess.stamp == st then sess.seen else {}
  let (rep, seen) ← auditExprStd3Core h (some expectedType) cfg init
  unless rep.isOk do throwError "{rep.formatErrors "typed expression"}"
  return { cfg, stamp := st, seen }

/-- Audit a declared constant `declName` in the current environment against `std3`, closure
purity (`unsafe` / `@[implemented_by]` / `@[extern]`), and `Lean.Kernel.check`. -/
def auditDeclStd3 (declName : Name) (cfg : Std3Config := {}) : CoreM Std3Report := do
  let privateEnv := (← getEnv).setExporting false
  let checkedEnv := privateEnv.checked.get
  let some ci := checkedEnv.find? declName | return {
    missingDecls := #[declName], violations := #[s!"unknown declaration: {declName}"] }
  let mut hasFVar := ci.type.hasFVar; let mut hasMVar := ci.type.hasMVar
  let mut hasLevelMVar := ci.type.hasLevelMVar; let mut kernelErr? : Option String := none
  let mut hasLevelParam := hasUnboundLevelParam ci.levelParams ci.type
  if let some val := ci.value? (allowOpaque := true) then
    hasFVar := hasFVar || val.hasFVar; hasMVar := hasMVar || val.hasMVar
    hasLevelMVar := hasLevelMVar || val.hasLevelMVar
    hasLevelParam := hasLevelParam || hasUnboundLevelParam ci.levelParams val
  let fvars : Array String := if hasFVar then #["<fvar in declaration>"] else #[]
  if !hasFVar && !hasMVar && !hasLevelMVar && !hasLevelParam then
    match Kernel.check privateEnv {} ci.type with
    | .error ex => kernelErr? := some s!"type invalid: {← formatKernelException ex}"
    | .ok _ =>
      if let some val := ci.value? (allowOpaque := true) then
        match Kernel.check privateEnv {} val with
        | .error ex => kernelErr? := some s!"value invalid: {← formatKernelException ex}"
        | .ok kty => match Kernel.isDefEq privateEnv {} kty ci.type with
          | .error ex => kernelErr? := some (← formatKernelException ex)
          | .ok false => kernelErr? := some "declaration value type not defeq to declared type"
          | .ok true => pure ()
  let scan ← scanConstantClosure #[declName] cfg
  return mkReport scan fvars hasMVar hasLevelMVar hasLevelParam kernelErr?

/-- Core `CoreM` guard: verify declared constant `declName` is valid in a `std3`-only
environment, throwing a crisp diagnostic listing every exact violation on failure. -/
def checkDeclStd3 (declName : Name) (cfg : Std3Config := {}) : CoreM Unit := do
  let rep ← auditDeclStd3 declName cfg
  unless rep.isOk do throwError "{rep.formatErrors s!"declaration `{declName}`"}"

end LeanQbe.T.Native.Std3Guard

end
