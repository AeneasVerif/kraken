module

public meta import Lean

/-!
# Reusable `std3`-Only Environment Checker, Tactic, and Command (`Std3GuardElab`)

Pure Lean metaprogramming guard (`0` `@[extern]`, `0` custom axioms, `<= std3`) enforcing that a
proof term `h : T` or declared constant is closed and valid in a `std3`-only Lean kernel
environment (`{propext, Classical.choice, Quot.sound}`) BEFORE native code execution or claim
publication.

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

public section

namespace LeanQbe.T.Native.Std3Guard

/-- Tactic verifying that `<term>` is a closed, kernel-valid, `std3`-only term. -/
syntax (name := assertStd3Tactic) "assert_std3 " term : tactic

/-- Command verifying that a declaration name or closed term is valid in a `std3`-only env. -/
syntax (name := hashAssertStd3Cmd) "#assert_std3 " term : command

/-- Top-level declaration-checking command verifying `<ident>` is valid in a `std3`-only env. -/
syntax (name := assertStd3Cmd) "assert_std3 " ident : command

end LeanQbe.T.Native.Std3Guard

end

public meta section

namespace LeanQbe.T.Native.Std3Guard

open Lean Elab Meta Tactic Command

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
  missingDecls : Array Name := #[]
  fvarNames : Array String := #[]
  hasMVar : Bool := false
  hasLevelMVar : Bool := false
  kernelError? : Option String := none
  violations : Array String := #[]
  deriving Repr, Inhabited

/-- Return `true` iff the report recorded zero violations. -/
def Std3Report.isOk (r : Std3Report) : Bool :=
  r.violations.isEmpty

/-- Format all violations in `r` into a crisp multi-line diagnostic message. -/
def Std3Report.formatErrors (label : String) (r : Std3Report) : String :=
  let header := s!"std3 guard failed for {label} ({r.violations.size} violation(s)):"
  r.violations.foldl (init := header) fun acc v => acc ++ "\n  - " ++ v

private def getModuleName? (env : Environment) (c : Name) : Option Name :=
  match env.getModuleIdxFor? c with
  | some modIdx =>
    if h : modIdx.toNat < env.header.moduleNames.size then
      some env.header.moduleNames[modIdx.toNat]
    else
      none
  | none => none

private def isInitModule (env : Environment) (c : Name) : Bool :=
  match getModuleName? env c with
  | some modName => modName == `Init || modName.getRoot == `Init
  | none => false

private def isOpaqueDecl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .opaqueInfo _ => true
  | _ => Lean.getOriginalConstKind? env c == some .opaque

private def isTrustedInitOpaqueExtern (env : Environment) (c : Name)
    (ci : ConstantInfo) : Bool :=
  if ci.isUnsafe || !Lean.isExtern env c then
    false
  else if (Lean.Compiler.getImplementedBy? env c).isSome then
    false
  else
    match getModuleName? env c with
    | some `Init.Prelude =>
      c == ``mixHash || c == ``mixHash32 || c == ``String.hash ||
        c == ``System.Platform.getNumBits
    | some `Init.Data.ByteArray.Basic =>
      c == ``ByteArray.hash
    | some `Init.Data.String.Bootstrap =>
      c.getPrefix == `String.Internal ||
        c.getPrefix == `Substring.Raw.Internal ||
        c.getPrefix == `String.Pos.Raw.Internal
    | _ => false

private def isTrustedInitDef (env : Environment) (cfg : Std3Config)
    (c : Name) (ci : ConstantInfo) : Bool :=
  cfg.allowInitRuntime && !ci.isUnsafe && isInitModule env c &&
    (!isOpaqueDecl env c ci || isTrustedInitOpaqueExtern env c ci)

private def isTrustedInitImplementedBy (env : Environment) (cfg : Std3Config)
    (c impName : Name) (ci : ConstantInfo) : Bool :=
  cfg.allowInitRuntime && !ci.isUnsafe && !isOpaqueDecl env c ci &&
    isInitModule env c && isInitModule env impName &&
    (Lean.Compiler.getImplementedBy? env impName).all (isInitModule env)

private def pushUniqueName (arr : Array Name) (n : Name) : Array Name :=
  if arr.contains n then arr else arr.push n

private def collectFVarLabels (lctx : LocalContext) (e : Expr) : Array String := Id.run do
  let fvars := (Lean.collectFVars {} e).fvarIds
  let mut out : Array String := #[]
  for fid in fvars do
    let lbl :=
      match lctx.find? fid with
      | some ldecl => s!"{ldecl.userName} ({fid.name})"
      | none => s!"<free-var {fid.name}>"
    if !out.contains lbl then
      out := out.push lbl
  return out

private def findConstInfo? (privateEnv : Environment) (checkedEnv : Kernel.Environment)
    (c : Name) : Option ConstantInfo :=
  match checkedEnv.find? c with
  | some ci => some ci
  | none => privateEnv.find? c

private def peelNLams (n : Nat) (e : Expr) : Option Expr :=
  match n, e with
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
  let some (.inductInfo indVal) := findConstInfo? privateEnv checkedEnv indName
    | return false
  if indVal.isUnsafe || indVal.numCtors == 1 then return false
  let some (.defnInfo cVal) := some ci | return false
  if cVal.safety != .safe || Lean.isExtern privateEnv c then return false
  unless Lean.isProtected privateEnv c && Lean.isProtected privateEnv impName do
    return false
  unless privateEnv.getModuleIdxFor? c == privateEnv.getModuleIdxFor? indName do
    return false
  unless privateEnv.getModuleIdxFor? impName == privateEnv.getModuleIdxFor? indName do
    return false
  unless cVal.levelParams == indVal.levelParams do return false
  let arity := indVal.numParams + indVal.numIndices + 1
  let some cBody := peelNLams arity cVal.value | return false
  let fn := cBody.getAppFn
  let args := cBody.getAppArgs
  let expectedArgs := indVal.numParams + 1 + indVal.numIndices + 1 + indVal.numCtors
  let expectedCasesOn := mkCasesOnName indName
  let expectedLvls := Level.one :: indVal.levelParams.map Level.param
  unless fn == Expr.const expectedCasesOn expectedLvls && args.size == expectedArgs do
    return false
  for j in [:indVal.numParams] do
    unless args[j]! == Expr.bvar (indVal.numIndices + indVal.numParams - j) do
      return false
  for k in [:indVal.numIndices] do
    unless args[indVal.numParams + 1 + k]! == Expr.bvar (indVal.numIndices - k) do
      return false
  unless args[indVal.numParams + 1 + indVal.numIndices]! == Expr.bvar 0 do
    return false
  let altsStart := indVal.numParams + 1 + indVal.numIndices + 1
  for i in [:indVal.numCtors] do
    let some ctorName := indVal.ctors[i]? | return false
    let some (.ctorInfo ctorVal) := findConstInfo? privateEnv checkedEnv ctorName
      | return false
    let some altBody := peelNLams ctorVal.numFields args[altsStart + i]! | return false
    unless altBody == Expr.lit (.natVal i) do
      return false
  let some (.defnInfo impVal) := findConstInfo? privateEnv checkedEnv impName
    | return false
  if Lean.isExtern privateEnv impName ||
      (Lean.Compiler.getImplementedBy? privateEnv impName).isSome then
    return false
  unless impVal.levelParams == indVal.levelParams && impVal.type == cVal.type do
    return false
  unless impVal.safety == .unsafe && impVal.hints == .opaque do
    return false
  let some impBody := peelNLams arity impVal.value | return false
  let .app (.app (.const tagFn [_]) indTy) (.bvar 0) := impBody | return false
  unless tagFn == ``getObjTagNat && indTy.getAppFn.constName? == some indName do
    return false
  return true

private def bvDecideBasicMod : Name :=
  `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

private def bvDecideHashConsTargets : Array Name :=
  #[ `Std.Tactic.BVDecide.BVExpr.var
   , `Std.Tactic.BVDecide.BVExpr.const
   , `Std.Tactic.BVDecide.BVExpr.extract
   , `Std.Tactic.BVDecide.BVExpr.bin
   , `Std.Tactic.BVDecide.BVExpr.un
   , `Std.Tactic.BVDecide.BVExpr.append
   , `Std.Tactic.BVDecide.BVExpr.replicate
   , `Std.Tactic.BVDecide.BVExpr.shiftLeft
   , `Std.Tactic.BVDecide.BVExpr.shiftRight
   , `Std.Tactic.BVDecide.BVExpr.arithShiftRight
   , `Std.Tactic.BVDecide.BVExpr.casesOn
   , `Std.Tactic.BVDecide.BVLogicalExpr.literal
   , `Std.Tactic.BVDecide.BVLogicalExpr.const
   , `Std.Tactic.BVDecide.BVLogicalExpr.not
   , `Std.Tactic.BVDecide.BVLogicalExpr.gate
   , `Std.Tactic.BVDecide.BVLogicalExpr.ite
   , `Std.Tactic.BVDecide.BVLogicalExpr.casesOn ]

/-- Verify that `(c, impName)` is one of the 17 module-pinned `Std.Tactic.BVDecide` hash-consing
`@[implemented_by]` overrides (`BVExpr` / `BVLogicalExpr` constructors and `casesOn`) in
`Std.Tactic.BVDecide.Bitblast.BVExpr.Basic`, with matching type and zero `@[extern]`. Direct
references to `._override` remain rejected as `unsafe`. -/
private def isGenuineBVDecideHashConsOverride (privateEnv : Environment)
    (checkedEnv : Kernel.Environment) (cfg : Std3Config) (c impName : Name)
    (ci : ConstantInfo) : Bool :=
  cfg.allowInitRuntime &&
  !ci.isUnsafe &&
  !isOpaqueDecl privateEnv c ci &&
  !Lean.isExtern privateEnv c &&
  bvDecideHashConsTargets.contains c &&
  impName == Name.str c "_override" &&
  getModuleName? privateEnv c == some bvDecideBasicMod &&
  getModuleName? privateEnv impName == some bvDecideBasicMod &&
  match findConstInfo? privateEnv checkedEnv impName with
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
  missingDecls : Array Name := #[]
  visited : Std.HashSet Name := {}

private def scanConstantClosure (roots : Array Name) (cfg : Std3Config)
    (visitedInit : Std.HashSet Name := {}) : CoreM ClosureScan := withoutExporting do
  let env ← getEnv
  let privateEnv := env.setExporting false
  let checkedEnv := privateEnv.checked.get
  let mut allAxioms : Std.HashSet Name := {}
  let mut axChecked : Std.HashSet Name := {}
  let mut visited : Std.HashSet Name := visitedInit
  let mut stack : Array Name := roots
  let mut scan : ClosureScan := {}
  while !stack.isEmpty do
    let some c := stack.back? | break
    stack := stack.pop
    if visited.contains c then
      continue
    visited := visited.insert c
    if !axChecked.contains c then
      axChecked := axChecked.insert c
      let axs ← Lean.collectAxioms c
      for ax in axs do
        allAxioms := allAxioms.insert ax
    match findConstInfo? privateEnv checkedEnv c with
    | none =>
      scan := { scan with missingDecls := pushUniqueName scan.missingDecls c }
    | some ci =>
      if ci.isUnsafe then
        scan := { scan with unsafeDecls := pushUniqueName scan.unsafeDecls c }
      if let some impName := Lean.Compiler.getImplementedBy? privateEnv c then
        let impTrusted :=
          isTrustedInitImplementedBy privateEnv cfg c impName ci ||
          isGenuineCtorIdxImpl privateEnv checkedEnv c impName ci ||
          isGenuineBVDecideHashConsOverride privateEnv checkedEnv cfg c impName ci
        if !impTrusted then
          let pair := (c, impName)
          if !scan.implementedByDecls.contains pair then
            scan := { scan with implementedByDecls := scan.implementedByDecls.push pair }
      if Lean.isExtern privateEnv c then
        if !isTrustedInitDef privateEnv cfg c ci then
          scan := { scan with externDecls := pushUniqueName scan.externDecls c }
      stack := ci.type.foldConsts stack (fun d s => if visited.contains d then s else s.push d)
      match ci.value? (allowOpaque := true) with
      | some val =>
        stack := val.foldConsts stack (fun d s => if visited.contains d then s else s.push d)
      | none =>
        match ci with
        | .inductInfo v =>
          for d in v.ctors do
            if !visited.contains d then stack := stack.push d
        | .ctorInfo v =>
          if !visited.contains v.induct then stack := stack.push v.induct
        | .recInfo v =>
          for d in v.all do
            if !visited.contains d then stack := stack.push d
        | _ => pure ()
  let sortedAxioms := allAxioms.toArray.qsort Name.lt
  let disallowed := sortedAxioms.filter fun ax => !allowedStd3Axioms.contains ax
  return {
    scan with
    axioms := sortedAxioms
    disallowedAxioms := disallowed
    visited
  }

private def buildViolations (scan : ClosureScan) (fvarNames : Array String)
    (hasMVar hasLevelMVar : Bool) (kernelErr? : Option String) : Array String := Id.run do
  let mut vs : Array String := #[]
  if !fvarNames.isEmpty then
    let joined := ", ".intercalate fvarNames.toList
    vs := vs.push s!"local hypothesis / section variable (FVar): {joined}"
  if hasMVar then
    vs := vs.push "unresolved expression metavariable (MVar)"
  if hasLevelMVar then
    vs := vs.push "unresolved universe level metavariable (LevelMVar)"
  for c in scan.missingDecls do
    vs := vs.push s!"unknown / unchecked constant in kernel environment: {c}"
  for ax in scan.disallowedAxioms do
    vs := vs.push s!"disallowed axiom outside std3: {ax}"
  for u in scan.unsafeDecls do
    vs := vs.push s!"unsafe declaration in transitive closure: {u}"
  for (c, imp) in scan.implementedByDecls do
    vs := vs.push s!"@[implemented_by {imp}] override in transitive closure: {c}"
  for e in scan.externDecls do
    vs := vs.push s!"@[extern] declaration in transitive closure: {e}"
  if let some kerr := kernelErr? then
    vs := vs.push s!"kernel type-check failed: {kerr}"
  return vs

private def formatKernelException (ex : Kernel.Exception) : CoreM String := do
  let msg := ex.toMessageData (← getOptions)
  msg.toString

private def auditExprStd3Core (h : Expr) (expectedType? : Option Expr := none)
    (cfg : Std3Config := {}) (visitedInit : Std.HashSet Name := {}) :
    MetaM (Std3Report × Std.HashSet Name) := do
  let h ← instantiateMVars h
  let expectedType? ← expectedType?.mapM instantiateMVars
  let elabTy? ←
    try
      let t ← inferType h
      pure (some (← instantiateMVars t))
    catch _ =>
      pure none
  let lctx ← getLCtx
  let mut fvars := collectFVarLabels lctx h
  let mut hasMVar := h.hasMVar
  let mut hasLevelMVar := h.hasLevelMVar
  if let some t := elabTy? then
    for lbl in collectFVarLabels lctx t do
      if !fvars.contains lbl then fvars := fvars.push lbl
    hasMVar := hasMVar || t.hasMVar
    hasLevelMVar := hasLevelMVar || t.hasLevelMVar
  if let some exp := expectedType? then
    for lbl in collectFVarLabels lctx exp do
      if !fvars.contains lbl then fvars := fvars.push lbl
    hasMVar := hasMVar || exp.hasMVar
    hasLevelMVar := hasLevelMVar || exp.hasLevelMVar
  let env ← getEnv
  let privateEnv := env.setExporting false
  let mut kernelErr? : Option String := none
  let mut kernelTy? : Option Expr := none
  if fvars.isEmpty && !hasMVar && !hasLevelMVar then
    match Kernel.check privateEnv {} h with
    | .error ex =>
      kernelErr? := some (← formatKernelException ex)
    | .ok kty =>
      kernelTy? := some kty
      if let some exp := expectedType? then
        match Kernel.check privateEnv {} exp with
        | .error ex =>
          kernelErr? := some s!"expected type invalid: {← formatKernelException ex}"
        | .ok _ =>
          match Kernel.isDefEq privateEnv {} kty exp with
          | .error ex =>
            kernelErr? := some (← formatKernelException ex)
          | .ok false =>
            kernelErr? := some "kernel-inferred type is not defeq to expected type"
          | .ok true => pure ()
  let mut roots : Array Name := h.getUsedConstants
  if let some t := elabTy? then
    roots := roots ++ t.getUsedConstants
  if let some t := kernelTy? then
    roots := roots ++ t.getUsedConstants
  if let some exp := expectedType? then
    roots := roots ++ exp.getUsedConstants
  let scan ← scanConstantClosure roots cfg visitedInit
  let violations := buildViolations scan fvars hasMVar hasLevelMVar kernelErr?
  return ({
    axioms := scan.axioms
    disallowedAxioms := scan.disallowedAxioms
    unsafeDecls := scan.unsafeDecls
    externDecls := scan.externDecls
    implementedByDecls := scan.implementedByDecls
    missingDecls := scan.missingDecls
    fvarNames := fvars
    hasMVar := hasMVar
    hasLevelMVar := hasLevelMVar
    kernelError? := kernelErr?
    violations := violations
  }, scan.visited)

/-- Audit an arbitrary term `h` (and its type, plus optional `expectedType?`) against `std3`,
closure purity (`unsafe` / `@[implemented_by]` / `@[extern]`), closedness (`FVar`/`MVar`), and
direct C++ kernel validation (`Lean.Kernel.check` under an empty `LocalContext`). -/
def auditExprStd3 (h : Expr) (expectedType? : Option Expr := none)
    (cfg : Std3Config := {}) : MetaM Std3Report :=
  (·.1) <$> auditExprStd3Core h expectedType? cfg

/-- Core `MetaM` guard: verify that `h` is closed, kernel-valid, and `std3`-only (zero extra
axioms, zero `unsafe`, zero non-`Init` `@[extern]`/`@[implemented_by]`). Throws a crisp diagnostic
listing every exact violation on failure. -/
def ensureStd3Closed (h : Expr) (cfg : Std3Config := {}) : MetaM Unit := do
  let rep ← auditExprStd3 h none cfg
  unless rep.isOk do
    throwError "{rep.formatErrors "expression"}"

/-- Like `ensureStd3Closed`, also checking in the Lean kernel (`Kernel.isDefEq`) that `h` has
type `expectedType`. -/
def ensureStd3ClosedOfType (h expectedType : Expr) (cfg : Std3Config := {}) : MetaM Unit := do
  let rep ← auditExprStd3 h (some expectedType) cfg
  unless rep.isOk do
    throwError "{rep.formatErrors "typed expression"}"

/-- Opaque witness of constants already verified `std3`-clean in a single read-only `env`. -/
structure Std3Session where
  private mk ::
  private cfg : Std3Config := {}
  private seen : Std.HashSet Name := {}
  deriving Inhabited

/-- Like `ensureStd3ClosedOfType`, reusing and extending `sess` within a read-only `env` pass. -/
def ensureStd3ClosedOfTypeIn (sess : Std3Session) (h expectedType : Expr)
    (cfg : Std3Config := {}) : MetaM Std3Session := do
  let init := if sess.cfg == cfg then sess.seen else {}
  let (rep, seen) ← auditExprStd3Core h (some expectedType) cfg init
  unless rep.isOk do throwError "{rep.formatErrors "typed expression"}"
  return { cfg, seen }

/-- Audit a declared constant `declName` in the current environment against `std3`, closure
purity (`unsafe` / `@[implemented_by]` / `@[extern]`), and `Lean.Kernel.check`. -/
def auditDeclStd3 (declName : Name) (cfg : Std3Config := {}) : CoreM Std3Report := do
  let env ← getEnv
  let privateEnv := env.setExporting false
  let checkedEnv := privateEnv.checked.get
  match findConstInfo? privateEnv checkedEnv declName with
  | none =>
    let msg := s!"unknown declaration: {declName}"
    return { missingDecls := #[declName], violations := #[msg] }
  | some ci =>
    let mut hasFVar := ci.type.hasFVar
    let mut hasMVar := ci.type.hasMVar
    let mut hasLevelMVar := ci.type.hasLevelMVar
    let mut kernelErr? : Option String := none
    if let some val := ci.value? (allowOpaque := true) then
      hasFVar := hasFVar || val.hasFVar
      hasMVar := hasMVar || val.hasMVar
      hasLevelMVar := hasLevelMVar || val.hasLevelMVar
    let fvars : Array String := if hasFVar then #["<fvar in declaration>"] else #[]
    if !hasFVar && !hasMVar && !hasLevelMVar then
      match Kernel.check privateEnv {} ci.type with
      | .error ex =>
        kernelErr? := some s!"type invalid: {← formatKernelException ex}"
      | .ok _ =>
        if let some val := ci.value? (allowOpaque := true) then
          match Kernel.check privateEnv {} val with
          | .error ex =>
            kernelErr? := some s!"value invalid: {← formatKernelException ex}"
          | .ok kty =>
            match Kernel.isDefEq privateEnv {} kty ci.type with
            | .error ex =>
              kernelErr? := some (← formatKernelException ex)
            | .ok false =>
              kernelErr? := some "declaration value type not defeq to declared type"
            | .ok true => pure ()
    let scan ← scanConstantClosure #[declName] cfg
    let violations := buildViolations scan fvars hasMVar hasLevelMVar kernelErr?
    return {
      axioms := scan.axioms
      disallowedAxioms := scan.disallowedAxioms
      unsafeDecls := scan.unsafeDecls
      externDecls := scan.externDecls
      implementedByDecls := scan.implementedByDecls
      missingDecls := scan.missingDecls
      fvarNames := fvars
      hasMVar := hasMVar
      hasLevelMVar := hasLevelMVar
      kernelError? := kernelErr?
      violations := violations
    }

/-- Core `CoreM` guard: verify declared constant `declName` is valid in a `std3`-only
environment, throwing a crisp diagnostic listing every exact violation on failure. -/
def checkDeclStd3 (declName : Name) (cfg : Std3Config := {}) : CoreM Unit := do
  let rep ← auditDeclStd3 declName cfg
  unless rep.isOk do
    throwError "{rep.formatErrors s!"declaration `{declName}`"}"

@[tactic assertStd3Tactic]
def elabAssertStd3Tactic : Tactic := fun stx => do
  let termStx := stx[1]
  withMainContext do
    let e ← Term.withoutErrToSorry <| Term.elabTerm termStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    ensureStd3Closed e

@[command_elab assertStd3Cmd]
def elabAssertStd3Cmd : CommandElab := fun stx => do
  let idStx := stx[1]
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo idStx
  liftCoreM <| checkDeclStd3 declName

@[command_elab hashAssertStd3Cmd]
def elabHashAssertStd3Cmd : CommandElab := fun stx => do
  let termStx := stx[1]
  if termStx.isIdent then
    let resolved? ←
      try
        let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo termStx
        pure (some nm)
      catch _ =>
        pure none
    if let some declName := resolved? then
      liftCoreM <| checkDeclStd3 declName
      return
  liftTermElabM do
    let e ← Term.withoutErrToSorry <| Term.elabTerm termStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    ensureStd3Closed e

end LeanQbe.T.Native.Std3Guard

end
