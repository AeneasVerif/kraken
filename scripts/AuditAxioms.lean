module

public import Lean

/-!
Single-session compiled `.olean` axiom and `isUnsafe` auditor (`audit_axioms`).

Reads a manifest with `GROUP <name>` headers followed by `<Module> <Const>` lines,
loads each group's public `.olean` closure via
`importModules (loadExts := true) (level := .exported) (trustLevel := 0)`, and verifies
every headline constant in a single pass:
1. Constant exists in the loaded environment (`env.find?`).
2. `Lean.collectAxioms` (using Lean's kernel-exported `exportedAxiomsExt`, which
   records transitive axioms across both public and private proof bodies) returns
   exclusively standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. Single-pass O(V + E) iterative DFS with a shared `Std.HashSet Name` verifies
   `!ci.isUnsafe` / `!v.isUnsafe` across all reachable exported constants.

Optional modes:
* `--fingerprints <manifest_path>`: also prints `SIG <mod> <const> <typeHashHex> <binders>`
  for every verified theorem.
* `--check-binders <claims_manifest.json>`: parses `docs/claims_manifest.json`, loads each
  claim's module environment, prints signature fingerprints, verifies `std3` axioms +
  `!isUnsafe`, and runs an elaborated `MetaM` binder-type check rejecting `forbid_hypotheses`
  plus `ModuleOk`/`PModuleOk`/`HModuleOk`/`LinkedCert`/`LinkedCertScc`/`XedDb.Wf` (and
  unfolded `ModuleOk` patterns) on non-generic `status = landed` claims.
-/

set_option autoImplicit false

open Lean

private def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous

/-- Read-only `MonadEnv` wrapper over an imported `Environment` for `Lean.collectAxioms`. -/
private abbrev AuditReadM := ReaderT Environment Id

private instance : MonadEnv AuditReadM where
  getEnv := read
  modifyEnv _ := pure ()

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

private def u64Hex (v : UInt64) : String := Id.run do
  let mut out := ""
  let mut x := v.toNat
  for _ in [0:16] do
    out := String.singleton (hexChar (x % 16)) ++ out
    x := x / 16
  return out

private def countForallBinders : Expr → Nat
  | .forallE _ _ body _ => 1 + countForallBinders body
  | _ => 0

private def sigFingerprintLine (env : Environment) (modNm resolvedNm : Name) : String :=
  match env.find? resolvedNm with
  | some ci =>
    let ty := ci.type
    s!"SIG {modNm} {resolvedNm} {u64Hex ty.hash} {countForallBinders ty}"
  | none =>
    s!"SIG {modNm} {resolvedNm} missing 0"

private def getModuleName? (env : Environment) (c : Name) : Option Name :=
  match env.getModuleIdxFor? c with
  | some modIdx => env.header.moduleNames[modIdx.toNat]?
  | none => none

private def collectInitModules (env : Environment) : Std.HashSet Name := Id.run do
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let some initIdx := modNames.idxOf? `Init | return {}
  let mut idxMap : Std.HashMap Name Nat := {}
  for i in [:modNames.size] do
    idxMap := idxMap.insert modNames[i]! i
  let mut mods : Std.HashSet Name := {}
  let mut stk : Array Name := #[modNames[initIdx]!]
  while !stk.isEmpty do
    let some m := stk.back? | break
    stk := stk.pop
    if mods.contains m then continue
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
    s.startsWith "Init.Data." || s.startsWith "Init.Grind." || s.startsWith "Init.Control.Lawful" ||
    m == `Init.Control.Basic || m == `Init.Control.Id || m == `Init.Control.Option ||
    m == `Init.Control.Except || m == `Init.Control.State || m == `Init.Control.Reader

private def isImpureInitDecl (c : Name) : Bool :=
  c == ``dbgTrace || c == ``dbgSleep || c == ``dbgStackTrace || c == ``dbgTraceVal ||
    c == ``dbgTraceIfShared || c == ``panicCore || c == ``withIsExclusive ||
    c == ``withIsExclusiveUnsafe || c == ``Lean.Order.fix ||
    c.getRoot == `ShareCommon || c.getRoot == `IO || c.getRoot == `ST ||
    c.getRoot == `EIO || c.getRoot == `BaseIO || c.getRoot == `Task

private def isOpaqueDecl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .opaqueInfo _ => true
  | _ => Lean.getOriginalConstKind? env c == some .opaque

private def mkPriv (m d : Name) : Name := ((Name.mkSimple "_private" ++ m).num 0) ++ d
private def stdIterIdOpaque : Name := mkPriv `Init.Data.Iterators.Basic `Std.Internal.idOpaque
private def wfOpaqueFix1 : Name := mkPriv `Init.WFExtrinsicFix `WellFounded.opaqueFix
private def wfOpaqueFix2 : Name := mkPriv `Init.WFExtrinsicFix `WellFounded.opaqueFix₂
private def listAttachWithImpl : Name := mkPriv `Init.Data.List.Attach `List.attachWithImpl

private def isTrustedInitOpaqueExtern (initMods : Std.HashSet Name) (env : Environment)
    (c : Name) (ci : ConstantInfo) : Bool :=
  if ci.isUnsafe || env.contains (c ++ `_unsafe_rec) ||
      (Lean.Compiler.getImplementedBy? env c).isSome then false
  else if !Lean.isExtern env c then
    (c == `unresolvedLabel && getModuleName? env c == some `Kraken.X64.Semantics) ||
    (c == ``Lean.opaqueId && isInitModule initMods env c) ||
    (c == stdIterIdOpaque && getModuleName? env c == some `Init.Data.Iterators.Basic &&
      initMods.contains `Init.Data.Iterators.Basic)
  else match getModuleName? env c with
    | some m =>
      if !initMods.contains m then false
      else match m with
      | `Init.Prelude =>
        c == ``mixHash || c == ``mixHash32 || c == ``String.hash ||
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
    (isPriv : Bool) (c imp : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpaqueDecl env c ci && !Lean.isExtern env c &&
    ((c == ``List.attachWith && imp == listAttachWithImpl &&
      getModuleName? env c == some `Init.Data.List.Attach &&
      getModuleName? env imp == some `Init.Data.List.Attach &&
      initMods.contains `Init.Data.List.Attach &&
      !Lean.isExtern env imp && (Lean.Compiler.getImplementedBy? env imp).isNone) ||
     (getModuleName? env c == some `Init.WFExtrinsicFix &&
      getModuleName? env imp == some `Init.WFExtrinsicFix &&
      initMods.contains `Init.WFExtrinsicFix &&
      ((c == ``WellFounded.extrinsicFix && imp == wfOpaqueFix1) ||
       (c == ``WellFounded.extrinsicFix₂ && imp == wfOpaqueFix2) ||
       (c == ``WellFounded.extrinsicFix₃ && imp == ``WellFounded.opaqueFix₃)) &&
      match env.find? imp with
      | some impCi => isWFExtrinsicFixOpaque initMods env imp impCi
      | none => !isPriv))

private def isTrustedInitDef (initMods : Std.HashSet Name) (env : Environment) (c : Name)
    (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isImpureInitDecl c && isInitModule initMods env c &&
    (!isOpaqueDecl env c ci || isTrustedInitOpaqueExtern initMods env c ci)

private def isTrustedInitImplementedBy (initMods : Std.HashSet Name) (env : Environment)
    (c impName : Name) (ci : ConstantInfo) : Bool := Id.run do
  if ci.isUnsafe || isOpaqueDecl env c ci || isImpureInitDecl c ||
      !isInitModule initMods env c then return false
  let mut cur := impName
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert c
  for _ in [:32] do
    if seen.contains cur then return false
    seen := seen.insert cur
    if !isInitModule initMods env cur || isImpureInitDecl cur then return false
    let some curCi := env.find? cur | return false
    if isOpaqueDecl env cur curCi && !isTrustedInitOpaqueExtern initMods env cur curCi then
      return false
    match Lean.Compiler.getImplementedBy? env cur with
    | some nxt => cur := nxt
    | none => return true
  return false

private def bvDecideBasicMod : Name := `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

private def bvDecideHashConsTargets : Array Name :=
  #[`Std.Tactic.BVDecide.BVExpr.var, `Std.Tactic.BVDecide.BVExpr.const,
    `Std.Tactic.BVDecide.BVExpr.extract, `Std.Tactic.BVDecide.BVExpr.bin,
    `Std.Tactic.BVDecide.BVExpr.un, `Std.Tactic.BVDecide.BVExpr.append,
    `Std.Tactic.BVDecide.BVExpr.replicate, `Std.Tactic.BVDecide.BVExpr.shiftLeft,
    `Std.Tactic.BVDecide.BVExpr.shiftRight, `Std.Tactic.BVDecide.BVExpr.arithShiftRight,
    `Std.Tactic.BVDecide.BVExpr.casesOn, `Std.Tactic.BVDecide.BVLogicalExpr.literal,
    `Std.Tactic.BVDecide.BVLogicalExpr.const, `Std.Tactic.BVDecide.BVLogicalExpr.not,
    `Std.Tactic.BVDecide.BVLogicalExpr.gate, `Std.Tactic.BVDecide.BVLogicalExpr.ite,
    `Std.Tactic.BVDecide.BVLogicalExpr.casesOn]

private def isGenuineCtorIdxImpl (env : Environment) (c impName : Name) (ci : ConstantInfo) :
    Bool :=
  match c with
  | .str indName "ctorIdx" =>
    if impName != Name.str c "_impl" then false
    else match env.find? indName, ci, env.find? impName with
      | some (.inductInfo indVal), .defnInfo cVal, some (.defnInfo impVal) =>
        !indVal.isUnsafe && indVal.numCtors != 1 && cVal.safety == .safe &&
          !Lean.isExtern env c && !Lean.isExtern env impName &&
          (Lean.Compiler.getImplementedBy? env impName).isNone &&
          Lean.isProtected env c && Lean.isProtected env impName &&
          env.getModuleIdxFor? c == env.getModuleIdxFor? indName &&
          env.getModuleIdxFor? impName == env.getModuleIdxFor? indName &&
          cVal.levelParams == indVal.levelParams && impVal.levelParams == indVal.levelParams &&
          impVal.type == cVal.type && impVal.safety == .unsafe && impVal.hints == .opaque
      | _, _, _ => false
  | _ => false

private def isGenuineBVDecideOverride (env : Environment) (c impName : Name) (ci : ConstantInfo) :
    Bool :=
  !ci.isUnsafe && !isOpaqueDecl env c ci && !Lean.isExtern env c &&
    bvDecideHashConsTargets.contains c && impName == Name.str c "_override" &&
    getModuleName? env c == some bvDecideBasicMod &&
    getModuleName? env impName == some bvDecideBasicMod &&
    match env.find? impName with
    | some (.defnInfo impVal) =>
      impVal.levelParams == ci.levelParams && impVal.type == ci.type &&
        !Lean.isExtern env impName && (Lean.Compiler.getImplementedBy? env impName).isNone
    | _ => false

private def hasUnboundLevelParam (allowed : List Name) (e : Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)

private def isTrustedMeta (env : Environment) (isRoot : Bool) (c : Name) (ci : ConstantInfo) :
    Bool :=
  !isRoot && !ci.isUnsafe &&
    ((ci.type == Expr.const ``Lean.Syntax [] &&
      match c with | .str _ s => s == "_autoParam" || s.startsWith "_auto_" | _ => false) ||
     ((c == `gimmickId || c == `gimmick || c == `gimmickInv) &&
      getModuleName? env c == some `Kraken.Tactics))

private def isPanicLeaf (d : Name) : Bool :=
  d == ``panicCore || d == ``panic || d == ``panicWithPos || d == ``panicWithPosWithDecl

private def isPartialPanicSite (initMods : Std.HashSet Name) (env : Environment) (c : Name) :
    Bool :=
  let isBang := match c with
    | .str (.str _ p) "_f" | .str (.str _ p) "_sunfold" => p.endsWith "!"
    | .str _ s => s.endsWith "!"
    | _ => false
  (getModuleName? env c).any fun m =>
    let ms := m.toString
    (initMods.contains m && (c == ``List.get!Internal ||
      c == Name.str ``List.get!Internal "_f" || c == ``outOfBounds ||
      c == ``String.Slice.Pos.sliceOrPanic ||
      ((m == `Init.GetElem || ms.startsWith "Init.Data.") && isBang))) ||
    ((ms.startsWith "Std.Data." || ms.startsWith "Std.Internal.List.") && isBang) ||
    (m == `Kraken.X64.Semantics && c == `unresolvedLabel) ||
    (m == `Kraken.AArch64.Semantics &&
      (c == `Labels.label! || c == `Labels.label!_of_label? || c == `Labels.label!_eq_get!_label?))

private abbrev AuditCSimpMap := Std.HashMap Name (Array Lean.Compiler.CSimp.Entry)

private def collectAllCSimp (env : Environment) : AuditCSimpMap := Id.run do
  let active := (Lean.Compiler.CSimp.ext.getState env).map
  let mut out : AuditCSimpMap := {}
  for i in [:env.header.moduleNames.size] do
    for ent in Lean.Compiler.CSimp.ext.ext.getModuleEntries env i do
      let e := match ent with | .global x | .scoped _ x => x
      let arr := out[e.fromDeclName]?.getD #[]
      if !arr.any (·.thmName == e.thmName) then out := out.insert e.fromDeclName (arr.push e)
  for (_, e) in active.toList do
    let arr := out[e.fromDeclName]?.getD #[]
    if !arr.any (·.thmName == e.thmName) then out := out.insert e.fromDeclName (arr.push e)
  return out

/-- Iterative O(V + E) purity & compiler-override audit across reachable constants:
    checks `isUnsafe`, `isMarkedMeta`, `partial`/opaque, `@[extern]`, `@[implemented_by]`,
    `@[csimp]` (including `thmName` axioms and `toDeclName`), unbound `Level.param`, and
    unexposed non-`Init` module stubs (signaling `needsPriv = true` when loaded at `.exported`). -/
private def checkPurityRec (env : Environment) (initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv : Bool) (root : Name)
    (visited : Std.HashSet Name) (errors : Array String) :
    Std.HashSet Name × Array String × Bool := Id.run do
  let mut vis := visited
  let mut errs := errors
  let mut needsPriv := false
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let some c := stack.back? | break
    stack := stack.pop
    if vis.contains c then continue
    vis := vis.insert c
    match env.find? c with
    | none =>
      if Lean.isMarkedMeta env c then
        errs := errs.push s!"meta decl {c} (from {root})"
    | some ci =>
      if Lean.isMarkedMeta env c && !isTrustedMeta env (c == root) c ci then
        errs := errs.push s!"meta decl {c} (from {root})"
      if ci.isUnsafe then
        errs := errs.push s!"unsafe decl {c} (from {root})"
      if c == root then
        if hasUnboundLevelParam ci.levelParams ci.type ||
            (ci.value? (allowOpaque := true)).any (hasUnboundLevelParam ci.levelParams) then
          errs := errs.push s!"unbound Level.param in {c}"
      let isPartialDef : Bool := match ci with | .defnInfo v => v.safety == .partial | _ => false
      let isOp := isOpaqueDecl env c ci
      let isDefStub := ci.isAxiom && Lean.getOriginalConstKind? env c == some .defn
      if isPartialDef then
        errs := errs.push s!"partial decl {c} (from {root})"
      else if isOp then
        if !(isTrustedInitOpaqueExtern initMods env c ci ||
            isWFExtrinsicFixOpaque initMods env c ci) then
          errs := errs.push s!"partial/opaque decl {c} (from {root})"
      else if isDefStub then
        let initStubOk := !isImpureInitDecl c &&
          (getModuleName? env c).any fun m => initMods.contains m && isPureInitStubModule m
        if !initStubOk then
          if !isPriv && !isInitModule initMods env c then
            needsPriv := true
          else
            errs := errs.push s!"unexposed/impure def stub {c} (from {root})"
      else if isImpureInitDecl c && !Lean.isExtern env c &&
          (Lean.Compiler.getImplementedBy? env c).isNone then
        errs := errs.push s!"impure Init decl {c} (from {root})"
      if let some impName := Lean.Compiler.getImplementedBy? env c then
        let impOk := isTrustedInitImplementedBy initMods env c impName ci ||
          isWFExtrinsicFixImpl initMods env isPriv c impName ci ||
          isGenuineCtorIdxImpl env c impName ci ||
          isGenuineBVDecideOverride env c impName ci
        if !impOk then
          if !isPriv && (c matches .str _ "ctorIdx") && impName == Name.str c "_impl" then
            needsPriv := true
          else
            errs := errs.push s!"@[implemented_by {impName}] on {c} (from {root})"
      if Lean.isExtern env c then
        if !isTrustedInitDef initMods env c ci then
          errs := errs.push s!"@[extern] decl {c} (from {root})"
      for ent in csimpMap[c]?.getD #[] do
        let csimpOk := isInitModule initMods env c &&
          isInitModule initMods env ent.thmName &&
          isInitModule initMods env ent.toDeclName &&
          !isImpureInitDecl ent.toDeclName
        if !csimpOk then
          errs := errs.push s!"@[csimp] {c} -> {ent.toDeclName} via {ent.thmName} (from {root})"
        let thmAxs : Array Name :=
          (Lean.collectAxioms ent.thmName : AuditReadM (Array Name)).run env
        for ax in thmAxs do
          if !allowedAxioms.contains ax then
            errs := errs.push s!"disallowed @[csimp] axiom {ax} via {ent.thmName} (from {root})"
        if !vis.contains ent.thmName then stack := stack.push ent.thmName
        if !vis.contains ent.toDeclName then stack := stack.push ent.toDeclName
      for d in ci.type.getUsedConstants do
        if !vis.contains d then stack := stack.push d
      let skipPanic := isPartialPanicSite initMods env c
      match ci.value? (allowOpaque := true) with
      | some val =>
        for d in val.getUsedConstants do
          if !(skipPanic && isPanicLeaf d) && !vis.contains d then stack := stack.push d
      | none =>
        match ci with
        | .inductInfo v =>
          for d in v.all do if !vis.contains d then stack := stack.push d
          for d in v.ctors do if !vis.contains d then stack := stack.push d
        | .ctorInfo v =>
          if !vis.contains v.induct then stack := stack.push v.induct
        | .recInfo v =>
          for d in v.all do if !vis.contains d then stack := stack.push d
        | _ => pure ()
  return (vis, errs, needsPriv)

private def resolveAuditName (env : Environment) (modNm constNm : Name) : Option Name :=
  let qualNm := modNm ++ constNm
  if modNm != Name.anonymous && (env.find? qualNm).isSome then
    some qualNm
  else if (env.find? constNm).isSome then
    some constNm
  else
    let privPfx := (Name.mkSimple "_private" ++ modNm).num 0
    let privQualNm := privPfx ++ qualNm
    if modNm != Name.anonymous && (env.find? privQualNm).isSome then
      some privQualNm
    else
      let privNm := privPfx ++ constNm
      if (env.find? privNm).isSome then some privNm else none

private def runAuditEntries (env : Environment) (isPriv : Bool) (grp : String)
    (entries : Array (Name × Name)) (printFp : Bool) :
    IO (Nat × Array String × Nat × Bool × Bool) := do
  let initMods := collectInitModules env
  let csimpMap := collectAllCSimp env
  let mut vis : Std.HashSet Name := {}
  let mut errs : Array String := #[]
  let mut checked := 0
  let mut missing := false
  let mut needsPriv := false
  for (modNm, nm) in entries do
    match resolveAuditName env modNm nm with
    | none =>
      IO.eprintln s!"FAIL [{grp}] missing constant: {nm}"
      missing := true
    | some resolvedNm =>
      if printFp then
        IO.println (sigFingerprintLine env modNm resolvedNm)
      let axs : Array Name := (Lean.collectAxioms resolvedNm : AuditReadM (Array Name)).run env
      for ax in axs do
        if !allowedAxioms.contains ax then
          errs := errs.push s!"disallowed axiom {ax} (from {nm})"
      let (vis', errs', np) := checkPurityRec env initMods csimpMap isPriv resolvedNm vis errs
      vis := vis'
      errs := errs'
      needsPriv := needsPriv || np
      checked := checked + 1
  return (checked, errs, vis.size, missing, needsPriv)

private def auditEnv (grp : String) (mods : Array Name) (entries : Array (Name × Name))
    (printFp : Bool := false) : IO (Nat × Bool) := do
  let imps : Array Import := mods.map fun m => { module := m }
  unsafe enableInitializersExecution
  let mut env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .exported)
  let mut isPriv := false
  if entries.any (fun (m, c) => (resolveAuditName env m c).isNone && m != Name.anonymous) then
    unsafe enableInitializersExecution
    env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .private)
    isPriv := true
  let (c0, e0, v0, m0, needsPriv) ← runAuditEntries env isPriv grp entries printFp
  let mut checked := c0
  let mut errs := e0
  let mut visSz := v0
  let mut missing := m0
  if needsPriv && !isPriv then
    unsafe enableInitializersExecution
    env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .private)
    let (c2, e2, v2, m2, _) ← runAuditEntries env true grp entries false
    checked := c2; errs := e2; visSz := v2; missing := m2
  let mut failed := missing
  for e in errs do
    IO.eprintln s!"FAIL [{grp}] {e}"
    failed := true
  let msg := s!"audit_axioms [{grp}]: {checked} theorems checked"
  IO.println s!"{msg} (visited={visSz}, bad={errs.size})"
  return (checked, failed)

private def parseTotalFromOutput (out : String) : Nat :=
  let prefix_ := "audit_axioms: TOTAL "
  (out.splitOn "\n").foldl (init := 0) fun acc ln =>
    if ln.startsWith prefix_ then
      let rest := (ln.drop prefix_.length).toString
      match (rest.splitOn " ").head? >>= String.toNat? with
      | some n => n
      | none => acc
    else
      acc

private def auditGroup (manifestPath : String) (grp : String)
    (entries : Array (Name × Name)) (printFp : Bool := false) : IO (Nat × Bool) := do
  if entries.isEmpty then
    return (0, false)
  let mut modSeen : Std.HashSet Name := {}
  let mut mods : Array Name := #[]
  for (m, _) in entries do
    if !modSeen.contains m then
      modSeen := modSeen.insert m
      mods := mods.push m
  try
    auditEnv grp mods entries printFp
  catch e =>
    if mods.size <= 1 then
      IO.eprintln s!"FAIL [{grp}] importModules failed: {e}"
      return (0, true)
    IO.println s!"NOTE [{grp}]: batch import failed ({e}); retrying per-module"
    let exe ← IO.appPath
    let modFlag := if printFp then "--module-fp" else "--module"
    let mut total := 0
    let mut anyFail := false
    for m in mods do
      let res ← IO.Process.output {
        cmd := exe.toString
        args := #[modFlag, grp, m.toString, manifestPath]
      }
      if !res.stdout.isEmpty then IO.print res.stdout
      if !res.stderr.isEmpty then IO.eprint res.stderr
      total := total + parseTotalFromOutput res.stdout
      if res.exitCode != 0 then
        anyFail := true
    return (total, anyFail)

private def parseManifest (content : String) :
    Except String (Array (String × Array (Name × Name))) := Id.run do
  let mut groups : Array (String × Array (Name × Name)) := #[]
  let mut curName : Option String := none
  let mut curEntries : Array (Name × Name) := #[]
  let mut lineNo := 0
  for raw in content.splitOn "\n" do
    lineNo := lineNo + 1
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    let parts := (line.splitOn " ").filter (!·.isEmpty)
    if parts[0]? == some "GROUP" then
      if let some g := curName then
        groups := groups.push (g, curEntries)
      match parts[1]? with
      | some g =>
        curName := some g
        curEntries := #[]
      | none =>
        return .error s!"line {lineNo}: GROUP missing name"
    else
      match curName, parts[0]?, parts[1]? with
      | some _, some modStr, some constStr =>
        curEntries := curEntries.push (parseName modStr, parseName constStr)
      | none, _, _ =>
        return .error s!"line {lineNo}: entry before GROUP header"
      | _, _, _ =>
        return .error s!"line {lineNo}: malformed entry `{line}`"
  if let some g := curName then
    groups := groups.push (g, curEntries)
  return .ok groups

private def childStdio : IO.Process.StdioConfig :=
  { stdin := .null, stdout := .piped, stderr := .piped }

private def runGroupsParallel (manifestPath : String)
    (groups : Array (String × Array (Name × Name))) (printFp : Bool := false) :
    IO (Nat × Bool) := do
  let exe ← IO.appPath
  let maxJobs : Nat := 6
  let grpFlag := if printFp then "--group-fp" else "--group"
  let mut total := 0
  let mut failed := false
  let mut idx := 0
  while idx < groups.size do
    let endIdx := min groups.size (idx + maxJobs)
    let mut children : Array (IO.Process.Child childStdio) := #[]
    for j in [idx:endIdx] do
      let (grp, _) := groups[j]!
      let child ← IO.Process.spawn {
        toStdioConfig := childStdio
        cmd := exe.toString
        args := #[grpFlag, grp, manifestPath]
      }
      children := children.push child
    for child in children do
      let errTask ← IO.asTask child.stderr.readToEnd
      let stdout ← child.stdout.readToEnd
      let stderr ← IO.ofExcept errTask.get
      let rc ← child.wait
      if !stdout.isEmpty then
        for ln in stdout.splitOn "\n" do
          if !ln.isEmpty && !ln.startsWith "audit_axioms: TOTAL " then
            IO.println ln
      if !stderr.isEmpty then
        IO.eprint stderr
      total := total + parseTotalFromOutput stdout
      if rc != 0 then
        failed := true
    idx := endIdx
  return (total, failed)

/-! ## Elaborated Binder-Type Audit (`--check-binders <claims_manifest.json>`) -/

private structure ClaimSpec where
  id : String
  status : String
  arch : String
  mod : Name
  theorems : Array Name
  forbidHyps : Array String
  axiomsKind : String
  genericCompiler : Bool

private def inferClaimArch (modStr : String) : String :=
  if (modStr.splitOn "Arm64").length > 1 || (modStr.splitOn "AArch64").length > 1 then
    "arm64"
  else if (modStr.splitOn "X64").length > 1 || (modStr.splitOn "Amd64").length > 1 ||
      (modStr.splitOn "Bootstrap0").length > 1 then
    "x64"
  else
    "generic"

private def getOptStr (j : Json) (k : String) (dflt : String) : String :=
  match j.getObjValAs? String k with
  | .ok s => s
  | .error _ => dflt

private def getOptBool (j : Json) (k : String) (dflt : Bool) : Bool :=
  match j.getObjValAs? Bool k with
  | .ok b => b
  | .error _ => dflt

private def getOptStrArr (j : Json) (k : String) (dflt : Array String := #[]) : Array String :=
  match j.getObjValAs? (Array String) k with
  | .ok xs => xs
  | .error _ => dflt

private def deriveModuleFromFile (fileStr : String) : String :=
  if fileStr.endsWith ".lean" then
    let stem := (fileStr.dropEnd 5).toString
    String.intercalate "." (stem.splitOn "/")
  else
    ""

private def parseClaimsJson (content : String) : Except String (Array ClaimSpec) := do
  let j ← Json.parse content
  let arr ← match j.getObjVal? "claims" with
    | .ok c => c.getArr?
    | .error e => throw e
  let mut out : Array ClaimSpec := #[]
  for item in arr do
    let id := getOptStr item "id" "<unknown>"
    let status := getOptStr item "status" ""
    let fileStr := getOptStr item "file" ""
    let rawModStr := getOptStr item "module" ""
    let modStr := if rawModStr.isEmpty then deriveModuleFromFile fileStr else rawModStr
    let archRaw := getOptStr item "arch" ""
    let arch := if archRaw == "x64" || archRaw == "arm64" || archRaw == "generic" then
        archRaw
      else if archRaw == "core" then
        "generic"
      else
        inferClaimArch modStr
    let thmStrs := getOptStrArr item "theorems"
    let forbidHyps := getOptStrArr item "forbid_hypotheses" #["ModuleOk"]
    let axiomsKind := getOptStr item "axioms" "std3"
    let genericCompiler := getOptBool item "generic_compiler_theorem" false
    out := out.push {
      id := id
      status := status
      arch := arch
      mod := parseName modStr
      theorems := thmStrs.map parseName
      forbidHyps := forbidHyps
      axiomsKind := axiomsKind
      genericCompiler := genericCompiler
    }
  return out

private def constMatchesPattern (c : Name) (pat : String) : Bool :=
  let s := c.toString
  s == pat || s.endsWith ("." ++ pat)

private def collectBinderConsts (ty : Expr) : MetaM (Array Name) := do
  Meta.forallTelescopeReducing ty fun fvars _ => do
    let mut seen : Std.HashSet Name := {}
    let mut out : Array Name := #[]
    for fv in fvars do
      let ldecl ← fv.fvarId!.getDecl
      let bty := ldecl.type
      let redTy ← Meta.withTransparency .reducible (Meta.whnf bty)
      let whnfTy ← Meta.whnf bty
      for e in #[bty, redTy, whnfTy] do
        for c in e.getUsedConstants do
          if !seen.contains c then
            seen := seen.insert c
            out := out.push c
    return out

private def strictLandedForbidden : Array String :=
  #["ModuleOk", "PModuleOk", "HModuleOk", "LinkedCert", "LinkedCertScc", "XedDb.Wf"]

private def checkClaimBinders (env : Environment) (claim : ClaimSpec) (resolvedNm : Name) :
    IO (Array String) := do
  let some ci := env.find? resolvedNm | return #[s!"missing constant {resolvedNm}"]
  let ctx : Core.Context := { fileName := "<audit-binders>", fileMap := default }
  let st : Core.State := { env := env }
  let (binderConsts, _) ← (Core.CoreM.toIO (ctx := ctx) (s := st)) <| Meta.MetaM.run' do
    collectBinderConsts ci.type
  let mut errs : Array String := #[]
  if claim.status == "landed" then
    for fh in claim.forbidHyps do
      if binderConsts.any (fun c => constMatchesPattern c fh) then
        errs := errs.push
          s!"claim '{claim.id}' ({resolvedNm}): landed theorem carries forbidden binder '{fh}'"
    if !claim.genericCompiler then
      for fh in strictLandedForbidden do
        if binderConsts.any (fun c => constMatchesPattern c fh) then
          errs := errs.push
            s!"claim '{claim.id}' ({resolvedNm}): landed non-generic theorem carries '{fh}'"
      let hasWfOrNodup := binderConsts.any (fun c =>
        constMatchesPattern c "Fn.Wf" || constMatchesPattern c "Func.Wf" ||
        constMatchesPattern c "Module.namesNodup" || constMatchesPattern c "Fn.callsOk")
      let hasWpOrAcyc := binderConsts.any (fun c =>
        constMatchesPattern c "Func.wp" || constMatchesPattern c "Module.checkAcyclic")
      if hasWfOrNodup && hasWpOrAcyc then
        errs := errs.push
          s!"claim '{claim.id}' ({resolvedNm}): landed theorem carries unfolded ModuleOk"
  return errs

private def auditClaimsGroup (jsonPath grp : String) (claims : Array ClaimSpec) :
    IO (Nat × Bool) := do
  let groupClaims := claims.filter (fun c => c.arch == grp && c.mod != Name.anonymous)
  if groupClaims.isEmpty then
    return (0, false)
  let mut modSeen : Std.HashSet Name := {}
  let mut mods : Array Name := #[]
  for c in groupClaims do
    if !modSeen.contains c.mod then
      modSeen := modSeen.insert c.mod
      mods := mods.push c.mod
  try
    let imps : Array Import := mods.map fun m => { module := m }
    unsafe enableInitializersExecution
    let mut env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .exported)
    let mut isPriv := false
    let needsPriv0 := groupClaims.any fun c =>
      c.theorems.any fun t => (resolveAuditName env c.mod t).isNone
    if needsPriv0 then
      unsafe enableInitializersExecution
      env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .private)
      isPriv := true
    let runClaims (e : Environment) (priv : Bool) (emitFp : Bool) :
        IO (Nat × Array String × Bool) := do
      let initMods := collectInitModules e
      let csimpMap := collectAllCSimp e
      let mut vis : Std.HashSet Name := {}
      let mut errs : Array String := #[]
      let mut checked := 0
      let mut needP := false
      for c in groupClaims do
        for thm in c.theorems do
          match resolveAuditName e c.mod thm with
          | none =>
            errs := errs.push s!"claim '{c.id}' ({c.mod}): missing theorem {thm}"
          | some resolvedNm =>
            if emitFp then IO.println (sigFingerprintLine e c.mod resolvedNm)
            if c.axiomsKind == "std3" then
              let axs : Array Name :=
                (Lean.collectAxioms resolvedNm : AuditReadM (Array Name)).run e
              for ax in axs do
                if !allowedAxioms.contains ax then
                  errs := errs.push s!"disallowed axiom {ax} (from {resolvedNm})"
              let (vis', errs', np) := checkPurityRec e initMods csimpMap priv resolvedNm vis errs
              vis := vis'; errs := errs'; needP := needP || np
            let bErrs ← checkClaimBinders e c resolvedNm
            for be in bErrs do errs := errs.push be
            checked := checked + 1
      return (checked, errs, needP)
    let (c0, e0, needP) ← runClaims env isPriv true
    let mut checked := c0
    let mut errs := e0
    if needP && !isPriv then
      unsafe enableInitializersExecution
      env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .private)
      let (c2, e2, _) ← runClaims env true false
      checked := c2; errs := e2
    for e in errs do
      IO.eprintln s!"FAIL [{grp}] {e}"
    IO.println
      s!"audit_axioms --check-binders [{grp}]: {checked} theorems checked (bad={errs.size})"
    return (checked, !errs.isEmpty)
  catch e =>
    if mods.size <= 1 then
      IO.eprintln s!"FAIL [{grp}] importModules failed: {e}"
      return (0, true)
    IO.println s!"NOTE [{grp}]: batch import failed ({e}); retrying per-module"
    let exe ← IO.appPath
    let mut total := 0
    let mut anyFail := false
    for m in mods do
      let res ← IO.Process.output {
        cmd := exe.toString
        args := #["--check-binders-module", grp, m.toString, jsonPath]
      }
      if !res.stdout.isEmpty then IO.print res.stdout
      if !res.stderr.isEmpty then IO.eprint res.stderr
      total := total + parseTotalFromOutput res.stdout
      if res.exitCode != 0 then
        anyFail := true
    return (total, anyFail)

private def runCheckBindersAll (jsonPath : String) : IO UInt32 := do
  let content ← IO.FS.readFile jsonPath
  match parseClaimsJson content with
  | .error err =>
    IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"
    return 2
  | .ok claims =>
    let mut activeGrps : Array String := #[]
    for g in #["generic", "x64", "arm64"] do
      if claims.any (fun c => c.arch == g && c.mod != Name.anonymous) then
        activeGrps := activeGrps.push g
    let exe ← IO.appPath
    let mut children : Array (IO.Process.Child childStdio) := #[]
    for g in activeGrps do
      let child ← IO.Process.spawn {
        toStdioConfig := childStdio
        cmd := exe.toString
        args := #["--check-binders-group", g, jsonPath]
      }
      children := children.push child
    let mut total := 0
    let mut failed := false
    for child in children do
      let errTask ← IO.asTask child.stderr.readToEnd
      let stdout ← child.stdout.readToEnd
      let stderr ← IO.ofExcept errTask.get
      let rc ← child.wait
      if !stdout.isEmpty then
        for ln in stdout.splitOn "\n" do
          if !ln.isEmpty && !ln.startsWith "audit_axioms: TOTAL " then
            IO.println ln
      if !stderr.isEmpty then
        IO.eprint stderr
      total := total + parseTotalFromOutput stdout
      if rc != 0 then
        failed := true
    if failed then
      IO.eprintln s!"audit_axioms --check-binders: FAILED (checked {total} theorems)"
      return 1
    IO.println s!"audit_axioms: TOTAL {total} theorems verified (binders + std3)"
    return 0

private def runManifestMode (manifestPath : String) (printFp : Bool) : IO UInt32 := do
  let content ← IO.FS.readFile manifestPath
  match parseManifest content with
  | .error err =>
    IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"
    return 2
  | .ok groups =>
    let (total, failed) ←
      if groups.size <= 1 then
        initSearchPath (← findSysroot)
        match groups[0]? with
        | none => pure (0, false)
        | some (grp, entries) => auditGroup manifestPath grp entries printFp
      else
        runGroupsParallel manifestPath groups printFp
    if failed then
      IO.eprintln s!"audit_axioms: FAILED (checked {total} theorems)"
      return 1
    IO.println s!"audit_axioms: TOTAL {total} theorems verified (0 unsafe, <= std3)"
    return 0

private def runManifestGroup (targetGrp manifestPath : String) (printFp : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let content ← IO.FS.readFile manifestPath
  match parseManifest content with
  | .error err =>
    IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"
    return 2
  | .ok groups =>
    let some (_, entries) := groups.find? (fun p => p.1 == targetGrp)
      | IO.eprintln s!"FAIL: group not found in manifest: {targetGrp}"
        return 2
    let (cnt, failed) ← auditGroup manifestPath targetGrp entries printFp
    if failed then
      return 1
    IO.println s!"audit_axioms: TOTAL {cnt} theorems verified (0 unsafe, <= std3)"
    return 0

private def runManifestModule (targetGrp targetMod manifestPath : String) (printFp : Bool) :
    IO UInt32 := do
  initSearchPath (← findSysroot)
  let content ← IO.FS.readFile manifestPath
  match parseManifest content with
  | .error err =>
    IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"
    return 2
  | .ok groups =>
    let some (_, entries) := groups.find? (fun p => p.1 == targetGrp)
      | IO.eprintln s!"FAIL: group not found in manifest: {targetGrp}"
        return 2
    let modName := parseName targetMod
    let modEntries := entries.filter (fun p => p.1 == modName)
    let (cnt, failed) ← auditEnv s!"{targetGrp}:{targetMod}" #[modName] modEntries printFp
    if failed then
      return 1
    IO.println s!"audit_axioms: TOTAL {cnt} theorems verified (0 unsafe, <= std3)"
    return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--group", targetGrp, manifestPath] =>
    runManifestGroup targetGrp manifestPath false
  | ["--group-fp", targetGrp, manifestPath] =>
    runManifestGroup targetGrp manifestPath true
  | ["--module", targetGrp, targetMod, manifestPath] =>
    runManifestModule targetGrp targetMod manifestPath false
  | ["--module-fp", targetGrp, targetMod, manifestPath] =>
    runManifestModule targetGrp targetMod manifestPath true
  | ["--fingerprints", manifestPath] =>
    runManifestMode manifestPath true
  | ["--check-binders", jsonPath] =>
    runCheckBindersAll jsonPath
  | ["--check-binders-group", targetGrp, jsonPath] =>
    initSearchPath (← findSysroot)
    let content ← IO.FS.readFile jsonPath
    match parseClaimsJson content with
    | .error err =>
      IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"
      return 2
    | .ok claims =>
      let (cnt, failed) ← auditClaimsGroup jsonPath targetGrp claims
      if failed then
        return 1
      IO.println s!"audit_axioms: TOTAL {cnt} theorems verified (binders + std3)"
      return 0
  | ["--check-binders-module", targetGrp, targetMod, jsonPath] =>
    initSearchPath (← findSysroot)
    let content ← IO.FS.readFile jsonPath
    match parseClaimsJson content with
    | .error err =>
      IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"
      return 2
    | .ok claims =>
      let modNm := parseName targetMod
      let modClaims := claims.filter (fun c => c.arch == targetGrp && c.mod == modNm)
      let (cnt, failed) ← auditClaimsGroup jsonPath targetGrp modClaims
      if failed then
        return 1
      IO.println s!"audit_axioms: TOTAL {cnt} theorems verified (binders + std3)"
      return 0
  | [manifestPath] =>
    runManifestMode manifestPath false
  | _ =>
    IO.eprintln
      "Usage: audit_axioms [--fingerprints <m> | --check-binders <claims.json> | <m>]"
    return 2
