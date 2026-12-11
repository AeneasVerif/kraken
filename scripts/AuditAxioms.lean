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

/-- Read-only `MonadEnv` wrapper over an imported `Environment` for `Lean.collectAxioms`. -/
private abbrev AuditReadM := ReaderT Environment Id

private instance : MonadEnv AuditReadM where
  getEnv := read
  modifyEnv _ := pure ()

@[noinline] private def collectAxiomsEnv (env : Environment) (c : Name) : Array Name :=
  (Lean.collectAxioms c : AuditReadM (Array Name)).run env

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

private def u64HexGo (rem x : Nat) (acc : String) : String :=
  match rem with
  | 0 => acc
  | k + 1 => u64HexGo k (x / 16) (String.singleton (hexChar (x % 16)) ++ acc)

private def u64Hex (v : UInt64) : String :=
  u64HexGo 16 v.toNat ""

private def allIdxGo (n i : Nat) (f : Nat → Bool) : Bool :=
  if h : i < n then
    if f i then allIdxGo n (i + 1) f else false
  else
    true
termination_by n - i

private def allIdx (n : Nat) (f : Nat → Bool) : Bool :=
  allIdxGo n 0 f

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
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)

private def collectInitModules (env : Environment) : Std.HashSet Name := Id.run do
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let some initIdx := modNames.idxOf? `Init | return {}
  let mut idxMap : Std.HashMap Name Nat := {}
  for h : i in [:modNames.size] do
    idxMap := idxMap.insert modNames[i] i
  let mut mods : Std.HashSet Name := {}
  let mut stk : Array Name := #[modNames[initIdx]!]
  while !stk.isEmpty do
    let m := stk.back!
    stk := stk.pop
    if !mods.contains m then
      mods := mods.insert m
      if let some i := idxMap[m]? then
        if h : i < modData.size then
          stk := modData[i].imports.foldl
            (fun acc d => if mods.contains d.module then acc else acc.push d.module) stk
  return mods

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

private def pushUnvisitedArrGo (vis : Std.HashSet Name) (src : Array Name)
    (skipPanic : Bool) (i : Nat) (stk : Array Name) : Array Name :=
  if h : i < src.size then
    let d := src[i]
    let stk' := if (skipPanic && isPanicLeaf d) || vis.contains d then stk else stk.push d
    pushUnvisitedArrGo vis src skipPanic (i + 1) stk'
  else stk
termination_by src.size - i

private def pushUnvisitedList (vis : Std.HashSet Name) (stk : Array Name) : List Name → Array Name
  | [] => stk
  | d :: ds =>
    let stk' := if vis.contains d then stk else stk.push d
    pushUnvisitedList vis stk' ds

private def pushUsedConsts (vis : Std.HashSet Name) (stk : Array Name) (e : Expr)
    (skipPanic : Bool := false) : Array Name :=
  pushUnvisitedArrGo vis e.getUsedConstants skipPanic 0 stk

private def isTrustedStdlibMod (initMods : Std.HashSet Name) (env : Environment) (c : Name) :
    Bool :=
  (getModuleName? env c).any fun m =>
    initMods.contains m || m.getRoot == `Std || m.getRoot == `Lean

private structure PurityStepAcc where
  stk : Array Name
  errs : Array String
  needsPriv : Bool
  allowedImp : Std.HashSet Name
  nonStdDecls : Std.HashMap Name ConstantInfo
  irRoots : Array Name

private def checkPurityNode (env : Environment) (initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv : Bool) (root c : Name)
    (vis : Std.HashSet Name) (acc : PurityStepAcc) : PurityStepAcc :=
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
      if ((env.getModuleIdxFor? c).isNone || !isTrustedStdlibMod initMods env c) &&
          !(ci matches .inductInfo _ | .ctorInfo _ | .recInfo _) then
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
        if !isTrustedOpaque initMods env true c ci then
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
    let (stk, errs) := (csimpMap[c]?.getD #[]).foldl (init := (acc.stk, errs)) fun (s, es) ent =>
      let csimpOk := isInitModule initMods env c &&
        isInitModule initMods env ent.thmName &&
        isInitModule initMods env ent.toDeclName &&
        !isImpureInitDecl ent.toDeclName
      let es :=
        if !csimpOk then
          es.push s!"@[csimp] {c} -> {ent.toDeclName} via {ent.thmName} (from {root})"
        else es
      let es := (collectAxiomsEnv env ent.thmName).foldl (init := es) fun es2 ax =>
        if !allowedStd3Axioms.contains ax then
          es2.push s!"disallowed @[csimp] axiom {ax} via {ent.thmName} (from {root})"
        else es2
      let s := if vis.contains ent.thmName then s else s.push ent.thmName
      let s := if vis.contains ent.toDeclName then s else s.push ent.toDeclName
      (s, es)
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
    { stk, errs, needsPriv, allowedImp, nonStdDecls, irRoots }

private def hasNonIndCycle (decls : Std.HashMap Name ConstantInfo) : Option Name := Id.run do
  let mut col : Std.HashMap Name UInt8 := {}
  for (root, _) in decls do
    if col[root]?.isSome then continue
    let mut stk : Array (Name × Bool) := #[(root, false)]
    while !stk.isEmpty do
      let (n, done) := stk.back!; stk := stk.pop
      if done then col := col.insert n 2
      else match col[n]? with
        | some 2 => pure ()
        | some _ => return some n
        | none =>
          col := col.insert n 1; stk := stk.push (n, true)
          if let some ci := decls[n]? then
            let pushD d s := if !decls.contains d || col[d]? == some 2 then s else s.push (d, false)
            stk := ci.type.foldConsts stk pushD
            if let some v := ci.value? (allowOpaque := true) then stk := v.foldConsts stk pushD
  return none

private def checkDeclKernel (env : Environment) (c : Name) (ci : ConstantInfo) : Option String :=
  let isPart := match ci with | .defnInfo v => v.safety == .partial | _ => false
  if ci.isUnsafe || isPart || ci.isAxiom || isOpaqueDecl env c ci then
    none
  else if ci.levelParams.eraseDups.length != ci.levelParams.length then
    some s!"duplicate level params in {c}"
  else if ci.type.hasFVar || ci.type.hasMVar || ci.type.hasLevelMVar ||
      hasUnboundLevelParam ci.levelParams ci.type then
    some s!"non-closed type in {c}"
  else match Kernel.check env {} ci.type with
  | .error _ => some s!"kernel type-check failed on type of {c}"
  | .ok tyS =>
    match Kernel.whnf env {} tyS with
    | .ok (.sort l) =>
      if (ci matches .thmInfo _) && l.normalize != .zero then
        some s!"theorem {c} type is not Prop"
      else match ci.value? (allowOpaque := true) with
        | none => none
        | some val =>
          if val.hasFVar || val.hasMVar || val.hasLevelMVar ||
              hasUnboundLevelParam ci.levelParams val then
            some s!"non-closed value in {c}"
          else match Kernel.check env {} val with
          | .error _ => some s!"kernel type-check failed on value of {c}"
          | .ok valTy => match Kernel.isDefEq env {} valTy ci.type with
            | .ok true => none
            | _ => some s!"kernel value type mismatch for {c}"
    | _ => some s!"type of {c} is not a Sort"

private def collectIRCalls (body : IR.FnBody) : Array Name := Id.run do
  let mut stk : Array IR.FnBody := #[body]; let mut out : Array Name := #[]
  while !stk.isEmpty do
    let b := stk.back!; stk := stk.pop
    match b with
    | .vdecl _ _ (.fap f _) n | .vdecl _ _ (.pap f _) n =>
      if !out.contains f then out := out.push f
      stk := stk.push n
    | .jdecl _ _ v n => stk := (stk.push n).push v
    | .vdecl _ _ _ n | .set _ _ _ n | .setTag _ _ n | .uset _ _ _ n
    | .sset _ _ _ _ _ n | .inc _ _ _ _ n | .dec _ _ _ _ n | .del _ n => stk := stk.push n
    | .case _ _ _ alts => for a in alts do stk := stk.push a.body
    | _ => pure ()
  return out

private def irOwnerOf (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (env.find? n).isSome then n else irOwnerOf env p
  | n => n

/-- Iterative O(V + E) purity & compiler-override audit across reachable constants:
    checks `isUnsafe`, `isMarkedMeta`, `partial`/opaque, `@[extern]`, `@[implemented_by]`,
    `@[csimp]` (including `thmName` axioms and `toDeclName`), baked IR overrides, kernel
    re-verification of non-stdlib decls (including cycle detection), unbound `Level.param`, and
    unexposed non-`Init` module stubs (signaling `needsPriv = true` when loaded at `.exported`). -/
@[noinline] private def checkPurityRec (env : Environment) (initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv : Bool) (root : Name)
    (visited : Std.HashSet Name) (errors : Array String) :
    Std.HashSet Name × Array String × Bool := Id.run do
  let mut vis := visited
  let mut allowedImp : Std.HashSet Name := {}
  let mut nonStdDecls : Std.HashMap Name ConstantInfo := {}
  let mut irRoots : Array Name := #[]
  let mut errs := errors
  let mut needsPriv := false
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let some c := stack.back? | break
    stack := stack.pop
    if vis.contains c then continue
    vis := vis.insert c
    let acc := checkPurityNode env initMods csimpMap isPriv root c vis
      { stk := stack, errs, needsPriv, allowedImp, nonStdDecls, irRoots }
    stack := acc.stk
    errs := acc.errs
    needsPriv := acc.needsPriv
    allowedImp := acc.allowedImp
    nonStdDecls := acc.nonStdDecls
    irRoots := acc.irRoots
  if let some cyc := hasNonIndCycle nonStdDecls then
    errs := errs.push s!"cyclic declaration {cyc} (from {root})"
  else
    for (c, ci) in nonStdDecls do
      if let some kerr := checkDeclKernel env c ci then
        errs := errs.push s!"{kerr} (from {root})"
  let mut irVis : Std.HashSet Name := {}
  for origC in irRoots do
    let isOkIRCallee (cal : Name) : Bool :=
      isInitModule initMods env cal || allowedImp.contains cal || vis.contains cal ||
        match cal with
        | .str b "_impl" | .str b "_override" =>
          Lean.Compiler.getImplementedBy? env b == some cal && vis.contains b &&
            (env.find? b).any (fun bci =>
              isGenuineCtorIdxImpl env b cal bci ||
              isAllowedNonCtorImpl initMods env isPriv b cal bci)
        | _ => false
    let mut irStk : Array Name := #[origC]
    while !irStk.isEmpty do
      let f := irStk.back!; irStk := irStk.pop
      if irVis.contains f then continue
      irVis := irVis.insert f
      match IR.findEnvDecl env f with
      | some (.fdecl _ _ _ body _) =>
        for cal in collectIRCalls body do
          if (env.find? cal).isSome then
            if !isOkIRCallee cal then
              errs := errs.push
                s!"@[csimp] baked IR call {origC} -> {cal} outside kernel closure (from {root})"
          else if !irVis.contains cal && !isInitModule initMods env (irOwnerOf env cal) then
            irStk := irStk.push cal
      | some (.extern _ _ _ _) =>
        if f != origC && !isOkIRCallee (irOwnerOf env f) then
          errs := errs.push
            s!"@[csimp] baked IR extern {origC} -> {f} outside kernel closure (from {root})"
      | none => pure ()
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

private inductive AuditTier where
  | std3
  | attestObs
  deriving BEq, Inhabited

private inductive ObsKind where
  | native
  | interp

private def tier0ExactRoots : Array String := #[
  "LeanQbe", "LeanQbeAmd64", "LeanQbeArm64", "LeanQbeBootstrap0",
  "LeanQbeBedrock2", "LeanQbeXed", "LeanQbeTest", "LeanQbeBootstrap0Test",
  "Claims", "Kraken", "KrakenAArch64", "KrakenRISCV",
  "KrakenRunnerX64", "KrakenRunnerAArch64", "KrakenRunnerRISCV",
  "Att2Intel", "Bedrock2C", "scripts"
]

private def isTier0Module (mod : Name) : Bool :=
  match mod.getRoot with
  | .str .anonymous rawRoot =>
    let s1 := if rawRoot.startsWith "«" then (rawRoot.drop 1).toString else rawRoot
    let rootStr := if s1.endsWith "»" then (s1.dropEnd 1).toString else s1
    tier0ExactRoots.contains rootStr ||
      rootStr.startsWith "LeanQbeClaims" || rootStr.startsWith "Main"
  | _ => false

private def privModOf? (c : Name) : Option Name :=
  match Lean.privatePrefix? c with
  | some (.num p 0) => go p
  | _ => none
where
  go : Name → Option Name
    | .str p s =>
      if p == Lean.privateHeader then some (.str .anonymous s) else (go p).map (.str · s)
    | _ => none

private def isObsDigitsSuffix (rest : String) : Bool :=
  if rest.isEmpty then
    true
  else if !rest.startsWith "_" then
    false
  else
    let segs := (rest.drop 1).toString.splitOn "_"
    !segs.isEmpty && segs.all (fun seg => !seg.isEmpty && seg.all Char.isDigit)

private def classifyObsAxiomName? (ax : Name) : Option ObsKind :=
  if (ax.toString.splitOn "_native_obs_unpinned").length > 1 then
    none
  else
    match ax with
    | .str _ leaf =>
      if leaf.startsWith "_native_obs" &&
          isObsDigitsSuffix (leaf.drop "_native_obs".length).toString then
        some .native
      else if leaf.startsWith "_interp_obs" &&
          isObsDigitsSuffix (leaf.drop "_interp_obs".length).toString then
        some .interp
      else
        none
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

private def scanObsTypeClosureMods (qEnv : Environment) (initMods : Std.HashSet Name)
    (roots : Array Name) : Array Name × Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stk : Array Name := roots
  let mut extraMods : Array Name := #[]
  let mut missing : Array Name := #[]
  while !stk.isEmpty do
    let some c := stk.back? | break
    stk := stk.pop
    if seen.contains c then continue
    seen := seen.insert c
    match qEnv.find? c with
    | none =>
      missing := if missing.contains c then missing else missing.push c
      if let some pm := privModOf? c then
        extraMods := pushModUnique extraMods pm
    | some ci =>
      let origKind := Lean.getOriginalConstKind? qEnv c
      let isDefOrThmStub := ci.isAxiom && (origKind == some .defn || origKind == some .thm)
      if isDefOrThmStub then
        let initStubOk := !isImpureInitDecl c &&
          ((origKind == some .thm && isInitModule initMods qEnv c) ||
           (getModuleName? qEnv c).any fun m => initMods.contains m && isPureInitStubModule m)
        if !initStubOk && !isInitModule initMods qEnv c then
          if let some dm := getModuleName? qEnv c then
            extraMods := pushModUnique extraMods dm
      stk := pushUsedConsts seen stk ci.type
      if let some val := ci.value? (allowOpaque := true) then
        stk := pushUsedConsts seen stk val
  return (extraMods, missing)

private def isKernelStringLit (qEnv : Environment) (fnE : Expr) : Bool :=
  match fnE.consumeMData with
  | .lit (.strVal _) => true
  | e =>
    match Kernel.whnf qEnv {} e with
    | .ok v => (v.consumeMData matches .lit (.strVal _))
    | .error _ => false

private structure ObsVerifyState where
  vis : Std.HashSet Name := {}
  errs : Array String := #[]
  needsPriv : Bool := false
  extraMods : Array Name := #[]
  verifiedObs : Std.HashMap Name ObsKind := {}
  obsNative : Std.HashSet Name := {}
  obsInterp : Std.HashSet Name := {}

private def recordObsKind (st : ObsVerifyState) (ax : Name) (k : ObsKind) : ObsVerifyState :=
  match k with
  | .native =>
    { st with
      verifiedObs := st.verifiedObs.insert ax k
      obsNative := st.obsNative.insert ax }
  | .interp =>
    { st with
      verifiedObs := st.verifiedObs.insert ax k
      obsInterp := st.obsInterp.insert ax }

private def isTier0ObsAxiom (qEnv : Environment) (ax : Name) : Bool :=
  let userNm := Lean.privateToUserName ax
  isTier0Module ax ||
    (privModOf? ax).any isTier0Module ||
    (getModuleName? qEnv ax).any isTier0Module ||
    (userNm.getPrefix.getPrefix != Name.anonymous && isTier0Module userNm)

/-- Verify all 5 Tier-1 provenance conditions on a non-`std3` axiom `ax`:
    1. Strict `_native_obs*` / `_interp_obs*` auxiliary name (never `*_unpinned*`) from a
       non-Tier-0 module/namespace.
    2. Closed, safe, universe-monomorphic kernel `Prop` axiom (`Kernel.check`).
    3. Exact `CodeImage.Returns` + module-pinned `byteSem` or `Eq InterpCallResult` +
       `interpFlatNatResult` / `InterpCallResult.ok` type shape with string-literal `fn`.
    4. Every constant in `ax`'s type closure is `<= std3` and passes `checkPurityRec`.
    5. Records exact `obs_native` / `obs_interp` counts for deterministic reporting. -/
private def checkObsProp (qEnv : Environment) (ty : Expr) : Bool :=
  match Kernel.check qEnv {} ty with
  | .ok (.sort .zero) => true
  | .ok kty =>
    match Kernel.whnf qEnv {} kty with
    | .ok (.sort .zero) => true
    | _ => false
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

private def verifyAttestObsAxiomType (qEnv : Environment) (initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv hasNewMod : Bool)
    (obsKind : ObsKind) (thmLabel : String) (ax : Name) (typeRoots : Array Name)
    (st0 st : ObsVerifyState) : ObsVerifyState :=
  let errsBefore := st.errs.size
  let stAfter := typeRoots.foldl (init := st) fun acc c =>
    let errs1 := (collectAxiomsEnv qEnv c).foldl (init := acc.errs) fun es cax =>
      if allowedStd3Axioms.contains cax then es
      else es.push (s!"observation axiom {ax} type depends on non-std3 axiom " ++
        s!"{cax} via {c} (from {thmLabel})")
    let (vis', errs', np) := checkPurityRec qEnv initMods csimpMap isPriv c acc.vis errs1
    let tagged := tagObsErrs ax thmLabel errs' errs1.size errs1
    { acc with vis := vis', errs := tagged, needsPriv := acc.needsPriv || np }
  if allowDeferPriv && (stAfter.needsPriv || hasNewMod) && !isPriv then
    { stAfter with errs := st0.errs, needsPriv := true }
  else if stAfter.errs.size == errsBefore && !stAfter.needsPriv then
    recordObsKind stAfter ax obsKind
  else stAfter

@[noinline] private def verifyAttestObsAxiom (env : Environment) (initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv : Bool) (thmLabel : String)
    (ax : Name) (st0 : ObsVerifyState) : ObsVerifyState :=
  if let some prevKind := st0.verifiedObs[ax]? then
    recordObsKind st0 ax prevKind
  else
    match classifyObsAxiomName? ax with
    | none => { st0 with errs := st0.errs.push s!"disallowed axiom {ax} (from {thmLabel})" }
    | some obsKind =>
      let qEnv := env.setExporting false
      if isTier0ObsAxiom qEnv ax then
        { st0 with
          errs := st0.errs.push (s!"Tier-0 observation axiom {ax} is forbidden in " ++
            s!"Tier-1 attest_obs audit (from {thmLabel})") }
      else
        match qEnv.find? ax with
        | none =>
          let extraMods := match privModOf? ax with
            | some pm => pushModUnique st0.extraMods pm
            | none => st0.extraMods
          let st := { st0 with extraMods := extraMods }
          if allowDeferPriv then { st with needsPriv := true }
          else
            { st with
              errs := st.errs.push s!"unresolvable observation axiom {ax} (from {thmLabel})" }
        | some ci =>
          let origKind := Lean.getOriginalConstKind? qEnv ax
          let badDecl := !ci.isAxiom || isOpaqueDecl qEnv ax ci || origKind == some .defn ||
            origKind == some .thm || ci.isUnsafe || Lean.isMarkedMeta qEnv ax ||
            !ci.levelParams.isEmpty
          let ty := ci.type
          if badDecl then
            { st0 with
              errs := st0.errs.push (s!"invalid observation axiom declaration {ax} " ++
                s!"(from {thmLabel})") }
          else if ty.hasFVar || ty.hasMVar || ty.hasLevelMVar || ty.hasLevelParam then
            { st0 with
              errs := st0.errs.push (s!"non-closed observation axiom type in {ax} " ++
                s!"(from {thmLabel})") }
          else
            let typeRoots := ty.getUsedConstants
            let (discoveredMods, missingConsts) := scanObsTypeClosureMods qEnv initMods typeRoots
            let (extraMods, hasNewMod) := discoveredMods.foldl (init := (st0.extraMods, false))
              fun (ms, added) m =>
                if ms.contains m then (ms, added) else (pushModUnique ms m, true)
            let st := { st0 with extraMods := extraMods }
            if !missingConsts.isEmpty then
              if allowDeferPriv && (!isPriv || hasNewMod) then
                { st with needsPriv := true }
              else
                let errs := missingConsts.foldl (init := st.errs) fun es mc =>
                  es.push (s!"observation axiom {ax} references unresolvable constant {mc} " ++
                    s!"(from {thmLabel})")
                { st with errs := errs }
            else if !checkObsProp qEnv ty then
              if allowDeferPriv && (!isPriv || hasNewMod) then
                { st with needsPriv := true }
              else
                { st with
                  errs := st.errs.push
                    s!"kernel Prop check failed on observation axiom {ax} (from {thmLabel})" }
            else
              match checkObsShape qEnv obsKind ax.toString thmLabel ty with
              | some (deferrable, msg) =>
                if deferrable && allowDeferPriv && (!isPriv || hasNewMod) then
                  { st with needsPriv := true }
                else { st with errs := st.errs.push msg }
              | none =>
                verifyAttestObsAxiomType qEnv initMods csimpMap isPriv allowDeferPriv hasNewMod
                  obsKind thmLabel ax typeRoots st0 st

private structure AuditPassResult where
  checked : Nat
  errs : Array String
  visSize : Nat
  obsNativeCount : Nat
  obsInterpCount : Nat
  missing : Bool
  needsPriv : Bool
  extraMods : Array Name

private def auditResolvedConst (qEnv : Environment) (initMods : Std.HashSet Name)
    (csimpMap : AuditCSimpMap) (isPriv allowDeferPriv : Bool) (tier : AuditTier)
    (thmLabel : String) (resolvedNm : Name) (st0 : ObsVerifyState) : ObsVerifyState :=
  let axs := collectAxiomsEnv qEnv resolvedNm
  let st1 := axs.foldl (init := st0) fun st ax =>
    if allowedStd3Axioms.contains ax then st
    else
      match tier with
      | .std3 => { st with errs := st.errs.push s!"disallowed axiom {ax} (from {thmLabel})" }
      | .attestObs =>
        verifyAttestObsAxiom qEnv initMods csimpMap isPriv allowDeferPriv thmLabel ax st
  let (vis', errs', np) := checkPurityRec qEnv initMods csimpMap isPriv resolvedNm st1.vis st1.errs
  { st1 with vis := vis', errs := errs', needsPriv := st1.needsPriv || np }

@[noinline] private def runAuditEntries (env : Environment) (isPriv allowDeferPriv : Bool)
    (grp : String) (tier : AuditTier) (entries : Array (Name × Name)) (printFp : Bool)
    (extraModsInit : Array Name := #[]) : IO AuditPassResult := do
  let qEnv := if isPriv then env.setExporting false else env
  let initMods := collectInitModules qEnv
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
        st := auditResolvedConst qEnv initMods csimpMap isPriv allowDeferPriv
          tier nm.toString resolvedNm st
      checked := checked + 1
  return {
    checked := checked
    errs := st.errs
    visSize := st.vis.size
    obsNativeCount := st.obsNative.size
    obsInterpCount := st.obsInterp.size
    missing := missing
    needsPriv := st.needsPriv
    extraMods := st.extraMods
  }

private def buildPrivImports (baseMods extraMods : Array Name) (useImportAll : Bool) :
    Array Import :=
  let pushImps (acc : Std.HashSet Name × Array Import) (impAll : Bool) (mods : Array Name) :=
    mods.foldl (init := acc) fun (seen, out) m =>
      if seen.contains m then (seen, out)
      else (seen.insert m, out.push { module := m, importAll := impAll })
  let acc1 := pushImps ({}, #[]) useImportAll baseMods
  (pushImps acc1 true extraMods).2

private def runWithPrivRetry (mods : Array Name) (useImportAllInit : Bool)
    (step : Environment → Bool → Bool → Array Name → IO AuditPassResult) : IO AuditPassResult := do
  unsafe enableInitializersExecution
  let mut env ←
    importModules (buildPrivImports mods #[] useImportAllInit) {}
      (trustLevel := 0) (loadExts := true) (level := .private)
  let mut res ← step env true true #[]
  let mut loadedExtra : Array Name := #[]
  let mut round := 0
  while res.needsPriv && round < 2 do
    if res.extraMods.any (!loadedExtra.contains ·) then
      loadedExtra := res.extraMods
      unsafe enableInitializersExecution
      env ←
        importModules (buildPrivImports mods loadedExtra true) {}
          (trustLevel := 0) (loadExts := true) (level := .private)
      res ← step env (round == 0) false loadedExtra
      round := round + 1
    else
      res ← step env false false loadedExtra
      break
  return res

private def checkTier0NamespaceGuard (grp : String) (tier : AuditTier)
    (entries : Array (Name × Name)) : IO Bool := do
  if tier != .attestObs then
    return false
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
  let mut failed := res.missing
  for e in res.errs do
    IO.eprintln s!"FAIL [{grp}] {e}"
    failed := true
  let msg := s!"audit_axioms [{grp}]: {res.checked} theorems checked"
  match tier with
  | .std3 =>
    IO.println s!"{msg} (visited={res.visSize}, bad={res.errs.size})"
  | .attestObs =>
    let stats :=
      s!"obs_native={res.obsNativeCount}, obs_interp={res.obsInterpCount}, " ++
        s!"visited={res.visSize}, bad={res.errs.size}"
    IO.println s!"{msg} ({stats})"
  return (res.checked, failed)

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

private def retryPerModuleSubproc (grp : String) (mods : Array Name)
    (mkArgs : Name → Array String) (err : IO.Error) : IO (Nat × Bool) := do
  if mods.size <= 1 then
    IO.eprintln s!"FAIL [{grp}] importModules failed: {err}"
    return (0, true)
  IO.println s!"NOTE [{grp}]: batch import failed ({err}); retrying per-module"
  let exe ← IO.appPath
  let mut total := 0
  let mut anyFail := false
  for m in mods do
    let res ← IO.Process.output { cmd := exe.toString, args := mkArgs m }
    if !res.stdout.isEmpty then IO.print res.stdout
    if !res.stderr.isEmpty then IO.eprint res.stderr
    total := total + parseTotalFromOutput res.stdout
    if res.exitCode != 0 then
      anyFail := true
  return (total, anyFail)

private def auditGroup (manifestPath : String) (allowAttestObs : Bool) (grp : String)
    (tier : AuditTier) (entries : Array (Name × Name)) (printFp : Bool := false) :
    IO (Nat × Bool) := do
  if entries.isEmpty then
    return (0, false)
  if ← checkTier0NamespaceGuard grp tier entries then
    IO.println
      s!"audit_axioms [{grp}]: 0 theorems checked (obs_native=0, obs_interp=0, visited=0, bad=1)"
    return (0, true)
  let mut modSeen : Std.HashSet Name := {}
  let mut mods : Array Name := #[]
  for (m, _) in entries do
    if !modSeen.contains m then
      modSeen := modSeen.insert m
      mods := mods.push m
  try
    auditEnv grp tier mods entries printFp
  catch e =>
    let modFlag := if printFp then "--module-fp" else "--module"
    let pfxArgs : Array String := if allowAttestObs then #["--allow-attest-obs"] else #[]
    retryPerModuleSubproc grp mods (fun m => pfxArgs ++ #[modFlag, grp, m.toString, manifestPath]) e

private structure ManifestGroup where
  name : String
  tier : AuditTier
  entries : Array (Name × Name)
  deriving Inhabited

private def parseGroupHeaderTier (lineNo : Nat) (grp : String) (tag? : Option String)
    (allowAttestObs : Bool) : Except String AuditTier :=
  match tag? with
  | none =>
    .ok (if allowAttestObs then .attestObs else .std3)
  | some "STD3" | some "TIER0_STD3" =>
    .ok .std3
  | some "TIER1_ATTEST_OBS" =>
    if allowAttestObs then
      .ok .attestObs
    else
      .error s!"line {lineNo}: GROUP '{grp}' requests TIER1_ATTEST_OBS without --allow-attest-obs"
  | some other =>
    .error s!"line {lineNo}: GROUP '{grp}' has unknown tier tag '{other}'"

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
    if line.isEmpty || line.startsWith "#" then
      continue
    let parts := (line.splitOn " ").filter (!·.isEmpty)
    if parts[0]? == some "GROUP" then
      if let some g := curName then
        groups := groups.push { name := g, tier := curTier, entries := curEntries }
      if parts.length < 2 then
        return .error s!"line {lineNo}: GROUP missing name"
      if parts.length > 3 then
        return .error s!"line {lineNo}: malformed GROUP header `{line}`"
      let g := parts[1]!
      match parseGroupHeaderTier lineNo g parts[2]? allowAttestObs with
      | .ok tier =>
        curName := some g
        curTier := tier
        curEntries := #[]
      | .error e =>
        return .error e
    else
      if parts.length != 2 then
        return .error s!"line {lineNo}: malformed entry `{line}`"
      match curName with
      | some _ =>
        curEntries := curEntries.push (parseName parts[0]!, parseName parts[1]!)
      | none =>
        return .error s!"line {lineNo}: entry before GROUP header"
  if let some g := curName then
    groups := groups.push { name := g, tier := curTier, entries := curEntries }
  return .ok groups

private def childStdio : IO.Process.StdioConfig :=
  { stdin := .null, stdout := .piped, stderr := .piped }

private def runArgBatchesParallel (argBatches : Array (Array String)) (maxJobs : Nat) :
    IO (Nat × Bool) := do
  let exe ← IO.appPath
  let mut total := 0
  let mut failed := false
  let mut idx := 0
  while idx < argBatches.size do
    let endIdx := min argBatches.size (idx + maxJobs)
    let mut children : Array (IO.Process.Child childStdio) := #[]
    let mut j := idx
    while j < endIdx do
      let child ← IO.Process.spawn {
        toStdioConfig := childStdio
        cmd := exe.toString
        args := argBatches[j]!
      }
      children := children.push child
      j := j + 1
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

private def runGroupsParallel (manifestPath : String) (allowAttestObs : Bool)
    (groups : Array ManifestGroup) (printFp : Bool := false) : IO (Nat × Bool) :=
  let grpFlag := if printFp then "--group-fp" else "--group"
  let pfxArgs : Array String := if allowAttestObs then #["--allow-attest-obs"] else #[]
  runArgBatchesParallel (groups.map fun g => pfxArgs ++ #[grpFlag, g.name, manifestPath]) 6

/-! ## Elaborated Binder-Type Audit (`--check-binders <claims_manifest.json>`) -/

private structure ClaimSpec where
  id : String
  status : String
  arch : String
  fileStr : String
  fileMod : Name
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

private def normalizeRelPath (raw : String) : Option String :=
  let s := (raw.trimAscii.toString.splitOn "\\").foldl
    (fun a p => if a.isEmpty then p else a ++ "/" ++ p) ""
  if s.isEmpty || s.startsWith "/" then none
  else
    let res? := (s.splitOn "/").foldlM (init := (#[] : Array String)) fun stk seg =>
      if seg.isEmpty || seg == "." then some stk
      else if seg == ".." then if stk.isEmpty then none else some stk.pop
      else some (stk.push seg)
    res?.bind fun stk =>
      if stk.isEmpty then none else some (String.intercalate "/" stk.toList)

private def deriveModuleFromFile (fileStr : String) : String :=
  if fileStr.endsWith ".lean" then
    let stem := (fileStr.dropEnd 5).toString
    String.intercalate "." (stem.splitOn "/")
  else
    ""

private def isCoreOrTier0Mod (m : Name) : Bool :=
  m == Name.anonymous || isTier0Module m ||
    m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean

private def tier1PkgPrefixes : Array String :=
  #["native/", "attest/", "bv_decide_qbe/", "sundance_tactic/", "tier1/",
    "bench/grind_checkers/"]

private def tier1SrcSubdirs : Array String := #["Test/", "field/"]

private def validModulesForClaimFile (rawFile : String) : Array Name := Id.run do
  let some norm := normalizeRelPath rawFile | return #[]
  if !norm.endsWith ".lean" then return #[]
  let direct := parseName (deriveModuleFromFile norm)
  if direct == Name.anonymous then return #[]
  if isTier0Module direct then
    return #[direct]
  let mut out : Array Name := #[direct]
  let pushSafe (arr : Array Name) (subPath : String) : Array Name :=
    let cand := parseName (deriveModuleFromFile subPath)
    if isCoreOrTier0Mod cand || arr.contains cand then arr else arr.push cand
  for pfx in tier1PkgPrefixes do
    if norm.startsWith pfx then
      let sub := (norm.drop pfx.length).toString
      out := pushSafe out sub
      for sd in tier1SrcSubdirs do
        if sub.startsWith sd then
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
  | .error _ => .ok dflt
  | .ok (.str s) => .ok s.trimAscii.toString
  | .ok v => .error s!"claim '{id}': '{field}' must be a string, got {v.compress}"

private def parseClaimSpec (item : Json) : Except String ClaimSpec := do
  let id := getOptStr item "id" "<unknown>"
  let status := getOptStr item "status" ""
  let fileStr ← getOptTrimStrField item id "file" ""
  let rawModStr ← getOptTrimStrField item id "module" ""
  let derivedFileModStr :=
    match normalizeRelPath fileStr with
    | some norm => deriveModuleFromFile norm
    | none => deriveModuleFromFile fileStr
  let modStr := if rawModStr.isEmpty then derivedFileModStr else rawModStr
  let archRaw := getOptStr item "arch" ""
  let arch := if archRaw == "x64" || archRaw == "arm64" || archRaw == "generic" then
      archRaw
    else if archRaw == "core" then
      "generic"
    else
      inferClaimArch modStr
  let thmStrs := getOptStrArr item "theorems"
  let forbidHyps := getOptStrArr item "forbid_hypotheses" #["ModuleOk"]
  let axiomsKind ← getOptTrimStrField item id "axioms" "std3"
  let genericCompiler := getOptBool item "generic_compiler_theorem" false
  return {
    id := id
    status := status
    arch := arch
    fileStr := fileStr
    fileMod := parseName derivedFileModStr
    mod := parseName modStr
    theorems := thmStrs.map parseName
    forbidHyps := forbidHyps
    axiomsKind := axiomsKind
    genericCompiler := genericCompiler
  }

private def parseClaimsJson (content : String) : Except String (Array ClaimSpec) := do
  let j ← Json.parse content
  let arr ← match j.getObjVal? "claims" with
    | .ok c => c.getArr?
    | .error e => throw e
  arr.mapM parseClaimSpec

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

private def validateClaimSpec (c : ClaimSpec) : Array String := Id.run do
  let mut errs : Array String := #[]
  if c.mod == Name.anonymous then
    errs := errs.push s!"claim '{c.id}': missing module"
  if c.axiomsKind == "std3" then
    pure ()
  else if c.axiomsKind == "attest_obs" then
    if isTier0Module c.mod || isTier0Module c.fileMod then
      let badMod := if isTier0Module c.mod then c.mod else c.fileMod
      errs := errs.push (s!"claim '{c.id}' ({badMod}): " ++
        s!"axioms='attest_obs' is forbidden on Tier-0 module '{badMod}'")
  else
    errs := errs.push (s!"claim '{c.id}' ({c.mod}): invalid axioms kind '{c.axiomsKind}' " ++
      "(expected 'std3' or 'attest_obs')")
  if !c.fileStr.isEmpty then
    let validMods := validModulesForClaimFile c.fileStr
    if validMods.isEmpty then
      errs := errs.push s!"claim '{c.id}': invalid 'file' path '{c.fileStr}'"
    else if c.mod != Name.anonymous && !validMods.contains c.mod then
      errs := errs.push
        s!"claim '{c.id}': module '{c.mod}' does not match file '{c.fileStr}'"
  return errs

private def bindersSummaryLabel (claims : Array ClaimSpec) : String :=
  if claims.any (·.axiomsKind == "attest_obs") then
    "binders + std3/attest_obs"
  else
    "binders + std3"

@[noinline] private def runClaimsPass (groupClaims : Array ClaimSpec) (env : Environment)
    (isPriv allowDefer emitFp : Bool) (extraInit : Array Name := #[]) : IO AuditPassResult := do
  let qEnv := if isPriv then env.setExporting false else env
  let initMods := collectInitModules qEnv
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
          st := auditResolvedConst qEnv initMods csimpMap isPriv allowDefer
            .std3 resolvedNm.toString resolvedNm st
        else if c.axiomsKind == "attest_obs" then
          if isTier0Module c.mod || isTier0Module c.fileMod || isTier0Module resolvedNm ||
              (getModuleName? qEnv resolvedNm).any isTier0Module then
            let t0Msg := s!"claim '{c.id}' ({resolvedNm}): " ++
              "axioms='attest_obs' is forbidden on Tier-0 declaration"
            st := { st with errs := st.errs.push t0Msg }
          else
            st := auditResolvedConst qEnv initMods csimpMap isPriv allowDefer
              .attestObs s!"{c.id}:{resolvedNm}" resolvedNm st
        else
          st := { st with
            errs := st.errs.push
              s!"claim '{c.id}' ({c.mod}): invalid axioms kind '{c.axiomsKind}'" }
        let bErrs ← checkClaimBinders qEnv c resolvedNm
        for be in bErrs do
          st := { st with errs := st.errs.push be }
        checked := checked + 1
  return {
    checked := checked
    errs := st.errs
    visSize := st.vis.size
    obsNativeCount := st.obsNative.size
    obsInterpCount := st.obsInterp.size
    missing := false
    needsPriv := st.needsPriv
    extraMods := st.extraMods
  }

private def auditClaimsGroup (jsonPath grp : String) (claims : Array ClaimSpec) :
    IO (Nat × Bool) := do
  let groupClaims := claims.filter (fun c => c.arch == grp)
  if groupClaims.isEmpty then
    return (0, false)
  let mut preErrs : Array String := #[]
  for c in groupClaims do
    for ve in validateClaimSpec c do
      preErrs := preErrs.push ve
  if !preErrs.isEmpty then
    for e in preErrs do
      IO.eprintln s!"FAIL [{grp}] {e}"
    IO.println
      s!"audit_axioms --check-binders [{grp}]: 0 theorems checked (bad={preErrs.size})"
    return (0, true)
  let hasAttestObs := groupClaims.any (·.axiomsKind == "attest_obs")
  let mut modSeen : Std.HashSet Name := {}
  let mut mods : Array Name := #[]
  for c in groupClaims do
    if !modSeen.contains c.mod then
      modSeen := modSeen.insert c.mod
      mods := mods.push c.mod
  try
    let res ← runWithPrivRetry mods hasAttestObs fun env allowDefer isFirst extra =>
      runClaimsPass groupClaims env true allowDefer isFirst extra
    for e in res.errs do
      IO.eprintln s!"FAIL [{grp}] {e}"
    IO.println
      s!"audit_axioms --check-binders [{grp}]: {res.checked} theorems checked (bad={res.errs.size})"
    return (res.checked, !res.errs.isEmpty)
  catch e =>
    retryPerModuleSubproc grp mods
      (fun m => #["--check-binders-module", grp, m.toString, jsonPath]) e

private def runCheckBindersAll (jsonPath : String) : IO UInt32 := do
  let content ← IO.FS.readFile jsonPath
  match parseClaimsJson content with
  | .error err =>
    IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"
    return 2
  | .ok claims =>
    let mut schemaErrs : Array String := #[]
    for c in claims do
      for ve in validateClaimSpec c do
        schemaErrs := schemaErrs.push ve
    if !schemaErrs.isEmpty then
      for e in schemaErrs do
        IO.eprintln s!"FAIL: {e}"
      IO.eprintln s!"audit_axioms --check-binders: FAILED ({schemaErrs.size} schema/tier error(s))"
      return 1
    let mut activeGrps : Array String := #[]
    for g in #["generic", "x64", "arm64"] do
      if claims.any (fun c => c.arch == g && c.mod != Name.anonymous) then
        activeGrps := activeGrps.push g
    let argBatches := activeGrps.map fun g => #["--check-binders-group", g, jsonPath]
    let (total, failed) ← runArgBatchesParallel argBatches activeGrps.size
    if failed then
      IO.eprintln s!"audit_axioms --check-binders: FAILED (checked {total} theorems)"
      return 1
    IO.println s!"audit_axioms: TOTAL {total} theorems verified ({bindersSummaryLabel claims})"
    return 0

private def manifestSummaryLabel (allowAttestObs : Bool) : String :=
  if allowAttestObs then "0 unsafe, <= std3 + attest_obs" else "0 unsafe, <= std3"

private def runManifestMode (manifestPath : String) (allowAttestObs printFp : Bool) :
    IO UInt32 := do
  let content ← IO.FS.readFile manifestPath
  match parseManifest content allowAttestObs with
  | .error err =>
    IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"
    return 2
  | .ok groups =>
    let (total, failed) ←
      if groups.size <= 1 then
        initSearchPath (← findSysroot)
        match groups[0]? with
        | none => pure (0, false)
        | some g => auditGroup manifestPath allowAttestObs g.name g.tier g.entries printFp
      else
        runGroupsParallel manifestPath allowAttestObs groups printFp
    if failed then
      IO.eprintln s!"audit_axioms: FAILED (checked {total} theorems)"
      return 1
    IO.println
      s!"audit_axioms: TOTAL {total} theorems verified ({manifestSummaryLabel allowAttestObs})"
    return 0

private def runManifestGroup (targetGrp manifestPath : String) (allowAttestObs printFp : Bool) :
    IO UInt32 := do
  initSearchPath (← findSysroot)
  let content ← IO.FS.readFile manifestPath
  match parseManifest content allowAttestObs with
  | .error err =>
    IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"
    return 2
  | .ok groups =>
    let some g := groups.find? (fun p => p.name == targetGrp)
      | IO.eprintln s!"FAIL: group not found in manifest: {targetGrp}"
        return 2
    let (cnt, failed) ← auditGroup manifestPath allowAttestObs targetGrp g.tier g.entries printFp
    if failed then
      return 1
    IO.println
      s!"audit_axioms: TOTAL {cnt} theorems verified ({manifestSummaryLabel allowAttestObs})"
    return 0

private def runManifestModule (targetGrp targetMod manifestPath : String)
    (allowAttestObs printFp : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let content ← IO.FS.readFile manifestPath
  match parseManifest content allowAttestObs with
  | .error err =>
    IO.eprintln s!"FAIL: invalid manifest {manifestPath}: {err}"
    return 2
  | .ok groups =>
    let some g := groups.find? (fun p => p.name == targetGrp)
      | IO.eprintln s!"FAIL: group not found in manifest: {targetGrp}"
        return 2
    let modName := parseName targetMod
    let modEntries := g.entries.filter (fun p => p.1 == modName)
    let (cnt, failed) ← auditEnv s!"{targetGrp}:{targetMod}" g.tier #[modName] modEntries printFp
    if failed then
      return 1
    IO.println
      s!"audit_axioms: TOTAL {cnt} theorems verified ({manifestSummaryLabel allowAttestObs})"
    return 0

private def usageMsg : String :=
  "Usage: audit_axioms [--strict-std3 | --allow-attest-obs] [--fingerprints] <manifest>" ++
    " | audit_axioms --check-binders <claims.json>"

private def stripTierFlags :
    List String → Bool → Bool → Bool → Except String (Bool × Bool × List String)
  | "--strict-std3" :: rest, _, allowObs, fp =>
    if allowObs then
      .error "conflicting flags: --strict-std3 and --allow-attest-obs cannot be combined"
    else
      stripTierFlags rest true false fp
  | "--allow-attest-obs" :: rest, strict, _, fp =>
    if strict then
      .error "conflicting flags: --strict-std3 and --allow-attest-obs cannot be combined"
    else
      stripTierFlags rest false true fp
  | "--fingerprints" :: rest, strict, allowObs, _ =>
    stripTierFlags rest strict allowObs true
  | args, _, allowObs, fp =>
    .ok (allowObs, fp, args)

private def runCheckBindersSubset (jsonPath targetGrp : String)
    (modFilter? : Option Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let content ← IO.FS.readFile jsonPath
  match parseClaimsJson content with
  | .error err =>
    IO.eprintln s!"FAIL: invalid claims JSON {jsonPath}: {err}"
    return 2
  | .ok claims =>
    let subClaims := claims.filter fun c =>
      c.arch == targetGrp && (match modFilter? with | some m => c.mod == m | none => true)
    let (cnt, failed) ← auditClaimsGroup jsonPath targetGrp subClaims
    if failed then
      return 1
    IO.println
      s!"audit_axioms: TOTAL {cnt} theorems verified ({bindersSummaryLabel subClaims})"
    return 0

public def main (args : List String) : IO UInt32 := do
  match stripTierFlags args false false false with
  | .error msg =>
    IO.eprintln s!"FAIL: {msg}\n{usageMsg}"
    return 2
  | .ok (allowObs, fp, rest) =>
    match rest with
    | ["--group", targetGrp, manifestPath] =>
      runManifestGroup targetGrp manifestPath allowObs fp
    | ["--group-fp", targetGrp, manifestPath] =>
      runManifestGroup targetGrp manifestPath allowObs true
    | ["--module", targetGrp, targetMod, manifestPath] =>
      runManifestModule targetGrp targetMod manifestPath allowObs fp
    | ["--module-fp", targetGrp, targetMod, manifestPath] =>
      runManifestModule targetGrp targetMod manifestPath allowObs true
    | ["--check-binders", jsonPath] =>
      if allowObs || fp then IO.eprintln usageMsg; return 2
      runCheckBindersAll jsonPath
    | ["--check-binders-group", targetGrp, jsonPath] =>
      if allowObs || fp then IO.eprintln usageMsg; return 2
      runCheckBindersSubset jsonPath targetGrp none
    | ["--check-binders-module", targetGrp, targetMod, jsonPath] =>
      if allowObs || fp then IO.eprintln usageMsg; return 2
      runCheckBindersSubset jsonPath targetGrp (some (parseName targetMod))
    | [manifestPath] =>
      if manifestPath.startsWith "-" then
        IO.eprintln usageMsg
        return 2
      runManifestMode manifestPath allowObs fp
    | _ =>
      IO.eprintln usageMsg
      return 2
