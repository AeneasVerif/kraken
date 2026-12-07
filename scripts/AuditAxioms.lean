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

/-- Iterative O(V + E) `isUnsafe` check across reachable exported constants.
    (Under `level := .exported`, non-`@[expose]` definitions and theorems appear as
    `.axiomInfo` stubs whose true transitive axioms are audited by `Lean.collectAxioms`
    via `exportedAxiomsExt`; their `isUnsafe` flag is preserved on the stub.) -/
private def checkUnsafeRec (env : Environment) (root : Name)
    (visited : Std.HashSet Name) (errors : Array String) :
    Std.HashSet Name × Array String := Id.run do
  let mut vis := visited
  let mut errs := errors
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let some c := stack.back? | break
    stack := stack.pop
    if vis.contains c then
      continue
    vis := vis.insert c
    match env.find? c with
    | none => pure ()
    | some (.axiomInfo v) =>
      if v.isUnsafe then
        errs := errs.push s!"unsafe decl {c} (from {root})"
      for d in v.type.getUsedConstants do
        if !vis.contains d then
          stack := stack.push d
    | some ci =>
      if ci.isUnsafe then
        errs := errs.push s!"unsafe decl {c} (from {root})"
      for d in ci.type.getUsedConstants do
        if !vis.contains d then
          stack := stack.push d
      match ci.value? (allowOpaque := true) with
      | some val =>
        for d in val.getUsedConstants do
          if !vis.contains d then
            stack := stack.push d
      | none =>
        match ci with
        | .inductInfo v =>
          for d in v.ctors do
            if !vis.contains d then
              stack := stack.push d
        | .ctorInfo v =>
          if !vis.contains v.induct then
            stack := stack.push v.induct
        | .recInfo v =>
          for d in v.all do
            if !vis.contains d then
              stack := stack.push d
        | _ => pure ()
  return (vis, errs)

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

private def auditEnv (grp : String) (mods : Array Name) (entries : Array (Name × Name))
    (printFp : Bool := false) : IO (Nat × Bool) := do
  let imps : Array Import := mods.map fun m => { module := m }
  unsafe enableInitializersExecution
  let mut env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .exported)
  if entries.any (fun (m, c) => (resolveAuditName env m c).isNone && m != Name.anonymous) then
    unsafe enableInitializersExecution
    env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .private)
  let mut vis : Std.HashSet Name := {}
  let mut errs : Array String := #[]
  let mut checked := 0
  let mut failed := false
  for (modNm, nm) in entries do
    match resolveAuditName env modNm nm with
    | none =>
      IO.eprintln s!"FAIL [{grp}] missing constant: {nm}"
      failed := true
    | some resolvedNm =>
      if printFp then
        IO.println (sigFingerprintLine env modNm resolvedNm)
      let axs : Array Name := (Lean.collectAxioms resolvedNm : AuditReadM (Array Name)).run env
      for ax in axs do
        if !allowedAxioms.contains ax then
          errs := errs.push s!"disallowed axiom {ax} (from {nm})"
      let (vis', errs') := checkUnsafeRec env resolvedNm vis errs
      vis := vis'
      errs := errs'
      checked := checked + 1
  for e in errs do
    IO.eprintln s!"FAIL [{grp}] {e}"
    failed := true
  let msg := s!"audit_axioms [{grp}]: {checked} theorems checked"
  IO.println s!"{msg} (visited={vis.size}, bad={errs.size})"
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
    let needsPriv := groupClaims.any fun c =>
      c.theorems.any fun t => (resolveAuditName env c.mod t).isNone
    if needsPriv then
      unsafe enableInitializersExecution
      env ← importModules imps {} (trustLevel := 0) (loadExts := true) (level := .private)
    let mut vis : Std.HashSet Name := {}
    let mut errs : Array String := #[]
    let mut checked := 0
    for c in groupClaims do
      for thm in c.theorems do
        match resolveAuditName env c.mod thm with
        | none =>
          errs := errs.push s!"claim '{c.id}' ({c.mod}): missing theorem {thm}"
        | some resolvedNm =>
          IO.println (sigFingerprintLine env c.mod resolvedNm)
          if c.axiomsKind == "std3" then
            let axs : Array Name :=
              (Lean.collectAxioms resolvedNm : AuditReadM (Array Name)).run env
            for ax in axs do
              if !allowedAxioms.contains ax then
                errs := errs.push s!"disallowed axiom {ax} (from {resolvedNm})"
            let (vis', errs') := checkUnsafeRec env resolvedNm vis errs
            vis := vis'
            errs := errs'
          let bErrs ← checkClaimBinders env c resolvedNm
          for be in bErrs do
            errs := errs.push be
          checked := checked + 1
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
