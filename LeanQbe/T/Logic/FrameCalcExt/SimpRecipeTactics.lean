/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Simp
public meta import Lean.Elab.Tactic.Location
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Tactic.Grind.Types
public meta import Lean.Meta.Tactic.Grind.Main

/-!
# Zero-Quotation Declarative Simp-Set & Tactic-Recipe Engine (`FrameCalcExt.SimpRecipeTactics`)

Internal `meta` implementation of FrameCalc V2.9's zero-quotation, zero-`LCNF`/`IR` proof
automation primitives:

1. **Declarative Simp / Leaf Sets (`fc_simp_set!` + `fsimp` / `fleaf`)**:
   Stores lightweight metadata (`Name`, direction/post/simproc/unfold flags, `Simp.Config` flags,
   optional `dsimp`/`unfold` lists) in a `SimpleScopedEnvExtension` (`fcSimpSetExt`), validates
   every listed identifier at command elaboration time, caches compiled `(SimpTheorems, Simprocs,
   dsimpPasses)` in an `IO.Ref` keyed by `(mainModule, resolvedItems, exprTypeHashes)`, and runs
   `Meta.simpGoal` / `Meta.dsimpGoal` + pure-`MetaM` leaf closers in both `by` and `sym =>` modes.
2. **Parameterized Tactic Recipes (`fc_recipe!` / `fc_grind_recipe!` + `frecipe`)**:
   Stores `(Name, params, body, isGrind, ns, openDecls)` in a `SimpleScopedEnvExtension`
   (`fcRecipeExt`), validates placeholders and parses the template body at definition time, and
   executes token-boundary-substituted scripts via `Parser.runParserCategory` + `stripInfo` in both
   `by` and `sym =>` modes without generating `Macro` functions or `LCNF`/`IR` AST-builder closures.

Imported via `public meta import` by `LeanQbe.T.Logic.FrameCalcExt.SimpRecipeSyntax` so compiled IR
stays out of `SimpRecipe.olean` and all domain proof files remain 100% `meta`-free.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public meta section

open Lean Elab Meta Tactic Command
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)

/-! ## 1. Data Model & Scoped Environment Extensions -/

inductive FcSimpItemKind where
  | thm (post : Bool) (inv : Bool)
  | simproc (post : Bool)
  | unfold
  deriving Inhabited, BEq, Hashable, Repr

structure FcSimpItem where
  declName : Name
  kind     : FcSimpItemKind
  deriving Inhabited, BEq, Hashable, Repr

structure FcSimpConfig where
  maxSteps        : Option Nat  := none
  decide          : Option Bool := none
  zeta            : Option Bool := none
  zetaDelta       : Option Bool := none
  failIfUnchanged : Option Bool := none
  beta            : Option Bool := none
  eta             : Option Bool := none
  iota            : Option Bool := none
  proj            : Option Bool := none
  singlePass      : Option Bool := none
  dsimpAll        : Option Bool := none
  deriving Inhabited, BEq, Hashable, Repr

def FcSimpConfig.merge (base over : FcSimpConfig) : FcSimpConfig := {
  maxSteps        := over.maxSteps <|> base.maxSteps
  decide          := over.decide <|> base.decide
  zeta            := over.zeta <|> base.zeta
  zetaDelta       := over.zetaDelta <|> base.zetaDelta
  failIfUnchanged := over.failIfUnchanged <|> base.failIfUnchanged
  beta            := over.beta <|> base.beta
  eta             := over.eta <|> base.eta
  iota            := over.iota <|> base.iota
  proj            := over.proj <|> base.proj
  singlePass      := over.singlePass <|> base.singlePass
  dsimpAll        := over.dsimpAll <|> base.dsimpAll
}

def FcSimpConfig.toLeanSimpConfig (cfg : FcSimpConfig)
    (defaultFailIfUnchanged : Bool := true) : Meta.Simp.Config :=
  let d : Meta.Simp.Config := {}
  { d with
    maxSteps        := cfg.maxSteps.getD d.maxSteps
    decide          := cfg.decide.getD d.decide
    zeta            := cfg.zeta.getD d.zeta
    zetaDelta       := cfg.zetaDelta.getD d.zetaDelta
    failIfUnchanged := cfg.failIfUnchanged.getD defaultFailIfUnchanged
    beta            := cfg.beta.getD d.beta
    eta             := cfg.eta.getD d.eta
    iota            := cfg.iota.getD d.iota
    proj            := cfg.proj.getD d.proj
    singlePass      := cfg.singlePass.getD d.singlePass }

structure FcSimpSet where
  name        : Name
  config      : FcSimpConfig := {}
  dsimpPasses : Array (Array Name) := #[]
  unfoldDecls : Array Name := #[]
  items       : Array FcSimpItem := #[]
  deriving Inhabited, BEq, Repr

structure FcSimpSetState where
  sets    : NameMap FcSimpSet := {}
  byShort : NameMap FcSimpSet := {}
  deriving Inhabited

def FcSimpSetState.add (s : FcSimpSetState) (e : FcSimpSet) : FcSimpSetState :=
  let short := Name.mkSimple e.name.getString!
  { sets := s.sets.insert e.name e, byShort := s.byShort.insert short e }

initialize fcSimpSetExt : SimpleScopedEnvExtension FcSimpSet FcSimpSetState ←
  registerSimpleScopedEnvExtension {
    initial  := {}
    addEntry := FcSimpSetState.add
  }

structure FcRecipe where
  name      : Name
  params    : Array String
  body      : String
  isGrind   : Bool := false
  ns        : Name := .anonymous
  openDecls : List OpenDecl := []
  deriving Inhabited

structure FcRecipeState where
  recipes : NameMap FcRecipe := {}
  byShort : NameMap FcRecipe := {}
  deriving Inhabited

def FcRecipeState.add (s : FcRecipeState) (e : FcRecipe) : FcRecipeState :=
  let short := Name.mkSimple e.name.getString!
  { recipes := s.recipes.insert e.name e, byShort := s.byShort.insert short e }

initialize fcRecipeExt : SimpleScopedEnvExtension FcRecipe FcRecipeState ←
  registerSimpleScopedEnvExtension {
    initial  := {}
    addEntry := FcRecipeState.add
  }

/-! ## 2. Namespace-Aware Lookup Helpers -/

private partial def resolveInNamespaceChain {α : Type}
    (map : NameMap α) (ns : Name) (id : Name) : Option α :=
  match map.find? (ns ++ id) with
  | some v => some v
  | none =>
    match ns with
    | .anonymous => none
    | _ => resolveInNamespaceChain map ns.getPrefix id

private def lookupScopedName? {α : Type} {m : Type → Type} [Monad m] [MonadResolveName m]
    (map : NameMap α) (byShort : NameMap α) (rawId : Name) : m (Option α) := do
  let id := rawId.eraseMacroScopes
  if let some v := map.find? id then
    return some v
  let ns ← getCurrNamespace
  if let some v := resolveInNamespaceChain map ns id then
    return some v
  for od in (← getOpenDecls) do
    match od with
    | .simple ons _ =>
      if let some v := map.find? (ons ++ id) then
        return some v
    | .explicit alias full =>
      if alias == id then
        if let some v := map.find? full then
          return some v
  return byShort.find? id

def findSimpSet? {m : Type → Type} [Monad m] [MonadEnv m] [MonadResolveName m]
    (id : Name) : m (Option FcSimpSet) := do
  let st := fcSimpSetExt.getState (← getEnv)
  lookupScopedName? st.sets st.byShort id

def findRecipe? {m : Type → Type} [Monad m] [MonadEnv m] [MonadResolveName m]
    (id : Name) : m (Option FcRecipe) := do
  let st := fcRecipeExt.getState (← getEnv)
  lookupScopedName? st.recipes st.byShort id

/-! ## 3. Shared `GrindTacticM` Bridge & `Syntax.stripInfo` -/

private partial def stripSyntaxInfo : Syntax → Syntax
  | .node _ k args => .node .none k (args.map stripSyntaxInfo)
  | .ident _ raw val pre => .ident .none raw val pre
  | .atom _ val => .atom .none val
  | .missing => .missing

private def runTacticInGrind (tac : TacticM Unit) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId tac
  let gs' ← gs.mapM fun m => do
    let d ← m.getDecl
    let extends_ := parent.foldl (fun ok x => ok && d.lctx.contains x.fvarId) true
    Elab.Tactic.Grind.liftGrindM do
      if extends_ && d.lctx.size == parent.size then
        pure { g with mvarId := m }
      else
        (← Meta.Grind.mkGoal m).internalizeAll
  Elab.Tactic.Grind.replaceMainGoal gs'

/-! ## 4. Option Parsing & `fc_simp_set!` Command Elaboration -/

structure ParsedFcOpts where
  config      : FcSimpConfig := {}
  dsimpPasses : Array (Array Syntax) := #[]
  unfoldIdents : Array Syntax := #[]
  guardPat?   : Option Term := none

private partial def extractAtomOrIdentText (stx : Syntax) : String :=
  match stx with
  | .atom _ s => s
  | .ident _ _ n _ => n.eraseMacroScopes.toString
  | .node _ _ args =>
    if args.size == 1 then extractAtomOrIdentText args[0]! else ""
  | .missing => ""

private def parseBoolAtom (stx : Syntax) : CoreM Bool := do
  match extractAtomOrIdentText stx with
  | "true" => return true
  | "false" => return false
  | s => throwErrorAt stx "expected `true` or `false`, got `{s}`"

private def parseFcOpts (optStxs : Array Syntax) (allowGuard : Bool) : CoreM ParsedFcOpts := do
  let mut cfg : FcSimpConfig := {}
  let mut dsimpPasses : Array (Array Syntax) := #[]
  let mut unfoldIdents : Array Syntax := #[]
  let mut guardPat? : Option Term := none
  for opt in optStxs do
    let key := opt[1].getAtomVal
    match key with
    | "maxSteps" =>
      let some n := opt[3].isNatLit? | throwErrorAt opt[3] "expected natural number for `maxSteps`"
      cfg := { cfg with maxSteps := some n }
    | "decide" => cfg := { cfg with decide := some (← parseBoolAtom opt[3]) }
    | "zeta" => cfg := { cfg with zeta := some (← parseBoolAtom opt[3]) }
    | "zetaDelta" => cfg := { cfg with zetaDelta := some (← parseBoolAtom opt[3]) }
    | "failIfUnchanged" => cfg := { cfg with failIfUnchanged := some (← parseBoolAtom opt[3]) }
    | "beta" => cfg := { cfg with beta := some (← parseBoolAtom opt[3]) }
    | "eta" => cfg := { cfg with eta := some (← parseBoolAtom opt[3]) }
    | "iota" => cfg := { cfg with iota := some (← parseBoolAtom opt[3]) }
    | "proj" => cfg := { cfg with proj := some (← parseBoolAtom opt[3]) }
    | "singlePass" => cfg := { cfg with singlePass := some (← parseBoolAtom opt[3]) }
    | "dsimpAll" => cfg := { cfg with dsimpAll := some (← parseBoolAtom opt[3]) }
    | "dsimp" =>
      let elems := opt[4].getSepArgs
      if !elems.isEmpty then
        dsimpPasses := dsimpPasses.push elems
    | "unfold" =>
      for id in opt[4].getSepArgs do
        unfoldIdents := unfoldIdents.push id
    | "guard" =>
      if !allowGuard then
        throwErrorAt opt
          "`(guard := ...)` is only supported on `fleaf`, not `fc_simp_set!` or `fsimp`"
      guardPat? := some ⟨opt[3]⟩
    | _ =>
      throwErrorAt opt "unknown FrameCalc simp-set option `{key}`"
  return { config := cfg, dsimpPasses, unfoldIdents, guardPat? }

private def resolveDeclNameWithInfo (id : Syntax) : MetaM Name := do
  realizeGlobalConstNoOverloadWithInfo id

private def elabFcSimpItem (itemStx : Syntax) : MetaM FcSimpItem := withRef itemStx do
  -- `syntax ("↓" <|> "↑")? (unicode("← ", "<- "))? ident : fcSimpItem`
  let post : Bool :=
    if itemStx[0].isNone then true
    else extractAtomOrIdentText itemStx[0] != "↓"
  let inv : Bool := !itemStx[1].isNone
  let idStx := itemStx[2]
  if let .ok declName ← observing (realizeGlobalConstNoOverloadWithInfo idStx) then
    if ← Simp.isSimproc declName then
      if inv then
        throwErrorAt itemStx[1] "Invalid `←` modifier: `{.ofConstName declName}` is a simproc"
      return { declName, kind := .simproc post }
    let info ← getConstVal declName
    if ← isProp info.type then
      return { declName, kind := .thm post inv }
    else
      if inv then
        throwErrorAt itemStx[1]
          "Invalid `←` modifier: `{.ofConstName declName}` is a definition to unfold"
      return { declName, kind := .unfold }
  else
    let rawName := idStx.getId.eraseMacroScopes
    if ← Simp.isBuiltinSimproc rawName then
      if inv then
        throwErrorAt itemStx[1] "Invalid `←` modifier: `{rawName}` is a builtin simproc"
      return { declName := rawName, kind := .simproc post }
    throwUnknownConstantAt idStx rawName

private def pushUnique {α : Type} [BEq α] (arr : Array α) (x : α) : Array α :=
  if arr.contains x then arr else arr.push x

public def elabFcSimpSetImpl (kind : AttributeKind) (idStx : Ident)
    (baseStxs : Array Ident) (optStxs : Array Syntax) (itemStxs : Array Syntax) :
    CommandElabM Unit := do
  let parsed ← liftCoreM (parseFcOpts optStxs (allowGuard := false))
  let mut cfg : FcSimpConfig := {}
  let mut dsimpPasses : Array (Array Name) := #[]
  let mut unfoldDecls : Array Name := #[]
  let mut items : Array FcSimpItem := #[]
  for baseId in baseStxs do
    let some baseSet ← findSimpSet? baseId.getId
      | throwErrorAt baseId "fc_simp_set!: unknown base simp set `{baseId.getId}`"
    cfg := cfg.merge baseSet.config
    for pass in baseSet.dsimpPasses do
      dsimpPasses := dsimpPasses.push pass
    for u in baseSet.unfoldDecls do
      unfoldDecls := pushUnique unfoldDecls u
    for it in baseSet.items do
      items := pushUnique items it
  cfg := cfg.merge parsed.config
  let (extraPasses, extraUnfolds, extraItems) ← liftTermElabM do
    let mut ps : Array (Array Name) := #[]
    for rawPass in parsed.dsimpPasses do
      let mut resolved : Array Name := #[]
      for id in rawPass do
        if let some refSet ← findSimpSet? id.getId then
          for p in refSet.dsimpPasses do
            for n in p do resolved := pushUnique resolved n
          for u in refSet.unfoldDecls do resolved := pushUnique resolved u
          for it in refSet.items do resolved := pushUnique resolved it.declName
        else
          resolved := pushUnique resolved (← resolveDeclNameWithInfo id)
      if !resolved.isEmpty then ps := ps.push resolved
    let mut us : Array Name := #[]
    for id in parsed.unfoldIdents do
      if let some refSet ← findSimpSet? id.getId then
        for u in refSet.unfoldDecls do us := pushUnique us u
        for it in refSet.items do us := pushUnique us it.declName
      else
        us := pushUnique us (← resolveDeclNameWithInfo id)
    let mut its : Array FcSimpItem := #[]
    for itStx in itemStxs do
      its := pushUnique its (← elabFcSimpItem itStx)
    return (ps, us, its)
  for p in extraPasses do dsimpPasses := dsimpPasses.push p
  for u in extraUnfolds do unfoldDecls := pushUnique unfoldDecls u
  for it in extraItems do items := pushUnique items it
  let fullName := (← getCurrNamespace) ++ idStx.getId
  let entry : FcSimpSet := {
    name := fullName, config := cfg, dsimpPasses, unfoldDecls, items
  }
  fcSimpSetExt.add entry kind

/-! ## 5. Cached `SimpTheorems` / `Simprocs` Builder & `fsimp` / `fleaf` -/

structure CachedSimpPack where
  thms        : SimpTheorems
  simprocs    : Simp.Simprocs
  dsimpPasses : Array SimpTheorems

structure SimpCacheKey where
  mainModule : Name
  setNames   : Array Name
  sigHash    : UInt64
  deriving BEq, Hashable

initialize simpPackCacheRef : IO.Ref (Std.HashMap SimpCacheKey CachedSimpPack) ← IO.mkRef {}

private def computeSetsSigHash (env : Environment) (sets : Array FcSimpSet) : UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for s in sets do
    h := mixHash h (hash s.name)
    h := mixHash h (hash s.items.size)
    for it in s.items do
      h := mixHash h (hash it)
      if let some ci := env.find? it.declName then
        h := mixHash h ci.type.hash
    for pass in s.dsimpPasses do
      h := mixHash h (hash pass.size)
      for n in pass do
        h := mixHash h (hash n)
        if let some ci := env.find? n then
          h := mixHash h ci.type.hash
  return h

private def buildDsimpTheorems (declNames : Array Name) : MetaM SimpTheorems := do
  let mut thms : SimpTheorems := {}
  for declName in declNames do
    let info ← getConstVal declName
    if ← isProp info.type then
      let entries ← mkSimpTheoremFromConst declName (post := true) (inv := false)
      for e in entries do
        thms := thms.addSimpEntry (.thm e)
    else
      thms := thms.addSimpEntry (.toUnfold declName)
  return thms

private def buildSimpPackUncached (sets : Array FcSimpSet) : MetaM CachedSimpPack := do
  let mut thms ← simpOnlyBuiltins.foldlM (·.addConst ·) ({} : SimpTheorems)
  let mut simprocs : Simp.Simprocs := {}
  let mut dsimpPasses : Array SimpTheorems := #[]
  for s in sets do
    for it in s.items do
      match it.kind with
      | .thm post inv =>
        let entries ← mkSimpTheoremFromConst it.declName (post := post) (inv := inv)
        for e in entries do
          thms := thms.addSimpEntry (.thm e)
      | .simproc post =>
        simprocs ← simprocs.add it.declName post
      | .unfold =>
        let entries ← mkSimpEntryOfDeclToUnfold it.declName
        for e in entries do
          thms := thms.addSimpEntry e
    for pass in s.dsimpPasses do
      if !pass.isEmpty then
        dsimpPasses := dsimpPasses.push (← buildDsimpTheorems pass)
  return { thms, simprocs, dsimpPasses }

private def getCachedSimpPack (sets : Array FcSimpSet) : MetaM CachedSimpPack := do
  let env ← getEnv
  let key : SimpCacheKey := {
    mainModule := env.header.mainModule
    setNames   := sets.map (·.name)
    sigHash    := computeSetsSigHash env sets
  }
  let cache ← simpPackCacheRef.get
  if let some pack := cache[key]? then
    return pack
  let pack ← buildSimpPackUncached sets
  simpPackCacheRef.modify fun m =>
    let m' := if m.size ≥ 64 then {} else m
    m'.insert key pack
  return pack

private def isPlainIdentSimpLemma? (argStx : Syntax) : Option Ident :=
  if argStx.getKind == ``Lean.Parser.Tactic.simpLemma &&
     argStx[0].isNone && argStx[1].isNone && argStx[2].isIdent then
    some ⟨argStx[2]⟩
  else
    none

private def mkSimpArgsNode (args : Array Syntax) : Syntax :=
  if args.isEmpty then mkNullNode
  else mkNullNode #[mkAtom "[", (mkAtom ",").mkSep args, mkAtom "]"]

private def runDsimpPass (thms : SimpTheorems) (fvarIds : Array FVarId) (simplifyTarget : Bool)
    (extraLetFVars : Array FVarId := #[]) : TacticM Unit := withMainContext do
  let mut thms' := thms
  for fv in extraLetFVars do
    thms' := thms'.addLetDeclToUnfold fv
  let cfg : Meta.Simp.Config := { failIfUnchanged := false }
  let ctx ← Simp.mkContext (config := cfg) (simpTheorems := #[thms'])
    (congrTheorems := ← getSimpCongrTheorems)
  let mvarId ← getMainGoal
  let (result?, _) ← dsimpGoal mvarId ctx #[] (simplifyTarget := simplifyTarget)
    (fvarIdsToSimp := fvarIds)
  match result? with
  | none => replaceMainGoal []
  | some mvarId' => replaceMainGoal [mvarId']

private def resolveLocationFVars (loc : Location) : TacticM (Array FVarId × Bool) :=
  withMainContext do
    match loc with
    | .targets hyps simplifyTarget =>
      let fvarIds ← getFVarIds hyps
      return (fvarIds, simplifyTarget)
    | .wildcard =>
      return (← (← getMainGoal).getNondepPropHyps, true)

private def evalUnfoldPass (unfoldDecls : Array Name) (unfoldIdents : Array Syntax)
    (declLoc : Location) (letLoc : Location) : TacticM Unit := withMainContext do
  if unfoldDecls.isEmpty && unfoldIdents.isEmpty then return
  let mut decls : Array Name := unfoldDecls
  let mut letFVars : Array FVarId := #[]
  let lctx ← getLCtx
  for idStx in unfoldIdents do
    let rawId := idStx.getId.eraseMacroScopes
    if let some refSet ← findSimpSet? rawId then
      for u in refSet.unfoldDecls do decls := pushUnique decls u
      for it in refSet.items do decls := pushUnique decls it.declName
    else if let some ld := lctx.findFromUserName? rawId then
      if ld.isLet then
        letFVars := letFVars.push ld.fvarId
      else
        throwErrorAt idStx "fleaf: local variable `{rawId}` is not a `let` declaration"
    else
      decls := pushUnique decls (← resolveDeclNameWithInfo idStx)
  if !decls.isEmpty then
    let thms ← buildDsimpTheorems decls
    let (fvarIds, simplifyTarget) ← resolveLocationFVars declLoc
    runDsimpPass thms fvarIds simplifyTarget
  if !letFVars.isEmpty && !(← getGoals).isEmpty then
    let (fvarIds, simplifyTarget) ← resolveLocationFVars letLoc
    runDsimpPass {} fvarIds simplifyTarget letFVars

private def prepareFsimpParts (optStxs : Array Syntax) (argsOpt : Syntax)
    (allowGuard : Bool) :
    TacticM (ParsedFcOpts × FcSimpConfig × Array FcSimpSet × Array Syntax ×
      CachedSimpPack × Array SimpTheorems) := withMainContext do
  let parsed ← parseFcOpts optStxs allowGuard
  let rawArgs : Array Syntax :=
    if argsOpt.isNone then #[] else argsOpt[1].getSepArgs
  let mut sets : Array FcSimpSet := #[]
  let mut inlineArgs : Array Syntax := #[]
  for argStx in rawArgs do
    match isPlainIdentSimpLemma? argStx with
    | some id =>
      -- Local hypotheses shadow simp-set names if identically named.
      if (← getLCtx).findFromUserName? id.getId.eraseMacroScopes |>.isSome then
        inlineArgs := inlineArgs.push argStx
      else if let some s ← findSimpSet? id.getId then
        sets := sets.push s
      else
        inlineArgs := inlineArgs.push argStx
    | none =>
      inlineArgs := inlineArgs.push argStx
  let mut mergedCfg : FcSimpConfig := {}
  for s in sets do
    mergedCfg := mergedCfg.merge s.config
  mergedCfg := mergedCfg.merge parsed.config
  let pack ← getCachedSimpPack sets
  let mut extraDsimpPasses := pack.dsimpPasses
  for rawPass in parsed.dsimpPasses do
    let mut decls : Array Name := #[]
    for id in rawPass do
      if let some refSet ← findSimpSet? id.getId then
        for p in refSet.dsimpPasses do
          for n in p do decls := pushUnique decls n
        for u in refSet.unfoldDecls do decls := pushUnique decls u
        for it in refSet.items do decls := pushUnique decls it.declName
      else
        decls := pushUnique decls (← resolveDeclNameWithInfo id)
    if !decls.isEmpty then
      extraDsimpPasses := extraDsimpPasses.push (← buildDsimpTheorems decls)
  return (parsed, mergedCfg, sets, inlineArgs, pack, extraDsimpPasses)

private def buildSimpCtxFromParts (mergedCfg : FcSimpConfig) (pack : CachedSimpPack)
    (inlineArgs : Array Syntax) (defaultFailIfUnchanged : Bool) :
    TacticM (Simp.Context × Simp.SimprocsArray) := withMainContext do
  let leanCfg := mergedCfg.toLeanSimpConfig (defaultFailIfUnchanged := defaultFailIfUnchanged)
  let ctx0 ← Simp.mkContext (config := leanCfg) (simpTheorems := #[pack.thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let res ← elabSimpArgs (mkSimpArgsNode inlineArgs) ctx0 #[pack.simprocs]
    (eraseLocal := false) (kind := .simp)
  return (res.ctx, res.simprocs)

public def evalFsimpCore (optStxs : Array Syntax) (argsOpt : Syntax) (locOpt : Syntax) :
    TacticM Unit := withMainContext do
  let (_, mergedCfg, _, inlineArgs, pack, _) ←
    prepareFsimpParts optStxs argsOpt (allowGuard := false)
  let (ctx, simprocs) ←
    buildSimpCtxFromParts mergedCfg pack inlineArgs (defaultFailIfUnchanged := true)
  let loc := expandOptLocation locOpt
  let _ ← simpLocation ctx simprocs none loc

private partial def closeLeafGoal (mvarId : MVarId) (fuel : Nat := 16) : MetaM Bool := do
  if ← mvarId.isAssigned then return true
  if ← withReducibleAndInstances mvarId.assumptionCore then return true
  try
    withReducibleAndInstances mvarId.refl
    return true
  catch _ => pure ()
  if fuel == 0 then return false
  let ty ← mvarId.withContext <| withReducible (whnf (← instantiateMVars (← mvarId.getType)))
  if ty.isConstOf ``True then
    mvarId.assign (mkConst ``True.intro)
    return true
  if ty.isAppOfArity ``And 2 then
    let p := ty.getArg! 0
    let q := ty.getArg! 1
    let saved ← saveState
    let m1 ← mvarId.withContext <| mkFreshExprSyntheticOpaqueMVar p
    let m2 ← mvarId.withContext <| mkFreshExprSyntheticOpaqueMVar q
    if (← closeLeafGoal m1.mvarId! (fuel - 1)) &&
       (← closeLeafGoal m2.mvarId! (fuel - 1)) then
      mvarId.assign (mkApp4 (mkConst ``And.intro) p q m1 m2)
      return true
    restoreState saved
  return false

private def checkGuardTarget (patStx : Term) : TacticM Unit := withMainContext do
  let ok ← withoutModifyingState do
    let tgt ← instantiateMVars (← getMainTarget)
    let pat ← Term.withoutErrToSorry <| Term.elabTerm patStx (← inferType tgt)
    withTransparency .reducible (isDefEq tgt pat)
  unless ok do
    throwError "fleaf: main target does not match `(guard := {patStx})`"

public def evalFleafCore (optStxs : Array Syntax) (argsOpt : Syntax) (locOpt : Syntax) :
    TacticM Unit := withMainContext do
  let (parsed, mergedCfg, sets, inlineArgs, pack, dsimpPasses) ←
    prepareFsimpParts optStxs argsOpt (allowGuard := true)
  let loc := expandOptLocation locOpt
  if let some patStx := parsed.guardPat? then
    checkGuardTarget patStx
  -- Optional unfold pass: when `(guard := ...)` is paired with explicit hyp target(s)
  -- `at h ... ⊢`, unfold only at those hypotheses (never bloating the guarded target `⊢`).
  let mut setUnfolds : Array Name := #[]
  if parsed.guardPat?.isSome || !parsed.unfoldIdents.isEmpty then
    for s in sets do
      for u in s.unfoldDecls do setUnfolds := pushUnique setUnfolds u
  let unfoldLoc := match parsed.guardPat?, loc with
    | some _, .targets hyps _ => if hyps.isEmpty then loc else .targets hyps false
    | _, _ => loc
  evalUnfoldPass setUnfolds parsed.unfoldIdents unfoldLoc loc
  if (← getGoals).isEmpty then return
  -- Sequential `dsimp` pre-passes
  let dsimpLoc := if mergedCfg.dsimpAll.getD false then Location.wildcard else loc
  for passThms in dsimpPasses do
    if (← getGoals).isEmpty then return
    let (fvs, simpTgt) ← resolveLocationFVars dsimpLoc
    runDsimpPass passThms fvs simpTgt
  if (← getGoals).isEmpty then return
  -- Elaborate inline simp args (`*`, local hyps, etc.) AFTER unfold/dsimp updated the `lctx`!
  let (ctx, simprocs) ←
    buildSimpCtxFromParts mergedCfg pack inlineArgs (defaultFailIfUnchanged := false)
  let _ ← simpLocation ctx simprocs none loc
  if (← getGoals).isEmpty then return
  let mvarId ← getMainGoal
  if ← closeLeafGoal mvarId then
    replaceMainGoal []
  else
    let goalFmt ← mvarId.withContext (ppGoal mvarId)
    throwError "fleaf: failed to close simplified goal{indentD goalFmt}"

public def evalTacFsimpImpl (optStxs : Array Syntax) (argsOpt : Syntax) (locOpt : Syntax) :
    TacticM Unit :=
  evalFsimpCore optStxs argsOpt locOpt

public def evalGrindFsimpImpl (optStxs : Array Syntax) (argsOpt : Syntax) (locOpt : Syntax) :
    GrindTacticM Unit :=
  runTacticInGrind (evalFsimpCore optStxs argsOpt locOpt)

public def evalTacFleafImpl (optStxs : Array Syntax) (argsOpt : Syntax) (locOpt : Syntax) :
    TacticM Unit :=
  evalFleafCore optStxs argsOpt locOpt

public def evalGrindFleafImpl (optStxs : Array Syntax) (argsOpt : Syntax) (locOpt : Syntax) :
    GrindTacticM Unit :=
  runTacticInGrind (evalFleafCore optStxs argsOpt locOpt)

/-! ## 6. Zero-Quotation Parameterized Tactic Recipes (`fc_recipe!` & `frecipe`) -/

private def isRecipeIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isRecipeIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Token-boundary-aware `$param` and `${param}` substitution.
    `$$` escapes a literal `$`; `$ ` (space, e.g. Lean `$` application operator) is preserved.
    Returns `.error unknownParam` if an unbound `$ident` or `${ident}` placeholder is found. -/
def substRecipeBody (body : String) (paramMap : Std.HashMap String String) :
    Except String String := Id.run do
  let chars := body.toList.toArray
  let n := chars.size
  let mut out := ""
  let mut i := 0
  while i < n do
    let c := chars[i]!
    if c == '$' && i + 1 < n then
      let nxt := chars[i + 1]!
      if nxt == '$' then
        out := out.push '$'
        i := i + 2
      else if nxt == '{' then
        let mut j := i + 2
        let mut key := ""
        while j < n && chars[j]! != '}' do
          key := key.push chars[j]!
          j := j + 1
        if j < n && chars[j]! == '}' then
          match paramMap[key]? with
          | some val =>
            out := out ++ val
            i := j + 1
          | none => return .error ("${" ++ key ++ "}")
        else
          return .error ("unterminated `${" ++ key ++ "`")
      else if isRecipeIdentStart nxt then
        let mut j := i + 1
        let mut key := ""
        while j < n && isRecipeIdentChar chars[j]! do
          key := key.push chars[j]!
          j := j + 1
        match paramMap[key]? with
        | some val =>
          out := out ++ val
          i := j
        | none => return .error ("$" ++ key)
      else
        out := out.push '$'
        i := i + 1
    else
      out := out.push c
      i := i + 1
  return .ok out

private def wrapRecipeSource (src : String) : String :=
  "(\n" ++ src ++ "\n)"

private def parseErrPosKey (err : String) : Nat × Nat := Id.run do
  -- Extract `(line, col)` from Lean parser errors like `<fc_recipe!>:2:14: expected ...`
  let parts := err.splitOn ":"
  if parts.length ≥ 3 then
    let ln := (parts[1]!).trimAscii.toString.toNat?.getD 0
    let col := (parts[2]!).trimAscii.toString.toNat?.getD 0
    return (ln, col)
  return (0, 0)

private def posKeyGt (a b : Nat × Nat) : Bool :=
  a.1 > b.1 || (a.1 == b.1 && a.2 > b.2)

private def validateRecipeBodySyntax (env : Environment) (cat : Name)
    (body : String) (params : Array String) : Except String Unit := Id.run do
  let mut dummyVals : Array String := Array.ofFn (n := params.size) fun i => s!"_fc_p_{i.val}"
  let buildMap (vals : Array String) : Std.HashMap String String := Id.run do
    let mut m : Std.HashMap String String := {}
    for i in [:params.size] do
      m := m.insert params[i]! vals[i]!
    return m
  let tryParse (vals : Array String) : Except String Unit :=
    match substRecipeBody body (buildMap vals) with
    | .error e => .error s!"unbound placeholder `{e}`"
    | .ok src =>
      match Parser.runParserCategory env cat (wrapRecipeSource src) "<fc_recipe!>" with
      | .ok _ => .ok ()
      | .error err => .error err
  match tryParse dummyVals with
  | .ok () => return .ok ()
  | .error firstErr =>
    if params.isEmpty then return .error firstErr
    let mut bestErr := firstErr
    let mut bestPos := parseErrPosKey firstErr
    -- Greedily promote placeholders that sit in `[...]`, `at ...`, or `⟨...⟩` positions.
    for _ in [:params.size] do
      let mut improved := false
      for i in [:params.size] do
        let cands := #[s!"[_fc_p_{i}]", s!"at _fc_p_{i}", s!"⟨_fc_p_{i}⟩"]
        for cand in cands do
          if dummyVals[i]! == cand then continue
          let trial := dummyVals.set! i cand
          match tryParse trial with
          | .ok () => return .ok ()
          | .error err =>
            let p := parseErrPosKey err
            if posKeyGt p bestPos then
              dummyVals := trial
              bestPos := p
              bestErr := err
              improved := true
      if !improved then break
    return .error firstErr

public def elabFcRecipeImpl (kind : AttributeKind) (isGrind : Bool) (idStx : Ident)
    (paramIdents : Array Ident) (bodyStx : TSyntax `str) : CommandElabM Unit := do
  let body := bodyStx.getString
  let mut params : Array String := #[]
  let mut dummyMap : Std.HashMap String String := {}
  for i in [:paramIdents.size] do
    let p := paramIdents[i]!.getId.eraseMacroScopes.toString
    if dummyMap.contains p then
      throwErrorAt paramIdents[i]! "fc_recipe!: duplicate parameter name `{p}`"
    params := params.push p
    dummyMap := dummyMap.insert p s!"_fc_p_{i}"
  match substRecipeBody body dummyMap with
  | .ok _ => pure ()
  | .error bad =>
    throwErrorAt bodyStx
      "fc_recipe!: unknown parameter placeholder `{bad}` (declared params: {params.toList})"
  let cat := if isGrind then `grind else `tactic
  let env ← getEnv
  match validateRecipeBodySyntax env cat body params with
  | .ok () => pure ()
  | .error err =>
    throwErrorAt bodyStx "fc_recipe!: syntax error in recipe body:\n{err}"
  let ns ← getCurrNamespace
  let openDecls ← getOpenDecls
  let fullName := ns ++ idStx.getId
  let entry : FcRecipe := { name := fullName, params, body, isGrind, ns, openDecls }
  fcRecipeExt.add entry kind

private partial def renderRecipeSyntaxPlain (stx : Syntax) : String :=
  match stx with
  | .missing => ""
  | .atom _ val => val
  | .ident _ raw val _ =>
    let s := raw.toString
    if s.isEmpty then val.eraseMacroScopes.toString else s
  | .node _ _ args =>
    let pieces := args.toList.filterMap fun a =>
      let s := (renderRecipeSyntaxPlain a).trimAscii.toString
      if s.isEmpty then none else some s
    let rec joinTokens : List String → String
      | [] => ""
      | [x] => x
      | x :: y :: rest =>
        let noSpaceAfter := x == "(" || x == "[" || x == "⟨"
        let noSpaceBefore := y == ")" || y == "]" || y == "⟩" || y == "," || y == ";"
        let sep := if noSpaceAfter || noSpaceBefore then "" else " "
        x ++ sep ++ joinTokens (y :: rest)
    joinTokens pieces

private def formatRecipeArg (argStx : Syntax) : TermElabM String := do
  let inner := if argStx.getNumArgs == 1 then argStx[0] else argStx
  if inner.isIdent then
    return inner.getId.eraseMacroScopes.toString
  if let some n := inner.isNatLit? then
    return toString n
  if let some s := inner.isStrLit? then
    return reprStr s
  if inner.isAtom then
    return inner.getAtomVal
  -- Parenthesized term `(t)`, `rcasesPat` `⟨...⟩`, `at ident`, or bracketed list `[...]`
  if let some raw := argStx.reprint then
    let trimmed := raw.trimAscii.toString
    if !trimmed.isEmpty then
      return trimmed
  let rendered := (renderRecipeSyntaxPlain argStx).trimAscii.toString
  if !rendered.isEmpty then
    return rendered
  let termStx : Term := if argStx.getNumArgs ≥ 2 then ⟨argStx[1]⟩ else ⟨argStx⟩
  let fmt ← PrettyPrinter.ppTerm termStx
  return "(" ++ fmt.pretty ++ ")"

private def mergeRecipeOpenDecls (cur : List OpenDecl) (r : FcRecipe) : List OpenDecl := Id.run do
  let mut acc := cur
  if r.ns != .anonymous then
    let nsDecl := OpenDecl.simple r.ns []
    if !(acc.any fun d => match d with | .simple n [] => n == r.ns | _ => false) then
      acc := acc ++ [nsDecl]
  for od in r.openDecls do
    let exists_ := acc.any fun d => match d, od with
      | .simple n1 e1, .simple n2 e2 => n1 == n2 && e1 == e2
      | .explicit a1 f1, .explicit a2 f2 => a1 == a2 && f1 == f2
      | _, _ => false
    if !exists_ then
      acc := acc ++ [od]
  return acc

private def instantiateRecipeSyntax (recipe : FcRecipe) (argStxs : Array Syntax)
    (cat : Name) : TermElabM Syntax := do
  if argStxs.size != recipe.params.size then
    throwError "frecipe `{recipe.name}` expects {recipe.params.size} argument(s) \
      ({recipe.params.toList}), got {argStxs.size}"
  let mut pmap : Std.HashMap String String := {}
  for i in [:recipe.params.size] do
    let v ← formatRecipeArg argStxs[i]!
    pmap := pmap.insert recipe.params[i]! v
  let src ← match substRecipeBody recipe.body pmap with
    | .ok s => pure s
    | .error bad => throwError "frecipe `{recipe.name}`: unbound placeholder `{bad}`"
  match Parser.runParserCategory (← getEnv) cat (wrapRecipeSource src) "<frecipe>" with
  | .ok stx => return stripSyntaxInfo stx
  | .error err => throwError "frecipe `{recipe.name}`: parse error after substitution:\n{err}"

public def evalTacFrecipeImpl (nameStx : Ident) (argStxs : Array Syntax) : TacticM Unit := do
  let some recipe ← findRecipe? nameStx.getId
    | throwErrorAt nameStx "frecipe: unknown recipe `{nameStx.getId}`"
  if recipe.isGrind then
    throwErrorAt nameStx
      "frecipe: `{nameStx.getId}` is a `fc_grind_recipe!`; invoke it inside `sym =>`"
  let stx ← instantiateRecipeSyntax recipe argStxs `tactic
  let mergedOpens := mergeRecipeOpenDecls (← getOpenDecls) recipe
  withTheReader Core.Context (fun c => { c with openDecls := mergedOpens }) do
    evalTactic stx

public def evalGrindFrecipeImpl (nameStx : Ident) (argStxs : Array Syntax) :
    GrindTacticM Unit := do
  let some recipe ← findRecipe? nameStx.getId
    | throwErrorAt nameStx "frecipe: unknown recipe `{nameStx.getId}`"
  if recipe.isGrind then
    let stx ← instantiateRecipeSyntax recipe argStxs `grind
    let mergedOpens := mergeRecipeOpenDecls (← getOpenDecls) recipe
    withTheReader Core.Context (fun c => { c with openDecls := mergedOpens }) do
      Elab.Tactic.Grind.evalGrindTactic stx
  else
    runTacticInGrind (evalTacFrecipeImpl nameStx argStxs)

end

end LeanQbe.T.FC.Ext
