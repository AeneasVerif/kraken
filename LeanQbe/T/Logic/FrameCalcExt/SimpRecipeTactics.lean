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
public import LeanQbe.T.Logic.FrameCalc.MetaUtil

/-!
# Zero-Quotation Declarative Simp-Set & Tactic-Recipe Engine (`FrameCalcExt.SimpRecipeTactics`)

Internal `meta` implementation of FrameCalc V2.9's zero-quotation, zero-`LCNF`/`IR` proof
automation primitives:

1. **Declarative Simp / Leaf Sets (`fc_simp_set!` + `fsimp` / `fleaf`)**:
   Stores lightweight metadata (`Name`, direction/post/simproc/unfold flags, `Simp.Config` flags,
   optional `dsimp`/`unfold` lists) in a `SimpleScopedEnvExtension` (`fcSimpSetExt`), validates
   every listed identifier at command elaboration time, caches aux-decl-free compiled
   `(SimpTheorems, Simprocs, dsimpPasses, eqnParents)` in an `IO.Ref` keyed by
   `(mainModule, setNames, sigHash)` (safe under concurrent `Elab.async` branches and `try`
   rollbacks), and runs `Meta.simpGoal` / `Meta.dsimpGoal` + pure-`MetaM` leaf closers in both
   `by` and `sym =>` modes.
2. **Parameterized Tactic Recipes (`fc_recipe!` / `fc_grind_recipe!` + `frecipe`)**:
   Stores `(Name, params, body, isGrind, ns, openDecls)` in a `SimpleScopedEnvExtension`
   (`fcRecipeExt`), validates placeholders and parses the template body at definition time, and
   executes token-boundary-substituted scripts via `Parser.runParserCategory` + `stripInfo` in both
   `by` and `sym =>` modes without generating `Macro` functions or `LCNF`/`IR` AST-builder closures.

Imported via `public meta import` by `LeanQbe.T.Logic.FrameCalcExt.SimpRecipeSyntax` so compiled IR
stays out of `SimpRecipe.olean` and all domain proof files remain 100% `meta`-free.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.FC.Ext

meta section

open Lean Elab Meta Tactic Command
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)
open FC.MetaUtil (errCore errMeta instExpr withMVarCtx assignMVar isAssignedMVar arrFold
  arrFoldCore arrFoldMeta arrAny pushUniqueName stripSyntaxInfo)

/-! ## 0. Compact Monomorphic Error, Option & Array Helpers -/

private abbrev assignMV := @assignMVar
private abbrev isAssignedMV := @isAssignedMVar

@[noinline] private def errCoreAt {α : Type} (ref : Syntax) (msg : MessageData) : CoreM α :=
  throw (.error ref msg)

@[noinline] private def errMetaAt {α : Type} (ref : Syntax) (msg : MessageData) : MetaM α := do
  throw (.error ref (← addMessageContext msg))

@[noinline] private def getConstTypeOrErr (declName : Name) : MetaM Expr := do
  match (← getEnv).find? declName with
  | some ci => return ci.type
  | none => errMeta m!"unknown constant `{declName}`"

@[noinline] private def optOr {α : Type} (a b : Option α) : Option α :=
  match a with | some _ => a | none => b

@[noinline] private def optBoolBeq (a b : Option Bool) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

@[noinline] private def optNatBeq (a b : Option Nat) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

@[noinline] private def mixOptBool (h : UInt64) (o : Option Bool) : UInt64 :=
  mixHash h (match o with | none => 0 | some false => 1 | some true => 2)

@[noinline] private def mixOptNat (h : UInt64) (o : Option Nat) : UInt64 :=
  mixHash h (match o with | none => 0 | some n => mixHash 1 (hash n))

private def arrFoldTacGo {α β : Type} (xs : Array α) (f : β → α → TacticM β) (i : Nat) (acc : β) :
    Nat → TacticM β
  | 0 => return acc
  | rem + 1 =>
    if h : i < xs.size then do
      arrFoldTacGo xs f (i + 1) (← f acc xs[i]) rem
    else return acc

@[noinline, nospecialize] private def arrFoldTac {α β : Type} (xs : Array α) (init : β)
    (f : β → α → TacticM β) : TacticM β :=
  arrFoldTacGo xs f 0 init xs.size

private def arrEqGo {α : Type} (eq : α → α → Bool) (a b : Array α) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h1 : i < a.size then
      if h2 : i < b.size then
        if eq a[i] b[i] then arrEqGo eq a b (i + 1) rem else false
      else false
    else true

@[noinline, nospecialize] private def arrEqBy {α : Type} (eq : α → α → Bool)
    (a b : Array α) : Bool :=
  a.size == b.size && arrEqGo eq a b 0 a.size

/-! ## 1. Data Model & Scoped Environment Extensions -/

public inductive FcSimpItemKind where
  | thm (post : Bool) (inv : Bool)
  | simproc (post : Bool)
  | unfold

public instance instInhabitedFcSimpItemKind : Inhabited FcSimpItemKind := ⟨.unfold⟩

public instance instBEqFcSimpItemKind : BEq FcSimpItemKind := ⟨fun a b =>
  match a, b with
  | .thm p1 i1, .thm p2 i2 => p1 == p2 && i1 == i2
  | .simproc p1, .simproc p2 => p1 == p2
  | .unfold, .unfold => true
  | _, _ => false⟩

public instance instHashableFcSimpItemKind : Hashable FcSimpItemKind := ⟨fun
  | .thm p i => mixHash 1 (mixHash (if p then 1 else 0) (if i then 2 else 0))
  | .simproc p => mixHash 2 (if p then 1 else 0)
  | .unfold => 3⟩

public instance instReprFcSimpItemKind : Repr FcSimpItemKind := ⟨fun k _ =>
  match k with
  | .thm p i => .text s!"FcSimpItemKind.thm {p} {i}"
  | .simproc p => .text s!"FcSimpItemKind.simproc {p}"
  | .unfold => .text "FcSimpItemKind.unfold"⟩

public structure FcSimpItem where
  declName : Name
  kind     : FcSimpItemKind

public instance instInhabitedFcSimpItem : Inhabited FcSimpItem :=
  ⟨{ declName := .anonymous, kind := .unfold }⟩

public instance instBEqFcSimpItem : BEq FcSimpItem :=
  ⟨fun a b => a.declName == b.declName && a.kind == b.kind⟩

public instance instHashableFcSimpItem : Hashable FcSimpItem :=
  ⟨fun a => mixHash (hash a.declName) (hash a.kind)⟩

public instance instReprFcSimpItem : Repr FcSimpItem :=
  ⟨fun a _ => .text s!"FcSimpItem({a.declName})"⟩

@[noinline] private def pushUniqueItem (arr : Array FcSimpItem) (x : FcSimpItem) :
    Array FcSimpItem :=
  if arrAny arr (· == x) then arr else arr.push x

public structure FcSimpConfig where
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

public instance instInhabitedFcSimpConfig : Inhabited FcSimpConfig := ⟨{}⟩

public def FcSimpConfig.beq (a b : FcSimpConfig) : Bool :=
  optNatBeq a.maxSteps b.maxSteps &&
  optBoolBeq a.decide b.decide &&
  optBoolBeq a.zeta b.zeta &&
  optBoolBeq a.zetaDelta b.zetaDelta &&
  optBoolBeq a.failIfUnchanged b.failIfUnchanged &&
  optBoolBeq a.beta b.beta &&
  optBoolBeq a.eta b.eta &&
  optBoolBeq a.iota b.iota &&
  optBoolBeq a.proj b.proj &&
  optBoolBeq a.singlePass b.singlePass &&
  optBoolBeq a.dsimpAll b.dsimpAll

public instance instBEqFcSimpConfig : BEq FcSimpConfig := ⟨FcSimpConfig.beq⟩

public def FcSimpConfig.hashVal (c : FcSimpConfig) : UInt64 :=
  let h := mixOptNat 17 c.maxSteps
  let h := mixOptBool h c.decide
  let h := mixOptBool h c.zeta
  let h := mixOptBool h c.zetaDelta
  let h := mixOptBool h c.failIfUnchanged
  let h := mixOptBool h c.beta
  let h := mixOptBool h c.eta
  let h := mixOptBool h c.iota
  let h := mixOptBool h c.proj
  let h := mixOptBool h c.singlePass
  mixOptBool h c.dsimpAll

public instance instHashableFcSimpConfig : Hashable FcSimpConfig := ⟨FcSimpConfig.hashVal⟩

public instance instReprFcSimpConfig : Repr FcSimpConfig :=
  ⟨fun _ _ => .text "FcSimpConfig{...}"⟩

public def FcSimpConfig.merge (base over : FcSimpConfig) : FcSimpConfig := {
  maxSteps        := optOr over.maxSteps base.maxSteps
  decide          := optOr over.decide base.decide
  zeta            := optOr over.zeta base.zeta
  zetaDelta       := optOr over.zetaDelta base.zetaDelta
  failIfUnchanged := optOr over.failIfUnchanged base.failIfUnchanged
  beta            := optOr over.beta base.beta
  eta             := optOr over.eta base.eta
  iota            := optOr over.iota base.iota
  proj            := optOr over.proj base.proj
  singlePass      := optOr over.singlePass base.singlePass
  dsimpAll        := optOr over.dsimpAll base.dsimpAll
}

public def FcSimpConfig.toLeanSimpConfig (cfg : FcSimpConfig)
    (defaultFailIfUnchanged : Bool := true) : Meta.Simp.Config :=
  { maxSteps        := cfg.maxSteps.getD Meta.Simp.defaultMaxSteps
    decide          := cfg.decide.getD false
    zeta            := cfg.zeta.getD true
    zetaDelta       := cfg.zetaDelta.getD false
    failIfUnchanged := cfg.failIfUnchanged.getD defaultFailIfUnchanged
    beta            := cfg.beta.getD true
    eta             := cfg.eta.getD true
    iota            := cfg.iota.getD true
    proj            := cfg.proj.getD true
    singlePass      := cfg.singlePass.getD false }

public structure FcSimpSet where
  name        : Name
  config      : FcSimpConfig := {}
  dsimpPasses : Array (Array Name) := #[]
  unfoldDecls : Array Name := #[]
  items       : Array FcSimpItem := #[]

public instance instInhabitedFcSimpSet : Inhabited FcSimpSet := ⟨{ name := .anonymous }⟩

public def FcSimpSet.beq (a b : FcSimpSet) : Bool :=
  a.name == b.name && a.config == b.config &&
  a.dsimpPasses.size == b.dsimpPasses.size &&
  arrEqBy (· == ·) a.unfoldDecls b.unfoldDecls && arrEqBy (· == ·) a.items b.items

public instance instBEqFcSimpSet : BEq FcSimpSet := ⟨FcSimpSet.beq⟩

public instance instReprFcSimpSet : Repr FcSimpSet :=
  ⟨fun s _ => .text s!"FcSimpSet({s.name})"⟩

public structure FcSimpSetState where
  sets    : NameMap FcSimpSet := {}
  byShort : NameMap FcSimpSet := {}

public instance instInhabitedFcSimpSetState : Inhabited FcSimpSetState := ⟨{}⟩

public def FcSimpSetState.add (s : FcSimpSetState) (e : FcSimpSet) : FcSimpSetState :=
  let short := Name.mkSimple e.name.getString!
  { sets := s.sets.insert e.name e, byShort := s.byShort.insert short e }

public initialize fcSimpSetExt : SimpleScopedEnvExtension FcSimpSet FcSimpSetState ←
  registerSimpleScopedEnvExtension {
    initial  := {}
    addEntry := FcSimpSetState.add
  }

public structure FcRecipe where
  name      : Name
  params    : Array String
  body      : String
  isGrind   : Bool := false
  ns        : Name := .anonymous
  openDecls : List OpenDecl := []

public instance instInhabitedFcRecipe : Inhabited FcRecipe :=
  ⟨{ name := .anonymous, params := #[], body := "" }⟩

public structure FcRecipeState where
  recipes : NameMap FcRecipe := {}
  byShort : NameMap FcRecipe := {}

public instance instInhabitedFcRecipeState : Inhabited FcRecipeState := ⟨{}⟩

public def FcRecipeState.add (s : FcRecipeState) (e : FcRecipe) : FcRecipeState :=
  let short := Name.mkSimple e.name.getString!
  { recipes := s.recipes.insert e.name e, byShort := s.byShort.insert short e }

public initialize fcRecipeExt : SimpleScopedEnvExtension FcRecipe FcRecipeState ←
  registerSimpleScopedEnvExtension {
    initial  := {}
    addEntry := FcRecipeState.add
  }

/-! ## 2. Namespace-Aware Lookup Helpers -/

private def resolveInNamespaceChain {α : Type}
    (map : NameMap α) : Name → Name → Option α
  | .anonymous, _ => none
  | ns@(.str p _), id =>
    match map.find? (ns ++ id) with
    | some v => some v
    | none => resolveInNamespaceChain map p id
  | ns@(.num p _), id =>
    match map.find? (ns ++ id) with
    | some v => some v
    | none => resolveInNamespaceChain map p id

private def lookupInOpenDecls {α : Type} (map : NameMap α) (id : Name) :
    List OpenDecl → Option α
  | [] => none
  | .simple ons _ :: rest =>
    match map.find? (ons ++ id) with
    | some v => some v
    | none => lookupInOpenDecls map id rest
  | .explicit alias full :: rest =>
    if alias == id then
      match map.find? full with
      | some v => some v
      | none => lookupInOpenDecls map id rest
    else lookupInOpenDecls map id rest

@[noinline] private def lookupScopedPure {α : Type}
    (map byShort : NameMap α) (ns : Name) (openDecls : List OpenDecl)
    (rawId : Name) : Option α :=
  let id := rawId.eraseMacroScopes
  match map.find? id with
  | some v => some v
  | none =>
    match resolveInNamespaceChain map ns id with
    | some v => some v
    | none =>
      match lookupInOpenDecls map id openDecls with
      | some v => some v
      | none => byShort.find? id

@[noinline, nospecialize] public def findSimpSet? {m : Type → Type}
    [Monad m] [MonadEnv m] [MonadResolveName m] (id : Name) : m (Option FcSimpSet) := do
  let st := fcSimpSetExt.getState (← getEnv)
  return lookupScopedPure st.sets st.byShort (← getCurrNamespace) (← getOpenDecls) id

@[noinline, nospecialize] public def findRecipe? {m : Type → Type}
    [Monad m] [MonadEnv m] [MonadResolveName m] (id : Name) : m (Option FcRecipe) := do
  let st := fcRecipeExt.getState (← getEnv)
  return lookupScopedPure st.recipes st.byShort (← getCurrNamespace) (← getOpenDecls) id

/-! ## 3. Shared `GrindTacticM` Bridge & `Syntax.stripInfo` -/

@[noinline] private def lctxExtendsSameSize (parent child : LocalContext) : Bool :=
  child.size == parent.size &&
    !arrAny parent.getFVarIds (fun fid => (child.find? fid).isNone)

@[noinline] private def liftGoalToGrind (g : Meta.Grind.Goal) (parent : LocalContext)
    (m : MVarId) : GrindTacticM Meta.Grind.Goal := do
  let d ← m.getDecl
  Elab.Tactic.Grind.liftGrindM do
    if lctxExtendsSameSize parent d.lctx then
      pure { g with mvarId := m }
    else
      (← Meta.Grind.mkGoal m).internalizeAll

private def liftGoalsToGrindGo (g : Meta.Grind.Goal) (parent : LocalContext)
    (acc : List Meta.Grind.Goal) : List MVarId → GrindTacticM (List Meta.Grind.Goal)
  | [] => return acc.reverse
  | m :: ms => do
    let g' ← liftGoalToGrind g parent m
    liftGoalsToGrindGo g parent (g' :: acc) ms

@[noinline] private def runTacticInGrind (tac : TacticM Unit) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId tac
  let gs' ← liftGoalsToGrindGo g parent [] gs
  Elab.Tactic.Grind.replaceMainGoal gs'

/-! ## 4. Option Parsing & `fc_simp_set!` Command Elaboration -/

private structure ParsedFcOpts where
  config       : FcSimpConfig := {}
  dsimpPasses  : Array (Array Syntax) := #[]
  unfoldIdents : Array Syntax := #[]
  guardPat?    : Option Term := none

@[noinline] private def findSimpSetCore? (id : Name) : CoreM (Option FcSimpSet) := do
  let st := fcSimpSetExt.getState (← getEnv)
  return lookupScopedPure st.sets st.byShort (← getCurrNamespace) (← getOpenDecls) id

@[noinline] private def findRecipeCore? (id : Name) : CoreM (Option FcRecipe) := do
  let st := fcRecipeExt.getState (← getEnv)
  return lookupScopedPure st.recipes st.byShort (← getCurrNamespace) (← getOpenDecls) id

private def extractAtomOrIdentTextGo : Nat → Syntax → String
  | 0, _ => ""
  | fuel + 1, stx =>
    match stx with
    | .atom _ s => s
    | .ident _ _ n _ => n.eraseMacroScopes.toString
    | .node _ _ args =>
      if h : args.size == 1 then
        if h0 : 0 < args.size then extractAtomOrIdentTextGo fuel args[0] else ""
      else ""
    | .missing => ""

@[noinline] private def extractAtomOrIdentText (stx : Syntax) : String :=
  extractAtomOrIdentTextGo 32 stx

@[noinline] private def parseBoolAtom (stx : Syntax) : CoreM Bool := do
  match extractAtomOrIdentText stx with
  | "true" => return true
  | "false" => return false
  | s => errCoreAt stx m!"expected `true` or `false`, got `{s}`"

@[noinline] private def boolOptIdx? (key : String) : Option Nat :=
  match key with
  | "decide" => some 0
  | "zeta" => some 1
  | "zetaDelta" => some 2
  | "failIfUnchanged" => some 3
  | "beta" => some 4
  | "eta" => some 5
  | "iota" => some 6
  | "proj" => some 7
  | "singlePass" => some 8
  | "dsimpAll" => some 9
  | _ => none

@[noinline] private def setBoolOptIdx (cfg : FcSimpConfig) (idx : Nat) (b : Bool) :
    FcSimpConfig :=
  let v := some b
  { maxSteps        := cfg.maxSteps
    decide          := if idx == 0 then v else cfg.decide
    zeta            := if idx == 1 then v else cfg.zeta
    zetaDelta       := if idx == 2 then v else cfg.zetaDelta
    failIfUnchanged := if idx == 3 then v else cfg.failIfUnchanged
    beta            := if idx == 4 then v else cfg.beta
    eta             := if idx == 5 then v else cfg.eta
    iota            := if idx == 6 then v else cfg.iota
    proj            := if idx == 7 then v else cfg.proj
    singlePass      := if idx == 8 then v else cfg.singlePass
    dsimpAll        := if idx == 9 then v else cfg.dsimpAll }

@[noinline] private def parseOneFcOpt (allowGuard : Bool) (acc : ParsedFcOpts) (opt : Syntax) :
    CoreM ParsedFcOpts := do
  let key := opt[1].getAtomVal
  if key == "maxSteps" then
    let some n := opt[3].isNatLit?
      | errCoreAt opt[3] "expected natural number for `maxSteps`"
    return { acc with config := { acc.config with maxSteps := some n } }
  if key == "dsimp" then
    let elems := opt[4].getSepArgs
    if elems.isEmpty then return acc
    return { acc with dsimpPasses := acc.dsimpPasses.push elems }
  if key == "unfold" then
    return { acc with unfoldIdents := acc.unfoldIdents ++ opt[4].getSepArgs }
  if key == "guard" then
    if !allowGuard then
      errCoreAt opt "`(guard := ...)` is only supported on `fleaf`, not `fc_simp_set!` or `fsimp`"
    return { acc with guardPat? := some ⟨opt[3]⟩ }
  match boolOptIdx? key with
  | some idx =>
    let b ← parseBoolAtom opt[3]
    return { acc with config := setBoolOptIdx acc.config idx b }
  | none => errCoreAt opt m!"unknown FrameCalc simp-set option `{key}`"

@[noinline] private def parseFcOpts (optStxs : Array Syntax) (allowGuard : Bool) :
    CoreM ParsedFcOpts :=
  arrFoldCore optStxs {} (parseOneFcOpt allowGuard)

@[noinline] private def resolveDeclNameWithInfo (id : Syntax) : MetaM Name :=
  realizeGlobalConstNoOverloadWithInfo id

@[noinline] private def elabFcSimpItem (itemStx : Syntax) : MetaM FcSimpItem := withRef itemStx do
  -- `syntax ("↓" <|> "↑")? (unicode("← ", "<- "))? ident : fcSimpItem`
  let post : Bool :=
    if itemStx[0].isNone then true
    else extractAtomOrIdentText itemStx[0] != "↓"
  let inv : Bool := !itemStx[1].isNone
  let idStx := itemStx[2]
  if let .ok declName ← observing (realizeGlobalConstNoOverloadWithInfo idStx) then
    if ← Simp.isSimproc declName then
      if inv then
        errMetaAt itemStx[1] m!"Invalid `←` modifier: `{.ofConstName declName}` is a simproc"
      return { declName, kind := .simproc post }
    let ty ← getConstTypeOrErr declName
    if ← isProp ty then
      return { declName, kind := .thm post inv }
    else
      if inv then
        errMetaAt itemStx[1]
          m!"Invalid `←` modifier: `{.ofConstName declName}` is a definition to unfold"
      return { declName, kind := .unfold }
  else
    let rawName := idStx.getId.eraseMacroScopes
    if ← Simp.isBuiltinSimproc rawName then
      if inv then
        errMetaAt itemStx[1] m!"Invalid `←` modifier: `{rawName}` is a builtin simproc"
      return { declName := rawName, kind := .simproc post }
    errMetaAt idStx m!"unknown constant `{rawName}`"

@[noinline] private def appendUniqueNames (acc src : Array Name) : Array Name :=
  arrFold src acc pushUniqueName

@[noinline] private def appendUniqueItems (acc src : Array FcSimpItem) : Array FcSimpItem :=
  arrFold src acc pushUniqueItem

@[noinline] private def collectRefSetNames (refSet : FcSimpSet) (includePasses : Bool)
    (acc : Array Name) : Array Name :=
  let acc := if includePasses then arrFold refSet.dsimpPasses acc appendUniqueNames else acc
  let acc := appendUniqueNames acc refSet.unfoldDecls
  arrFold refSet.items acc (fun a it => pushUniqueName a it.declName)

@[noinline] private def resolveNameRefs (rawIds : Array Syntax) (includePasses : Bool) :
    MetaM (Array Name) :=
  arrFoldMeta rawIds #[] fun acc id => do
    match ← findSimpSetCore? id.getId with
    | some refSet => pure (collectRefSetNames refSet includePasses acc)
    | none => pure (pushUniqueName acc (← resolveDeclNameWithInfo id))

@[noinline] private def elabFcSimpSetExtras (parsed : ParsedFcOpts) (itemStxs : Array Syntax) :
    MetaM (Array (Array Name) × Array Name × Array FcSimpItem) := do
  let ps ← arrFoldMeta parsed.dsimpPasses #[] fun acc rawPass => do
    let resolved ← resolveNameRefs rawPass true
    return if resolved.isEmpty then acc else acc.push resolved
  let us ← resolveNameRefs parsed.unfoldIdents false
  let its ← arrFoldMeta itemStxs #[] fun acc itStx =>
    return pushUniqueItem acc (← elabFcSimpItem itStx)
  return (ps, us, its)

public def elabFcSimpSetImpl (kind : AttributeKind) (idStx : Ident)
    (baseStxs : Array Ident) (optStxs : Array Syntax) (itemStxs : Array Syntax) :
    CommandElabM Unit := do
  let parsed ← liftCoreM (parseFcOpts optStxs (allowGuard := false))
  let (cfg0, dsimp0, unfold0, items0) ← liftCoreM <|
    arrFoldCore baseStxs (({} : FcSimpConfig), (#[] : Array (Array Name)), (#[] : Array Name),
        (#[] : Array FcSimpItem))
      fun (cfg, ds, us, its) baseId => do
        let some baseSet ← findSimpSetCore? baseId.getId
          | errCoreAt baseId m!"fc_simp_set!: unknown base simp set `{baseId.getId}`"
        return (cfg.merge baseSet.config, ds ++ baseSet.dsimpPasses,
          appendUniqueNames us baseSet.unfoldDecls, appendUniqueItems its baseSet.items)
  let cfg := cfg0.merge parsed.config
  let (extraPasses, extraUnfolds, extraItems) ← liftTermElabM (elabFcSimpSetExtras parsed itemStxs)
  let dsimpPasses := dsimp0 ++ extraPasses
  let unfoldDecls := appendUniqueNames unfold0 extraUnfolds
  let items := appendUniqueItems items0 extraItems
  let fullName := (← getCurrNamespace) ++ idStx.getId
  let entry : FcSimpSet := {
    name := fullName, config := cfg, dsimpPasses, unfoldDecls, items
  }
  fcSimpSetExt.add entry kind

/-! ## 5. Cached `SimpTheorems` / `Simprocs` Builder & `fsimp` / `fleaf` -/

private structure CachedSimpPack where
  thms        : SimpTheorems
  simprocs    : Simp.Simprocs
  dsimpPasses : Array SimpTheorems
  eqnParents  : Array (Name × Array Name)

private structure SimpCacheKey where
  mainModule : Name
  setNames   : Array Name
  sigHash    : UInt64

@[noinline] private def simpCacheKeyEq (a b : SimpCacheKey) : Bool :=
  a.sigHash == b.sigHash && a.mainModule == b.mainModule && arrEqBy (· == ·) a.setNames b.setNames

private initialize simpPackCacheRef :
    IO.Ref (Array (SimpCacheKey × CachedSimpPack)) ← IO.mkRef #[]

private def findCachedPackGo (entries : Array (SimpCacheKey × CachedSimpPack))
    (key : SimpCacheKey) (i : Nat) : Nat → Option CachedSimpPack
  | 0 => none
  | rem + 1 =>
    if h : i < entries.size then
      if simpCacheKeyEq entries[i].1 key then some entries[i].2
      else findCachedPackGo entries key (i + 1) rem
    else none

@[noinline] private def mixDeclTypeHash (env : Environment) (h : UInt64) (n : Name) : UInt64 :=
  match env.find? n with
  | some ci => mixHash h ci.type.hash
  | none => h

private def hashItemsU64 (env : Environment) (items : Array FcSimpItem) (i : Nat) (h : UInt64) :
    Nat → UInt64
  | 0 => h
  | rem + 1 =>
    if hi : i < items.size then
      let it := items[i]
      hashItemsU64 env items (i + 1) (mixDeclTypeHash env (mixHash h (hash it)) it.declName) rem
    else h

private def hashNamesU64 (env : Environment) (ns : Array Name) (i : Nat) (h : UInt64) :
    Nat → UInt64
  | 0 => h
  | rem + 1 =>
    if hi : i < ns.size then
      let n := ns[i]
      hashNamesU64 env ns (i + 1) (mixDeclTypeHash env (mixHash h (hash n)) n) rem
    else h

private def hashPassesU64 (env : Environment) (passes : Array (Array Name)) (i : Nat) (h : UInt64) :
    Nat → UInt64
  | 0 => h
  | rem + 1 =>
    if hi : i < passes.size then
      let p := passes[i]
      hashPassesU64 env passes (i + 1) (hashNamesU64 env p 0 (mixHash h (hash p.size)) p.size) rem
    else h

private def hashSetsU64 (env : Environment) (sets : Array FcSimpSet) (i : Nat) (h : UInt64) :
    Nat → UInt64
  | 0 => h
  | rem + 1 =>
    if hi : i < sets.size then
      let s := sets[i]
      let h := mixHash (mixHash h (hash s.name)) (hash s.items.size)
      let h := hashItemsU64 env s.items 0 h s.items.size
      let h := hashPassesU64 env s.dsimpPasses 0 h s.dsimpPasses.size
      hashSetsU64 env sets (i + 1) h rem
    else h

@[noinline] private def computeSetsSigHash (env : Environment) (sets : Array FcSimpSet) : UInt64 :=
  hashSetsU64 env sets 0 14695981039346656037 sets.size

@[noinline] private def addSimpThmsList (thms : SimpTheorems)
    (entries : Array SimpTheorem) : SimpTheorems :=
  arrFold entries thms (fun t e => t.addSimpEntry (.thm e))

private partial def isPermExpr : Expr → Expr → MetaM Bool
  | .app f₁ a₁, .app f₂ a₂ => isPermExpr f₁ f₂ <&&> isPermExpr a₁ a₂
  | .mdata _ s, t => isPermExpr s t
  | s, .mdata _ t => isPermExpr s t
  | s@(.mvar ..), t@(.mvar ..) => isDefEq s t
  | .forallE n₁ d₁ b₁ _, .forallE _ d₂ b₂ _ =>
    isPermExpr d₁ d₂ <&&> withLocalDeclD n₁ d₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .lam n₁ d₁ b₁ _, .lam _ d₂ b₂ _ =>
    isPermExpr d₁ d₂ <&&> withLocalDeclD n₁ d₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .letE n₁ t₁ v₁ b₁ _, .letE _ t₂ v₂ b₂ _ =>
    isPermExpr t₁ t₂ <&&> isPermExpr v₁ v₂ <&&> withLetDecl n₁ t₁ v₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .proj _ i₁ b₁, .proj _ i₂ b₂ => pure (i₁ == i₂) <&&> isPermExpr b₁ b₂
  | s, t => return s == t

@[noinline] private def checkBadRewriteNoAux (lhs rhs : Expr) : MetaM Unit := do
  let lhs ← withSimpGlobalConfig <| DiscrTree.reduceDT lhs (root := true)
  if lhs == rhs && lhs.isFVar then
    errMeta m!"Invalid simp theorem: Equation is equivalent to{indentExpr (← mkEq lhs rhs)}"

@[noinline] private def mkSimpTheoremKeysNoAux (type : Expr) :
    MetaM (Array SimpTheoremKey × Bool) :=
  withNewMCtxDepth do
    let (_, _, type) ← forallMetaTelescopeReducing type
    let type ← whnfR type
    match type.eq? with
    | some (_, lhs, rhs) =>
      let keys ← DiscrTree.mkPath lhs (noIndexAtArgs := false)
      return (keys, ← isPermExpr lhs rhs)
    | none => errMeta m!"Unexpected kind of simp theorem{indentExpr type}"

private def abstractPairListMeta (xs : Array Expr) :
    List (Expr × Expr) → MetaM (List (Expr × Expr))
  | [] => return []
  | (e, ty) :: rest => do
    let e' ← mkLambdaFVars xs e
    let ty' ← mkForallFVars xs ty
    return (e', ty') :: (← abstractPairListMeta xs rest)

private partial def preprocessNoAuxGo (inv : Bool) (e type : Expr) :
    MetaM (List (Expr × Expr)) := do
  let type ← whnf type
  if type.isForall then
    forallTelescopeReducing type fun xs body => do
      let ps ← preprocessNoAuxGo inv (mkAppN e xs) body
      abstractPairListMeta xs ps
  else if let some (_, lhs, rhs) := type.eq? then
    checkBadRewriteNoAux lhs rhs
    if inv then
      return [(← mkEqSymm e, ← mkEq rhs lhs)]
    else
      return [(e, type)]
  else if let some (lhs, rhs) := type.iff? then
    checkBadRewriteNoAux lhs rhs
    if inv then
      return [(← mkEqSymm (← mkPropExt e), ← mkEq rhs lhs)]
    else
      return [(← mkPropExt e, ← mkEq lhs rhs)]
  else if let some (_, lhs, rhs) := type.ne? then
    if inv then
      errMeta m!"Invalid `←` modifier: Cannot be applied to simp theorems of the form `a ≠ b`"
    if rhs.isConstOf ``Bool.true then
      return [(← mkAppM ``Bool.of_not_eq_true #[e], ← mkEq lhs (mkConst ``Bool.false))]
    else if rhs.isConstOf ``Bool.false then
      return [(← mkAppM ``Bool.of_not_eq_false #[e], ← mkEq lhs (mkConst ``Bool.true))]
    return [(← mkEqFalse e, ← mkEq (← mkEq lhs rhs) (mkConst ``False))]
  else if let some p := type.not? then
    if inv then
      errMeta m!"Invalid `←` modifier: Cannot be applied to simp theorems of the form `¬ P`"
    if let some (_, lhs, rhs) := p.eq? then
      if rhs.isConstOf ``Bool.true then
        return [(← mkAppM ``Bool.of_not_eq_true #[e], ← mkEq lhs (mkConst ``Bool.false))]
      else if rhs.isConstOf ``Bool.false then
        return [(← mkAppM ``Bool.of_not_eq_false #[e], ← mkEq lhs (mkConst ``Bool.true))]
    return [(← mkEqFalse e, ← mkEq p (mkConst ``False))]
  else if let some (type₁, type₂) := type.and? then
    let ps₁ ← preprocessNoAuxGo inv (mkProj ``And 0 e) type₁
    let ps₂ ← preprocessNoAuxGo inv (mkProj ``And 1 e) type₂
    return ps₁ ++ ps₂
  else
    if inv then
      errMeta m!"Invalid `←` modifier: Cannot be applied to a rule that rewrites to `True`"
    return [(← mkEqTrue e, ← mkEq type (mkConst ``True))]

private def buildPreprocessedThmsGo (origin : Origin) (levelParams : Array Name)
    (post : Bool) (prio : Nat) (acc : Array SimpTheorem) :
    List (Expr × Expr) → MetaM (Array SimpTheorem)
  | [] => return acc
  | (pVal, pType) :: rest => do
    let thm ← withoutExporting do
      let pType ← instantiateMVars pType
      let (keys, perm) ← mkSimpTheoremKeysNoAux pType
      let rfl ← isRflProof pVal
      let backwardRfl ← if rfl then pure true else isBackwardRflProof pVal
      return {
        origin, keys, perm, post, levelParams, proof := pVal, priority := prio, rfl, backwardRfl
      }
    buildPreprocessedThmsGo origin levelParams post prio (acc.push thm) rest

/-- Build `SimpTheorem` entries for global `declName` without ever calling `mkAuxLemma`
(which would mint branch-local `<currDecl>._simp_1_N` constants that leak across concurrent
`Elab.async` theorem branches or `try` rollbacks via `simpPackCacheRef`). Direct `Eq` theorems
keep the zero-overhead `Expr.const declName []` representation; preprocessed (`Iff`/`←`/`¬`/
`And`/bare `Prop`) theorems store the self-contained inline proof expression instead. -/
@[noinline] private def mkSimpTheoremNoAux (declName : Name) (post := true) (inv := false)
    (prio : Nat := eval_prio default) : MetaM (Array SimpTheorem) := do
  let cinfo ← getConstVal declName
  let us := cinfo.levelParams.map mkLevelParam
  let origin := .decl declName post inv
  let val := mkConst declName us
  withSimpGlobalConfig do
    let type ← inferType val
    unless ← isProp type do
      errMeta m!"Invalid simp theorem: Expected a proposition, but found{indentExpr type}"
    let directEq? ←
      if inv then pure none
      else forallTelescopeReducing type fun _ result =>
        match result.eq? with
        | some (_, lhs, rhs) => do checkBadRewriteNoAux lhs rhs; return some ()
        | none => return none
    if directEq?.isSome then
      withoutExporting do
        let (keys, perm) ← mkSimpTheoremKeysNoAux type
        let proof := mkConst declName
        let rfl ← isRflProof proof
        let backwardRfl ← if rfl then pure true else isBackwardRflProof proof
        return #[{
          origin, keys, perm, post, levelParams := #[], proof, priority := prio, rfl, backwardRfl
        }]
    else
      let pairs ← withoutExporting do preprocessNoAuxGo inv val type
      buildPreprocessedThmsGo origin cinfo.levelParams.toArray post prio #[] pairs

private def addEqnSimpEntriesGo (eqns : Array Name) (i : Nat) (acc : Array SimpEntry) :
    Nat → MetaM (Array SimpEntry)
  | 0 => return acc
  | rem + 1 =>
    if hi : i < eqns.size then do
      let prio :=
        if eqns.size > 100 then
          if i + 1 == eqns.size then 0 else 1
        else
          100 - i
      let thms ← mkSimpTheoremNoAux eqns[i] (prio := prio)
      let acc := arrFold thms acc (fun a t => a.push (.thm t))
      addEqnSimpEntriesGo eqns (i + 1) acc rem
    else return acc

@[noinline] private def mkSimpEntryOfDeclToUnfoldNoAux (declName : Name) :
    MetaM (Array SimpEntry × Array (Name × Array Name)) := do
  let env ← getEnv
  if !(← getConstInfo declName).isDefinition &&
      getOriginalConstKind? env declName == some .defn then
    errMeta m!"Invalid simp theorem `{.ofConstName declName}`: \
      Expected a definition with an exposed body"
  if ← Simp.ignoreEquations declName then
    return (#[.toUnfold declName], #[])
  else if let some eqns ← getEqnsFor? declName then
    let entries ← addEqnSimpEntriesGo eqns 0 #[] eqns.size
    let entries :=
      if ← Simp.unfoldEvenWithEqns declName then entries.push (.toUnfold declName)
      else entries
    let env' ← getEnv
    let unimported := arrFold eqns #[] fun acc eq =>
      if env'.isImportedConst eq then acc else acc.push eq
    let parents := if unimported.isEmpty then #[] else #[(declName, unimported)]
    return (entries, parents)
  else
    return (#[.toUnfold declName], #[])

@[noinline] private def appendUniqueEqnParents (acc src : Array (Name × Array Name)) :
    Array (Name × Array Name) :=
  arrFold src acc fun a p =>
    if arrAny a (fun x => x.1 == p.1) then a else a.push p

@[noinline] private def ensureEqnParentsOnBranch
    (eqnParents : Array (Name × Array Name)) : MetaM Unit :=
  arrFoldMeta eqnParents () fun () (parentDecl, eqns) => do
    let env ← getEnv
    if arrAny eqns (fun eq => !env.containsOnBranch eq) then
      let _ ← getEqnsFor? parentDecl
      pure ()

@[noinline] private def buildDsimpTheorems (declNames : Array Name) : MetaM SimpTheorems :=
  arrFoldMeta declNames {} fun thms declName => do
    let ty ← getConstTypeOrErr declName
    if ← isProp ty then
      let entries ← mkSimpTheoremNoAux declName (post := true) (inv := false)
      return addSimpThmsList thms entries
    else
      return thms.addSimpEntry (.toUnfold declName)

private def addBuiltinsGo (thms : SimpTheorems) : List Name → MetaM SimpTheorems
  | [] => return thms
  | n :: rest => do
    let entries ← mkSimpTheoremNoAux n
    addBuiltinsGo (addSimpThmsList thms entries) rest

@[noinline] private def buildSimpPackUncached (sets : Array FcSimpSet) : MetaM CachedSimpPack := do
  let thms0 ← addBuiltinsGo {} simpOnlyBuiltins
  let (thms, simprocs, dsimpPasses, eqnParents) ←
    arrFoldMeta sets (thms0, ({} : Simp.Simprocs), #[], (#[] : Array (Name × Array Name)))
      fun (thms, simprocs, passes, parents) s => do
        let (thms, simprocs, parents) ←
          arrFoldMeta s.items (thms, simprocs, parents) fun (t, sp, ps) it => do
            match it.kind with
            | .thm post inv =>
              let entries ← mkSimpTheoremNoAux it.declName (post := post) (inv := inv)
              return (addSimpThmsList t entries, sp, ps)
            | .simproc post =>
              return (t, ← sp.add it.declName post, ps)
            | .unfold =>
              let (entries, newParents) ← mkSimpEntryOfDeclToUnfoldNoAux it.declName
              return (arrFold entries t (fun acc e => acc.addSimpEntry e), sp,
                appendUniqueEqnParents ps newParents)
        let passes ← arrFoldMeta s.dsimpPasses passes fun ps pass => do
          if pass.isEmpty then return ps else return ps.push (← buildDsimpTheorems pass)
        return (thms, simprocs, passes, parents)
  return { thms, simprocs, dsimpPasses, eqnParents }

@[noinline] private def getCachedSimpPack (sets : Array FcSimpSet) : MetaM CachedSimpPack := do
  let env ← getEnv
  let key : SimpCacheKey := {
    mainModule := env.header.mainModule
    setNames   := arrFold sets #[] (fun a s => a.push s.name)
    sigHash    := computeSetsSigHash env sets
  }
  let cache ← simpPackCacheRef.get
  if let some pack := findCachedPackGo cache key 0 cache.size then
    ensureEqnParentsOnBranch pack.eqnParents
    return pack
  let pack ← buildSimpPackUncached sets
  simpPackCacheRef.modify fun arr =>
    if (findCachedPackGo arr key 0 arr.size).isSome then arr
    else
      let arr' := if arr.size ≥ 64 then #[] else arr
      arr'.push (key, pack)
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

@[noinline] private def runDsimpPass (thms : SimpTheorems) (fvarIds : Array FVarId)
    (simplifyTarget : Bool) (extraLetFVars : Array FVarId := #[]) : TacticM Unit :=
  withMainContext do
    let thms' := arrFold extraLetFVars thms (fun t fv => t.addLetDeclToUnfold fv)
    let cfg : Meta.Simp.Config := { failIfUnchanged := false }
    let ctx ← Simp.mkContext (config := cfg) (simpTheorems := #[thms'])
      (congrTheorems := ← getSimpCongrTheorems)
    let mvarId ← getMainGoal
    let (result?, _) ← dsimpGoal mvarId ctx #[] (simplifyTarget := simplifyTarget)
      (fvarIdsToSimp := fvarIds)
    match result? with
    | none => replaceMainGoal []
    | some mvarId' => replaceMainGoal [mvarId']

@[noinline] private def resolveLocationFVars (loc : Location) : TacticM (Array FVarId × Bool) :=
  withMainContext do
    match loc with
    | .targets hyps simplifyTarget =>
      let fvarIds ← getFVarIds hyps
      return (fvarIds, simplifyTarget)
    | .wildcard =>
      return (← (← getMainGoal).getNondepPropHyps, true)

@[noinline] private def evalUnfoldPass (unfoldDecls : Array Name) (unfoldIdents : Array Syntax)
    (declLoc : Location) (letLoc : Location) : TacticM Unit := withMainContext do
  if unfoldDecls.isEmpty && unfoldIdents.isEmpty then return
  let lctx ← getLCtx
  let (decls, letFVars) ← arrFoldMeta unfoldIdents (unfoldDecls, #[]) fun (ds, lfs) idStx => do
    let rawId := idStx.getId.eraseMacroScopes
    if let some refSet ← findSimpSetCore? rawId then
      return (collectRefSetNames refSet false ds, lfs)
    else if let some ld := lctx.findFromUserName? rawId then
      if ld.isLet then return (ds, lfs.push ld.fvarId)
      else errMetaAt idStx m!"fleaf: local variable `{rawId}` is not a `let` declaration"
    else
      return (pushUniqueName ds (← resolveDeclNameWithInfo idStx), lfs)
  if !decls.isEmpty then
    let thms ← buildDsimpTheorems decls
    let (fvarIds, simplifyTarget) ← resolveLocationFVars declLoc
    runDsimpPass thms fvarIds simplifyTarget
  if !letFVars.isEmpty && !(← getGoals).isEmpty then
    let (fvarIds, simplifyTarget) ← resolveLocationFVars letLoc
    runDsimpPass {} fvarIds simplifyTarget letFVars

@[noinline] private def prepareFsimpParts (optStxs : Array Syntax) (argsOpt : Syntax)
    (allowGuard : Bool) :
    TacticM (ParsedFcOpts × FcSimpConfig × Array FcSimpSet × Array Syntax ×
      CachedSimpPack × Array SimpTheorems) := withMainContext do
  let parsed ← parseFcOpts optStxs allowGuard
  let rawArgs : Array Syntax :=
    if argsOpt.isNone then #[] else argsOpt[1].getSepArgs
  let lctx ← getLCtx
  let (sets, inlineArgs) ← arrFoldCore rawArgs (#[], #[]) fun (ss, inl) argStx => do
    match isPlainIdentSimpLemma? argStx with
    | some id =>
      if (lctx.findFromUserName? id.getId.eraseMacroScopes).isSome then
        return (ss, inl.push argStx)
      else if let some s ← findSimpSetCore? id.getId then
        return (ss.push s, inl)
      else return (ss, inl.push argStx)
    | none => return (ss, inl.push argStx)
  let mergedCfg :=
    (arrFold sets ({} : FcSimpConfig) (fun c s => c.merge s.config)).merge parsed.config
  let pack ← getCachedSimpPack sets
  let extraDsimpPasses ← arrFoldMeta parsed.dsimpPasses pack.dsimpPasses fun acc rawPass => do
    let decls ← resolveNameRefs rawPass true
    if decls.isEmpty then return acc else return acc.push (← buildDsimpTheorems decls)
  return (parsed, mergedCfg, sets, inlineArgs, pack, extraDsimpPasses)

@[noinline] private def buildSimpCtxFromParts (mergedCfg : FcSimpConfig) (pack : CachedSimpPack)
    (inlineArgs : Array Syntax) (defaultFailIfUnchanged : Bool) :
    TacticM (Simp.Context × Simp.SimprocsArray) := withMainContext do
  let leanCfg := mergedCfg.toLeanSimpConfig (defaultFailIfUnchanged := defaultFailIfUnchanged)
  let ctx0 ← Simp.mkContext (config := leanCfg) (simpTheorems := #[pack.thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let res ← elabSimpArgs (mkSimpArgsNode inlineArgs) ctx0 #[pack.simprocs]
    (eraseLocal := false) (kind := .simp)
  return (res.ctx, res.simprocs)

@[noinline] public def evalFsimpCore (optStxs : Array Syntax) (argsOpt : Syntax) (locOpt : Syntax) :
    TacticM Unit := withMainContext do
  let (_, mergedCfg, _, inlineArgs, pack, _) ←
    prepareFsimpParts optStxs argsOpt (allowGuard := false)
  let (ctx, simprocs) ←
    buildSimpCtxFromParts mergedCfg pack inlineArgs (defaultFailIfUnchanged := true)
  let loc := expandOptLocation locOpt
  let _ ← simpLocation ctx simprocs none loc

private def closeLeafGoalAux (mvarId : MVarId) (fuel : Nat) : MetaM Bool := do
  if ← isAssignedMV mvarId then return true
  if ← withReducibleAndInstances mvarId.assumptionCore then return true
  try withReducibleAndInstances mvarId.refl; return true catch _ => pure ()
  match fuel with
  | 0 => return false
  | fuel' + 1 =>
    let ty ← withMVarCtx mvarId do
      withReducible (whnf (← instExpr (← mvarId.getType)))
    if ty.isConstOf ``True then
      assignMV mvarId (mkConst ``True.intro)
      return true
    if ty.isAppOfArity ``And 2 then
      let p := ty.getArg! 0
      let q := ty.getArg! 1
      let saved ← Meta.saveState
      let (m1, m2) ← withMVarCtx mvarId do
        return (← mkFreshExprSyntheticOpaqueMVar p, ← mkFreshExprSyntheticOpaqueMVar q)
      if (← closeLeafGoalAux m1.mvarId! fuel') &&
         (← closeLeafGoalAux m2.mvarId! fuel') then
        assignMV mvarId (mkApp4 (mkConst ``And.intro) p q m1 m2)
        return true
      saved.restore
    return false

@[noinline] private def checkGuardTarget (patStx : Term) : TacticM Unit := withMainContext do
  let saved ← Tactic.saveState
  let ok ← try
      let tgt ← instExpr (← getMainTarget)
      let pat ← Term.withoutErrToSorry <| Term.elabTerm patStx (← inferType tgt)
      withTransparency .reducible (isDefEq tgt pat)
    finally
      saved.restore
  unless ok do
    errMeta m!"fleaf: main target does not match `(guard := {patStx})`"

@[noinline] private def closeLeafOrErr (mvarId : MVarId) : MetaM Unit := do
  unless ← closeLeafGoalAux mvarId 16 do
    let goalFmt ← withMVarCtx mvarId (ppGoal mvarId)
    errMeta m!"fleaf: failed to close simplified goal{indentD goalFmt}"

@[noinline] public def evalFleafCore (optStxs : Array Syntax) (argsOpt : Syntax) (locOpt : Syntax) :
    TacticM Unit := withMainContext do
  let (parsed, mergedCfg, sets, inlineArgs, pack, dsimpPasses) ←
    prepareFsimpParts optStxs argsOpt (allowGuard := true)
  let loc := expandOptLocation locOpt
  if let some patStx := parsed.guardPat? then
    checkGuardTarget patStx
  let setUnfolds : Array Name :=
    if parsed.guardPat?.isSome || !parsed.unfoldIdents.isEmpty then
      arrFold sets #[] (fun acc s => appendUniqueNames acc s.unfoldDecls)
    else #[]
  let unfoldLoc := match parsed.guardPat?, loc with
    | some _, .targets hyps _ => if hyps.isEmpty then loc else .targets hyps false
    | _, _ => loc
  evalUnfoldPass setUnfolds parsed.unfoldIdents unfoldLoc loc
  if (← getGoals).isEmpty then return
  let dsimpLoc := if mergedCfg.dsimpAll.getD false then Location.wildcard else loc
  arrFoldTac dsimpPasses () fun () passThms => do
    if (← getGoals).isEmpty then return ()
    let (fvs, simpTgt) ← resolveLocationFVars dsimpLoc
    runDsimpPass passThms fvs simpTgt
  if (← getGoals).isEmpty then return
  let (ctx, simprocs) ←
    buildSimpCtxFromParts mergedCfg pack inlineArgs (defaultFailIfUnchanged := false)
  let _ ← simpLocation ctx simprocs none loc
  if (← getGoals).isEmpty then return
  closeLeafOrErr (← getMainGoal)
  replaceMainGoal []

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

private def scanWhileNotRBrace (chars : Array Char) (j : Nat) (acc : String) :
    Nat → Nat × String
  | 0 => (j, acc)
  | rem + 1 =>
    if h : j < chars.size then
      let c := chars[j]
      if c != '}' then scanWhileNotRBrace chars (j + 1) (acc.push c) rem
      else (j, acc)
    else (j, acc)

private def scanRecipeIdent (chars : Array Char) (j : Nat) (acc : String) :
    Nat → Nat × String
  | 0 => (j, acc)
  | rem + 1 =>
    if h : j < chars.size then
      let c := chars[j]
      if isRecipeIdentChar c then scanRecipeIdent chars (j + 1) (acc.push c) rem
      else (j, acc)
    else (j, acc)

private def substRecipeCharsGo (chars : Array Char) (lookup : String → Option String)
    (i : Nat) (out : String) : Nat → Except String String
  | 0 => .ok out
  | rem + 1 =>
    if hi : i < chars.size then
      let c := chars[i]
      if c == '$' then
        if hn : i + 1 < chars.size then
          let nxt := chars[i + 1]
          if nxt == '$' then
            substRecipeCharsGo chars lookup (i + 2) (out.push '$') rem
          else if nxt == '{' then
            let (j, key) := scanWhileNotRBrace chars (i + 2) "" (chars.size - (i + 2))
            if hj : j < chars.size then
              if chars[j] == '}' then
                match lookup key with
                | some val => substRecipeCharsGo chars lookup (j + 1) (out ++ val) rem
                | none => .error ("${" ++ key ++ "}")
              else .error ("unterminated `${" ++ key ++ "`")
            else .error ("unterminated `${" ++ key ++ "`")
          else if isRecipeIdentStart nxt then
            let (j, key) := scanRecipeIdent chars (i + 1) "" (chars.size - (i + 1))
            match lookup key with
            | some val => substRecipeCharsGo chars lookup j (out ++ val) rem
            | none => .error ("$" ++ key)
          else
            substRecipeCharsGo chars lookup (i + 1) (out.push '$') rem
        else
          .ok (out.push '$')
      else
        substRecipeCharsGo chars lookup (i + 1) (out.push c) rem
    else .ok out

@[noinline, nospecialize] private def substRecipeBodyWith (body : String)
    (lookup : String → Option String) : Except String String :=
  let chars := body.toList.toArray
  substRecipeCharsGo chars lookup 0 "" chars.size

private def lookupStrPairGo (pairs : Array (String × String)) (key : String) (i : Nat) :
    Nat → Option String
  | 0 => none
  | rem + 1 =>
    if h : i < pairs.size then
      if pairs[i].1 == key then some pairs[i].2
      else lookupStrPairGo pairs key (i + 1) rem
    else none

@[noinline] private def lookupStrPair (pairs : Array (String × String)) (key : String) :
    Option String :=
  lookupStrPairGo pairs key 0 pairs.size

/-- Token-boundary-aware `$param` and `${param}` substitution.
    `$$` escapes a literal `$`; `$ ` (space, e.g. Lean `$` application operator) is preserved.
    Returns `.error unknownParam` if an unbound `$ident` or `${ident}` placeholder is found. -/
@[noinline] public def substRecipeBody (body : String) (paramMap : Std.HashMap String String) :
    Except String String :=
  substRecipeBodyWith body (fun k => paramMap[k]?)

private def wrapRecipeSource (src : String) : String :=
  "(\n" ++ src ++ "\n)"

private def parseErrPosKey (err : String) : Nat × Nat :=
  -- Extract `(line, col)` from Lean parser errors like `<fc_recipe!>:2:14: expected ...`
  match err.splitOn ":" with
  | _ :: s1 :: s2 :: _ =>
    (s1.trimAscii.toString.toNat?.getD 0, s2.trimAscii.toString.toNat?.getD 0)
  | _ => (0, 0)

private def posKeyGt (a b : Nat × Nat) : Bool :=
  a.1 > b.1 || (a.1 == b.1 && a.2 > b.2)

private def mkDummyValsGo (n i : Nat) (acc : Array String) : Nat → Array String
  | 0 => acc
  | rem + 1 =>
    if i < n then mkDummyValsGo n (i + 1) (acc.push s!"_fc_p_{i}") rem
    else acc

private def zipPairsGo (ks vs : Array String) (i : Nat) (acc : Array (String × String)) :
    Nat → Array (String × String)
  | 0 => acc
  | rem + 1 =>
    if hk : i < ks.size then
      if hv : i < vs.size then
        zipPairsGo ks vs (i + 1) (acc.push (ks[i], vs[i])) rem
      else acc
    else acc

@[noinline] private def tryParseRecipeVals (env : Environment) (cat : Name) (body : String)
    (params vals : Array String) : Except String Unit :=
  let pairs := zipPairsGo params vals 0 #[] params.size
  match substRecipeBodyWith body (lookupStrPair pairs) with
  | .error e => .error s!"unbound placeholder `{e}`"
  | .ok src =>
    match Parser.runParserCategory env cat (wrapRecipeSource src) "<fc_recipe!>" with
    | .ok _ => .ok ()
    | .error err => .error err

private def tryPromoteCands (env : Environment) (cat : Name) (body : String)
    (params : Array String) (idx : Nat) (dummyVals : Array String)
    (bestPos : Nat × Nat) (improved : Bool) :
    List String → Option (Array String × (Nat × Nat) × Bool)
  | [] => some (dummyVals, bestPos, improved)
  | cand :: rest =>
    let curVal := if h : idx < dummyVals.size then dummyVals[idx] else ""
    if curVal == cand then
      tryPromoteCands env cat body params idx dummyVals bestPos improved rest
    else
      let trial := dummyVals.set! idx cand
      match tryParseRecipeVals env cat body params trial with
      | .ok () => none -- signals success!
      | .error err =>
        let p := parseErrPosKey err
        if posKeyGt p bestPos then
          tryPromoteCands env cat body params idx trial p true rest
        else
          tryPromoteCands env cat body params idx dummyVals bestPos improved rest

private def promotePassGo (env : Environment) (cat : Name) (body : String)
    (params : Array String) (i : Nat) (dummyVals : Array String)
    (bestPos : Nat × Nat) (improved : Bool) :
    Nat → Option (Array String × (Nat × Nat) × Bool)
  | 0 => some (dummyVals, bestPos, improved)
  | rem + 1 =>
    if i < params.size then
      let cands := [s!"[_fc_p_{i}]", s!"at _fc_p_{i}", s!"⟨_fc_p_{i}⟩"]
      match tryPromoteCands env cat body params i dummyVals bestPos improved cands with
      | none => none
      | some (dv', bp', imp') => promotePassGo env cat body params (i + 1) dv' bp' imp' rem
    else some (dummyVals, bestPos, improved)

private def promoteRoundsGo (env : Environment) (cat : Name) (body : String)
    (params : Array String) (dummyVals : Array String) (bestPos : Nat × Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    match promotePassGo env cat body params 0 dummyVals bestPos false params.size with
    | none => true
    | some (dv', bp', imp') =>
      if imp' then promoteRoundsGo env cat body params dv' bp' rem else false

@[noinline] private def validateRecipeBodySyntax (env : Environment) (cat : Name)
    (body : String) (params : Array String) : Except String Unit :=
  let dummyVals := mkDummyValsGo params.size 0 #[] params.size
  match tryParseRecipeVals env cat body params dummyVals with
  | .ok () => .ok ()
  | .error firstErr =>
    if params.isEmpty then .error firstErr
    else if promoteRoundsGo env cat body params dummyVals (parseErrPosKey firstErr) params.size then
      .ok ()
    else
      .error firstErr

private def collectRecipeParamsGo (paramIdents : Array Ident) (i : Nat)
    (params : Array String) (dummyPairs : Array (String × String)) :
    Nat → CoreM (Array String × Array (String × String))
  | 0 => return (params, dummyPairs)
  | rem + 1 =>
    if h : i < paramIdents.size then do
      let idStx := paramIdents[i]
      let p := idStx.getId.eraseMacroScopes.toString
      if (lookupStrPair dummyPairs p).isSome then
        errCoreAt idStx m!"fc_recipe!: duplicate parameter name `{p}`"
      collectRecipeParamsGo paramIdents (i + 1)
        (params.push p) (dummyPairs.push (p, s!"_fc_p_{i}")) rem
    else return (params, dummyPairs)

public def elabFcRecipeImpl (kind : AttributeKind) (isGrind : Bool) (idStx : Ident)
    (paramIdents : Array Ident) (bodyStx : TSyntax `str) : CommandElabM Unit := do
  let body := bodyStx.getString
  let (params, dummyPairs) ←
    liftCoreM (collectRecipeParamsGo paramIdents 0 #[] #[] paramIdents.size)
  match substRecipeBodyWith body (lookupStrPair dummyPairs) with
  | .ok _ => pure ()
  | .error bad =>
    liftCoreM <| errCoreAt bodyStx
      m!"fc_recipe!: unknown parameter placeholder `{bad}` (declared params: {params.toList})"
  let cat := if isGrind then `grind else `tactic
  let env ← getEnv
  match validateRecipeBodySyntax env cat body params with
  | .ok () => pure ()
  | .error err =>
    liftCoreM <| errCoreAt bodyStx m!"fc_recipe!: syntax error in recipe body:\n{err}"
  let ns ← getCurrNamespace
  let openDecls ← getOpenDecls
  let fullName := ns ++ idStx.getId
  let entry : FcRecipe := { name := fullName, params, body, isGrind, ns, openDecls }
  fcRecipeExt.add entry kind

private def joinRecipeTokens : List String → String
  | [] => ""
  | [x] => x
  | x :: y :: rest =>
    let noSpaceAfter := x == "(" || x == "[" || x == "⟨"
    let noSpaceBefore := y == ")" || y == "]" || y == "⟩" || y == "," || y == ";"
    let sep := if noSpaceAfter || noSpaceBefore then "" else " "
    x ++ sep ++ joinRecipeTokens (y :: rest)

private def renderRecipeSyntaxPlainGo : Nat → Syntax → String
  | 0, _ => ""
  | fuel + 1, stx =>
    match stx with
    | .missing => ""
    | .atom _ val => val
    | .ident _ raw val _ =>
      let s := raw.toString
      if s.isEmpty then val.eraseMacroScopes.toString else s
    | .node _ _ args =>
      let pieces := args.toList.filterMap fun a =>
        let s := (renderRecipeSyntaxPlainGo fuel a).trimAscii.toString
        if s.isEmpty then none else some s
      joinRecipeTokens pieces

@[noinline] private def formatRecipeArg (argStx : Syntax) : TermElabM String := do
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
  let rendered := (renderRecipeSyntaxPlainGo 512 argStx).trimAscii.toString
  if !rendered.isEmpty then
    return rendered
  let termStx : Term := if argStx.getNumArgs ≥ 2 then ⟨argStx[1]⟩ else ⟨argStx⟩
  let fmt ← PrettyPrinter.ppTerm termStx
  return "(" ++ fmt.pretty ++ ")"

private def openDeclEq (d1 d2 : OpenDecl) : Bool :=
  match d1, d2 with
  | .simple n1 e1, .simple n2 e2 => n1 == n2 && e1 == e2
  | .explicit a1 f1, .explicit a2 f2 => a1 == a2 && f1 == f2
  | _, _ => false

private def hasOpenDecl (od : OpenDecl) : List OpenDecl → Bool
  | [] => false
  | d :: rest => openDeclEq d od || hasOpenDecl od rest

private def appendUniqueOpenDecls (acc : List OpenDecl) : List OpenDecl → List OpenDecl
  | [] => acc
  | od :: rest =>
    let acc' := if hasOpenDecl od acc then acc else acc ++ [od]
    appendUniqueOpenDecls acc' rest

@[noinline] private def mergeRecipeOpenDecls (cur : List OpenDecl) (r : FcRecipe) :
    List OpenDecl :=
  let acc :=
    if r.ns != .anonymous then
      let nsDecl := OpenDecl.simple r.ns []
      if hasOpenDecl nsDecl cur then cur else cur ++ [nsDecl]
    else cur
  appendUniqueOpenDecls acc r.openDecls

private def buildRecipeParamPairsGo (params : Array String) (argStxs : Array Syntax) (i : Nat)
    (acc : Array (String × String)) : Nat → TermElabM (Array (String × String))
  | 0 => return acc
  | rem + 1 =>
    if hp : i < params.size then
      if ha : i < argStxs.size then do
        let v ← formatRecipeArg argStxs[i]
        buildRecipeParamPairsGo params argStxs (i + 1) (acc.push (params[i], v)) rem
      else return acc
    else return acc

@[noinline] private def instantiateRecipeSyntax (recipe : FcRecipe) (argStxs : Array Syntax)
    (cat : Name) : TermElabM Syntax := do
  if argStxs.size != recipe.params.size then
    errCore m!"frecipe `{recipe.name}` expects {recipe.params.size} argument(s) \
      ({recipe.params.toList}), got {argStxs.size}"
  let pairs ← buildRecipeParamPairsGo recipe.params argStxs 0 #[] recipe.params.size
  let src ← match substRecipeBodyWith recipe.body (lookupStrPair pairs) with
    | .ok s => pure s
    | .error bad => errCore m!"frecipe `{recipe.name}`: unbound placeholder `{bad}`"
  match Parser.runParserCategory (← getEnv) cat (wrapRecipeSource src) "<frecipe>" with
  | .ok stx => return stripSyntaxInfo stx
  | .error err => errCore m!"frecipe `{recipe.name}`: parse error after substitution:\n{err}"

@[noinline] public def evalTacFrecipeImpl (nameStx : Ident) (argStxs : Array Syntax) :
    TacticM Unit := do
  let some recipe ← findRecipeCore? nameStx.getId
    | errCoreAt nameStx m!"frecipe: unknown recipe `{nameStx.getId}`"
  if recipe.isGrind then
    errCoreAt nameStx
      m!"frecipe: `{nameStx.getId}` is a `fc_grind_recipe!`; invoke it inside `sym =>`"
  let stx ← instantiateRecipeSyntax recipe argStxs `tactic
  let mergedOpens := mergeRecipeOpenDecls (← getOpenDecls) recipe
  withTheReader Core.Context (fun c => { c with openDecls := mergedOpens }) do
    evalTactic stx

@[noinline] public def evalGrindFrecipeImpl (nameStx : Ident) (argStxs : Array Syntax) :
    GrindTacticM Unit := do
  let some recipe ← findRecipeCore? nameStx.getId
    | errCoreAt nameStx m!"frecipe: unknown recipe `{nameStx.getId}`"
  if recipe.isGrind then
    let stx ← instantiateRecipeSyntax recipe argStxs `grind
    let mergedOpens := mergeRecipeOpenDecls (← getOpenDecls) recipe
    withTheReader Core.Context (fun c => { c with openDecls := mergedOpens }) do
      Elab.Tactic.Grind.evalGrindTactic stx
  else
    runTacticInGrind (evalTacFrecipeImpl nameStx argStxs)

end

end LeanQbe.T.FC.Ext
