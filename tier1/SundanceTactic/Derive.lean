/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.Datatype
public meta import Lean

/-!
# `deriving SmtDatatype` (`SundanceTactic/Derive.lean`)

For an inductive type `T` (parameters `α … : Type`, no indices, not nested, in `Type`,
constructor fields neither propositions nor functions), `deriving SmtDatatype` adds
* `T.smtTag : T → Nat`, the constructor index,
* `T.smtSel_C_i : T → τ`, field `i` of constructor `C` (the projection `x.(i+1)` for a structure;
  otherwise a `match`, `default` on other constructors, or the argument itself if `τ = T`),
* `instance [SizeOf α] [Inhabited α] … : SmtDatatype (T α …)`: constructors in declaration order
  with rank `sizeOf` on every field; exhaustiveness by `cases`, disjointness by `smtTag`
  (`TagsOk.disjoint`), the selector law by `rfl`, and the rank law by `C.sizeOf_spec` and
  `omega`.

A multi-constructor `T` needs `Inhabited τ` for each field type `τ` other than `T` and the
types of its mutual block (selector defaults); the handler derives `Inhabited` for the types of
the mutual block that have none (`deriving instance Inhabited for …`). Fields of type `Nat` (or
any other type without instance) are uninterpreted sorts for `by sundance`.

The declarations are generated as source text (names from the root namespace) and elaborated as
commands, with the deriving clause as their syntax reference.
-/

open Lean Elab Command Meta

namespace SundanceTactic

/-- One constructor: full name, short name, field type texts, and whether each field has type
`T α …`. -/
public structure SmtCtorInfo where
  name : Name
  short : String
  fields : Array String
  selfFields : Array Bool

meta def ppTypeText (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => o.set `pp.fullNames true |>.set `pp.universes false) <|
    ppExpr e
  return s!"({fmt.pretty 100000})"

/-- The parameter names and constructors of `T`; throws on unsupported types. -/
public meta def smtDatatypeInfo (indName : Name) : MetaM (Array Name × Array SmtCtorInfo) := do
  let ind ← getConstInfoInduct indName
  let fail (msg : MessageData) : MetaM Unit :=
    throwError "cannot derive `SmtDatatype` for `{.ofConstName indName}`: {msg}"
  if ind.numIndices != 0 then fail "indexed families are not supported"
  if ind.isNested then fail "nested inductives are not supported"
  let lvls := ind.levelParams.map fun _ => Level.zero
  let ty := ind.type.instantiateLevelParams ind.levelParams lvls
  forallTelescopeReducing ty fun params res => do
    unless res.isType do fail "the type must live in `Type`"
    let mut names := #[]
    for p in params do
      unless (← inferType p).isType do fail "parameters must be types `α : Type`"
      names := names.push (← p.fvarId!.getUserName)
    let self := mkAppN (.const indName lvls) params
    let mut ctors := #[]
    let mut needInh : Array (Name × Expr) := #[]
    for cn in ind.ctors do
      let cinfo ← getConstInfoCtor cn
      let cty ← instantiateForall (cinfo.type.instantiateLevelParams cinfo.levelParams lvls) params
      let (info, τs) ← forallTelescopeReducing cty fun xs _ => do
        let mut fields := #[]
        let mut selfs := #[]
        let mut τs := #[]
        for x in xs do
          let τ ← inferType x
          if ← isProp τ then fail m!"field of constructor `{.ofConstName cn}` is a proposition"
          if (← whnfR τ).isForall then
            fail m!"field of constructor `{.ofConstName cn}` is a function"
          if τ.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then
            fail m!"field types of constructor `{.ofConstName cn}` are dependent"
          unless (← inferType τ).isType do
            fail m!"field of constructor `{.ofConstName cn}` is not in `Type`"
          fields := fields.push (← ppTypeText τ)
          let isSelf ← isDefEq τ self
          selfs := selfs.push isSelf
          unless isSelf || τ.getAppFn.constName?.any ind.all.contains do τs := τs.push τ
        let info : SmtCtorInfo :=
          { name := privateToUserName cn, short := cn.getString!, fields := fields,
            selfFields := selfs }
        return (info, τs)
      ctors := ctors.push info
      needInh := needInh ++ τs.map (cn, ·)
    if ctors.isEmpty then fail "empty types are not supported"
    if ctors.size > 1 then
      let inhDecls ← params.mapM fun p => return (`inst, mkApp (.const ``Inhabited [1]) p)
      withLocalDeclsDND inhDecls fun _ => do
        for (cn, τ) in needInh do
          if (← synthInstance? (mkApp (.const ``Inhabited [1]) τ)).isNone then
            fail m!"field type `{τ}` of constructor `{.ofConstName cn}` has no `Inhabited` \
              instance"
    return (names, ctors)

/-- Whether `T α …` is `Inhabited` given `Inhabited α …`. -/
meta def hasInhabited (indName : Name) : MetaM Bool := do
  let ind ← getConstInfoInduct indName
  let lvls := ind.levelParams.map fun _ => Level.zero
  forallTelescopeReducing (ind.type.instantiateLevelParams ind.levelParams lvls) fun params _ => do
    let inhDecls ← params.mapM fun p => return (`inst, mkApp (.const ``Inhabited [1]) p)
    withLocalDeclsDND inhDecls fun _ => do
      let self := mkAppN (.const indName lvls) params
      return (← synthInstance? (mkApp (.const ``Inhabited [1]) self)).isSome

/-- `List.mem` proof for element `k`. -/
meta def memText (k : Nat) : String :=
  (List.range k).foldl (fun s _ => s!"List.mem_cons_of_mem _ ({s})") "List.mem_cons_self .."

/-- The generated commands for `T`; `pub` is whether the current scope is public. -/
meta def smtDatatypeCmds (indName : Name) (pub : Bool) : MetaM (Array String) := do
  let (params, ctors) ← smtDatatypeInfo indName
  let T := (privateToUserName indName).toString
  let expose :=
    if isPrivateName indName then "private " else if pub then "@[expose] " else ""
  let ps := params.map (·.toString)
  let selfTy := if ps.isEmpty then T else s!"({T} {" ".intercalate ps.toList})"
  let tyBinders := if ps.isEmpty then "" else s!"\{{" ".intercalate ps.toList} : Type} "
  let inhBinders := if ctors.size > 1 then
    " ".intercalate (ps.toList.map fun p => s!"[Inhabited {p}]") else ""
  let sizeBinders := " ".intercalate (ps.toList.map fun p => s!"[SizeOf {p}]")
  let args (n : Nat) (pre : String) : String :=
    " ".intercalate ((List.range n).map fun i => s!"{pre}{i}")
  let isStruct := isStructure (← getEnv) indName
  let mut cmds := #[]
  -- tag
  let tagAlts := ctors.toList.zipIdx.map fun (c, k) => s!"  | {c.name} .. => {k}"
  cmds := cmds.push
    s!"{expose}def _root_.{T}.smtTag {tyBinders}: {selfTy} → Nat\n{"\n".intercalate tagAlts}"
  -- selectors
  for c in ctors do
    for i in [0:c.fields.size] do
      let pat := s!"{c.name} " ++ " ".intercalate
        ((List.range c.fields.size).map fun k => if k == i then s!"a{k}" else "_")
      let dflt := if c.selfFields[i]! then "x" else "default"
      let other := if ctors.size > 1 then s!"\n  | _ => {dflt}" else ""
      let body := if isStruct then s!"x.{i + 1}" else s!"match x with\n  | {pat} => a{i}{other}"
      let sel := s!"{T}.smtSel_{c.short}_{i}"
      cmds := cmds.push
        s!"{expose}def _root_.{sel} {tyBinders}{inhBinders} (x : {selfTy}) : {c.fields[i]!} :=\
          \n  {body}"
  -- instance
  let ctorTexts := ctors.toList.map fun c =>
    let fields := ", ".intercalate (c.fields.toList.map fun t => s!"⟨{t}, sizeOf⟩")
    let conTy := " → ".intercalate (c.fields.toList ++ [selfTy])
    let sels := ", ".intercalate
      ((List.range c.fields.size).map (fun i =>
        s!"({T}.smtSel_{c.short}_{i} : {selfTy} → {c.fields[i]!})") ++ ["PUnit.unit"])
    s!"\{ fields := [{fields}], con := ({c.name} : {conTy}), sels := ({sels}) }"
  let exAlts := ctors.toList.zipIdx.map fun (c, k) =>
    let tup := ", ".intercalate ((List.range c.fields.size).map (s!"a{·}") ++ ["PUnit.unit"])
    s!"      | {c.short} {args c.fields.size "a"} => exact ⟨_, {memText k}, ({tup}), rfl⟩"
  let rfls := ", ".intercalate (ctors.toList.map (fun _ => "fun _ => rfl") ++ ["trivial"])
  let rankAlts := ctors.toList.map fun c =>
    if c.fields.isEmpty then "fun _ => trivial"
    else
      let pat := ", ".intercalate ((List.range c.fields.size).map (s!"a{·}") ++ ["_"])
      s!"fun ⟨{pat}⟩ => by
        simp only [LeanQbe.T.Examples.Sundance.Tactic.CtorV.app, List.map,
          LeanQbe.T.Examples.Sundance.Tactic.Curry.app,
          LeanQbe.T.Examples.Sundance.Tactic.RanksLt, {c.name}.sizeOf_spec]
        and_intros <;> first | trivial | omega"
  let rankTerm := ",\n       ".intercalate (rankAlts ++ ["trivial"])
  let instVis := if isPrivateName indName then "private " else ""
  cmds := cmds.push s!"{instVis}noncomputable instance {tyBinders}{sizeBinders} {inhBinders} :
    LeanQbe.T.Examples.Sundance.Tactic.SmtDatatype {selfTy} where
  ctors := [{",\n    ".intercalate ctorTexts}]
  laws := \{
    exhaustive := fun x => by
      cases x with
{"\n".intercalate exAlts}
    disjoint := LeanQbe.T.Examples.Sundance.Tactic.TagsOk.disjoint (tag := {T}.smtTag) (k := 0)
      ⟨{rfls}⟩
    selector := LeanQbe.T.Examples.Sundance.Tactic.CsAll.mem
      (P := fun c => ∀ xs, LeanQbe.T.Examples.Sundance.Tactic.Sels.app _ c.sels (c.app xs) = xs)
      ⟨{rfls}⟩
    rank := LeanQbe.T.Examples.Sundance.Tactic.CsAll.mem
      (P := fun c => ∀ xs,
        LeanQbe.T.Examples.Sundance.Tactic.RanksLt c.fields xs (sizeOf (c.app xs)))
      ⟨{rankTerm}⟩ }"
  return cmds

/-- `stx` with source info `info` everywhere. -/
meta partial def withInfo (info : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node info k (args.map (withInfo info))
  | .atom _ v => .atom info v
  | .ident _ raw n pre => .ident info raw n pre
  | s => s

meta def elabCmdText (txt : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command txt "<deriving SmtDatatype>" with
  | .ok stx => elabCommand (withInfo (SourceInfo.fromRef (← getRef)) stx)
  | .error e => throwError "deriving SmtDatatype: generated command does not parse: {e}\n{txt}"

meta def mkSmtDatatypeHandler (declNames : Array Name) : CommandElabM Bool := do
  unless ← declNames.allM fun n => return isInductiveCore (← getEnv) n do return false
  for n in declNames do discard <| liftTermElabM (smtDatatypeInfo n)
  -- `Inhabited` for the types of the mutual blocks (selector defaults), all at once
  let mut block : Array Name := #[]
  for n in declNames do
    for m in (← getConstInfoInduct n).all do
      unless block.contains m do block := block.push m
  let missing ← block.filterM fun n => return !(← liftTermElabM (hasInhabited n))
  unless missing.isEmpty do
    elabCmdText s!"deriving instance Inhabited for \
      {", ".intercalate (missing.toList.map fun n => (privateToUserName n).toString)}"
  for n in declNames do
    let pub := (← getScope).isPublic
    let cmds ← liftTermElabM (smtDatatypeCmds n pub)
    for c in cmds do elabCmdText c
  return true
where
  isInductiveCore (env : Environment) (n : Name) : Bool :=
    match env.find? n with
    | some (.inductInfo _) => true
    | _ => false

meta initialize
  registerDerivingHandler ``LeanQbe.T.Examples.Sundance.Tactic.SmtDatatype mkSmtDatatypeHandler

end SundanceTactic
