/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Tactic
meta import Lean.Elab.Tactic
meta import Lean.Meta.Sym.Simp
meta import Lean.Meta.Sym.Grind
meta import Lean.Meta.Tactic.Grind.Arith.Cutsat.Action
meta import Lean.Meta.Tactic.Grind.Arith.Cutsat.Model
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# `upd_nf`: Read-Over-Update Normal Form (`T5`)

Declarative `@[upd_nf]` `Sym.Simp` theorem set + kernel-sound `simproc`s + unified `SymM`
`lia`/`grind` side-condition discharger for normalizing reads over functional updates of:

1. **Records (`R1`)**:
   - `(r with f := v).f ↦ v`, `(r with f := v).g ↦ r.g` (`f ≠ g`),
   - `(S.set_f r v).f ↦ v`, `(S.set_f r v).g ↦ r.g` (including nested C0 record setters
     `Outer.set_b_q` and `let`-bound updated records),
   - constructor projections `(S.mk ...).f ↦ ...`.
   Each step builds an O(1) depth-1 abstracted `rfl` proof without running `isDefEq` on sibling
   fields.
2. **Record views (`R2`)**:
   - `π (S.set_f s v) ↦ π s` (and `π { s with f := v } ↦ π s`) for any `@[reducible]` record
     projection view (such as `FullHdr.cfg`) or any definition tagged `@[upd_nf_view]`, whenever
     `π` does not read `f`.
   - View-equality aliases (`abbrev R a b := π b = π a`, such as `FullHdr.CfgEq`) reduce directly
     (`h0.CfgEq (h.set_f v) ↦ h0.CfgEq h`).
3. **Tag-keyed bundles (`K`)**:
   - Literal-tag reads `(vs.set .tag₁ v) .tag₂` / `(vs.set .tag₁ v).get .tag₂` and field
     projections `(vs.set .tag₁ v).fld` reduce definitionally by constructor identity without
     enumerating tags.
   - Symbolic-tag reads `(vs.set t₁ v) t₂` are handled declaratively by `@[upd_nf]` rules (e.g.
     `ArrVals.get_set_self`, `ArrVals.get_set_ne`) with the `lia`/`grind` discharger.
4. **Lists and Arrays (`L1`/`L2`/`L3`)**:
   - `L1`: `(xs.set i v)[j] ↦ v` (when `i = j`), `(xs.set i v)[j] ↦ xs[j]` (when `i ≠ j`),
     `(xs.set i v)[j]?`, `(xs.set i v).getD j d`, `(xs.set i v).set j w ↦ xs.set j w` (when
     `i = j`), plus `Array.set` / `Array.setIfInBounds`.
   - `L2`: `List.length` (`set`, `append`, `drop`, `take` under `≤`/`≥`, `replicate`, `cons`,
     `nil`, `map`) and `Array.size` (`set`, `setIfInBounds`).
   - `L3`: `xs[i]?.getD d` and `xs.getD i d` reduce to `xs[i]` when `i < xs.length` (or `d` when
     `xs.length ≤ i`).

## Specification & Contract

* **Normalizer, not a closer ladder**: `upd_nf` only rewrites read-over-update redexes and never
  closes goals or introduces `if` terms. Closing is left to `rfl`, `lia`, `grind`, or `exact`.
* **Idempotent**: calling `upd_nf` on an already-normalized goal with no undecided redexes is a
  no-op.
* **Discharger**: uses the ambient `Grind.Goal` in `sym =>` mode (or a lazily initialized,
  spatial-pruned `Grind.Goal` in `TacticM`), supporting both `(discharger := lia)` (pure E-graph
  congruence + Cutsat linear arithmetic, zero E-matching/splits) and `(discharger := grind)`
  (default: bounded `grind` running Cutsat/CommRing/AC first plus 1 bounded E-matching/split round).
* **Diagnostics**: when no progress can be made because one or more read-over-update redexes have
  undischarged side conditions (e.g. `i ≠ j` or `i < xs.length`), `upd_nf` reports the exact
  redex, the exact undischarged conditions, `lia` countermodels (when available), and a hint.

## Tactic Forms (both `by` and `sym =>` modes)

* `upd_nf` / `upd_nf at h ⊢` / `upd_nf at *`
* `upd_nf (discharger := lia)` / `upd_nf (discharger := grind)`
* `upd_nf [extraRule₁, extraRule₂]`
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.UpdNf

/-! ## 1. Public Syntax, Attributes & Declarative Built-in Theorem Library -/

public section

/-- Register a theorem as a read-over-update rewrite rule for `upd_nf`. -/
syntax (name := Parser.Attr.upd_nf) "upd_nf" : attr

/-- Mark a record-projection view function for `upd_nf` rule `R2`. -/
syntax (name := Parser.Attr.upd_nf_view) "upd_nf_view" : attr

/-- Normalize read-over-update redexes (records, views, tag-keyed bundles, `List.set`,
`Array.set`, `getD`, `length`) in `TacticM` (`by` mode). -/
syntax (name := tacUpdNf)
  "upd_nf" (" (" "discharger" " := " ident ")")? (" [" ident,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

/-- Normalize read-over-update redexes in `sym =>` mode, reusing the ambient E-graph. -/
syntax (name := grindUpdNf)
  "upd_nf" (" (" "discharger" " := " ident ")")? (" [" ident,* "]")?
  (Lean.Parser.Tactic.location)? : grind

-- L1: List read-over-update (`getElem`, `getElem?`, `getD`, `set_set`)

theorem list_getElem_set_self {α : Type _} {l : List α} {i : Nat} {a : α}
    (h : i < (l.set i a).length) : (l.set i a)[i]'h = a :=
  List.getElem_set_self h

theorem list_getElem_set_eq {α : Type _} {l : List α} {i j : Nat} {a : α}
    (hij : i = j) (h : j < (l.set i a).length) : (l.set i a)[j]'h = a := by
  subst hij; exact List.getElem_set_self h

theorem list_getElem_set_ne {α : Type _} {l : List α} {i j : Nat} {a : α}
    (hne : i ≠ j) (hj : j < (l.set i a).length) :
    (l.set i a)[j]'hj = l[j]'(List.length_set ▸ hj) :=
  List.getElem_set_ne hne hj

theorem list_getElem?_set_self {α : Type _} {l : List α} {i : Nat} {a : α}
    (hi : i < l.length) : (l.set i a)[i]? = some a :=
  List.getElem?_set_self hi

theorem list_getElem?_set_eq {α : Type _} {l : List α} {i j : Nat} {a : α}
    (hij : i = j) (hi : i < l.length) : (l.set i a)[j]? = some a := by
  subst hij; exact List.getElem?_set_self hi

theorem list_getElem?_set_ne {α : Type _} {l : List α} {i j : Nat} {a : α}
    (hne : i ≠ j) : (l.set i a)[j]? = l[j]? :=
  List.getElem?_set_ne hne

theorem list_getD_set_self {α : Type _} {l : List α} {i : Nat} {a d : α}
    (hi : i < l.length) : (l.set i a).getD i d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

theorem list_getD_set_eq {α : Type _} {l : List α} {i j : Nat} {a d : α}
    (hij : i = j) (hi : i < l.length) : (l.set i a).getD j d = a := by
  subst hij; exact list_getD_set_self hi

theorem list_getD_set_ne {α : Type _} {l : List α} {i j : Nat} {a d : α}
    (hne : i ≠ j) : (l.set i a).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem list_set_set_self {α : Type _} {l : List α} {i : Nat} {a b : α} :
    (l.set i a).set i b = l.set i b :=
  List.set_set a

theorem list_set_set_eq {α : Type _} {l : List α} {i j : Nat} {a b : α}
    (hij : i = j) : (l.set i a).set j b = l.set j b := by
  subst hij; exact List.set_set a

-- L2: List lengths

theorem list_length_set {α : Type _} {l : List α} {i : Nat} {a : α} :
    (l.set i a).length = l.length :=
  List.length_set

theorem list_length_append {α : Type _} {xs ys : List α} :
    (xs ++ ys).length = xs.length + ys.length :=
  List.length_append

theorem list_length_drop {α : Type _} {n : Nat} {l : List α} :
    (l.drop n).length = l.length - n :=
  List.length_drop

theorem list_length_take_of_le {α : Type _} {n : Nat} {l : List α}
    (h : n ≤ l.length) : (l.take n).length = n := by
  rw [List.length_take]; exact Nat.min_eq_left h

theorem list_length_take_of_ge {α : Type _} {n : Nat} {l : List α}
    (h : l.length ≤ n) : (l.take n).length = l.length := by
  rw [List.length_take]; exact Nat.min_eq_right h

theorem list_length_replicate {α : Type _} {n : Nat} {a : α} :
    (List.replicate n a).length = n :=
  List.length_replicate

theorem list_length_cons {α : Type _} {a : α} {l : List α} :
    (a :: l).length = l.length + 1 :=
  List.length_cons

theorem list_length_nil {α : Type _} :
    ([] : List α).length = 0 :=
  List.length_nil

theorem list_length_map {α β : Type _} {f : α → β} {l : List α} :
    (l.map f).length = l.length :=
  List.length_map f

-- L3: Total reads (`Option.getD` + `getElem?` / `List.getD`)

theorem option_getD_some {α : Type _} {a d : α} :
    (some a).getD d = a := rfl

theorem option_getD_none {α : Type _} {d : α} :
    (none : Option α).getD d = d := rfl

theorem list_getElem?_getD_of_lt {α : Type _} {l : List α} {i : Nat} {d : α}
    (hi : i < l.length) : (l[i]?).getD d = l[i]'hi := by
  rw [List.getElem?_eq_getElem hi]; rfl

theorem list_getElem?_getD_of_le {α : Type _} {l : List α} {i : Nat} {d : α}
    (hi : l.length ≤ i) : (l[i]?).getD d = d := by
  rw [List.getElem?_eq_none hi]; rfl

theorem list_getD_of_lt {α : Type _} {l : List α} {i : Nat} {d : α}
    (hi : i < l.length) : l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem list_getD_of_le {α : Type _} {l : List α} {i : Nat} {d : α}
    (hi : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

-- Array read-over-update (`Array.set`, `Array.setIfInBounds`, `Array.size`)

theorem array_size_set {α : Type _} {xs : Array α} {i : Nat} {v : α}
    (h : i < xs.size) : (xs.set i v h).size = xs.size :=
  Array.size_set h

theorem array_size_setIfInBounds {α : Type _} {xs : Array α} {i : Nat} {v : α} :
    (xs.setIfInBounds i v).size = xs.size :=
  Array.size_setIfInBounds

theorem array_getElem_set_self {α : Type _} {xs : Array α} {i : Nat} {v : α}
    (hi : i < xs.size) (h : i < (xs.set i v hi).size) :
    (xs.set i v hi)[i]'h = v :=
  Array.getElem_set_self hi

theorem array_getElem_set_eq {α : Type _} {xs : Array α} {i j : Nat} {v : α}
    (hij : i = j) (hi : i < xs.size) (h : j < (xs.set i v hi).size) :
    (xs.set i v hi)[j]'h = v := by
  subst hij; exact Array.getElem_set_self hi

theorem array_getElem_set_ne {α : Type _} {xs : Array α} {i j : Nat} {v : α}
    (hne : i ≠ j) (hi : i < xs.size) (hj : j < (xs.set i v hi).size) :
    (xs.set i v hi)[j]'hj = xs[j]'(Array.size_set hi ▸ hj) :=
  Array.getElem_set_ne hi (Array.size_set hi ▸ hj) hne

theorem array_getElem_setIfInBounds_self {α : Type _} {xs : Array α} {i : Nat} {v : α}
    (h : i < (xs.setIfInBounds i v).size) :
    (xs.setIfInBounds i v)[i]'h = v :=
  Array.getElem_setIfInBounds_self (by simpa using h)

theorem array_getElem_setIfInBounds_eq {α : Type _} {xs : Array α} {i j : Nat} {v : α}
    (hij : i = j) (h : j < (xs.setIfInBounds i v).size) :
    (xs.setIfInBounds i v)[j]'h = v := by
  subst hij; exact array_getElem_setIfInBounds_self h

theorem array_getElem_setIfInBounds_ne {α : Type _} {xs : Array α} {i j : Nat} {v : α}
    (hne : i ≠ j) (hj : j < (xs.setIfInBounds i v).size) :
    (xs.setIfInBounds i v)[j]'hj = xs[j]'(Array.size_setIfInBounds ▸ hj) :=
  Array.getElem_setIfInBounds_ne (by simpa using hj) hne

theorem array_set_set_self {α : Type _} {xs : Array α} {i : Nat} {a b : α}
    (h1 : i < xs.size) (h2 : i < (xs.set i a h1).size) :
    (xs.set i a h1).set i b h2 = xs.set i b h1 :=
  Array.set_set a h1

theorem array_set_set_eq {α : Type _} {xs : Array α} {i j : Nat} {a b : α}
    (hij : i = j) (h1 : i < xs.size) (h2 : j < (xs.set i a h1).size) :
    (xs.set i a h1).set j b h2 = xs.set j b (hij ▸ h1) := by
  subst hij; exact Array.set_set a h1

end

/-! ## 2. Meta Infrastructure: Options, Attributes, Simprocs & Unified `lia`/`grind` Discharger -/

meta section

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

/-- Discharger selection for `upd_nf`: `"grind"` (default) or `"lia"`. -/
register_option upd_nf.discharger : String := {
  defValue := "grind"
  descr := "Default side-condition discharger for `upd_nf`: \"grind\" or \"lia\"."
}

/-- If `true`, `upd_nf` fails even after partial progress whenever any read-over-update redex
remains undecided. -/
register_option upd_nf.strict : Bool := {
  defValue := false
  descr := "If true, `upd_nf` fails whenever any read-over-update redex remains undecided."
}

initialize registerTraceClass `upd_nf

/-- Declarative `Sym.Simp` theorem set for `upd_nf` read-over-update normalization. -/
initialize updNfExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `upd_nf
    "Declarative Sym.Simp theorem set for `upd_nf` read-over-update normalization"

/-- Persistent registry of user-declared record views `π : S → V` for `upd_nf` rule `R2`. -/
initialize updNfViewExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (fun s arr => arr.foldl (fun s n => s.insert n) s) {}
    addEntryFn := fun s n => s.insert n
  }

initialize registerBuiltinAttribute {
  name := `upd_nf_view
  descr := "Mark a record-projection view function for `upd_nf` rule R2 (`π (S.set_f s v) = π s`)"
  add := fun declName _ kind => do
    if kind != .global then
      throwError "@[upd_nf_view] must be a global attribute"
    let env ← getEnv
    unless env.find? declName |>.isSome do
      throwError "@[upd_nf_view]: unknown declaration `{declName}`"
    modifyEnv fun env => updNfViewExt.addEntry env declName
}

private initialize baseUpdNfThmsRef : IO.Ref (Option (Array Sym.Simp.Theorem)) ← IO.mkRef none

private def getBaseUpdNfTheorems : MetaM (Array Sym.Simp.Theorem) := do
  if let some thms ← baseUpdNfThmsRef.get then return thms
  let decls : Array Name := #[
    ``list_getElem_set_self, ``list_getElem_set_eq, ``list_getElem_set_ne,
    ``list_getElem?_set_self, ``list_getElem?_set_eq, ``list_getElem?_set_ne,
    ``list_getD_set_self, ``list_getD_set_eq, ``list_getD_set_ne,
    ``list_set_set_self, ``list_set_set_eq,
    ``list_length_set, ``list_length_append, ``list_length_drop,
    ``list_length_take_of_le, ``list_length_take_of_ge,
    ``list_length_replicate, ``list_length_cons, ``list_length_nil, ``list_length_map,
    ``option_getD_some, ``option_getD_none,
    ``list_getElem?_getD_of_lt, ``list_getElem?_getD_of_le,
    ``list_getD_of_lt, ``list_getD_of_le,
    ``array_size_set, ``array_size_setIfInBounds,
    ``array_getElem_set_self, ``array_getElem_set_eq, ``array_getElem_set_ne,
    ``array_getElem_setIfInBounds_self, ``array_getElem_setIfInBounds_eq,
    ``array_getElem_setIfInBounds_ne,
    ``array_set_set_self, ``array_set_set_eq
  ]
  let mut out : Array Sym.Simp.Theorem := #[]
  for d in decls do
    out := out.push (← Sym.Simp.mkTheoremFromDecl d)
  baseUpdNfThmsRef.set (some out)
  return out

/-- Selected side-condition discharger for `upd_nf`. -/
private inductive DischargerMode where
  | lia
  | grind
  deriving BEq, Inhabited

/-- Record of a read-over-update redex whose side condition(s) could not be discharged. -/
private structure UndecidedRedex where
  redex : Expr
  conditions : Array Expr
  models : Array (Expr × Array (Expr × Rat))
  hint : String

/-- Per-invocation mutable state for `upd_nf` (discharger memoization + undecided diagnostics). -/
private structure UpdNfRunState where
  goalRef : IO.Ref (Option Meta.Grind.Goal)
  memoRef : IO.Ref (Std.HashMap Expr Sym.Simp.DischargeResult)
  modelRef : IO.Ref (Std.HashMap Expr (Array (Expr × Rat)))
  undecidedRef : IO.Ref (Array UndecidedRedex)
  undecidedSeenRef : IO.Ref (Std.HashSet Expr)
  baseLCtx : LocalContext
  baseInsts : LocalInstances
  mode : DischargerMode

private def isConstructorVal (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm _ =>
    match env.find? nm with
    | some (.ctorInfo _) => true
    | _ => false
  | _ => false

private def viewRecordProj? (env : Environment) (e : Expr) :
    Option (Name × Nat × Expr × (Expr → Expr)) :=
  match e with
  | .proj sName idx t =>
    if FC.isRecordStruct env sName then some (sName, idx, t, fun t' => .proj sName idx t')
    else none
  | _ =>
    match e.getAppFn with
    | .const fnName _ =>
      match env.getProjectionFnInfo? fnName with
      | some info =>
        match env.find? info.ctorName with
        | some (.ctorInfo ci) =>
          let sName := ci.induct
          if e.getAppNumArgs == info.numParams + 1 && FC.isRecordStruct env sName then
            let fn := e.appFn!
            some (sName, info.i, e.appArg!, fun t' => mkApp fn t')
          else none
        | _ => none
      | none => none
    | _ => none

private partial def sameProjChain (env : Environment) (a b : Expr) : Bool :=
  if a == b then true
  else match viewRecordProj? env a, viewRecordProj? env b with
    | some (s1, i1, t1, _), some (s2, i2, t2, _) =>
      s1 == s2 && i1 == i2 && sameProjChain env t1 t2
    | _, _ => false

private def mkProjCongrPf (mkProj : Expr → Expr) (a b h : Expr) : MetaM Expr := do
  let aTy ← inferType a
  let pa := mkProj a
  let pTy ← inferType pa
  let uA ← getLevel aTy
  let uP ← getLevel pTy
  let motive := mkLambda `x .default aTy (mkApp3 (mkConst ``Eq [uP]) pTy pa (mkProj (mkBVar 0)))
  let refl := mkApp2 (mkConst ``Eq.refl [uP]) pTy pa
  return mkApp6 (mkConst ``Eq.ndrec [Level.zero, uA]) aTy a motive refl b h

/-- Unfold `cur` up to `steps` times, reducing matcher applications on constructor discriminants
(so tag-keyed setters like `ArrVals.set s .arena v` reduce to `{ s with arena := v }`!). -/
private def unfoldToRecordCtor? (env : Environment) (sName : Name) (cur0 : Expr)
    (steps : Nat := 12) : MetaM (Option (Array Expr × ConstructorVal)) := do
  let mut cur := cur0
  for _ in [:steps] do
    if let .const cName _ := cur.getAppFn then
      if let some (.ctorInfo ci) := env.find? cName then
        let cArgs := cur.getAppArgs
        if ci.induct == sName && cArgs.size == ci.numParams + ci.numFields then
          return some (cArgs, ci)
        return none
    match ← reduceMatcher? cur with
    | .reduced e' =>
      cur := e'.headBeta
      continue
    | _ => pure ()
    match ← withDefault (unfoldDefinition? cur) with
    | some cur' => cur := cur'.headBeta
    | none => return none
  return none

/-- Depth-1 proof-producing record projection reduction `mkProj t = val` supporting:
* constructor applications `S.mk ...` (including `{ r with f := v }`),
* C0 / user setters `S.set_f r v` and nested setters `Outer.set_b_q r v`,
* tag-keyed setters `ArrVals.set vs .tag v` (keeps constructor-headed tag arguments unabstracted
  so `match` on the literal tag reduces!),
* `let`-bound local definitions (`let h' := h.set_f v`).
Never runs `isDefEq` on sibling field values. -/
private partial def reduceProjStepUpd? (sName : Name) (projIdx : Nat) (mkProj : Expr → Expr)
    (t : Expr) (letFuel : Nat := 8) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  if let .letE _ _ val body _ := t then
    if letFuel == 0 then return none
    let tZeta := body.instantiate1 val
    let some (res, pf) ← reduceProjStepUpd? sName projIdx mkProj tZeta (letFuel - 1) | return none
    let eqTy ← mkEq (mkProj t) res
    return some (res, ← mkExpectedTypeHint pf eqTy)
  if t.isFVar then
    if letFuel == 0 then return none
    let decl ← t.fvarId!.getDecl
    let some val := decl.value? | return none
    let some (res, pf) ← reduceProjStepUpd? sName projIdx mkProj val (letFuel - 1) | return none
    let eqTy ← mkEq (mkProj t) res
    return some (res, ← mkExpectedTypeHint pf eqTy)
  let fn := t.getAppFn
  let .const fnName _ := fn | return none
  let args := t.getAppArgs
  if let some (.ctorInfo ci) := env.find? fnName then
    if ci.induct == sName && args.size == ci.numParams + ci.numFields &&
        projIdx < ci.numFields then
      let fi := ci.numParams + projIdx
      let fv := args[fi]!
      let fTy ← inferType fv
      let pf ← withLocalDeclD `vVar fTy fun vVar => do
        let tAbs := mkAppN fn (args.set! fi vVar)
        let stepEq ← mkEq (mkProj tAbs) vVar
        let stepTy ← mkForallFVars #[vVar] stepEq
        let stepPf ← mkLambdaFVars #[vVar] (← mkEqRefl vVar)
        return mkApp (mkLambda `step .default stepTy (mkApp (mkBVar 0) fv)) stepPf
      return some (fv, pf)
    return none
  let rec abstractArgs (i : Nat) (fnTy : Expr) (mixed absVars absArgs : Array Expr) :
      MetaM (Option (Expr × Expr)) := do
    if h : i < args.size then
      let .forallE n dom body _ ← whnfR fnTy | return none
      let arg := args[i]
      -- Keep types, proofs, dependent args, and constructor-headed tag literals unabstracted.
      let keepConcrete := body.hasLooseBVar 0 || (← isType arg) || (← isProof arg) ||
        isConstructorVal env arg
      if !keepConcrete then
        withLocalDeclD n dom fun v =>
          abstractArgs (i + 1) body (mixed.push v) (absVars.push v) (absArgs.push arg)
      else
        abstractArgs (i + 1) (body.instantiate1 arg) (mixed.push arg) absVars absArgs
    else
      let tAbs := mkAppN fn mixed
      let some (cArgs, ci) ← unfoldToRecordCtor? env sName tAbs | return none
      unless projIdx < ci.numFields do return none
      let rhsAbs0 := cArgs[ci.numParams + projIdx]!
      let rhsAbs1 ← match rhsAbs0 with
        | .proj pName pIdx x =>
          if pName == sName && pIdx == projIdx then
            if ← withNewMCtxDepth (isDefEq (← inferType x) (← inferType tAbs)) then
              pure (mkProj x)
            else
              pure rhsAbs0
          else pure rhsAbs0
        | _ => pure rhsAbs0
      let rhsAbs ← Sym.foldProjs rhsAbs1
      let stepEq ← mkEq (mkProj tAbs) rhsAbs
      let stepTy ← mkForallFVars absVars stepEq
      let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
      let pf := mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
      let val := rhsAbs.replaceFVars absVars absArgs
      return some (val, pf)
  abstractArgs 0 (← inferType fn) #[] #[] #[]

/-- Reduce a chain of record projections over updates/constructors/`let`-bound updates. -/
public partial def reduceProjChainUpd? (e : Expr) (fuel : Nat := 128) :
    MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  let env ← getEnv
  let some (sName, projIdx, target, mkProj) := viewRecordProj? env e | return none
  let (t, hTarget?) ← match ← reduceProjChainUpd? target (fuel - 1) with
    | some (t', ht) => pure (t', some (← mkProjCongrPf mkProj target t' ht))
    | none => pure (target, none)
  if t.isMVar then
    return hTarget?.map fun h => (mkProj t, h)
  match ← reduceProjStepUpd? sName projIdx mkProj t with
  | some (val1, hStep) =>
    let h1 ← match hTarget? with
      | some ht => mkEqTrans ht hStep
      | none => pure hStep
    match ← reduceProjChainUpd? val1 (fuel - 1) with
    | some (val2, h2) => return some (val2, ← mkEqTrans h1 h2)
    | none => return some (val1, h1)
  | none =>
    return hTarget?.map fun h => (mkProj t, h)

/-- `R1` simproc: record field read-over-update (`(r with f := v).g`, `(S.set_f r v).g`,
`(vs.set .tag v).fld`, nested setters, `let`-bound updated records). -/
private def simprocRecordProj : Sym.Simp.Simproc := fun e => do
  let some (val, pf) ← reduceProjChainUpd? e | return .rfl
  let val ← Sym.shareCommonWithoutChecks (← Sym.foldProjs val)
  if e == val then return .rfl
  return .step val pf

/-- Check whether `fnName` is a record view (`@[upd_nf_view]` or `@[reducible]` 1-arg function
whose body is a record constructor applied to projection chains on its argument). -/
private def isRecordViewFn? (env : Environment) (fnName : Name) : MetaM Bool := do
  if updNfViewExt.getState env |>.contains fnName then
    return true
  unless ← isReducible fnName do return false
  let some (.defnInfo di) := env.find? fnName | return false
  let .lam _ dom body _ := di.value | return false
  let some sName := dom.getAppFn.constName? | return false
  unless FC.isRecordStruct env sName do return false
  let some (.ctorInfo ci) := body.getAppFn.constName?.bind env.find? | return false
  return FC.isRecordStruct env ci.induct

/-- Find the underlying record argument `base` of a single record update step `t` (setter,
tag setter, `{ s with f := v }` constructor, or `let`-bound update). -/
private partial def findUpdateBase? (env : Environment) (sName : Name) (t : Expr)
    (letFuel : Nat := 8) : MetaM (Option (Expr × Expr)) := do
  if let .letE _ _ val body _ := t then
    if letFuel == 0 then return none
    return ← findUpdateBase? env sName (body.instantiate1 val) (letFuel - 1)
  if t.isFVar then
    if letFuel == 0 then return none
    let decl ← t.fvarId!.getDecl
    let some val := decl.value? | return none
    return ← findUpdateBase? env sName val (letFuel - 1)
  let fn := t.getAppFn
  let .const fnName _ := fn | return none
  let args := t.getAppArgs
  if let some (.ctorInfo ci) := env.find? fnName then
    if ci.induct == sName && args.size == ci.numParams + ci.numFields then
      for j in [:ci.numFields] do
        if let some (pS, pIdx, base, _) := viewRecordProj? env args[ci.numParams + j]! then
          if pS == sName && pIdx == j then
            return some (t, base)
    return none
  for arg in args do
    let argTy ← whnfR (← inferType arg)
    if argTy.getAppFn.constName? == some sName then
      return some (t, arg)
  return none

/-- Given `viewAppFn : S → V` and an update term `t : S` with candidate base `base : S`, check
definitionally (via abstracted variables + O(depth) projection reduction) whether
`viewAppFn t = viewAppFn base`. Returns `(viewAppFn base, pf)` with an O(1) abstracted proof. -/
private def checkViewPreserved? (viewAppFn : Expr) (sName : Name)
    (origT tUnfolded base : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let sTy ← inferType base
  let fn := tUnfolded.getAppFn
  let args := tUnfolded.getAppArgs
  withLocalDeclD `sVar sTy fun sVar => do
    let rec abstractSetterArgs (i : Nat) (fnTy : Expr) (mixed absVars absArgs : Array Expr) :
        MetaM (Option (Expr × Expr)) := do
      if h : i < args.size then
        let .forallE n dom body _ ← whnfR fnTy | return none
        let arg := args[i]
        if arg == base then
          abstractSetterArgs (i + 1) (body.instantiate1 sVar) (mixed.push sVar) absVars absArgs
        else if let some (pS, _, pBase, mkP) := viewRecordProj? env arg then
          if pS == sName && pBase == base then
            let argAbs := mkP sVar
            abstractSetterArgs (i + 1) (body.instantiate1 argAbs)
              (mixed.push argAbs) absVars absArgs
          else if !body.hasLooseBVar 0 && !(← isType arg) && !(← isProof arg) &&
              !isConstructorVal env arg then
            withLocalDeclD n dom fun v =>
              abstractSetterArgs (i + 1) body (mixed.push v) (absVars.push v) (absArgs.push arg)
          else
            abstractSetterArgs (i + 1) (body.instantiate1 arg) (mixed.push arg) absVars absArgs
        else if !body.hasLooseBVar 0 && !(← isType arg) && !(← isProof arg) &&
            !isConstructorVal env arg then
          withLocalDeclD n dom fun v =>
            abstractSetterArgs (i + 1) body (mixed.push v) (absVars.push v) (absArgs.push arg)
        else
          abstractSetterArgs (i + 1) (body.instantiate1 arg) (mixed.push arg) absVars absArgs
      else
        let tAbs := mkAppN fn mixed
        let some _ ← unfoldToRecordCtor? env sName tAbs | return none
        let lhsAbs := mkApp viewAppFn tAbs
        let rhsAbs := mkApp viewAppFn sVar
        let some lhsUnf ← withDefault (unfoldDefinition? lhsAbs) | return none
        let some rhsUnf ← withDefault (unfoldDefinition? rhsAbs) | return none
        let lhsUnf := lhsUnf.headBeta
        let rhsUnf := rhsUnf.headBeta
        let lFn := lhsUnf.getAppFn
        let rFn := rhsUnf.getAppFn
        unless lFn == rFn do return none
        let lArgs := lhsUnf.getAppArgs
        let rArgs := rhsUnf.getAppArgs
        unless lArgs.size == rArgs.size do return none
        for j in [:lArgs.size] do
          let la := lArgs[j]!
          let ra := rArgs[j]!
          if la == ra then continue
          let la' := match ← reduceProjChainUpd? la with
            | some (x, _) => x
            | none => la
          let ra' := match ← reduceProjChainUpd? ra with
            | some (x, _) => x
            | none => ra
          unless sameProjChain env la' ra' do return none
        let stepEq ← mkEq lhsAbs rhsAbs
        let stepTy ← mkForallFVars absVars stepEq
        let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
        let pf0 := mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
        let res := mkApp viewAppFn base
        let pf ← if origT == tUnfolded then pure pf0
          else mkExpectedTypeHint pf0 (← mkEq (mkApp viewAppFn origT) res)
        return some (res, pf)
    abstractSetterArgs 0 (← inferType fn) #[] #[sVar] #[base]

/-- Try reducing a direct view application `π t` by one update step,
returning `(base, π base, pf)`. -/
private def reduceDirectViewApp? (env : Environment) (viewExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  unless viewExpr.isApp do return none
  let some fnName := viewExpr.getAppFn.constName? | return none
  unless ← isRecordViewFn? env fnName do return none
  let t := viewExpr.appArg!
  let tTy ← whnfR (← inferType t)
  let some sName := tTy.getAppFn.constName? | return none
  unless FC.isRecordStruct env sName do return none
  let some (tUnf, base) ← findUpdateBase? env sName t | return none
  let some (res, pf) ← checkViewPreserved? viewExpr.appFn! sName t tUnf base | return none
  return some (base, res, pf)

/-- Reduce a record view `π t` (`R2`) or view-equality alias `R a b` (`FullHdr.CfgEq h h'`). -/
public def reduceViewUpd? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let fn := e.getAppFn
  let some fnName := fn.constName? | return none
  -- Case A: direct view application `π t`.
  if let some (_, res, pf) ← reduceDirectViewApp? env e then
    return some (res, pf)
  -- Case B: `@[reducible]` view-equality alias (e.g. `FullHdr.CfgEq h h' := h'.cfg = h.cfg`).
  if (← isReducible fnName) && e.getAppNumArgs == 2 then
    let a := e.getArg! 0
    let b := e.getArg! 1
    let some (.defnInfo di) := env.find? fnName | return none
    if di.levelParams.isEmpty then
      let some unf ← withDefault (unfoldDefinition? e) | return none
      if let some (_, lhs, rhs) := unf.headBeta.eq? then
        let lhsRed? ← reduceDirectViewApp? env lhs
        let rhsRed? ← reduceDirectViewApp? env rhs
        let mut a' := a
        let mut b' := b
        let mut hLhs? : Option Expr := none
        let mut hRhs? : Option Expr := none
        if let some (base, _, pf) := lhsRed? then
          if lhs.appArg! == b then
            b' := base; hLhs? := some pf
          else if lhs.appArg! == a then
            a' := base; hLhs? := some pf
        if let some (base, _, pf) := rhsRed? then
          if rhs.appArg! == b && b' == b then
            b' := base; hRhs? := some pf
          else if rhs.appArg! == a && a' == a then
            a' := base; hRhs? := some pf
        if hLhs?.isSome || hRhs?.isSome then
          let res := mkApp2 e.appFn!.appFn! a' b'
          let tyLhs ← inferType lhs
          let eqC := mkApp (mkConst ``Eq [← getLevel tyLhs]) tyLhs
          let pfUnf ← match hLhs?, hRhs? with
            | some hl, some hr => mkCongr (← mkCongrArg eqC hl) hr
            | some hl, none => mkCongrFun (← mkCongrArg eqC hl) rhs
            | none, some hr => mkCongrArg (mkApp eqC lhs) hr
            | none, none => mkEqRefl unf
          let pf ← mkExpectedTypeHint pfUnf (← mkEq e res)
          return some (res, pf)
  return none

/-- `R2` simproc: record view preservation (`FullHdr.cfg (h.set_f v) ↦ h.cfg`,
`h0.CfgEq (h.set_f v) ↦ h0.CfgEq h`, and `@[upd_nf_view]` views). -/
private def simprocRecordView : Sym.Simp.Simproc := fun e => do
  let some (val, pf) ← reduceViewUpd? e | return .rfl
  let val ← Sym.shareCommonWithoutChecks (← Sym.foldProjs val)
  if e == val then return .rfl
  return .step val pf

/-- `K` simproc: literal tag-keyed read-over-update `(vs.set .tag₁ v) .tag₂ ↦ v` (if same tag)
or `vs .tag₂` (if distinct tags), for any tag-keyed record bundle (such as `ArrVals`). -/
public def reduceTagKeyedUpd? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  unless e.isApp && e.appFn!.isApp do return none
  let tag2 := e.appArg!
  unless isConstructorVal env tag2 do return none
  let getFn := e.appFn!.appFn!
  let some getFnName := getFn.constName? | return none
  let some (.defnInfo _) := env.find? getFnName | return none
  let recVal := e.appFn!.appArg!
  let recTy ← whnfR (← inferType recVal)
  let some sName := recTy.getAppFn.constName? | return none
  unless FC.isRecordStruct env sName do return none
  let some (tUnf, base) ← findUpdateBase? env sName recVal | return none
  let setFn := tUnf.getAppFn
  let setArgs := tUnf.getAppArgs
  withLocalDeclD `sVar recTy fun sVar => do
    let rec abstractSet (i : Nat) (fnTy : Expr) (mixed absVars absArgs : Array Expr) :
        MetaM (Option (Expr × Expr)) := do
      if h : i < setArgs.size then
        let .forallE n dom body _ ← whnfR fnTy | return none
        let arg := setArgs[i]
        if arg == base then
          abstractSet (i + 1) (body.instantiate1 sVar) (mixed.push sVar) absVars absArgs
        else if !body.hasLooseBVar 0 && !(← isType arg) && !(← isProof arg) &&
            !isConstructorVal env arg then
          withLocalDeclD n dom fun v =>
            abstractSet (i + 1) body (mixed.push v) (absVars.push v) (absArgs.push arg)
        else
          abstractSet (i + 1) (body.instantiate1 arg) (mixed.push arg) absVars absArgs
      else
        let tAbs := mkAppN setFn mixed
        let lhsAbs := mkApp2 getFn tAbs tag2
        let some lhsUnf0 ← withDefault (unfoldDefinition? lhsAbs) | return none
        let mut lhsCur := lhsUnf0.headBeta
        for _ in [:8] do
          match ← reduceMatcher? lhsCur with
          | .reduced e' => lhsCur := e'.headBeta
          | _ => break
        let some (lhsRed, _) ← reduceProjChainUpd? lhsCur | return none
        let rhsAbs? ← do
          if absVars.any (fun v => v == lhsRed && v != sVar) then
            pure (some lhsRed)
          else
            let baseRead := mkApp2 getFn sVar tag2
            let some baseUnf0 ← withDefault (unfoldDefinition? baseRead) | return none
            let mut baseCur := baseUnf0.headBeta
            for _ in [:8] do
              match ← reduceMatcher? baseCur with
              | .reduced e' => baseCur := e'.headBeta
              | _ => break
            if sameProjChain env lhsRed baseCur then
              pure (some baseRead)
            else
              pure none
        let some rhsAbs := rhsAbs? | return none
        let stepEq ← mkEq lhsAbs rhsAbs
        let stepTy ← mkForallFVars absVars stepEq
        let stepPf ← mkLambdaFVars absVars (← mkEqRefl rhsAbs)
        let pf0 := mkApp (mkLambda `step .default stepTy (mkAppN (mkBVar 0) absArgs)) stepPf
        let res := rhsAbs.replaceFVars absVars absArgs
        let pf ← if recVal == tUnf then pure pf0
          else mkExpectedTypeHint pf0 (← mkEq e res)
        return some (res, pf)
    abstractSet 0 (← inferType setFn) #[] #[sVar] #[base]

private def simprocTagKeyed : Sym.Simp.Simproc := fun e => do
  let some (val, pf) ← reduceTagKeyedUpd? e | return .rfl
  let val ← Sym.shareCommonWithoutChecks (← Sym.foldProjs val)
  if e == val then return .rfl
  return .step val pf

/-! ## 3. Unified `SymM` `lia` + `grind` Side-Condition Discharger -/

/-- Bounded `grind` config for speculative side-condition discharge (matches Lean's
`Elab.Tactic.Grind.defaultDischargerConfig`: Cutsat `lia` + CommRing + AC run first,
followed by at most 1 bounded E-matching/split round). -/
private def updNfGrindConfig (cfg : Lean.Grind.Config) : Lean.Grind.Config :=
  { cfg with ematch := 1, gen := 1, genLocal := 1, instances := 20 }

/-- Lazily build & internalize a spatial-pruned `Meta.Grind.Goal` for `TacticM` (`by` mode). -/
private def ensureGrindGoal (st : UpdNfRunState) :
    Meta.Grind.GrindM Meta.Grind.Goal := do
  if let some g ← st.goalRef.get then
    return g
  let g ← withLCtx st.baseLCtx st.baseInsts do
    let pm ← mkFreshExprMVarAt st.baseLCtx st.baseInsts (mkConst ``False)
    let g0 ← Meta.Grind.mkGoal pm.mvarId!
    Meta.Grind.GoalM.run' g0 (FC.internaliseDecls st.baseLCtx {})
  st.goalRef.set (some g)
  return g

/-- Run pure `SymM` `lia` (`Action.intros 0 >> Action.assertAll >> (Action.done <|> Action.lia)`)
on a speculative copy of `goal` to prove `prop`. Returns `.ok pf` on success, or `.error stuckGoal?`
on failure (for countermodel extraction). -/
private def runLiaDischarge (goal : Meta.Grind.Goal) (prop : Expr) :
    Meta.Grind.GrindM (Except (Option Meta.Grind.Goal) Expr) := do
  let savedIssues ← Sym.getIssues
  try
    let mvar ← mkFreshExprSyntheticOpaqueMVar prop
    let g0 := { goal with mvarId := mvar.mvarId! }
    let g1 ← Meta.Grind.processHypotheses g0
    let act : Meta.Grind.Action :=
      Meta.Grind.Action.intros 0 >> Meta.Grind.Action.assertAll >>
        (Meta.Grind.Action.done <|> Meta.Grind.Action.lia)
    match ← act.run g1 with
    | .closed _ =>
      return .ok (← instantiateMVars mvar)
    | .stuck gs =>
      return .error gs.head?
  finally
    modifyThe Sym.State fun s => { s with issues := savedIssues }

/-- Run bounded `grind` (`Meta.Grind.solve` with `updNfGrindConfig`) on a speculative copy of `goal`
to prove `prop`. Returns `.ok pf` on success, or `.error stuckGoal?` on failure. -/
private def runGrindDischarge (goal : Meta.Grind.Goal) (prop : Expr) :
    Meta.Grind.GrindM (Except (Option Meta.Grind.Goal) Expr) := do
  let savedIssues ← Sym.getIssues
  try
    let mvar ← mkFreshExprSyntheticOpaqueMVar prop
    let g0 := { goal with mvarId := mvar.mvarId! }
    let g1 ← Meta.Grind.processHypotheses g0
    let res ← withTheReader Meta.Grind.Context
        (fun ctx => { ctx with config := updNfGrindConfig ctx.config })
        (Meta.Grind.solve g1)
    match res with
    | none => return .ok (← instantiateMVars mvar)
    | some stuckG => return .error (some stuckG)
  finally
    modifyThe Sym.State fun s => { s with issues := savedIssues }

/-- Extract a concise integer countermodel from a stuck `Grind.Goal` via `Arith.Cutsat.mkModel`. -/
private def extractCountermodel (stuckG : Meta.Grind.Goal) : MetaM (Array (Expr × Rat)) := do
  try
    Meta.Grind.Arith.Cutsat.mkModel stuckG
  catch _ =>
    return #[]

/-- Build the `Sym.Simp.Discharger` backed by the ambient `Grind` state and `st.mode`
(`.lia` or `.grind`). Memoizes per-prop results and caches countermodels for diagnostics. -/
private def mkUpdNfDischarger (st : UpdNfRunState) (methods : Meta.Grind.MethodsRef)
    (ctx : Meta.Grind.Context) (gState : Meta.Grind.State) : Sym.Simp.Discharger := fun e => do
  let e ← Sym.instantiateMVarsS e
  if let some (_, a, b) := e.eq? then
    if a == b then
      return .solved (← mkEqRefl a) (contextDependent := false)
  let lctx ← getLCtx
  let inBase := lctx.size == st.baseLCtx.size
  if inBase then
    if let some cached := (← st.memoRef.get)[e]? then
      return cached
  if let some h := lctx.findDecl? fun d =>
      if !d.isImplementationDetail && d.type == e then some d.toExpr else none then
    let res := .solved h (contextDependent := true)
    if inBase then st.memoRef.modify (·.insert e res)
    return res
  let run : Meta.Grind.GrindM (Sym.Simp.DischargeResult × Option (Array (Expr × Rat))) := do
    let goal ← ensureGrindGoal st
    let r ← match st.mode with
      | .lia => runLiaDischarge goal e
      | .grind => runGrindDischarge goal e
    match r with
    | .ok pf => return (.solved pf (contextDependent := true), none)
    | .error stuckG? =>
      let model? ← match stuckG? with
        | some sg => some <$> extractCountermodel sg
        | none => pure none
      return (.failed (contextDependent := true), model?)
  let (res, model?) ← (run methods ctx).run' gState
  if inBase then
    st.memoRef.modify (·.insert e res)
    if let some m := model? then
      if !m.isEmpty then
        st.modelRef.modify (·.insert e m)
  return res

/-! ## 4. Generic Undecided Read-Over-Update Tracker & Diagnostic Formatter -/

/-- True when `c` is a trivially contradictory inequality `a ≠ a` (or `¬ a = a`), which should
never be reported as a missing side condition. -/
private def isTrivialFalseCond (c : Expr) : Bool :=
  if let some inner := c.not? then
    match inner.eq? with
    | some (_, a, b) => a == b
    | none => false
  else if c.isAppOfArity ``Ne 3 then
    c.getArg! 1 == c.getArg! 2
  else
    false

/-- Simplify `(xs.set i v).length` to `xs.length` inside a diagnostic condition so bounds
conditions are reported in canonical form (`i < xs.length` rather than duplicate
`i < (xs.set i v).length`). -/
private def normDiagLen (e : Expr) : Expr :=
  e.replace fun sub =>
    if sub.isAppOfArity ``List.length 2 then
      let inner := sub.appArg!
      if inner.isAppOfArity ``List.set 4 then
        some (mkApp sub.appFn! (inner.getArg! 1))
      else none
    else none

/-- Pretty-format `¬ (a = b)` as `a ≠ b` and normalize `(xs.set _ _).length` for diagnostics. -/
private def prettyCond (c : Expr) : MetaM Expr := do
  let c := normDiagLen c
  if let some inner := c.not? then
    if let some (_, a, b) := inner.eq? then
      return ← mkAppM ``Ne #[a, b]
  return c

/-- True for non-read normalization redexes (`set_set` collapse, `length_take`) where leaving the
term unchanged when keys are distinct/incomparable is normal rather than an undecided read. -/
private def isNonReadCollapse (e : Expr) : Bool :=
  e.isAppOfArity ``List.set 4 || e.isAppOfArity ``Array.set 5 ||
    e.isAppOfArity ``Array.setIfInBounds 4 || e.isAppOfArity ``List.length 2

private def hintForUndecided (e : Expr) (conds : Array Expr) : String :=
  let hasNe := conds.any fun c => c.isAppOf ``Ne || (c.not?.bind (·.eq?)).isSome
  let hasLt := conds.any fun c => c.isAppOf ``LT.lt || c.isAppOf ``LE.le
  if hasNe && hasLt then
    "prove index inequality (or equality + bounds), or case-split with `by_cases`"
  else if hasNe then
    "prove the index/key inequality (or equality), or case-split with `by_cases`"
  else if hasLt then
    "supply the bounds hypothesis (e.g. `i < xs.length`) in context"
  else
    let _ := e
    "add the missing side-condition hypothesis to the local context"

/-- Filter a Cutsat countermodel to terms occurring in `cond` (falling back to `redex`, then first
6 entries) so diagnostics show only relevant index/length assignments. -/
private def filterModel (redex cond : Expr) (m : Array (Expr × Rat)) :
    Array (Expr × Rat) :=
  let inCond := m.filter fun (k, _) => (cond.find? (· == k)).isSome
  if !inCond.isEmpty then inCond.extract 0 6
  else
    let inRedex := m.filter fun (k, _) => (redex.find? (· == k)).isSome
    if !inRedex.isEmpty then inRedex.extract 0 6 else m.extract 0 6

/-- Wrap `thms.rewrite d` so that whenever a read-over-update redex matches one or more
conditional `@[upd_nf]` rules whose side conditions all fail to discharge, the exact failed side
conditions and their Cutsat countermodels are recorded for diagnostics. Works generically for all
built-in (`List`, `Array`, `getD`) and user-registered (`@[upd_nf]`, `ArrVals`) rules. -/
private def rewriteTrackingUndecided (st : UpdNfRunState) (thms : Sym.Simp.Theorems)
    (d : Sym.Simp.Discharger) : Sym.Simp.Simproc := fun e => do
  let failedRef ← IO.mkRef (#[] : Array Expr)
  let trackingD : Sym.Simp.Discharger := fun cond => do
    let res ← d cond
    if res matches .failed _ then
      let cond' ← Sym.instantiateMVarsS cond
      unless isTrivialFalseCond cond' do
        failedRef.modify fun arr => if arr.contains cond' then arr else arr.push cond'
    return res
  let r ← thms.rewrite trackingD e
  if r.isRfl && !isNonReadCollapse e then
    let failed ← failedRef.get
    if !failed.isEmpty then
      let seen ← st.undecidedSeenRef.get
      unless seen.contains e do
        let modelMap ← st.modelRef.get
        let mut prettyConds := #[]
        let mut models := #[]
        for c in failed do
          let pc ← prettyCond c
          if prettyConds.contains pc then continue
          prettyConds := prettyConds.push pc
          if let some m := modelMap[c]? then
            let fm := filterModel e c m
            if !fm.isEmpty then
              models := models.push (pc, fm)
        if !prettyConds.isEmpty then
          st.undecidedSeenRef.modify (·.insert e)
          st.undecidedRef.modify (·.push {
            redex := e
            conditions := prettyConds
            models
            hint := hintForUndecided e prettyConds
          })
  return r

private def formatModel (m : Array (Expr × Rat)) : MessageData :=
  let parts := m.toList.map fun (k, v) => m!"{k} = {v}"
  MessageData.joinSep parts ", "

private def formatUndecidedMsg (mode : DischargerMode) (items : Array UndecidedRedex) :
    MessageData :=
  let solverName := match mode with | .lia => "lia" | .grind => "grind"
  let header := m!"upd_nf (discharger := {solverName}): {items.size} read-over-update redex(es) \
    left undecided:"
  let body := items.toList.map fun u =>
    let conds := MessageData.joinSep (u.conditions.toList.map fun c => m!"{c}") ", "
    let modelsMsg :=
      if u.models.isEmpty then m!""
      else
        let ms := u.models.toList.map fun (c, vals) =>
          m!"\n    countermodel for `{c}`: {formatModel vals}"
        MessageData.joinSep ms ""
    m!"\n  redex: {u.redex}\n  undischarged: {conds}{modelsMsg}\n  hint: {u.hint}"
  header ++ MessageData.joinSep body ""

/-! ## 5. Core `upd_nf` Simplifier Driver & Tactic Elaborators -/

private def resolveUpdNfTheorems (ids? : Option (Array (TSyntax `ident))) :
    TermElabM Sym.Simp.Theorems := do
  let mut thms ← updNfExt.getTheorems
  for thm in ← getBaseUpdNfTheorems do
    thms := thms.insert thm
  if let some ids := ids? then
    let lctx ← getLCtx
    for id in ids do
      if let some decl := lctx.findFromUserName? id.getId then
        thms := thms.insert (← Sym.Simp.mkTheoremFromExpr decl.toExpr)
      else
        let declName ← realizeGlobalConstNoOverload id
        for thm in ← Sym.Simp.mkTheoremsFromDecl declName do
          thms := thms.insert thm
  return thms

private def mkUpdNfMethods (st : UpdNfRunState) (thms : Sym.Simp.Theorems)
    (d : Sym.Simp.Discharger) : Sym.Simp.Methods :=
  let pre := simprocRecordProj <|> simprocRecordView <|> simprocTagKeyed
  let post :=
    simprocRecordProj >> simprocRecordView >> simprocTagKeyed >>
      rewriteTrackingUndecided st thms d
  { pre, post }

private def simpExprUpdNf (e : Expr) (methods : Sym.Simp.Methods) :
    Sym.SymM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  let eShared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e)
  match ← Sym.simp eShared methods with
  | .rfl _ _ => return none
  | .step e' pf _ _ =>
    if eShared == e' then return none
    return some (e', pf)

private def filterPresentUndecided (exprs : Array Expr) (items : Array UndecidedRedex) :
    Array UndecidedRedex :=
  items.filter fun u =>
    exprs.any fun e => (e.find? (fun sub => sub == u.redex)).isSome

private def parseDischargerMode (stx? : Option (TSyntax `ident)) :
    CoreM DischargerMode := do
  match stx? with
  | some id =>
    match id.getId with
    | `lia => return .lia
    | `grind => return .grind
    | other =>
      throwErrorAt id "upd_nf: unknown discharger `{other}` (expected `grind` or `lia`)"
  | none =>
    match upd_nf.discharger.get (← getOptions) with
    | "lia" => return .lia
    | "grind" => return .grind
    | other =>
      throwError "upd_nf: invalid option `upd_nf.discharger = \"{other}\"` \
        (expected \"grind\" or \"lia\")"

private def resolveLocFVarIds (loc : Location) : MetaM (Array FVarId × Bool) := do
  match loc with
  | .wildcard =>
    let lctx ← getLCtx
    let mut fvs := #[]
    for d in lctx do
      if !d.isImplementationDetail && (← isProp d.type) then
        fvs := fvs.push d.fvarId
    return (fvs, true)
  | .targets hyps tgt =>
    let lctx ← getLCtx
    let mut fvs := #[]
    for h in hyps do
      match lctx.findFromUserName? h.getId with
      | some d => fvs := fvs.push d.fvarId
      | none => throwErrorAt h "upd_nf: unknown hypothesis `{h}`"
    return (fvs, tgt)

/-- Run `upd_nf` on `mvarId` in `TacticM` (`by` mode), returning the updated `MVarId`. -/
private def runUpdNfTacticM (mvarId : MVarId) (mode : DischargerMode)
    (extraIds? : Option (Array (TSyntax `ident))) (loc : Location) : TermElabM MVarId := do
  let (fvarIds, simplifyTarget) ← mvarId.withContext (resolveLocFVarIds loc)
  let thms ← mvarId.withContext (resolveUpdNfTheorems extraIds?)
  let params ← Meta.Grind.mkDefaultParams {}
  let decl ← mvarId.getDecl
  let goalRef ← IO.mkRef (none : Option Meta.Grind.Goal)
  let memoRef ← IO.mkRef ({} : Std.HashMap Expr Sym.Simp.DischargeResult)
  let modelRef ← IO.mkRef ({} : Std.HashMap Expr (Array (Expr × Rat)))
  let undecidedRef ← IO.mkRef (#[] : Array UndecidedRedex)
  let undecidedSeenRef ← IO.mkRef ({} : Std.HashSet Expr)
  let st : UpdNfRunState := {
    goalRef, memoRef, modelRef, undecidedRef, undecidedSeenRef
    baseLCtx := decl.lctx, baseInsts := decl.localInstances, mode
  }
  let (mvarId', madeProgress, finalExprs) ← Meta.Grind.GrindM.run (params := params) do
    let gMethods ← Meta.Grind.getMethodsRef
    let gCtx ← readThe Meta.Grind.Context
    let gState ← getThe Meta.Grind.State
    let disch := mkUpdNfDischarger st gMethods gCtx gState
    let simpMethods := mkUpdNfMethods st thms disch
    let mut curMVar := mvarId
    let mut progress := false
    let mut finals : Array Expr := #[]
    for fv in fvarIds do
      let (nextMVar, changed, finTy) ← curMVar.withContext do
        let some d := (← getLCtx).find? fv | return (curMVar, false, mkConst ``True)
        let ty ← instantiateMVars d.type
        match ← simpExprUpdNf ty simpMethods with
        | none => return (curMVar, false, ty)
        | some (ty', pf) =>
          let r ← curMVar.replaceLocalDecl fv ty' pf
          return (r.mvarId, true, ty')
      curMVar := nextMVar
      progress := progress || changed
      finals := finals.push finTy
    if simplifyTarget then
      let (nextMVar, changed, finTgt) ← curMVar.withContext do
        let tgt ← instantiateMVars (← curMVar.getType)
        match ← simpExprUpdNf tgt simpMethods with
        | none => return (curMVar, false, tgt)
        | some (tgt', pf) =>
          let m' ← curMVar.replaceTargetEq tgt' pf
          return (m', true, tgt')
      curMVar := nextMVar
      progress := progress || changed
      finals := finals.push finTgt
    return (curMVar, progress, finals)
  let rawUndec ← undecidedRef.get
  let undec := filterPresentUndecided finalExprs rawUndec
  if !undec.isEmpty then
    let strict := upd_nf.strict.get (← getOptions)
    let msg := formatUndecidedMsg mode undec
    if !madeProgress || strict then
      mvarId'.withContext <| throwError msg
    else
      trace[upd_nf] "{msg}"
  return mvarId'

@[tactic tacUpdNf] public def evalTacUpdNf : Tactic := fun stx => do
  let `(tactic| upd_nf $[(discharger := $d?)]? $[[$[$extraIds],*]]? $[$loc?]?) := stx
    | throwUnsupportedSyntax
  let mode ← parseDischargerMode d?
  let loc := match loc? with
    | some l => expandLocation l
    | none => .targets #[] true
  let mvarId ← getMainGoal
  let mvarId' ← runUpdNfTacticM mvarId mode extraIds loc
  replaceMainGoal [mvarId']

/-- Run `upd_nf` inside `sym =>` mode (`GrindTacticM`), sharing the ambient E-graph.
For `upd_nf at h`, asserts the normalized hypothesis (preserving existing `FVarId`s referenced by
the ambient E-graph) and internalizes pure non-spatial normalized hypotheses. -/
@[grind_tactic grindUpdNf] public def evalGrindUpdNf : GrindTactic := fun stx => do
  let `(grind| upd_nf $[(discharger := $d?)]? $[[$[$extraIds],*]]? $[$loc?]?) := stx
    | throwUnsupportedSyntax
  let mode ← parseDischargerMode d?
  let loc := match loc? with
    | some l => expandLocation l
    | none => .targets #[] true
  let goal ← Elab.Tactic.Grind.getMainGoal
  let (fvarIds, simplifyTarget) ← goal.mvarId.withContext (resolveLocFVarIds loc)
  let thms ← goal.mvarId.withContext (resolveUpdNfTheorems extraIds)
  let decl ← goal.mvarId.getDecl
  let initGoal ← Elab.Tactic.Grind.liftGrindM <| goal.mvarId.withContext do
    Meta.Grind.GoalM.run' goal (FC.internaliseDecls decl.lctx {})
  let goalRef ← IO.mkRef (some initGoal)
  let memoRef ← IO.mkRef ({} : Std.HashMap Expr Sym.Simp.DischargeResult)
  let modelRef ← IO.mkRef ({} : Std.HashMap Expr (Array (Expr × Rat)))
  let undecidedRef ← IO.mkRef (#[] : Array UndecidedRedex)
  let undecidedSeenRef ← IO.mkRef ({} : Std.HashSet Expr)
  let st : UpdNfRunState := {
    goalRef, memoRef, modelRef, undecidedRef, undecidedSeenRef
    baseLCtx := decl.lctx, baseInsts := decl.localInstances, mode
  }
  let (goal', madeProgress, finalExprs) ← Elab.Tactic.Grind.liftGrindM do
    let gMethods ← Meta.Grind.getMethodsRef
    let gCtx ← readThe Meta.Grind.Context
    let gState ← getThe Meta.Grind.State
    let disch := mkUpdNfDischarger st gMethods gCtx gState
    let simpMethods := mkUpdNfMethods st thms disch
    let mut curGoal := goal
    let mut progress := false
    let mut finals : Array Expr := #[]
    for fv in fvarIds do
      let (nextGoal, changed, finTy) ← curGoal.mvarId.withContext do
        let some d := (← getLCtx).find? fv | return (curGoal, false, mkConst ``True)
        let ty ← instantiateMVars d.type
        match ← simpExprUpdNf ty simpMethods with
        | none => return (curGoal, false, ty)
        | some (ty', pf) =>
          let hNewVal ← mkEqMP pf d.toExpr
          let mAssert ← curGoal.mvarId.assert d.userName ty' hNewVal
          let (newFv, mIntro) ← mAssert.intro1P
          let gUpdated ← mIntro.withContext do
            let gMid := { curGoal with mvarId := mIntro }
            if (← isProp ty') && !(← FC.isSpatialHyp ty') && !ty'.hasExprMVar then
              Meta.Grind.GoalM.run' gMid do
                let r ← Meta.Grind.preprocess ty'
                let rPf ← r.getProof
                Meta.Grind.add r.expr
                  (mkApp4 (mkConst ``Eq.mp [Level.zero]) ty' r.expr rPf (mkFVar newFv))
            else
              pure gMid
          return (gUpdated, true, ty')
      curGoal := nextGoal
      progress := progress || changed
      finals := finals.push finTy
    if simplifyTarget then
      let (nextGoal, changed, finTgt) ← curGoal.mvarId.withContext do
        let tgt ← instantiateMVars (← curGoal.mvarId.getType)
        match ← simpExprUpdNf tgt simpMethods with
        | none => return (curGoal, false, tgt)
        | some (tgt', pf) =>
          let m' ← curGoal.mvarId.replaceTargetEq tgt' pf
          return ({ curGoal with mvarId := m' }, true, tgt')
      curGoal := nextGoal
      progress := progress || changed
      finals := finals.push finTgt
    return (curGoal, progress, finals)
  let rawUndec ← undecidedRef.get
  let undec := filterPresentUndecided finalExprs rawUndec
  if !undec.isEmpty then
    let strict := upd_nf.strict.get (← getOptions)
    let msg := formatUndecidedMsg mode undec
    if !madeProgress || strict then
      goal'.mvarId.withContext <| throwError msg
    else
      trace[upd_nf] "{msg}"
  Elab.Tactic.Grind.replaceMainGoal [goal']

end

end LeanQbe.T.FC.UpdNf
