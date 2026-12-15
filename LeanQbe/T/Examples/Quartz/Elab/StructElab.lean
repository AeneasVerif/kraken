/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public meta import Lean
public meta import LeanQbe.T.Examples.Quartz.Syntax
public meta import LeanQbe.T.Examples.Quartz.Transform

/-!
# Quartz Hardware Struct Elaborator (`quartz_struct!`)

Supports two forms:
1. Inline hardware structure declaration + automatic Quartz reification:
   ```lean
   quartz_struct! Pixel where
     valid : BitVec 1
     red   : BitVec 8
     green : BitVec 8
     blue  : BitVec 8
   ```
   (including parameterized structs `quartz_struct! FifoState (t : QType) where ...`,
   width/geometry-parameterized structs `quartz_struct! RamOut (g : SramGeom) where ...`,
   direct `QType`-valued fields such as `wdata : CsrPulseReg 32`, `QVec (RamOut geom) 4`,
   or `icacheBanks : ICacheBanksOut`, nested `quartz_struct!` structs, `quartz_enum!` enums,
   `Prod`, `Sum`, `QVec`, `BitVec n`).
2. Reification of an already-defined Lean `structure`:
   ```lean
   quartz_struct! Pixel
   ```

Generates (with exposed `def`s in public sections and non-exposed `theorem`s):
- `S.qtype` : `QType` (`.struct "S" [...]`)
- `S.toQ` / `S.ofQ` : conversion functions between `S` and `S.qtype.interp`
- `S.ofQ_toQ` : `∀ s, S.ofQ (S.toQ s) = s` (`rfl` for `BitVec`/nested-struct/`QVec`/`Prod` fields)
- `S.toQ_ofQ` : `∀ q, S.toQ (S.ofQ q) = q` (whenever all field conversions are bijective)
- `S.path_<field>` : concrete zero-cast `QPath.struct` for every field
- `S.qtype_wf` : `S.qtype ... |>.wf = true` (whenever `QType.wf` reduces to `true`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Elab

/-- Reify an existing Lean `structure` into a Quartz `QType.struct` with `toQ`/`ofQ` bijections
and per-field `QPath` accessors. -/
syntax (name := quartzStructReifyCmd) "quartz_struct! " ident : command

/-- Declare a Lean `structure` and immediately reify it as a Quartz `QType.struct`. -/
syntax (name := quartzStructDeclCmd)
  "quartz_struct! " ident (bracketedBinder)* " where "
    Lean.Parser.Command.structFields : command

end LeanQbe.T.Examples.Quartz.Elab

end

public meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Command

private structure ReifiedField where
  leanTy : Expr
  qtype : Expr
  isId : Bool
  toQ : Expr → Expr
  ofQ : Expr → Expr
  isRflBij : Bool
  ofQToQ : Expr → Expr
  toQOfQ? : Option (Expr → Expr)
  deriving Inhabited

private def mkQStructListExprS (elems : List (String × Expr)) : Expr :=
  let elemTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``String) (mkConst ``QType)
  elems.foldr
    (fun (nm, tyE) acc =>
      let pairE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkConst ``String) (mkConst ``QType) (mkStrLit nm) tyE
      mkApp3 (mkConst ``List.cons [Level.zero]) elemTy pairE acc)
    (mkApp (mkConst ``List.nil [Level.zero]) elemTy)

private def findMemberConst? (env : Environment) (typeName : Name) (member : String) :
    Option Name :=
  let cand := Name.str typeName member
  if env.contains cand then some cand
  else
    let priv := mkPrivateName env cand
    if env.contains priv then some priv else none

private partial def reifyFieldType (ty : Expr) : MetaM ReifiedField := do
  let ty ← instantiateMVars ty
  -- 1. Check `QType.interp t` BEFORE `whnf` (so parametric `t.interp` stays `t`)
  match_expr ty with
  | QType.interp t =>
    return {
      leanTy := ty, qtype := t, isId := true
      toQ := id, ofQ := id, isRflBij := true
      ofQToQ := fun x => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty x
      toQOfQ? := some fun q => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty q
    }
  | _ => pure ()
  -- 2. Check registered `quartz_struct!` / `quartz_enum!` types BEFORE `whnf`
  let env ← getEnv
  let head := ty.getAppFn
  let args := ty.getAppArgs
  if let .const typeName _ := head then
    if let (some qtypeNm, some toQNm, some ofQNm) :=
        (findMemberConst? env typeName "qtype",
         findMemberConst? env typeName "toQ",
         findMemberConst? env typeName "ofQ") then
      let qtypeE := mkAppN (mkConst qtypeNm) args
      let toQFn := mkAppN (mkConst toQNm) args
      let ofQFn := mkAppN (mkConst ofQNm) args
      let ofQToQFn :=
        match findMemberConst? env typeName "ofQ_toQ" with
        | some nm => fun x => mkApp (mkAppN (mkConst nm) args) x
        | none => fun x => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty x
      let toQOfQFn? :=
        match findMemberConst? env typeName "toQ_ofQ" with
        | some nm => some fun q => mkApp (mkAppN (mkConst nm) args) q
        | none => none
      return {
        leanTy := ty, qtype := qtypeE, isId := false
        toQ := fun x => mkApp toQFn x
        ofQ := fun q => mkApp ofQFn q
        isRflBij := false
        ofQToQ := ofQToQFn
        toQOfQ? := toQOfQFn?
      }
  -- 2b. Unfold type abbreviations one step at a time (without unfolding `QType.interp`,
  -- which already matched in step 1) so aliases of `QType.interp` or `quartz_struct!` reify
  if let some ty' ← unfoldDefinition? ty then
    if ty' != ty then
      return ← reifyFieldType ty'
  -- 3. Structural match after `whnf`
  let tyW ← whnf ty
  match_expr tyW with
  | BitVec n =>
    let qt := mkApp (mkConst ``QType.bits) n
    return {
      leanTy := ty, qtype := qt, isId := true
      toQ := id, ofQ := id, isRflBij := true
      ofQToQ := fun x => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty x
      toQOfQ? := some fun q => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty q
    }
  | PUnit =>
    let qt := mkConst ``QType.unit
    let zero0 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 0) (mkNatLit 0)
    let unitVal := mkConst ``PUnit.unit [Level.succ Level.zero]
    return {
      leanTy := ty, qtype := qt, isId := false
      toQ := fun _ => zero0
      ofQ := fun _ => unitVal
      isRflBij := false
      ofQToQ := fun x => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty x
      toQOfQ? := none
    }
  | Prod a b =>
    let ra ← reifyFieldType a
    let rb ← reifyFieldType b
    let qt := mkApp2 (mkConst ``QType.pair) ra.qtype rb.qtype
    if ra.isId && rb.isId then
      return {
        leanTy := ty, qtype := qt, isId := true
        toQ := id, ofQ := id, isRflBij := true
        ofQToQ := fun x => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty x
        toQOfQ? := some fun q => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty q
      }
    else
      let qa := mkApp (mkConst ``QType.interp) ra.qtype
      let qb := mkApp (mkConst ``QType.interp) rb.qtype
      let toQFn := fun (v : Expr) =>
        let v1 := mkProj ``Prod 0 v
        let v2 := mkProj ``Prod 1 v
        mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) qa qb (ra.toQ v1) (rb.toQ v2)
      let ofQFn := fun (q : Expr) =>
        let q1 := mkProj ``Prod 0 q
        let q2 := mkProj ``Prod 1 q
        mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) a b (ra.ofQ q1) (rb.ofQ q2)
      let ofQToQFn := fun (v : Expr) =>
        let v1 := mkProj ``Prod 0 v
        let v2 := mkProj ``Prod 1 v
        mkApp6 (mkConst ``Prod.ext [Level.zero, Level.zero]) a b
          (ofQFn (toQFn v)) v (ra.ofQToQ v1) (rb.ofQToQ v2)
      let toQOfQFn? :=
        match ra.toQOfQ?, rb.toQOfQ? with
        | some pa, some pb =>
          some fun (q : Expr) =>
            let q1 := mkProj ``Prod 0 q
            let q2 := mkProj ``Prod 1 q
            mkApp6 (mkConst ``Prod.ext [Level.zero, Level.zero]) qa qb
              (toQFn (ofQFn q)) q (pa q1) (pb q2)
        | _, _ => none
      return {
        leanTy := ty, qtype := qt, isId := false
        toQ := toQFn, ofQ := ofQFn, isRflBij := false
        ofQToQ := ofQToQFn, toQOfQ? := toQOfQFn?
      }
  | Sum a b =>
    let ra ← reifyFieldType a
    let rb ← reifyFieldType b
    let qt := mkApp2 (mkConst ``QType.either) ra.qtype rb.qtype
    if ra.isId && rb.isId then
      return {
        leanTy := ty, qtype := qt, isId := true
        toQ := id, ofQ := id, isRflBij := true
        ofQToQ := fun x => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty x
        toQOfQ? := some fun q => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty q
      }
    else
      throwError "quartz_struct!: non-identity `Sum` field is not yet supported: {ty}"
  | QVec a n =>
    let ra ← reifyFieldType a
    let qt := mkApp2 (mkConst ``QType.array) ra.qtype n
    if ra.isId then
      return {
        leanTy := ty, qtype := qt, isId := true
        toQ := id, ofQ := id, isRflBij := true
        ofQToQ := fun x => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty x
        toQOfQ? := some fun q => mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty q
      }
    else
      let qa := mkApp (mkConst ``QType.interp) ra.qtype
      let toQLam ← withLocalDecl `x .default a fun x => mkLambdaFVars #[x] (ra.toQ x)
      let ofQLam ← withLocalDecl `q .default qa fun q => mkLambdaFVars #[q] (ra.ofQ q)
      let toQFn := fun (v : Expr) =>
        mkAppN (mkConst ``QVec.qvecMap) #[a, qa, toQLam, n, v]
      let ofQFn := fun (q : Expr) =>
        mkAppN (mkConst ``QVec.qvecMap) #[qa, a, ofQLam, n, q]
      let ofQToQProofLam ← withLocalDecl `x .default a fun x => mkLambdaFVars #[x] (ra.ofQToQ x)
      let ofQToQFn := fun (v : Expr) =>
        mkAppN (mkConst ``QVec.qvecMap_inv) #[a, qa, toQLam, ofQLam, ofQToQProofLam, n, v]
      let toQOfQFn? ← match ra.toQOfQ? with
        | some pa =>
          let toQOfQProofLam ← withLocalDecl `q .default qa fun q => mkLambdaFVars #[q] (pa q)
          pure (some fun (q : Expr) =>
            mkAppN (mkConst ``QVec.qvecMap_inv) #[qa, a, ofQLam, toQLam, toQOfQProofLam, n, q])
        | none => pure none
      return {
        leanTy := ty, qtype := qt, isId := false
        toQ := toQFn, ofQ := ofQFn, isRflBij := false
        ofQToQ := ofQToQFn, toQOfQ? := toQOfQFn?
      }
  | _ =>
    throwError "quartz_struct!: cannot reify field type `{ty}` into a Quartz `QType`"

private def setExplicitPrefix : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .lam nm ty body _ => .lam nm ty (setExplicitPrefix n body) .default
  | n + 1, .forallE nm ty body _ => .forallE nm ty (setExplicitPrefix n body) .default
  | _, e => e

private def snapshotLcnfState : CoreM (
    Lean.Compiler.LCNF.DeclExtState .pure ×
    Lean.Compiler.LCNF.DeclExtState .pure ×
    (List Lean.Compiler.LCNF.AuxDeclCacheKey ×
      PersistentHashMap Lean.Compiler.LCNF.AuxDeclCacheKey Name)) := do
  let env ← getEnv
  return (Lean.Compiler.LCNF.baseExt.getState env,
    Lean.Compiler.LCNF.monoExt.getState env,
    Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.getState env)

private def addStructDef (name : Name) (type value : Expr) (forceExpose : Bool) : CoreM Unit := do
  let decl := .defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe
  }
  addDecl decl (forceExpose := forceExpose)
  withOptions (Elab.async.set · false) do
    let (baseBefore, monoBefore, auxBefore) ← snapshotLcnfState
    compileDecl decl
    modifyEnv fun env =>
      let env := Lean.Compiler.LCNF.baseExt.setState env baseBefore
      let env := Lean.Compiler.LCNF.monoExt.setState env monoBefore
      Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState env auxBefore
  enableRealizationsForConst name

private def addStructThm (name : Name) (type value : Expr) : CoreM Unit := do
  let decl := .thmDecl {
    name, levelParams := [], type, value
  }
  addDecl decl

/-- Build right-nested tuple `(e0, (e1, (..., ())))` of type `QType.interpStruct fs`. -/
private def mkStructTupleVal (elems : List (Expr × Expr)) : Expr :=
  elems.foldr
    (fun (valE, tyE) (accVal, accTy) =>
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) tyE accTy valE accVal,
       mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) tyE accTy))
    (mkConst ``Unit.unit, mkConst ``Unit)
  |>.1

/-- Extract the `i`-th component of a right-nested struct tuple `q`. -/
private def projStructTuple (q : Expr) (i : Nat) : Expr :=
  let rec go (cur : Expr) : Nat → Expr
    | 0 => mkProj ``Prod 0 cur
    | k + 1 => go (mkProj ``Prod 1 cur) k
  go q i

/-- Build `Prod.ext` chain proving two right-nested struct tuples equal given per-field proofs. -/
private def mkStructTupleEq (qFieldTys : List Expr) (lhs rhs : Expr)
    (fieldProofs : List Expr) : Expr :=
  let rec go (tys : List Expr) (l r : Expr) (pfs : List Expr) : Expr :=
    match tys, pfs with
    | [], _ =>
      mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Unit) (mkConst ``Unit.unit)
    | ty :: restTys, pf :: restPfs =>
      let restTy := restTys.foldr
        (fun t acc => mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) t acc)
        (mkConst ``Unit)
      let tailPf := go restTys (mkProj ``Prod 1 l) (mkProj ``Prod 1 r) restPfs
      mkApp6 (mkConst ``Prod.ext [Level.zero, Level.zero]) ty restTy l r pf tailPf
    | _, _ =>
      mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Unit) (mkConst ``Unit.unit)
  go qFieldTys lhs rhs fieldProofs

/-- Build `congr` chain proving `S.mk a0 ... am = S.mk b0 ... bm` from per-field equality proofs. -/
private def mkCtorCongrEq (ctorApp : Expr) (lhsArgs rhsArgs proofArgs : List Expr) :
    MetaM Expr := do
  let mut curL := ctorApp
  let mut curPf ← mkEqRefl ctorApp
  for (la, _ra, pf) in (lhsArgs.zip (rhsArgs.zip proofArgs)).map (fun (a, (b, c)) => (a, b, c)) do
    curPf ← mkCongr curPf pf
    curL := mkApp curL la
  return curPf

private def reifyQuartzStruct (sName : Name) : CommandElabM Unit := do
  liftTermElabM <| withoutExporting do
    let env ← getEnv
    let some (.inductInfo indVal) := env.find? sName
      | throwError "quartz_struct!: `{sName}` is not an inductive/structure type"
    let some sinfo := getStructureInfo? env sName
      | throwError "quartz_struct!: `{sName}` is not a structure"
    unless indVal.levelParams.isEmpty do
      throwError "quartz_struct!: universe-polymorphic structures are not supported (`{sName}`)"
    let some ctorName := indVal.ctors[0]?
      | throwError "quartz_struct!: `{sName}` has no constructor"
    let some (.ctorInfo ctorVal) := env.find? ctorName
      | throwError "quartz_struct!: missing constructor info for `{ctorName}`"
    let isPub := !isPrivateName sName
    let shortName :=
      match sName with
      | .str _ s => s
      | _ => sName.toString
    let mkMem (m : String) : Name := Name.str sName m
    let numParams := indVal.numParams
    let fieldNames := sinfo.fieldNames
    forallBoundedTelescope ctorVal.type (some (numParams + fieldNames.size)) fun allVars _ => do
      let paramVars := allVars.extract 0 numParams
      let fieldVars := allVars.extract numParams allVars.size
      let mut reified : Array (String × ReifiedField) := #[]
      for i in [:fieldNames.size] do
        let fname := fieldNames[i]!.toString
        let fty ← inferType fieldVars[i]!
        let rf ← reifyFieldType fty
        reified := reified.push (fname, rf)
      let structFieldsList := reified.toList.map fun (nm, rf) => (nm, rf.qtype)
      -- 1. `S.qtype`
      let qtypeBody := mkApp2 (mkConst ``QType.struct)
        (mkStrLit shortName) (mkQStructListExprS structFieldsList)
      let qtypeVal := setExplicitPrefix numParams (← mkLambdaFVars paramVars qtypeBody)
      let qtypeTy := setExplicitPrefix numParams (← mkForallFVars paramVars (mkConst ``QType))
      let qtypeName := mkMem "qtype"
      addStructDef qtypeName qtypeTy qtypeVal isPub
      -- 2. `S.toQ` and `S.ofQ`
      let sAppTy := mkAppN (mkConst sName) paramVars
      let qtypeApp := mkAppN (mkConst qtypeName) paramVars
      let qInterpTy := mkApp (mkConst ``QType.interp) qtypeApp
      let toQName := mkMem "toQ"
      let ofQName := mkMem "ofQ"
      let (toQVal, toQTy) ← withLocalDecl `s .default sAppTy fun sVar => do
        let tupleElems := reified.toList.zipIdx.map fun ((_, rf), idx) =>
          let fieldVal := mkProj sName idx sVar
          (rf.toQ fieldVal, mkApp (mkConst ``QType.interp) rf.qtype)
        let body := mkStructTupleVal tupleElems
        let val := setExplicitPrefix numParams (← mkLambdaFVars (paramVars.push sVar) body)
        let ty := setExplicitPrefix numParams (← mkForallFVars (paramVars.push sVar) qInterpTy)
        return (val, ty)
      addStructDef toQName toQTy toQVal isPub
      let (ofQVal, ofQTy) ← withLocalDecl `q .default qInterpTy fun qVar => do
        let ctorArgs := reified.toList.zipIdx.map fun ((_, rf), idx) =>
          rf.ofQ (projStructTuple qVar idx)
        let body := mkAppN (mkAppN (mkConst ctorName) paramVars) ctorArgs.toArray
        let val := setExplicitPrefix numParams (← mkLambdaFVars (paramVars.push qVar) body)
        let ty := setExplicitPrefix numParams (← mkForallFVars (paramVars.push qVar) sAppTy)
        return (val, ty)
      addStructDef ofQName ofQTy ofQVal isPub
      -- 3. `S.path_<field>` for each field
      for i in [:reified.size] do
        let (fname, _) := reified[i]!
        let pfx := (reified.extract 0 i).toList.map fun (p : String × ReifiedField) =>
          (p.1, p.2.qtype)
        let sfx := (reified.extract (i + 1) reified.size).toList.map
          fun (p : String × ReifiedField) => (p.1, p.2.qtype)
        let pathBody := mkApp5 (mkConst ``QPath.struct)
          (mkStrLit shortName) (mkQStructListExprS pfx) (mkStrLit fname)
          (mkConst ``QPath.hole) (mkQStructListExprS sfx)
        let pathVal := setExplicitPrefix numParams (← mkLambdaFVars paramVars pathBody)
        let pathTy := setExplicitPrefix numParams (← mkForallFVars paramVars (mkConst ``QPath))
        addStructDef (mkMem s!"path_{fname}") pathTy pathVal isPub
      -- 4. `S.ofQ_toQ` theorem (NEVER exposed)
      let allRfl := reified.all fun (_, rf) => rf.isRflBij
      let (ofQToQVal, ofQToQTy) ← withLocalDecl `s .default sAppTy fun sVar => do
        let lhs := mkApp (mkAppN (mkConst ofQName) paramVars)
          (mkApp (mkAppN (mkConst toQName) paramVars) sVar)
        let eqTy ← mkEq lhs sVar
        let pf ←
          if allRfl then
            mkEqRefl sVar
          else
            let lhsArgs := reified.toList.zipIdx.map fun ((_, rf), idx) =>
              rf.ofQ (rf.toQ (mkProj sName idx sVar))
            let rhsArgs := reified.toList.zipIdx.map fun (_, idx) => mkProj sName idx sVar
            let pfArgs := reified.toList.zipIdx.map fun ((_, rf), idx) =>
              rf.ofQToQ (mkProj sName idx sVar)
            mkCtorCongrEq (mkAppN (mkConst ctorName) paramVars) lhsArgs rhsArgs pfArgs
        return (setExplicitPrefix numParams (← mkLambdaFVars (paramVars.push sVar) pf),
                setExplicitPrefix numParams (← mkForallFVars (paramVars.push sVar) eqTy))
      addStructThm (mkMem "ofQ_toQ") ofQToQTy ofQToQVal
      -- 5. `S.toQ_ofQ` theorem (when all fields have `toQOfQ`, NEVER exposed)
      if reified.all (fun (_, rf) => rf.toQOfQ?.isSome) then
        let (toQOfQVal, toQOfQTy) ← withLocalDecl `q .default qInterpTy fun qVar => do
          let lhs := mkApp (mkAppN (mkConst toQName) paramVars)
            (mkApp (mkAppN (mkConst ofQName) paramVars) qVar)
          let eqTy ← mkEq lhs qVar
          let pf ←
            if allRfl then
              mkEqRefl qVar
            else
              let qFieldTys := reified.toList.map fun (_, rf) =>
                mkApp (mkConst ``QType.interp) rf.qtype
              let fieldPfs := reified.toList.zipIdx.map fun ((_, rf), idx) =>
                (rf.toQOfQ?.get!) (projStructTuple qVar idx)
              pure (mkStructTupleEq qFieldTys lhs qVar fieldPfs)
          return (setExplicitPrefix numParams (← mkLambdaFVars (paramVars.push qVar) pf),
                  setExplicitPrefix numParams (← mkForallFVars (paramVars.push qVar) eqTy))
        addStructThm (mkMem "toQ_ofQ") toQOfQTy toQOfQVal
      -- 6. `S.qtype_wf` theorem whenever `S.qtype ...` reduces to `wf = true` (NEVER exposed)
      let wfApp := mkApp (mkConst ``QType.wf) qtypeApp
      let trueE := mkConst ``Bool.true
      if ← isDefEq wfApp trueE then
        let eqTy ← mkEq wfApp trueE
        let pf ← mkEqRefl trueE
        let wfTy := setExplicitPrefix numParams (← mkForallFVars paramVars eqTy)
        let wfVal := setExplicitPrefix numParams (← mkLambdaFVars paramVars pf)
        addStructThm (mkMem "qtype_wf") wfTy wfVal

/-- Speculatively check whether `tyStx` elaborates cleanly with expected type `expectedTy`
without leaking diagnostics, metavariables, or `sorry`. -/
private def tryElabTermHasType (tyStx : Term) (expectedTy : Expr) : TermElabM Bool := do
  let saved ← saveState
  Core.setMessageLog {}
  try
    let e ← withRef tyStx do
      let e ← Term.elabTermEnsuringType tyStx expectedTy
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let newMsgs ← Core.getMessageLog
    let ok := !newMsgs.hasErrors && !e.hasSorry && !e.hasExprMVar
    restoreState saved
    return ok
  catch _ =>
    restoreState saved
    return false

private def resolvesToConst (id : Ident) (target : Name) : TermElabM Bool := do
  try
    let nms ← resolveGlobalConst id
    return nms.contains target
  catch _ =>
    return false

/-- Lower `QType`-valued field type syntax inside `quartz_struct! ... where` into `QType.interp _`,
recursing through `QVec`, `Prod`/`×`, `Sum`/`⊕`, and parentheses while leaving valid Lean `Type`
expressions completely untouched. -/
private partial def lowerFieldTypeStx (tyStx : Term) : TermElabM (Term × Bool) := do
  if ← tryElabTermHasType tyStx (mkSort (Level.succ Level.zero)) then
    return (tyStx, false)
  if ← tryElabTermHasType tyStx (mkConst ``QType) then
    let interpId := mkCIdent ``QType.interp
    let lowered ← withRef tyStx `($interpId ($tyStx))
    return (lowered, true)
  match tyStx with
  | `(($inner)) =>
    let (inner', changed) ← lowerFieldTypeStx inner
    if changed then
      return (← withRef tyStx `(($inner')), true)
    else
      return (tyStx, false)
  | `($a × $b) =>
    let (a', ca) ← lowerFieldTypeStx a
    let (b', cb) ← lowerFieldTypeStx b
    if ca || cb then
      let aWrap ← if ca then withRef a `(($a')) else pure a'
      let bWrap ← if cb then withRef b `(($b')) else pure b'
      return (← withRef tyStx `($aWrap × $bWrap), true)
    else
      return (tyStx, false)
  | `($a ⊕ $b) =>
    let (a', ca) ← lowerFieldTypeStx a
    let (b', cb) ← lowerFieldTypeStx b
    if ca || cb then
      let aWrap ← if ca then withRef a `(($a')) else pure a'
      let bWrap ← if cb then withRef b `(($b')) else pure b'
      return (← withRef tyStx `($aWrap ⊕ $bWrap), true)
    else
      return (tyStx, false)
  | `($fn:ident $a:term $b:term) =>
    if ← resolvesToConst fn ``QVec then
      let (a', ca) ← lowerFieldTypeStx a
      if ca then
        return (← withRef tyStx `($fn ($a') $b), true)
      else
        return (tyStx, false)
    else if (← resolvesToConst fn ``Prod) || (← resolvesToConst fn ``Sum) then
      let (a', ca) ← lowerFieldTypeStx a
      let (b', cb) ← lowerFieldTypeStx b
      if ca || cb then
        let aWrap ← if ca then withRef a `(($a')) else pure a'
        let bWrap ← if cb then withRef b `(($b')) else pure b'
        return (← withRef tyStx `($fn $aWrap $bWrap), true)
      else
        return (tyStx, false)
    else
      return (tyStx, false)
  | _ => return (tyStx, false)

private def lowerOptDeclSigType (optDeclSig : Syntax) : TermElabM Syntax := do
  if !optDeclSig[0].getArgs.isEmpty then
    return optDeclSig
  let optType := optDeclSig[1]
  if optType.isNone then
    return optDeclSig
  let typeSpec := optType[0]
  let tyStx : Term := ⟨typeSpec[1]⟩
  let (tyStx', changed) ← lowerFieldTypeStx tyStx
  if !changed then
    return optDeclSig
  let typeSpec' := typeSpec.setArg 1 tyStx'.raw
  let optType' := optType.setArg 0 typeSpec'
  return optDeclSig.setArg 1 optType'

private def lowerDeclSigType (declSig : Syntax) : TermElabM Syntax := do
  if !declSig[0].getArgs.isEmpty then
    return declSig
  let typeSpec := declSig[1]
  let tyStx : Term := ⟨typeSpec[1]⟩
  let (tyStx', changed) ← lowerFieldTypeStx tyStx
  if !changed then
    return declSig
  let typeSpec' := typeSpec.setArg 1 tyStx'.raw
  return declSig.setArg 1 typeSpec'

private def lowerStructFieldBinder (fieldBinder : Syntax) : TermElabM Syntax := do
  let k := fieldBinder.getKind
  if k == ``Lean.Parser.Command.structSimpleBinder then
    let sig' ← lowerOptDeclSigType fieldBinder[2]
    return fieldBinder.setArg 2 sig'
  else if k == ``Lean.Parser.Command.structExplicitBinder then
    let sig' ← lowerOptDeclSigType fieldBinder[3]
    return fieldBinder.setArg 3 sig'
  else if k == ``Lean.Parser.Command.structImplicitBinder ||
          k == ``Lean.Parser.Command.structInstBinder then
    let sig' ← lowerDeclSigType fieldBinder[3]
    return fieldBinder.setArg 3 sig'
  else
    return fieldBinder

private def lowerStructFields
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (fields : TSyntax ``Lean.Parser.Command.structFields) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structFields) := do
  runTermElabM fun _ => withoutExporting do
    let saved ← saveState
    Core.setMessageLog {}
    try
      Term.elabBinders (binders.map (·.raw)) fun _ => do
        Term.synthesizeSyntheticMVarsNoPostponing
        if (← Core.getMessageLog).hasErrors then
          restoreState saved
          return fields
        let rawFields := fields.raw[0].getArgs
        let lowered ← rawFields.mapM lowerStructFieldBinder
        restoreState saved
        let nullNode := fields.raw[0].setArgs lowered
        return ⟨fields.raw.setArg 0 nullNode⟩
    catch _ =>
      restoreState saved
      return fields

@[command_elab quartzStructReifyCmd]
def elabQuartzStructReify : CommandElab := fun stx => do
  match stx with
  | `(quartz_struct! $id:ident) =>
    let sName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    reifyQuartzStruct sName
  | _ => throwUnsupportedSyntax

@[command_elab quartzStructDeclCmd]
def elabQuartzStructDecl : CommandElab := fun stx => do
  match stx with
  | `(quartz_struct! $id:ident $[$binders:bracketedBinder]* where $fields:structFields) =>
    let fields' ← lowerStructFields binders fields
    let structStx ← `(command|
      structure $id $binders* where
        $fields':structFields
    )
    let countErrs (msgs : MessageLog) : Nat :=
      msgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
    let initErrs := countErrs (← get).messages
    elabCommand structStx
    if countErrs (← get).messages > initErrs then
      return
    let ns ← getCurrNamespace
    let env ← getEnv
    let pubName := ns ++ id.getId
    let sName := if env.contains pubName then pubName else mkPrivateName env pubName
    unless env.contains sName do
      return
    reifyQuartzStruct sName
  | _ => throwUnsupportedSyntax

end LeanQbe.T.Examples.Quartz.Elab

end
