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
- `S.qtype_wf` : `S.qtype ... |>.wf = true` (whenever `QType.wf` reduces to `true`).
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

public section

namespace LeanQbe.T.Examples.Quartz.Elab

/-- Reify an existing Lean `structure` into a Quartz `QType.struct` with `toQ`/`ofQ` bijections. -/
syntax (name := quartzStructReifyCmd) "quartz_struct! " ident : command

/-- Declare a Lean `structure` and immediately reify it as a Quartz `QType.struct`. -/
syntax (name := quartzStructDeclCmd)
  "quartz_struct! " ident (bracketedBinder)* " where "
    Lean.Parser.Command.structFields : command

end LeanQbe.T.Examples.Quartz.Elab

end

meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Command

/-! ## 1. Compact Shared `Expr` & `MetaM` Helpers -/

private structure ReifiedField where
  leanTy : Expr
  qtype : Expr
  isId : Bool
  toQ : Expr → Expr
  ofQ : Expr → Expr
  isRflBij : Bool
  ofQToQ : Expr → Expr
  toQOfQ? : Option (Expr → Expr)

@[noinline] private def qTypeE : Expr := mkConst ``QType
@[noinline] private def qUnitE : Expr := mkConst ``QType.unit
@[noinline] private def strTyE : Expr := mkConst ``String
@[noinline] private def unitTyE : Expr := mkConst ``Unit
@[noinline] private def unitValE : Expr := mkConst ``Unit.unit
@[noinline] private def qInterpE (qt : Expr) : Expr := mkApp (mkConst ``QType.interp) qt
@[noinline] private def qBitsE (w : Expr) : Expr := mkApp (mkConst ``QType.bits) w
@[noinline] private def qPairE (a b : Expr) : Expr := mkApp2 (mkConst ``QType.pair) a b
@[noinline] private def qEitherE (a b : Expr) : Expr := mkApp2 (mkConst ``QType.either) a b
@[noinline] private def qArrayE (a n : Expr) : Expr := mkApp2 (mkConst ``QType.array) a n
@[noinline] private def prodTyE (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) a b
@[noinline] private def prodMkE (a b x y : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) a b x y
@[noinline] private def prodExtE (a b l r h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Prod.ext [.zero, .zero]) a b l r h1 h2
@[noinline] private def eqReflE (ty x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) ty x
@[noinline] private def qStructFieldElemTyE : Expr := prodTyE strTyE qTypeE

@[noinline] private def mkQStructListExprS : List (String × Expr) → Expr
  | [] => mkApp (mkConst ``List.nil [.zero]) qStructFieldElemTyE
  | (nm, tyE) :: rest =>
    let pairE := prodMkE strTyE qTypeE (mkStrLit nm) tyE
    mkApp3 (mkConst ``List.cons [.zero]) qStructFieldElemTyE pairE (mkQStructListExprS rest)

@[noinline] private def mkIdField (leanTy qtype : Expr) : ReifiedField :=
  { leanTy, qtype, isId := true, toQ := id, ofQ := id, isRflBij := true
    ofQToQ := fun x => eqReflE leanTy x
    toQOfQ? := some fun q => eqReflE leanTy q }

@[noinline] private def mkLam1 (nm : Name) (ty : Expr) (f : Expr → Expr) : MetaM Expr :=
  withLocalDecl nm .default ty fun x => mkLambdaFVars #[x] (f x)

@[noinline] private def findMemberConst? (env : Environment) (typeName : Name) (member : String) :
    Option Name :=
  let cand := Name.str typeName member
  if env.contains cand then some cand
  else
    let priv := mkPrivateName env cand
    if env.contains priv then some priv else none

/-! ## 2. Field Type Reification -/

@[noinline] private def reifyRegisteredField? (ty : Expr) : MetaM (Option ReifiedField) := do
  let some typeName := ty.getAppFn.constName? | return none
  let env ← getEnv
  let some qtypeNm := findMemberConst? env typeName "qtype" | return none
  let some toQNm := findMemberConst? env typeName "toQ" | return none
  let some ofQNm := findMemberConst? env typeName "ofQ" | return none
  let args := ty.getAppArgs
  let qtypeE := mkAppN (mkConst qtypeNm) args
  let toQFn := mkAppN (mkConst toQNm) args
  let ofQFn := mkAppN (mkConst ofQNm) args
  let ofQToQFn :=
    match findMemberConst? env typeName "ofQ_toQ" with
    | some nm => fun x => mkApp (mkAppN (mkConst nm) args) x
    | none => fun x => eqReflE ty x
  let toQOfQFn? :=
    match findMemberConst? env typeName "toQ_ofQ" with
    | some nm => some fun q => mkApp (mkAppN (mkConst nm) args) q
    | none => none
  return some {
    leanTy := ty, qtype := qtypeE, isId := false
    toQ := fun x => mkApp toQFn x
    ofQ := fun q => mkApp ofQFn q
    isRflBij := false, ofQToQ := ofQToQFn, toQOfQ? := toQOfQFn?
  }

@[noinline] private def mkPUnitField (ty : Expr) : ReifiedField :=
  let zero0 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 0) (mkNatLit 0)
  let unitVal := mkConst ``PUnit.unit [.one]
  { leanTy := ty, qtype := qUnitE, isId := false
    toQ := fun _ => zero0, ofQ := fun _ => unitVal, isRflBij := false
    ofQToQ := fun x => eqReflE ty x, toQOfQ? := none }

@[noinline] private def mkProdField (ty a b : Expr) (ra rb : ReifiedField) : ReifiedField :=
  let qt := qPairE ra.qtype rb.qtype
  if ra.isId && rb.isId then mkIdField ty qt
  else
    let qa := qInterpE ra.qtype
    let qb := qInterpE rb.qtype
    let toQFn := fun (v : Expr) =>
      prodMkE qa qb (ra.toQ (mkProj ``Prod 0 v)) (rb.toQ (mkProj ``Prod 1 v))
    let ofQFn := fun (q : Expr) =>
      prodMkE a b (ra.ofQ (mkProj ``Prod 0 q)) (rb.ofQ (mkProj ``Prod 1 q))
    let ofQToQFn := fun (v : Expr) =>
      prodExtE a b (ofQFn (toQFn v)) v
        (ra.ofQToQ (mkProj ``Prod 0 v)) (rb.ofQToQ (mkProj ``Prod 1 v))
    let toQOfQFn? :=
      match ra.toQOfQ?, rb.toQOfQ? with
      | some pa, some pb =>
        some fun (q : Expr) =>
          prodExtE qa qb (toQFn (ofQFn q)) q
            (pa (mkProj ``Prod 0 q)) (pb (mkProj ``Prod 1 q))
      | _, _ => none
    { leanTy := ty, qtype := qt, isId := false
      toQ := toQFn, ofQ := ofQFn, isRflBij := false
      ofQToQ := ofQToQFn, toQOfQ? := toQOfQFn? }

@[noinline] private def mkQVecField (ty a n : Expr) (ra : ReifiedField) : MetaM ReifiedField := do
  let qt := qArrayE ra.qtype n
  if ra.isId then return mkIdField ty qt
  let qa := qInterpE ra.qtype
  let toQLam ← mkLam1 `x a ra.toQ
  let ofQLam ← mkLam1 `q qa ra.ofQ
  let toQFn := fun (v : Expr) => mkApp5 (mkConst ``QVec.qvecMap) a qa toQLam n v
  let ofQFn := fun (q : Expr) => mkApp5 (mkConst ``QVec.qvecMap) qa a ofQLam n q
  let ofQToQProofLam ← mkLam1 `x a ra.ofQToQ
  let ofQToQFn := fun (v : Expr) =>
    mkApp7 (mkConst ``QVec.qvecMap_inv) a qa toQLam ofQLam ofQToQProofLam n v
  let toQOfQFn? ← match ra.toQOfQ? with
    | some pa =>
      let toQOfQProofLam ← mkLam1 `q qa pa
      pure (some fun (q : Expr) =>
        mkApp7 (mkConst ``QVec.qvecMap_inv) qa a ofQLam toQLam toQOfQProofLam n q)
    | none => pure none
  return {
    leanTy := ty, qtype := qt, isId := false
    toQ := toQFn, ofQ := ofQFn, isRflBij := false
    ofQToQ := ofQToQFn, toQOfQ? := toQOfQFn?
  }

private partial def reifyFieldType (ty : Expr) : MetaM ReifiedField := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  -- 1. Check `QType.interp t` BEFORE `whnf` (so parametric `t.interp` stays `t`)
  if ty.isAppOfArity ``QType.interp 1 then
    return mkIdField ty ty.appArg!
  -- 2. Check registered `quartz_struct!` / `quartz_enum!` types BEFORE `whnf`
  if let some rf ← reifyRegisteredField? ty then
    return rf
  -- 2b. Unfold type abbreviations one step at a time (without unfolding `QType.interp`)
  if let some ty' ← unfoldDefinition? ty then
    if ty' != ty then
      return ← reifyFieldType ty'
  -- 3. Structural match after `whnf`
  let tyW := (← whnf ty).cleanupAnnotations
  let wArgs := tyW.getAppArgs
  if let some fnNm := tyW.getAppFn.constName? then
    if fnNm == ``BitVec && wArgs.size == 1 then
      return mkIdField ty (qBitsE wArgs[0]!)
    if fnNm == ``PUnit && wArgs.size == 0 then
      return mkPUnitField ty
    if fnNm == ``Prod && wArgs.size == 2 then
      let a := wArgs[0]!
      let b := wArgs[1]!
      return mkProdField ty a b (← reifyFieldType a) (← reifyFieldType b)
    if fnNm == ``Sum && wArgs.size == 2 then
      let ra ← reifyFieldType wArgs[0]!
      let rb ← reifyFieldType wArgs[1]!
      if ra.isId && rb.isId then
        return mkIdField ty (qEitherE ra.qtype rb.qtype)
      throwError "quartz_struct!: non-identity `Sum` field is not yet supported: {ty}"
    if fnNm == ``QVec && wArgs.size == 2 then
      let a := wArgs[0]!
      return ← mkQVecField ty a wArgs[1]! (← reifyFieldType a)
  throwError "quartz_struct!: cannot reify field type `{ty}` into a Quartz `QType`"

/-! ## 3. Declaration & Bijection Builders -/

private def setExplicitPrefix : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    if e.isLambda then
      .lam e.bindingName! e.bindingDomain! (setExplicitPrefix n e.bindingBody!) .default
    else if e.isForall then
      .forallE e.bindingName! e.bindingDomain! (setExplicitPrefix n e.bindingBody!) .default
    else e

@[noinline] private def addStructDef (name : Name) (type value : Expr) (forceExpose : Bool) :
    CoreM Unit := do
  let decl := .defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe
  }
  addDecl decl (forceExpose := forceExpose)
  withOptions (Elab.async.set · false) do
    let env0 ← getEnv
    let baseBefore := Lean.Compiler.LCNF.baseExt.getState env0
    let monoBefore := Lean.Compiler.LCNF.monoExt.getState env0
    let auxBefore := Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.getState env0
    compileDecl decl
    modifyEnv fun env =>
      let env := Lean.Compiler.LCNF.baseExt.setState env baseBefore
      let env := Lean.Compiler.LCNF.monoExt.setState env monoBefore
      Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState env auxBefore
  enableRealizationsForConst name

@[noinline] private def addStructThm (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

/-- Build right-nested tuple `(e0, (e1, (..., ())))` of type `QType.interpStruct fs`. -/
private def mkStructTupleValAux (sName : Name) (sVar : Expr) :
    List ReifiedField → Nat → Expr × Expr
  | [], _ => (unitValE, unitTyE)
  | rf :: rest, idx =>
    let (accVal, accTy) := mkStructTupleValAux sName sVar rest (idx + 1)
    let tyE := qInterpE rf.qtype
    let valE := rf.toQ (mkProj sName idx sVar)
    (prodMkE tyE accTy valE accVal, prodTyE tyE accTy)

/-- Build `S.ofQ` constructor arguments sharing the `Prod.2` projection spine in O(F). -/
private def mkOfQArgsLoop (curQ : Expr) : List ReifiedField → Array Expr → Array Expr
  | [], acc => acc
  | rf :: rest, acc =>
    let arg := rf.ofQ (mkProj ``Prod 0 curQ)
    mkOfQArgsLoop (mkProj ``Prod 1 curQ) rest (acc.push arg)

/-- Right-nested `Prod` type of a suffix of reified fields. -/
private def mkStructTupleTy : List ReifiedField → Expr
  | [] => unitTyE
  | rf :: rest => prodTyE (qInterpE rf.qtype) (mkStructTupleTy rest)

/-- Build `Prod.ext` chain proving `lhs = rhs` for right-nested struct tuples,
sharing `restTy` bottom-up in O(F) and short-circuiting trailing `rfl` suffixes. -/
private def mkStructTupleEq (fields : List ReifiedField) (lhs rhs : Expr) : Expr :=
  let rec go : List ReifiedField → Expr → Expr → Expr × Expr
    | [], _, _ => (eqReflE unitTyE unitValE, unitTyE)
    | rf :: rest, l, r =>
      if rf.isRflBij && rest.all (·.isRflBij) then
        let curTy := prodTyE (qInterpE rf.qtype) (mkStructTupleTy rest)
        (eqReflE curTy r, curTy)
      else
        let (tailPf, restTy) := go rest (mkProj ``Prod 1 l) (mkProj ``Prod 1 r)
        let ty := qInterpE rf.qtype
        let pf := (rf.toQOfQ?.get!) (mkProj ``Prod 0 r)
        (prodExtE ty restTy l r pf tailPf, prodTyE ty restTy)
  (go fields lhs rhs).1

/-- Build compact congruence proof for `S.mk (ofQ (toQ s.0)) ... = S.mk s.0 ...`. -/
@[noinline] private def mkCtorCongrEq (sName : Name) (sVar ctorApp : Expr)
    (fields : List ReifiedField) : MetaM Expr := do
  let rec go (curFn : Expr) (curPf? : Option Expr) (idx : Nat) : List ReifiedField → MetaM Expr
    | [] =>
      match curPf? with
      | some pf => return pf
      | none => mkEqRefl curFn
    | rf :: rest => do
      let fVal := mkProj sName idx sVar
      match curPf? with
      | none =>
        if rf.isRflBij then
          go (mkApp curFn fVal) none (idx + 1) rest
        else
          let pf ← mkCongrArg curFn (rf.ofQToQ fVal)
          go (mkApp curFn fVal) (some pf) (idx + 1) rest
      | some curPf =>
        let nextPf ←
          if rf.isRflBij then mkCongrFun curPf fVal
          else mkCongr curPf (rf.ofQToQ fVal)
        go (mkApp curFn fVal) (some nextPf) (idx + 1) rest
  go ctorApp none 0 fields

private def reifyFieldsLoop (fieldNames : Array Name) (fieldVars : Array Expr) :
    Nat → Nat → List (String × ReifiedField) → MetaM (List (String × ReifiedField))
  | 0, _, acc => return acc.reverse
  | k + 1, i, acc => do
    let fname := fieldNames[i]!.toString
    let rf ← reifyFieldType (← inferType fieldVars[i]!)
    reifyFieldsLoop fieldNames fieldVars k (i + 1) ((fname, rf) :: acc)

@[noinline] private def mkDefPair (numParams : Nat) (fvars : Array Expr) (val ty : Expr) :
    MetaM (Expr × Expr) := do
  let v := setExplicitPrefix numParams (← mkLambdaFVars fvars val)
  let t := setExplicitPrefix numParams (← mkForallFVars fvars ty)
  return (v, t)

@[noinline, nospecialize] private def addUnaryParamDecl (isThm : Bool) (declName : Name)
    (forceExpose : Bool) (numParams : Nat) (paramVars : Array Expr) (binderNm : Name)
    (domTy : Expr) (mkBodyTy : Expr → MetaM (Expr × Expr)) : MetaM Unit := do
  let (val, ty) ← withLocalDecl binderNm .default domTy fun v => do
    let (body, retTy) ← mkBodyTy v
    mkDefPair numParams (paramVars.push v) body retTy
  if isThm then addStructThm declName ty val
  else addStructDef declName ty val forceExpose

@[noinline] private def reifyQuartzStructMeta (sName : Name) : MetaM Unit := do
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
  let shortName := match sName with | .str _ s => s | _ => sName.toString
  let mkMem (m : String) : Name := Name.str sName m
  let numParams := indVal.numParams
  let fieldNames := sinfo.fieldNames
  forallBoundedTelescope ctorVal.type (some (numParams + fieldNames.size)) fun allVars _ => do
    let paramVars := allVars.extract 0 numParams
    let fieldVars := allVars.extract numParams allVars.size
    let reified ← reifyFieldsLoop fieldNames fieldVars fieldNames.size 0 []
    let rfs := reified.map (·.2)
    let structFieldsList := reified.map fun (nm, rf) => (nm, rf.qtype)
    -- 1. `S.qtype`
    let qtypeBody := mkApp2 (mkConst ``QType.struct)
      (mkStrLit shortName) (mkQStructListExprS structFieldsList)
    let (qtypeVal, qtypeTy) ← mkDefPair numParams paramVars qtypeBody qTypeE
    let qtypeName := mkMem "qtype"
    addStructDef qtypeName qtypeTy qtypeVal isPub
    -- 2. `S.toQ` and `S.ofQ`
    let sAppTy := mkAppN (mkConst sName) paramVars
    let qtypeApp := mkAppN (mkConst qtypeName) paramVars
    let qInterpTy := qInterpE qtypeApp
    let toQName := mkMem "toQ"
    let ofQName := mkMem "ofQ"
    addUnaryParamDecl false toQName isPub numParams paramVars `s sAppTy fun sVar =>
      return ((mkStructTupleValAux sName sVar rfs 0).1, qInterpTy)
    let ctorApp := mkAppN (mkConst ctorName) paramVars
    addUnaryParamDecl false ofQName isPub numParams paramVars `q qInterpTy fun qVar =>
      return (mkAppN ctorApp (mkOfQArgsLoop qVar rfs #[]), sAppTy)
    -- 3. `S.ofQ_toQ` theorem (NEVER exposed)
    let allRfl := rfs.all (·.isRflBij)
    let toQApp := mkAppN (mkConst toQName) paramVars
    let ofQApp := mkAppN (mkConst ofQName) paramVars
    addUnaryParamDecl true (mkMem "ofQ_toQ") false numParams paramVars `s sAppTy fun sVar => do
      let eqTy ← mkEq (mkApp ofQApp (mkApp toQApp sVar)) sVar
      let pf ← if allRfl then mkEqRefl sVar else mkCtorCongrEq sName sVar ctorApp rfs
      return (pf, eqTy)
    -- 4. `S.toQ_ofQ` theorem (when all fields have `toQOfQ`, NEVER exposed)
    if rfs.all (·.toQOfQ?.isSome) then
      addUnaryParamDecl true (mkMem "toQ_ofQ") false numParams paramVars `q qInterpTy fun qVar => do
        let lhs := mkApp toQApp (mkApp ofQApp qVar)
        let eqTy ← mkEq lhs qVar
        let pf ← if allRfl then mkEqRefl qVar else pure (mkStructTupleEq rfs lhs qVar)
        return (pf, eqTy)
    -- 5. `S.qtype_wf` theorem whenever `S.qtype ...` reduces to `wf = true` (NEVER exposed)
    let wfApp := mkApp (mkConst ``QType.wf) qtypeApp
    let trueE := mkConst ``Bool.true
    if ← isDefEq wfApp trueE then
      let eqTy ← mkEq wfApp trueE
      let (wfVal, wfTy) ← mkDefPair numParams paramVars (← mkEqRefl trueE) eqTy
      addStructThm (mkMem "qtype_wf") wfTy wfVal

@[noinline] private def reifyQuartzStructNonExp (sName : Name) : MetaM Unit := do
  let oldExp := (← getEnv).isExporting
  if oldExp then modifyEnv (·.setExporting false)
  try
    reifyQuartzStructMeta sName
    if oldExp then modifyEnv (·.setExporting true)
  catch e =>
    if oldExp then modifyEnv (·.setExporting true)
    throw e

@[noinline] private def reifyQuartzStruct (sName : Name) : CommandElabM Unit :=
  liftTermElabM (reifyQuartzStructNonExp sName)

/-! ## 4. Direct `QType` Field Lowering -/

@[noinline, nospecialize] private def withSavedTermState {α : Type} (fallback : α)
    (act : TermElabM α) : TermElabM α := do
  let saved ← saveState
  Core.setMessageLog {}
  try
    let res ← act
    restoreState saved
    return res
  catch _ =>
    restoreState saved
    return fallback

/-- Speculatively check whether `tyStx` elaborates cleanly with expected type `expectedTy`
without leaking diagnostics, metavariables, or `sorry`. -/
@[noinline] private def tryElabTermHasType (tyStx : Term) (expectedTy : Expr) :
    TermElabM Bool :=
  withSavedTermState false do
    let e ← withRef tyStx do
      let e ← Term.elabTermEnsuringType tyStx expectedTy
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let newMsgs ← Core.getMessageLog
    return !newMsgs.hasErrors && !e.hasSorry && !e.hasExprMVar

@[noinline] private def resolvesToConst (id : Ident) (target : Name) : TermElabM Bool := do
  match id.raw with
  | .ident _ _ n pre =>
    if !pre.isEmpty then
      return pre.any fun
        | .decl nm fields => fields.isEmpty && nm == target
        | .namespace _ => false
    let cs := ResolveName.resolveGlobalName (← getEnv) (← getOptions)
      (← getCurrNamespace) (← getOpenDecls) n
    return cs.any fun (nm, fields) => fields.isEmpty && nm == target
  | _ => return false

@[noinline] private def wrapParenStx (ref : Syntax) (t : Term) : TermElabM Term :=
  withRef ref `(($t))

@[noinline] private def mkInterpStx (tyStx : Term) : TermElabM Term := do
  let interpId := mkCIdent ``QType.interp
  withRef tyStx `($interpId ($tyStx))

@[noinline] private def lowerBinTerms (a b : Term)
    (lower : Term → TermElabM (Term × Bool)) : TermElabM (Option (Term × Term)) := do
  let (a', ca) ← lower a
  let (b', cb) ← lower b
  if !(ca || cb) then return none
  let aW ← if ca then wrapParenStx a a' else pure a'
  let bW ← if cb then wrapParenStx b b' else pure b'
  return some (aW, bW)

/-- Lower `QType`-valued field type syntax inside `quartz_struct! ... where` into `QType.interp _`,
recursing through `QVec`, `Prod`/`×`, `Sum`/`⊕`, and parentheses while leaving valid Lean `Type`
expressions completely untouched. -/
private partial def lowerFieldTypeStx (tyStx : Term) : TermElabM (Term × Bool) := do
  if ← tryElabTermHasType tyStx (mkSort .one) then
    return (tyStx, false)
  if ← tryElabTermHasType tyStx qTypeE then
    return (← mkInterpStx tyStx, true)
  let raw := tyStx.raw
  let k := raw.getKind
  if k == ``Lean.Parser.Term.paren && raw.getNumArgs == 3 then
    let (inner', changed) ← lowerFieldTypeStx ⟨raw[1]⟩
    if changed then return (⟨raw.setArg 1 inner'.raw⟩, true)
    return (tyStx, false)
  if (k == Name.mkSimple "term_×_" || k == Name.mkSimple "term_⊕_") && raw.getNumArgs == 3 then
    if let some (aW, bW) ← lowerBinTerms ⟨raw[0]⟩ ⟨raw[2]⟩ lowerFieldTypeStx then
      return (⟨(raw.setArg 0 aW.raw).setArg 2 bW.raw⟩, true)
    return (tyStx, false)
  if k == ``Lean.Parser.Term.app && raw.getNumArgs == 2 then
    let fnRaw := raw[0]
    let argsRaw := raw[1]
    if fnRaw.isIdent && argsRaw.getNumArgs == 2 then
      let fnId : Ident := ⟨fnRaw⟩
      if ← resolvesToConst fnId ``QVec then
        let (a', ca) ← lowerFieldTypeStx ⟨argsRaw[0]⟩
        if ca then
          let aW ← wrapParenStx argsRaw[0] a'
          return (⟨raw.setArg 1 (argsRaw.setArg 0 aW.raw)⟩, true)
        return (tyStx, false)
      if (← resolvesToConst fnId ``Prod) || (← resolvesToConst fnId ``Sum) then
        if let some (aW, bW) ← lowerBinTerms ⟨argsRaw[0]⟩ ⟨argsRaw[1]⟩ lowerFieldTypeStx then
          return (⟨raw.setArg 1 ((argsRaw.setArg 0 aW.raw).setArg 1 bW.raw)⟩, true)
  return (tyStx, false)

@[noinline] private def lowerTypeSpec (typeSpec : Syntax) : TermElabM (Option Syntax) := do
  let (tyStx', changed) ← lowerFieldTypeStx ⟨typeSpec[1]⟩
  if !changed then return none
  return some (typeSpec.setArg 1 tyStx'.raw)

@[noinline] private def lowerOptDeclSigType (optDeclSig : Syntax) : TermElabM Syntax := do
  if !optDeclSig[0].getArgs.isEmpty then return optDeclSig
  let optType := optDeclSig[1]
  if optType.isNone then return optDeclSig
  let some typeSpec' ← lowerTypeSpec optType[0] | return optDeclSig
  return optDeclSig.setArg 1 (optType.setArg 0 typeSpec')

@[noinline] private def lowerDeclSigType (declSig : Syntax) : TermElabM Syntax := do
  if !declSig[0].getArgs.isEmpty then return declSig
  let some typeSpec' ← lowerTypeSpec declSig[1] | return declSig
  return declSig.setArg 1 typeSpec'

@[noinline] private def lowerStructFieldBinder (fieldBinder : Syntax) : TermElabM Syntax := do
  let k := fieldBinder.getKind
  if k == ``Lean.Parser.Command.structSimpleBinder then
    return fieldBinder.setArg 2 (← lowerOptDeclSigType fieldBinder[2])
  if k == ``Lean.Parser.Command.structExplicitBinder then
    return fieldBinder.setArg 3 (← lowerOptDeclSigType fieldBinder[3])
  if k == ``Lean.Parser.Command.structImplicitBinder ||
      k == ``Lean.Parser.Command.structInstBinder then
    return fieldBinder.setArg 3 (← lowerDeclSigType fieldBinder[3])
  return fieldBinder

private def lowerFieldBindersLoop (rawFields : Array Syntax) :
    Nat → Nat → Array Syntax → TermElabM (Array Syntax)
  | 0, _, acc => return acc
  | k + 1, i, acc => do
    let b' ← lowerStructFieldBinder rawFields[i]!
    lowerFieldBindersLoop rawFields k (i + 1) (acc.push b')

@[noinline] private def lowerStructFields
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (fields : TSyntax ``Lean.Parser.Command.structFields) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structFields) :=
  runTermElabM fun _ => withSavedTermState fields do
    modifyEnv (·.setExporting false)
    Term.elabBinders (binders.map (·.raw)) fun _ => do
      Term.synthesizeSyntheticMVarsNoPostponing
      if (← Core.getMessageLog).hasErrors then
        return fields
      let rawFields := fields.raw[0].getArgs
      let lowered ← lowerFieldBindersLoop rawFields rawFields.size 0 (Array.mkEmpty rawFields.size)
      let nullNode := fields.raw[0].setArgs lowered
      return ⟨fields.raw.setArg 0 nullNode⟩

/-! ## 5. Command Elaborators -/

@[noinline] private def countMsgErrors (msgs : MessageLog) : Nat :=
  msgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0

@[noinline] private def setBoolOptFalseIfUnset (opts : Options) (opt : Lean.Option Bool) :
    Options :=
  if opts.contains opt.name then opts else opt.set opts false

@[command_elab quartzStructReifyCmd]
public def elabQuartzStructReify : CommandElab := fun stx => do
  match stx with
  | `(quartz_struct! $id:ident) =>
    let sName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    reifyQuartzStruct sName
  | _ => throwUnsupportedSyntax

@[command_elab quartzStructDeclCmd]
public def elabQuartzStructDecl : CommandElab := fun stx => do
  match stx with
  | `(quartz_struct! $id:ident $[$binders:bracketedBinder]* where $fields:structFields) =>
    let fields' ← lowerStructFields binders fields
    let structStx ← `(command|
      structure $id $binders* where
        $fields':structFields
    )
    let initErrs := countMsgErrors (← get).messages
    withScope (fun sc => { sc with
      opts := setBoolOptFalseIfUnset
        (setBoolOptFalseIfUnset sc.opts Lean.Meta.genSizeOf) Lean.Meta.genSizeOfSpec }) do
      elabCommand structStx
    if countMsgErrors (← get).messages > initErrs then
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
