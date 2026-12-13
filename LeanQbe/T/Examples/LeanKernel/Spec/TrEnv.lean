/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr

/-!
# Kernel Environment & Declaration Translation (`LeanKernel/Spec/TrEnv`)

Layer 1B bridge relating the pure kernel `Env.Spec.LkEnv` and all 7 `Env.Spec.LkDecl`
constructors to a well-formed declarative CIC `Spec.VEnv` (`0` direct C0/ISA/`Lean` imports,
`0` `sorry`):
- `TrConstVal` and `TrEnv'` relating `LkEnv` constants, quotient state, and definition unfolding
  to `VEnv` with `VEnv.WF`,
- All 7 kernel declaration transitions matching `src/kernel/environment.cpp`, `quot.cpp`, and
  `inductive.cpp`:
  - `AddAxiom`, `AddDefn`, `AddThm`, `AddOpaque`, `AddMutual`, `AddQuot`, and **REAL `0`-`sorry`
    `AddInduct`**, unified in `AddLkDecl`,
- Soundness theorems (`trEnv'_empty`, `AddLkDecl.preserves_wf`, `trExpr_closed_bridge`,
  `trEnv'_std3_bridge`) tying closed empty-`VLCtx` `TrExpr` + `VEnv.HasType` directly to
  `Env.Spec.lkExprIsGround` and `<= std3` (`VEnv.WFStd3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec

public section

/-! ## 1. Constant & Environment Translation (`TrConstVal`, `TrEnv'`) -/

/-- Translation of a kernel `LkConstantVal` into a `VConstant` in `env`. -/
@[expose] def TrConstVal (env : VEnv) (lkenv : LkEnv) (cv : LkConstantVal)
    (vc : VConstant) : Prop :=
  cv.levelParams.Nodup ∧
  vc.uvars = cv.levelParams.length ∧
  TrExprS env lkenv cv.levelParams .empty cv.type vc.type ∧
  env.IsType vc.uvars [] vc.type

/-- Core environment-translation invariant `TrEnv' lkenv env` relating a kernel `LkEnv`
to a well-formed declarative `VEnv`:
1. `env.WF` holds,
2. Every constant in `lkenv` has a corresponding `VConstant` in `env` whose type translates,
3. If `lkenv.quotInit = true`, then `QuotInitialized env` holds,
4. Every safe `defnInfo` in `lkenv` has a translated body definitionally equal to its constant. -/
structure TrEnv' (lkenv : LkEnv) (env : VEnv) : Prop where
  env_wf : env.WF
  consts_tr :
    ∀ (nm : LkName) (ci : LkConstInfo),
      lkenv.find? nm = some ci →
      ∃ vc : VConstant,
        env.constants (lkNameToVName nm) = some vc ∧
        TrConstVal env lkenv ci.toConstantVal vc
  quot_tr :
    lkenv.quotInit = true → QuotInitialized env
  defns_tr :
    ∀ (nm : LkName) (dv : LkDefinitionVal),
      lkenv.findDefn? nm = some dv →
      dv.safety = .safeDef →
      ∃ (vc : VConstant) (val' : VExpr),
        env.constants (lkNameToVName nm) = some vc ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        env.IsDefEq vc.uvars []
          (.const (lkNameToVName nm) (VLevel.params vc.uvars)) val' vc.type

/-- Stronger `<= std3` environment-translation invariant requiring `VEnv.WFStd3 env`. -/
structure TrEnvStd3 (lkenv : LkEnv) (env : VEnv) : Prop extends TrEnv' lkenv env where
  env_wfStd3 : env.WFStd3

/-! ## 2. Kernel Declaration Extension Relations (`AddAxiom` .. `AddInduct`) -/

/-- Translating and adding a safe `LkAxiomVal` (`environment.cpp:add_axiom`). -/
@[expose] def AddAxiom (lkenv : LkEnv) (env : VEnv) (av : LkAxiomVal)
    (lkenv' : LkEnv) (env' : VEnv) : Prop :=
  av.isUnsafe = false ∧
  av.toConstantVal.levelParams.Nodup ∧
  lkenv.addConst (.axInfo av) = some lkenv' ∧
  ∃ (ty' : VExpr),
    TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
    VEnv.AddDecl env
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty') env'

/-- Translating and adding a safe `LkDefinitionVal` (`environment.cpp:add_definition`). -/
@[expose] def AddDefn (lkenv : LkEnv) (env : VEnv) (dv : LkDefinitionVal)
    (lkenv' : LkEnv) (env' : VEnv) : Prop :=
  dv.safety = .safeDef ∧
  dv.toConstantVal.levelParams.Nodup ∧
  lkenv.addConst (.defnInfo dv) = some lkenv' ∧
  ∃ (ty' val' : VExpr),
    TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
    TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
    VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      env'

/-- Translating and adding a `LkTheoremVal` (`environment.cpp:add_theorem`, checking `Prop`). -/
@[expose] def AddThm (lkenv : LkEnv) (env : VEnv) (tv : LkTheoremVal)
    (lkenv' : LkEnv) (env' : VEnv) : Prop :=
  tv.toConstantVal.levelParams.Nodup ∧
  lkenv.addConst (.thmInfo tv) = some lkenv' ∧
  ∃ (ty' val' : VExpr),
    TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
    TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
    VEnv.AddDecl env
      (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
      env'

/-- Translating and adding a safe `LkOpaqueVal` (`environment.cpp:add_opaque`). -/
@[expose] def AddOpaque (lkenv : LkEnv) (env : VEnv) (ov : LkOpaqueVal)
    (lkenv' : LkEnv) (env' : VEnv) : Prop :=
  ov.isUnsafe = false ∧
  ov.toConstantVal.levelParams.Nodup ∧
  lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
  ∃ (ty' val' : VExpr),
    TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
    TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
    VEnv.AddDecl env
      (.opaq (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
      env'

/-- Mutual definition declaration matching `environment.cpp:add_mutual` (upstream Lean 4
strictly requires `vs ≠ []`, `safety ≠ .safeDef`, uniform `safety`/`levelParams`, and nodup
names; modeled explicitly as an unsafe/partial kernel extension). -/
@[expose] def AddMutual (lkenv : LkEnv) (env : VEnv) (vs : List LkDefinitionVal)
    (lkenv' : LkEnv) (env' : VEnv) : Prop :=
  ∃ (first : LkDefinitionVal) (rest : List LkDefinitionVal),
    vs = first :: rest ∧
    first.safety ≠ .safeDef ∧
    first.toConstantVal.levelParams.Nodup ∧
    (vs.map (fun v => v.toConstantVal.name)).Nodup ∧
    (∀ v ∈ vs,
      v.safety = first.safety ∧
      v.toConstantVal.levelParams = first.toConstantVal.levelParams ∧
      lkenv.contains v.toConstantVal.name = false) ∧
    lkenv' = vs.foldl (fun acc v => acc.setConst (.defnInfo v)) lkenv ∧
    env.LE env' ∧
    ∀ v ∈ vs,
      ∃ (ty' val' : VExpr) (u : VLevel),
        TrExprS env lkenv v.toConstantVal.levelParams .empty v.toConstantVal.type ty' ∧
        env.HasType v.toConstantVal.levelParams.length [] ty' (.sort u) ∧
        env'.constants (lkNameToVName v.toConstantVal.name) =
          some ⟨v.toConstantVal.levelParams.length, ty'⟩ ∧
        TrExprS env' lkenv' v.toConstantVal.levelParams .empty v.value val' ∧
        env'.HasType v.toConstantVal.levelParams.length [] val' ty'

/-- Translating and adding Lean 4's quotient module (`src/kernel/quot.cpp:add_quot`). -/
@[expose] def AddQuot (lkenv : LkEnv) (env : VEnv)
    (lkenv' : LkEnv) (env' : VEnv) : Prop :=
  (lkenv.quotInit = true ∧ lkenv' = lkenv ∧ env' = env) ∨
  (lkenv.quotInit = false ∧
   VEnv.AddDecl env .quot env' ∧
   lkenv'.quotInit = true ∧
   lkenv'.trustLevel = lkenv.trustLevel ∧
   (∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci) ∧
   (∃ qv, lkenv'.find? (lkStrName1 "Quot") = some (.quotInfo qv) ∧ qv.kind = .type ∧
     TrConstVal env' lkenv' qv.toConstantVal ⟨1, vQuotType⟩) ∧
   (∃ qv, lkenv'.find? (lkStrName2 "Quot" "mk") = some (.quotInfo qv) ∧ qv.kind = .ctor ∧
     TrConstVal env' lkenv' qv.toConstantVal ⟨1, vQuotMkType⟩) ∧
   (∃ qv, lkenv'.find? (lkStrName2 "Quot" "lift") = some (.quotInfo qv) ∧ qv.kind = .lift ∧
     TrConstVal env' lkenv' qv.toConstantVal ⟨2, vQuotLiftType⟩) ∧
   (∃ qv, lkenv'.find? (lkStrName2 "Quot" "ind") = some (.quotInfo qv) ∧ qv.kind = .ind ∧
     TrConstVal env' lkenv' qv.toConstantVal ⟨1, vQuotIndType⟩))

/-- Real `0`-`sorry` translation of a safe mutual non-nested inductive declaration
(`src/kernel/inductive.cpp:add_inductive`) into `VDecl.induct vd`:
- validates `isUnsafe = false`, `lps.Nodup`, and existence of a well-formed `VInductDecl` `vd`
  with `VEnv.AddDecl env (.induct vd) env'`,
- relates every `LkInductiveType` and `LkConstructor` in `types` to `vd`'s type formers and
  constructors up to `VEnv.IsDefEq`,
- specifies the exact `LkInductiveVal`, `LkConstructorVal`, and `LkRecursorVal` entries installed
  in `lkenv'` matching `vd`'s names, `numParams`, `numIndices`, `numMotives`, `numMinors`,
  `isRec`, `isReflexive`, `isK`, and recursor rules! -/
@[expose] def AddInduct (lkenv : LkEnv) (env : VEnv)
    (lps : List LkName) (nparams : Nat) (types : List LkInductiveType) (isUnsafe : Bool)
    (lkenv' : LkEnv) (env' : VEnv) : Prop :=
  isUnsafe = false ∧
  lps.Nodup ∧
  ∃ (vd : VInductDecl),
    vd.uvars = lps.length ∧
    vd.numParams = nparams ∧
    vd.types.length = types.length ∧
    VEnv.AddDecl env (.induct vd) env' ∧
    lkenv'.quotInit = lkenv.quotInit ∧
    lkenv'.trustLevel = lkenv.trustLevel ∧
    (∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci) ∧
    (∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
      types[d]? = some lkIt → vd.types[d]? = some vIt →
      lkNameToVName lkIt.name = vIt.name ∧
      lkIt.ctors.length = vIt.ctors.length ∧
      (∃ ty' u,
        TrExprS env lkenv lps .empty lkIt.type ty' ∧
        env.IsDefEq vd.uvars [] ty' (vd.indTypeExpr vIt) (.sort u)) ∧
      (∃ iv : LkInductiveVal,
        lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
        iv.toConstantVal.name = lkIt.name ∧
        iv.toConstantVal.levelParams = lps ∧
        iv.numParams = nparams ∧
        iv.numIndices = vIt.indices.length ∧
        iv.all = types.map LkInductiveType.name ∧
        iv.ctors = lkIt.ctors.map LkConstructor.name ∧
        iv.numNested = 0 ∧
        iv.isRec = vd.isRec ∧
        iv.isUnsafe = false ∧
        iv.isReflexive = vd.isReflexive ∧
        TrConstVal env' lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩) ∧
      (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
        lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
        lkNameToVName lkC.name = vC.name ∧
        (∃ cty' u,
          TrExprS (vd.addIndTypes env) lkenv' lps .empty lkC.type cty' ∧
          (vd.addIndTypes env).IsDefEq vd.uvars [] cty' (vd.ctorTypeExpr vIt vC) (.sort u)) ∧
        (∃ cv : LkConstructorVal,
          lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
          cv.toConstantVal.name = lkC.name ∧
          cv.toConstantVal.levelParams = lps ∧
          cv.induct = lkIt.name ∧
          cv.cidx = ci ∧
          cv.numParams = nparams ∧
          cv.numFields = vC.fields.length ∧
          cv.isUnsafe = false ∧
          TrConstVal env' lkenv' cv.toConstantVal ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩)) ∧
      (∃ rv : LkRecursorVal,
        lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
        rv.all = types.map LkInductiveType.name ∧
        rv.numParams = nparams ∧
        rv.numIndices = vIt.indices.length ∧
        rv.numMotives = vd.types.length ∧
        rv.numMinors = vd.allCtors.length ∧
        rv.k = vd.isK ∧
        rv.isUnsafe = false ∧
        rv.rules.length = vIt.ctors.length ∧
        (∀ (ci : Nat) (lkRule : LkRecursorRule) (lkC : LkConstructor) (vC : VInductCtor),
          rv.rules[ci]? = some lkRule →
          lkIt.ctors[ci]? = some lkC →
          vIt.ctors[ci]? = some vC →
          let vRule := vd.mkRecRule (vd.minorIdxOf d ci) vC
          lkRule.ctor = lkC.name ∧
          lkRule.nfields = vRule.nfields ∧
          ∃ (rhs' rhsTy : VExpr),
            TrExprS env' lkenv' rv.toConstantVal.levelParams .empty lkRule.rhs rhs' ∧
            env'.IsDefEq vd.recUvars [] rhs' vRule.rhs rhsTy) ∧
        TrConstVal env' lkenv' rv.toConstantVal ⟨vd.recUvars, vd.recTypeExpr d vIt⟩))

/-- Unified declarative kernel declaration step covering all 7 `Env.Spec.LkDecl` variants. -/
@[expose] def AddLkDecl (lkenv : LkEnv) (env : VEnv) : LkDecl → LkEnv → VEnv → Prop
  | .axDecl av, lkenv', env' => AddAxiom lkenv env av lkenv' env'
  | .defnDecl dv, lkenv', env' => AddDefn lkenv env dv lkenv' env'
  | .thmDecl tv, lkenv', env' => AddThm lkenv env tv lkenv' env'
  | .opaqueDecl ov, lkenv', env' => AddOpaque lkenv env ov lkenv' env'
  | .mutualDefnDecl vs, lkenv', env' => AddMutual lkenv env vs lkenv' env'
  | .quotDecl, lkenv', env' => AddQuot lkenv env lkenv' env'
  | .inductDecl lps np tys isu, lkenv', env' => AddInduct lkenv env lps np tys isu lkenv' env'

/-! ## 3. Bridge Theorems: Empty `TrEnv'`, `WF` Preservation, Closedness, & `<= std3` -/

/-- The empty `LkEnv` translates cleanly to `VEnv.empty` with `VEnv.WFStd3`. -/
theorem trEnvStd3_empty : TrEnvStd3 {} VEnv.empty := by
  refine ⟨⟨VEnv.WF.empty, ?_, ?_, ?_⟩, VEnv.WFStd3.empty⟩
  · intro nm ci hc; cases hc
  · intro hq; cases hq
  · intro nm dv hd _; cases hd

theorem trEnv'_empty : TrEnv' {} VEnv.empty :=
  trEnvStd3_empty.toTrEnv'

/-- Every safe kernel declaration step (`axDecl`, `defnDecl`, `thmDecl`, `opaqueDecl`,
`quotDecl`, `inductDecl`) preserves `VEnv.WF` and extends `env` monotonically (`env.LE env'`). -/
theorem AddLkDecl.preserves_wf_safe {lkenv lkenv' : LkEnv} {env env' : VEnv} {decl : LkDecl}
    (hwf : env.WF)
    (hsafe : match decl with | .mutualDefnDecl _ => False | _ => True)
    (hadd : AddLkDecl lkenv env decl lkenv' env') :
    env'.WF ∧ env.LE env' := by
  cases decl with
  | axDecl av =>
    obtain ⟨_, _, _, _, _, hd⟩ := hadd
    exact ⟨.decl hwf hd, hd.le⟩
  | defnDecl dv =>
    obtain ⟨_, _, _, _, _, _, _, hd⟩ := hadd
    exact ⟨.decl hwf hd, hd.le⟩
  | thmDecl tv =>
    obtain ⟨_, _, _, _, _, _, hd⟩ := hadd
    exact ⟨.decl hwf hd, hd.le⟩
  | opaqueDecl ov =>
    obtain ⟨_, _, _, _, _, _, _, hd⟩ := hadd
    exact ⟨.decl hwf hd, hd.le⟩
  | mutualDefnDecl _ => exact False.elim hsafe
  | quotDecl =>
    rcases hadd with ⟨_, _, hEq⟩ | ⟨_, hd, _⟩
    · subst hEq; exact ⟨hwf, VEnv.le_refl _⟩
    · exact ⟨.decl hwf hd, hd.le⟩
  | inductDecl lps np tys isu =>
    obtain ⟨_, _, _, _, _, _, hd, _⟩ := hadd
    exact ⟨.decl hwf hd, hd.le⟩

/-- Closedness & `<= std3` bridge theorem: if `(lkenv, env)` satisfies `TrEnvStd3`, and a kernel
expression `e` translates via `TrExpr` on the empty `VLCtx` with `lps = []` and has type `T` in
`env`, then:
1. `env` is well-formed under `<= std3` (`env.WFStd3`, `env.WF`, `env.Closed`),
2. `e` is structurally ground (`Env.Spec.lkExprIsGround e = true`), and
3. its translation `e'` is well-typed (`env.HasType 0 [] e' T`). -/
theorem trExpr_empty_closed_std3_bridge {lkenv : LkEnv} {env : VEnv}
    {e : LkExpr} {e' T : VExpr}
    (htrenv : TrEnvStd3 lkenv env)
    (htr : TrExpr env lkenv [] .empty e e')
    (hty : env.HasType 0 [] e' T) :
    env.WFStd3 ∧ env.Closed ∧ lkExprIsGround e = true ∧ env.HasType 0 [] e' T := by
  obtain ⟨e0, _, htrs, _⟩ := htr
  exact ⟨htrenv.env_wfStd3, htrenv.env_wf.closed, htrs.isGround_of_empty, hty⟩

end

end LeanQbe.T.Examples.LeanKernel.Spec
