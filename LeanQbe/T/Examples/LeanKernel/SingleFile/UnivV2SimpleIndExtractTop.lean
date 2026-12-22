/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSem
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` True Universal `0`-`hwfb` Extraction
(`SingleFile/UnivV2SimpleIndExtractTop`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) master universal
extraction theorem for compiled **`lk_sf_v2_ad_add_inductive`** (`32/32` of `lkSfV2SimpleIndMod`)
over **`MR 123` Pass-1 Plain `SfL2BudgetApi` (`M = 0, fl = 128`,
`maxB ≥ minFloor + 3354 * stepCost`)**:

1. **Zero `hwfb` Input Hypothesis**:
   - Neither `InductWFB`, `v2InductWFBSem`, `CanLargeElim`, `v2CanLargeElimSem`, `SynthClosed`,
     `RespectsStdHooks`, nor `vd : VInductDecl` is taken as an input hypothesis.
   - `v2Ind_extract_sound_all_regimes` constructs `vd` directly from the raw passing runtime
     checks of `SimpleInductV2` and proves exhaustive 3-regime soundness:
     - **Regime A** (direct standard inductives — large-elim AND `¬ CanLargeElim` small-elim):
       `InductWFB`, `RespectsStdHooks`, `AddDeclCastB`, `WFStd3CastB`, `TrEnvCastB`, `env.LE`,
       `EnvFreshAligned`.
     - **Regime D** (polymorphic `Box.{u}` / eta-struct via `v2CanLargeElimSem`):
       `v2CanLargeElimSem`, `v2InductWFBSem`, `v2NonRecEnvTyped`, `RespectsStdHooks`, `Closed`,
       `env.LE`, `EnvFreshAligned`, `v2TrEnvFields`, and full `SemHierarchy`
       `EnvUsesOnlyDeclared ∧ EnvModel ∧ DefEqSubtermOk ∧ HasAllStdHooks ∧ DefEqSemHasType ∧
       OneCtorProjSem`.
     - **Regime C** (canonicalized `vdC` — BOTH `Prop`-impredicative `has_large_elim = 0`
       empty-rules AND `isK = 0` on `IsKTarget`): `InductWFB`, `RespectsStdHooks`, `AddDeclCastB`,
       `WFStd3CastB`, `env.LE`, `EnvFreshAligned`, plus literal `TrEnvCastB` (`largeElim = true`)
       or `SemHierarchy` `Model` + `rv.rules = [] ∧ rv.k = false` + `HasTypeCastB` at `u = 0`
       (`largeElim = false`).
2. **Zero `hExec` Cheat**:
   - The compiled execution premise `hPre : v2AdAddInductiveSpec Γpre xs m Q (fun _ _ _ _ => False)`
     mentions ONLY the caller's arbitrary postcondition `Q : Post [i32]`.
   - `v2AdAddInductiveSpec_extract` walks ALL 19 header/init steps (closing all 13 early-exit
     error branches automatically) and ALL 6 compiled pipeline stages (closing all 6 stage error
     branches automatically), invoking `v2Ind_extract_sound_all_regimes` ONLY when every check
     and declaration stage succeeds (`rc = 0#32`).
3. **Unconditional `Sort 0..8` Consistency & Full `7/7` TC Coupling (`M = 0, fl = 128`)**:
   - `lk_sf_v2_ad_add_inductive_univ_extract_m0_fl128`
   - `lk_sf_v2_ad_add_inductive_univ_extract_consistent_sort8_m0_fl128`
   - `lk_sf_v2_ad_add_inductive_univ_extract_with_tc_all7_m0_fl128`
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2SimpleIndExtractTop: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractTop

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Core.Spec Env.Spec Env.AddDeclProofs Env.QuotProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.FullWpL3Plain SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcEnvBridgeBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3
open SingleFile.UnivTcFullCicClose
open SingleFile.UnivTcZeroAlgBase SingleFile.UnivTcBudgetStepSoundBase
open SingleFile.UnivTcBudgetStepSoundScc SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundSem
open SingleFile.UnivV2SimpleIndSoundTop
open SingleFile.UnivV2SimpleIndExtractBase SingleFile.UnivV2SimpleIndExtractSemBase
open SingleFile.UnivV2SimpleIndExtractSem SingleFile.UnivV2SimpleIndExtractChecks

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓ1b sfCanonΓ2

public section

/-! ## 1. Pure `0`-`hwfb` 3-Regime Extraction & Soundness Predicates -/

/-- The three environment-translation fields of `TrEnvCastB` (`consts_tr`, `quot_tr`, `defns_tr`),
decoupled from syntactic `WFStd3CastB` so Regime D (`Box.{u}`, `v2CanLargeElimSem`) preserves full
constant/quot/definition translation alongside its `SemHierarchy` semantic model tower. -/
@[expose] def v2TrEnvFields (env : Spec.VEnv) (lkenv : LkEnv) : Prop :=
  (∀ (nm : LkName) (ci : LkConstInfo),
    lkenv.find? nm = some ci →
    ∃ vc : VConstant,
      env.constants (lkNameToVName nm) = some vc ∧
      ci.toConstantVal.levelParams.Nodup ∧
      vc.uvars = ci.toConstantVal.levelParams.length ∧
      TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type) ∧
  (lkenv.quotInit = true → QuotInitialized env) ∧
  (∀ (nm : LkName) (dv : LkDefinitionVal),
    lkenv.findDefn? nm = some dv →
    dv.safety = .safeDef →
    ∃ (vc : VConstant) (val' : VExpr),
      env.constants (lkNameToVName nm) = some vc ∧
      TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
      env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩)

/-- Unified 3-regime extraction outcome produced on every `rc = 0#32` return of
`lk_sf_v2_ad_add_inductive` (Regime A direct standard inductives, Regime D polymorphic `Box.{u}`
via `v2CanLargeElimSem`, Regime C canonicalized `vdC` including `Prop`-impredicative
`has_large_elim = 0` empty-rules). -/
@[expose] def v2IndExtractOutcome.{u} (InBound : Nat → Prop) (budSub bud : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv) : Prop :=
  let budSub' := addInductBudget (InBound := InBound) budSub vd okInd
  let bud' := addInductBudget (InBound := InBound) bud vd okInd
  let oc' := fun I np ni nf nrecs curIdx =>
    oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
  let ocSem' := fun I np ni nf nrecs curIdx =>
    oc I np ni nf nrecs curIdx ∨
    DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx ∨
    (¬ vd.CanLargeElim ∧ v2DeclOneCtorFieldSem vd I np ni nf nrecs curIdx)
  -- Regime A: Direct standard inductive (large-elim OR `¬ CanLargeElim` small-elim)
  (InductWFB InBound budSub env vd okInd ∧
   RespectsStdHooks (.induct vd) ∧
   AddDeclCastB InBound budSub bud env oc (.induct vd) budSub' bud' (vd.addInduct env) ∧
   WFStd3CastB InBound budSub' bud' (vd.addInduct env) oc' ∧
   TrEnvCastB InBound budSub' bud' (vd.addInduct env) oc' lkenv' ∧
   env.LE (vd.addInduct env) ∧
   EnvFreshAligned lkenv' (vd.addInduct env)) ∨
  -- Regime D: Polymorphic `Box.{u}` / eta-struct via `v2CanLargeElimSem`
  (vd.largeElim = true ∧ ¬ vd.CanLargeElim ∧ v2CanLargeElimSem vd ∧
   v2InductWFBSem InBound budSub env vd okInd ∧
   v2NonRecEnvTyped InBound budSub env vd okInd ∧
   RespectsStdHooks (.induct vd) ∧
   (vd.addInduct env).Closed ∧
   env.LE (vd.addInduct env) ∧
   EnvFreshAligned lkenv' (vd.addInduct env) ∧
   v2TrEnvFields (vd.addInduct env) lkenv' ∧
   (∀ H : SemHierarchy.{u} InBound,
     EnvUsesOnlyDeclared (vd.addInduct env) ∧
     ∃ M' : ConstInterp H,
       EnvModel H bud' (vd.addInduct env) M' ∧
       DefEqSubtermOk H budSub' (vd.addInduct env) M' ∧
       HasAllStdHooks H (vd.addInduct env) M' ∧
       DefEqSemHasType H bud' (vd.addInduct env) M' ∧
       OneCtorProjSem H bud' (vd.addInduct env) M' ocSem')) ∨
  -- Regime C: Canonicalized `vdC` (`Prop`-impredicative `has_large_elim = 0` OR `isK = 0`)
  (vd.CanLargeElim ∧
   ∃ isKC : Bool,
     let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
     let budSubC' := addInductBudget (InBound := InBound) budSub vdC okInd
     let budC' := addInductBudget (InBound := InBound) bud vdC okInd
     let ocC' := fun I np ni nf nrecs curIdx =>
       oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vdC) I np ni nf nrecs curIdx
     (isKC = true ↔ vd.IsKTarget) ∧
     InductWFB InBound budSub env vdC okInd ∧
     RespectsStdHooks (.induct vdC) ∧
     AddDeclCastB InBound budSub bud env oc (.induct vdC) budSubC' budC' (vdC.addInduct env) ∧
     WFStd3CastB InBound budSubC' budC' (vdC.addInduct env) ocC' ∧
     env.LE (vdC.addInduct env) ∧
     EnvFreshAligned lkenv' (vdC.addInduct env) ∧
     ((vd.largeElim = true ∧
       TrEnvCastB InBound budSubC' budC' (vdC.addInduct env) ocC' lkenv') ∨
      (vd.largeElim = false ∧
       (∀ H : SemHierarchy.{u} InBound,
         ∃ M' : ConstInterp H,
           EnvModel H budC' (vdC.addInduct env) M' ∧
           DefEqSubtermOk H budSubC' (vdC.addInduct env) M' ∧
           HasAllStdHooks H (vdC.addInduct env) M' ∧
           DefEqSemHasType H budC' (vdC.addInduct env) M' ∧
           OneCtorProjSem H budC' (vdC.addInduct env) M' ocC') ∧
       ∀ vIt, vd.types = [vIt] →
         ∃ rv : LkRecursorVal,
           lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
           rv.rules = [] ∧ rv.k = false ∧
           rv.toConstantVal.levelParams.Nodup ∧
           vdC.uvars = rv.toConstantVal.levelParams.length ∧
           TrExprS (vdC.addInduct env) lkenv' rv.toConstantVal.levelParams .empty
             rv.toConstantVal.type
             ((vdC.recTypeExpr 0 vIt).instL (.zero :: VLevel.params vdC.uvars)) ∧
           ∀ (v : Nat → Nat),
             budC'.okConst vIt.name.mkRec (0 :: (VLevel.params vdC.uvars).map (·.eval v)) →
             HasTypeCastB InBound budC' (vdC.addInduct env) ocC' vdC.uvars v []
               (.const vIt.name.mkRec (.zero :: VLevel.params vdC.uvars))
               ((vdC.recTypeExpr 0 vIt).instL (.zero :: VLevel.params vdC.uvars)))))

/-- Raw Stage-1 runtime checks extracted when `lk_v2_ind_check_type` returns `0#32`. -/
@[expose] def v2Stage1CheckOk (InBound : Nat → Prop) (budSub : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (okInd : List Nat → Prop) : Prop :=
  (∃ us0, us0.length = lps.length ∧ okInd us0) ∧
  resLvl.WF lps.length ∧
  lkenv.find? lkIt.name = none ∧
  lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none ∧
  (lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk) ∧
  ∀ us, us.length = lps.length → okInd us →
    let v := fun i => us.getD i 0
    InBound (resLvl.eval v) ∧
    VTelescopeWFB InBound budSub env lps.length v [] params ∧
    VTelescopeWFB InBound budSub env lps.length v params.reverse indices

/-- Raw Stage-2 flag & elim guards extracted when `lk_v2_ind_check_flags_and_elim` returns
`0#32`. -/
@[expose] def v2Stage2CheckOk (lkIt : LkInductiveType) (indices : List VExpr) (resLvl : VLevel)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool) : Prop :=
  (isImpredB = true → resLvl.IsZero) ∧
  (hasProjsB = false → hasEtaB = false) ∧
  (hasProjsB = true → lkIt.ctors.length = 1 ∧ indices = [] ∧ isImpredB = false ∧
    (hasEtaB = true → isRecB = false)) ∧
  (isKB = true → resLvl.IsZero ∧ lkIt.ctors.length = 1) ∧
  (hasLEB = true → isImpredB = false ∧
    (isNotZeroB = false → lkIt.ctors.length ≤ 1 ∧
      (lkIt.ctors.length = 1 → hasEtaB = true ∨ isKB = true))) ∧
  (isNotZeroB = true → resLvl.IsNotZero)

/-- Raw Stage-3 constructor & std3-hook checks extracted when `lk_v2_ind_check_ctors` returns
`0#32` (ZERO `InductWFB`, ZERO `CanLargeElim`, ZERO `RespectsStdHooks`!). -/
@[expose] def v2Stage3CheckOk (InBound : Nat → Prop) (budSub : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (okInd : List Nat → Prop) (isRecB isImpredB isKB hasProjsB hasLEB : Bool) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) ∧
  (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup ∧
  (∀ c ∈ lkIt.ctors,
    lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
    lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec) ∧
  (∀ c ∈ vCtors, c.name ≠ vNameQuot ∧ c.name ≠ vNameQuotMk) ∧
  (isKB = true → ∀ c ∈ vCtors, c.fields = []) ∧
  (isRecB = false → vd.isRec = false) ∧
  (∀ c ∈ vCtors, ∀ idx ∈ c.indices, vd.hasIndOcc idx = false) ∧
  (∀ c ∈ vCtors, ∀ i < c.fields.length,
    isImpredB = false →
      (c.fieldSorts.getD i .zero).LE resLvl ∨
      (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
  (∀ us, us.length = lps.length → okInd us →
    let v := fun i => us.getD i 0
    let budInd := addIndTypesBudget budSub vd okInd
    ∀ c ∈ vCtors,
      VCtorFieldsWFB InBound budInd vd (vd.addIndTypes env) v 0 params.reverse
        c.fields c.fieldSorts ∧
      VIndexArgsWFB InBound budInd (vd.addIndTypes env) lps.length params.length
        c.fields.length v (c.fields.reverse ++ params.reverse) [] c.indices indices) ∧
  (isRecB = false →
    ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∀ c ∈ vCtors,
        VCtorFieldsWFB InBound budSub vd env v 0 params.reverse c.fields c.fieldSorts ∧
        VIndexArgsWFB InBound budSub env lps.length params.length c.fields.length
          v (c.fields.reverse ++ params.reverse) [] c.indices indices) ∧
  (vNameEq ∈ vd.allDeclaredNames →
    (env.constants vNameEq).isSome = true ∨
    { vd with largeElim := true, isK := true } = canonEqDecl) ∧
  (vNameIff ∈ vd.allDeclaredNames →
    (env.constants vNameIff).isSome = true ∨
    { vd with largeElim := true, isK := false } = canonIffDecl) ∧
  (vNameNonempty ∈ vd.allDeclaredNames →
    (env.constants vNameNonempty).isSome = true ∨ vd = canonNonemptyDecl) ∧
  (stdFalseName ∈ vd.allDeclaredNames →
    (env.constants stdFalseName).isSome = true ∨
    { vd with largeElim := true, isK := false } = canonFalseDecl)

/-- Raw Stage 4–6 declared environment translation extracted when `lk_v2_ind_check_rec` returns
`0#32`. -/
@[expose] def v2Stage6DeclOk (env : Spec.VEnv) (lkenv lkenv' : LkEnv)
    (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
    (resLvl : VLevel) (vCtors : List VInductCtor) (hasLEB isKB : Bool) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  lkenv'.quotInit = lkenv.quotInit ∧
  (∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci) ∧
  AddInductDomainClosed lkenv lkenv' [lkIt] ∧
  (∃ iv : LkInductiveVal, lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
    iv.toConstantVal.levelParams.Nodup ∧ vd.uvars = iv.toConstantVal.levelParams.length ∧
    TrExprS (vd.addIndTypes env) lkenv' iv.toConstantVal.levelParams .empty
      iv.toConstantVal.type (vd.indTypeExpr vIt)) ∧
  (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
    lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
    lkNameToVName lkC.name = vC.name ∧
    ∃ cv : LkConstructorVal, lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
      cv.toConstantVal.levelParams.Nodup ∧ vd.uvars = cv.toConstantVal.levelParams.length ∧
      TrExprS (vd.addIndTypes env) lkenv' cv.toConstantVal.levelParams .empty
        cv.toConstantVal.type (vd.ctorTypeExpr vIt vC)) ∧
  (∃ rv : LkRecursorVal,
    lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
    (hasLEB = false → rv.rules = [] ∧ rv.k = false) ∧
    rv.toConstantVal.levelParams.Nodup ∧ vd.recUvars = rv.toConstantVal.levelParams.length ∧
    TrExprS (vd.addIndTypes env) lkenv' rv.toConstantVal.levelParams .empty
      rv.toConstantVal.type (vd.recTypeExpr 0 vIt))

/-- Pure `Prop` conjunction of the 6 compiled stage runtime-check observation refinements on `Γc`
(NO new structure/inductive/class/abbrev-Hyp, ZERO `InductWFB`/`CanLargeElim`/`WFStd3CastB`!). -/
@[expose] def v2IndStagesObs (InBound : Nat → Prop) (budSub : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (Γc : Env)
    (St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop)
    (St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop)
    (St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop)
    (St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop) : Prop :=
  (∀ st lps lkIt m0 Q0, St0 st lps lkIt m0 →
    Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False) →
    Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params indices resLvl okInd,
          v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
          St1 st lps lkIt params indices resLvl okInd m1))
      (fun _ _ _ _ => False)) ∧
  (∀ st lps lkIt params indices resLvl okInd m1 Q1,
    St1 st lps lkIt params indices resLvl okInd m1 →
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q1 (fun _ _ _ _ => False) →
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => Q1 r m2 ∧ (r.1 = 0#32 →
        ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
          v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
            isNotZeroB ∧
          St2 st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB
            hasLEB isNotZeroB m2))
      (fun _ _ _ _ => False)) ∧
  (∀ st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
    isNotZeroB m2 Q2,
    St2 st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB m2 →
    Γc "lk_v2_ind_check_ctors" [i64] [i32] (st, ()) m2 Q2 (fun _ _ _ _ => False) →
    Γc "lk_v2_ind_check_ctors" [i64] [i32] (st, ()) m2
      (fun r m3 => Q2 r m3 ∧ (r.1 = 0#32 →
        ∃ vCtors,
          v2Stage3CheckOk InBound budSub env lkenv lps lkIt params indices resLvl vCtors okInd
            isRecB isImpredB isKB hasProjsB hasLEB ∧
          St3 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB
            hasEtaB hasLEB isNotZeroB m3))
      (fun _ _ _ _ => False)) ∧
  (∀ st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
    hasLEB isNotZeroB m3 Q3,
    St3 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m3 →
    Γc "lk_v2_ind_declare_ind_ctors" [i64] [i32] (st, ()) m3 Q3 (fun _ _ _ _ => False) →
    Γc "lk_v2_ind_declare_ind_ctors" [i64] [i32] (st, ()) m3
      (fun r m4 => Q3 r m4 ∧ (r.1 = 0#32 →
        St4 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB
          hasEtaB hasLEB isNotZeroB m4))
      (fun _ _ _ _ => False)) ∧
  (∀ st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
    hasLEB isNotZeroB m4 Q4,
    St4 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m4 →
    Γc "lk_v2_ind_declare_rec" [i64] [i32] (st, ()) m4 Q4 (fun _ _ _ _ => False) →
    Γc "lk_v2_ind_declare_rec" [i64] [i32] (st, ()) m4
      (fun r m5 => Q4 r m5 ∧ (r.1 = 0#32 →
        St5 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB
          hasEtaB hasLEB isNotZeroB m5))
      (fun _ _ _ _ => False)) ∧
  (∀ st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
    hasLEB isNotZeroB m5 Q5,
    St5 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m5 →
    Γc "lk_v2_ind_check_rec" [i64] [i32] (st, ()) m5 Q5 (fun _ _ _ _ => False) →
    Γc "lk_v2_ind_check_rec" [i64] [i32] (st, ()) m5
      (fun r m6 => Q5 r m6 ∧ (r.1 = 0#32 →
        ∃ lkenv' : LkEnv,
          v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors hasLEB isKB))
      (fun _ _ _ _ => False))

/-- Pure `Prop` header-check observation (`lk_v2_ind_check_dup_lparams` +
`lk_ngen_init_kernel_fresh`) bridging entry pointers to `St0`. -/
@[expose] def v2IndHeaderObs (Γc : Env) (tc_ctx rt pool envPtr declPtr : BitVec 64)
    (LpsOk : BitVec 64 → List LkName → Prop)
    (St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop) : Prop :=
  (∀ (lpsPtr : BitVec 64) (m10 : Mem 64) (Q0 : Post [i32]),
    tc_ctx ≠ 0#64 → rt ≠ 0#64 → envPtr ≠ 0#64 → declPtr ≠ 0#64 →
    Γc "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (pool, lpsPtr, ()) m10 Q0
      (fun _ _ _ _ => False) →
    Γc "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (pool, lpsPtr, ()) m10
      (fun r m11 => Q0 r m11 ∧ (r.1 = 0#32 → ∃ lps : List LkName, lps.Nodup ∧ LpsOk lpsPtr lps))
      (fun _ _ _ _ => False)) ∧
  (∀ (st lpsPtr : BitVec 64) (lps : List LkName) (m42 : Mem 64) (Q0 : Post [i32]),
    LpsOk lpsPtr lps →
    Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42 Q0
      (fun _ _ _ _ => False) →
    Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42
      (fun r m43 => Q0 r m43 ∧ (r.1 ≠ 0#32 → ∃ lkIt : LkInductiveType, St0 st lps lkIt m43))
      (fun _ _ _ _ => False))

private theorem v2RecTypeExpr_isK_irrel (d : VInductDecl) (k : Bool) (idx : Nat)
    (it : VInductType) :
    ({ d with isK := k }).recTypeExpr idx it = d.recTypeExpr idx it := by
  let d' : VInductDecl := { d with isK := k }
  have hOcc : ∀ e, d'.hasIndOcc e = d.hasIndOcc e := fun _ => rfl
  have hPva : ∀ dep t, d'.parseValidIndApp dep t = d.parseValidIndApp dep t := fun _ _ => rfl
  have hPrf : ∀ fi acc e, d'.parseRecFieldAux fi acc e = d.parseRecFieldAux fi acc e := by
    intro fi acc e; induction e generalizing acc with
    | forallE _ _ _ ihb => simp only [VInductDecl.parseRecFieldAux, hOcc, ihb]
    | _ => simp only [VInductDecl.parseRecFieldAux, hPva]
  have hRf : ∀ c, d'.recFieldsOf c = d.recFieldsOf c := by
    intro c
    have hGo : ∀ fi fs,
        VInductDecl.recFieldsOf.go d' fi fs = VInductDecl.recFieldsOf.go d fi fs := by
      intro fi fs; induction fs generalizing fi with
      | nil => rfl
      | cons f rest ih =>
        simp only [VInductDecl.recFieldsOf.go, hOcc, VInductDecl.parseRecField, hPrf, ih]
    exact hGo 0 c.fields
  have hMb : ∀ n c, d'.minorBase n c = d.minorBase n c := by
    intro n c; unfold VInductDecl.minorBase; simp only [hRf]; rfl
  have hMt : d'.minorTele = d.minorTele := by
    unfold VInductDecl.minorTele
    have hEq : (fun mi (entry : Nat × VInductCtor) => (d'.minorBase entry.1 entry.2).liftN mi 0) =
        (fun mi (entry : Nat × VInductCtor) => (d.minorBase entry.1 entry.2).liftN mi 0) := by
      funext mi entry; rw [hMb]
    change d.allCtors.mapIdx _ = d.allCtors.mapIdx _
    rw [hEq]
  have hShift : d'.shiftRec = d.shiftRec := funext fun _ => rfl
  have hMot : d'.motiveTele = d.motiveTele := rfl
  have hIndLvls : d'.indLvlsInRec = d.indLvlsInRec := rfl
  change d'.recTypeExpr idx it = d.recTypeExpr idx it
  unfold VInductDecl.recTypeExpr
  rw [hShift, hMot, hMt, hIndLvls]; rfl

private theorem v2Ind_le_addInduct_from_types {env : Spec.VEnv} {vd : VInductDecl}
    {vIt : VInductType} (hSingle : vd.types = [vIt])
    (hle : env.LE (vd.addInduct env))
    (hIndLookup : (vd.addInduct env).constants vIt.name = some ⟨vd.uvars, vd.indTypeExpr vIt⟩) :
    (vd.addIndTypes env).LE (vd.addInduct env) := by
  refine ⟨fun nm ci h => ?_, fun df hdf => ?_⟩
  · simp only [VInductDecl.addIndTypes, hSingle, List.foldl_cons, List.foldl_nil,
      Spec.VEnv.addConstRaw] at h
    split at h
    · rename_i heq; subst heq; injection h with hci; subst hci; exact hIndLookup
    · exact hle.1 nm ci h
  · simp only [VInductDecl.addIndTypes, hSingle, List.foldl_cons, List.foldl_nil,
      Spec.VEnv.addConstRaw] at hdf
    exact hle.2 df hdf

private theorem v2Ind_trEnvFields_of_lookups {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {vd : VInductDecl} {vIt : VInductType} {lkIt : LkInductiveType}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hle : env.LE (vd.addInduct env))
    (hNameEq : lkNameToVName lkIt.name = vIt.name)
    (hCtorsLen : lkIt.ctors.length = vIt.ctors.length)
    (hQuotEq : lkenv'.quotInit = lkenv.quotInit)
    (hPresOld : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci)
    (hDomClosed : AddInductDomainClosed lkenv lkenv' [lkIt])
    (hIndIn : (vd.addInduct env).constants vIt.name = some ⟨vd.uvars, vd.indTypeExpr vIt⟩)
    (hCtorIn : ∀ (ci : Nat) (vC : VInductCtor), vIt.ctors[ci]? = some vC →
      (vd.addInduct env).constants vC.name = some ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩)
    (hRecIn : (vd.addInduct env).constants vIt.name.mkRec =
      some ⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩)
    (hIndTr : ∃ iv : LkInductiveVal, lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
      iv.toConstantVal.levelParams.Nodup ∧ vd.uvars = iv.toConstantVal.levelParams.length ∧
      TrExprS (vd.addInduct env) lkenv' iv.toConstantVal.levelParams .empty
        iv.toConstantVal.type (vd.indTypeExpr vIt))
    (hCtorsTr : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      ∃ cv : LkConstructorVal, lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
        cv.toConstantVal.levelParams.Nodup ∧ vd.uvars = cv.toConstantVal.levelParams.length ∧
        TrExprS (vd.addInduct env) lkenv' cv.toConstantVal.levelParams .empty
          cv.toConstantVal.type (vd.ctorTypeExpr vIt vC))
    (hRecTr : ∃ rv : LkRecursorVal,
      lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
      rv.toConstantVal.levelParams.Nodup ∧ vd.recUvars = rv.toConstantVal.levelParams.length ∧
      TrExprS (vd.addInduct env) lkenv' rv.toConstantVal.levelParams .empty
        rv.toConstantVal.type (vd.recTypeExpr 0 vIt)) :
    v2TrEnvFields (vd.addInduct env) lkenv' := by
  refine ⟨?_, ?_, ?_⟩
  · intro nm ci hfind
    rcases hDomClosed nm ci hfind with hold | ⟨d, lkIt', hlkIt', hnew⟩
    · obtain ⟨vc, hvc, hnd, huv, htrE⟩ := htr.consts_tr nm ci hold
      exact ⟨vc, hle.1 _ _ hvc, hnd, huv, trExprS_mono_env hle hPresOld htrE⟩
    · cases d with
      | succ d' => simp at hlkIt'
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hlkIt'; subst hlkIt'
        rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨ciIdx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
        · obtain ⟨iv, hivFind, hnd, huv, htrE⟩ := hIndTr
          rw [hivFind] at hfind; injection hfind with h1; injection h1 with h2; subst h2
          rw [hNameEq]; exact ⟨⟨vd.uvars, vd.indTypeExpr vIt⟩, hIndIn, hnd, huv, htrE⟩
        · have hcLt : ciIdx < vIt.ctors.length := by
            rw [← hCtorsLen]; exact (List.getElem?_eq_some_iff.mp hlkC).1
          obtain ⟨vC, hvC⟩ := Option.isSome_iff_exists.mp
            (List.getElem?_eq_some_iff.mpr ⟨hcLt, rfl⟩ ▸ Option.isSome_some)
          obtain ⟨hcNm, cv, hcvFind, hnd, huv, htrE⟩ := hCtorsTr ciIdx lkC vC hlkC hvC
          rw [hcvFind] at hfind; injection hfind with h1; injection h1 with h2; subst h2
          rw [hcNm]
          exact ⟨⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩, hCtorIn ciIdx vC hvC, hnd, huv, htrE⟩
        · obtain ⟨rv, hrvFind, hnd, huv, htrE⟩ := hRecTr
          rw [← hNameEq] at hrvFind; rw [hrvFind] at hfind
          injection hfind with h1; injection h1 with h2; subst h2
          rw [lkNameToVName_vNameToLkName, hNameEq]
          exact ⟨⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩, hRecIn, hnd, huv, htrE⟩
  · intro hq'
    rw [hQuotEq] at hq'; have hq0 := htr.quot_tr hq'
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
  · intro nm dv hfd hs
    unfold LkEnv.findDefn? at hfd
    cases hf : lkenv'.find? nm with
    | none => simp [hf] at hfd
    | some ci =>
      rw [hf] at hfd
      cases ci with
      | defnInfo dv0 =>
        simp only [Option.some.injEq] at hfd; subst hfd
        rcases hDomClosed nm (.defnInfo dv0) hf with hold | ⟨d, lkIt', hlkIt', hnew⟩
        · have hfd0 : lkenv.findDefn? nm = some dv0 := by simp [LkEnv.findDefn?, hold]
          obtain ⟨vc, val', hvc, htrV, hdf⟩ := htr.defns_tr nm dv0 hfd0 hs
          exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hPresOld htrV, hle.2 _ hdf⟩
        · rcases hnew with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _
      | recInfo _ => simp at hfd

/-- **Master Pure `0`-`hwfb` Extraction + 3-Regime Soundness (`v2Ind_extract_sound_all_regimes`)**:
starting ONLY from `htr : TrEnvCastB`, `hFresh : EnvFreshAligned`, raw passing runtime checks
(`hLpsNodup`, `v2Stage1CheckOk`, `v2Stage2CheckOk`, `v2Stage3CheckOk` — ZERO `vd`, ZERO `hwfb`,
ZERO `CanLargeElim`, ZERO `RespectsStdHooks`!), and Stage 4–6 `v2Stage6DeclOk`, constructs `vd`
and proves `v2IndExtractOutcome` across ALL 3 regimes! -/
theorem v2Ind_extract_sound_all_regimes.{u} {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv}
    (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (okInd : List Nat → Prop)
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hLpsNodup : lps.Nodup)
    (hS1 : v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd)
    (hS2 : v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB)
    (hS3 : v2Stage3CheckOk InBound budSub env lkenv lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasLEB)
    (hS6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors hasLEB isKB) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    lps.Nodup ∧ v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv' := by
  intro vIt vd
  obtain ⟨hOkNE, hResLvlWF, hIndAbsent, hRecAbsent, hIndNoQ, hTele1⟩ := hS1
  obtain ⟨hImpZero, hProjs0, hProjs1, hIsK2, hLE2, hNZGuard⟩ := hS2
  obtain ⟨hCtorNames, hCtorsNodup, hCtorsAbsent, hCtorsNoQ, hKFields, hRecFalse, hIdxNoOcc,
    hFUnivGuard, hCtorWFB, hEnvNR, hHEq, hHIff, hHNE, hHFal⟩ := hS3
  obtain ⟨hQuotEq, hPresOld, hDomClosed, hIndTr0, hCtorsTr0, hRecTr0⟩ := hS6
  have hcl : env.Closed := htr.wf_cast.closed
  have hCtorsLen : lkIt.ctors.length = vIt.ctors.length := by
    have h1 := congrArg List.length hCtorNames; simpa [vIt] using h1.symm
  have hLenC : vCtors.length = lkIt.ctors.length := hCtorsLen.symm
  have hIndDecl : (lkenv'.find? lkIt.name).isSome = true := by
    obtain ⟨iv, hfind, _⟩ := hIndTr0; rw [hfind]; rfl
  have hCtorsDecl : ∀ c ∈ lkIt.ctors, (lkenv'.find? c.name).isSome = true := by
    intro lkC hmem
    obtain ⟨ci, hciLt, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hciV : ci < vIt.ctors.length := hCtorsLen ▸ hciLt
    obtain ⟨_, cv, hfind, _⟩ := hCtorsTr0 ci lkIt.ctors[ci] vIt.ctors[ci]
      (List.getElem?_eq_getElem hciLt) (List.getElem?_eq_getElem hciV)
    rw [hfind]; rfl
  have hRecDecl : (lkenv'.find? (vNameToLkName vIt.name.mkRec)).isSome = true := by
    obtain ⟨rv, hfind, _⟩ := hRecTr0; rw [hfind]; rfl
  obtain ⟨hLpsNd, hReg⟩ := v2Ind_extract_wfbSem_and_regimes lps lkIt params indices resLvl vCtors
    isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB okInd hcl hFresh hOkNE
    hLpsNodup hResLvlWF hIndAbsent hRecAbsent hCtorNames hCtorsNodup hCtorsAbsent hIndNoQ hCtorsNoQ
    hImpZero hProjs0 (fun hp => by rw [hLenC]; exact hProjs1 hp)
    (fun hk => ⟨(hIsK2 hk).1, hLenC.trans (hIsK2 hk).2, hKFields hk⟩)
    (fun hl => by rw [hLenC]; exact hLE2 hl) hNZGuard
    ⟨hRecFalse, hIdxNoOcc, hFUnivGuard,
      fun us hlen hok =>
        let ⟨hL, hP, hI⟩ := hTele1 us hlen hok
        ⟨hL, hP, hI, hCtorWFB us hlen hok⟩,
      hEnvNR⟩
    ⟨hHEq, hHIff, hHNE, hHFal⟩
  refine ⟨hLpsNd, ?_⟩
  rcases hReg with ⟨hwfb, hstd⟩ | ⟨hLE, hNoC, hCanSem, hwfbSem, hNR, hstd⟩ |
      ⟨hCanC, hSmallOrNoK, isKC, hIsKCIff, hwfbC, hstdC⟩
  · -- Regime A: Direct standard inductive
    left
    have hle : env.LE (vd.addInduct env) := VInductDecl.le_addInduct hwfb.wf
    have hLookup := addInduct_const_lookup hwfb.wf
    have hVd0 : 0 < vd.types.length := by simp [vd]
    have hVdEq : vd.types[0] = vIt := rfl
    have hIndIn : (vd.addInduct env).constants vIt.name = some ⟨vd.uvars, vd.indTypeExpr vIt⟩ :=
      hLookup.1 0 hVd0
    have hCtorIn : ∀ (ci : Nat) (vC : VInductCtor), vIt.ctors[ci]? = some vC →
        (vd.addInduct env).constants vC.name = some ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩ := by
      intro ci vC hvC
      have hcLt : ci < vIt.ctors.length := (List.getElem?_eq_some_iff.mp hvC).1
      have hcEq : vIt.ctors[ci] = vC := by
        rw [List.getElem?_eq_getElem hcLt] at hvC; exact Option.some.inj hvC
      have h0 := hLookup.2.1 0 hVd0 ci hcLt
      change (vd.addInduct env).constants vIt.ctors[ci].name =
        some ⟨vd.uvars, vd.ctorTypeExpr vIt vIt.ctors[ci]⟩ at h0
      rwa [hcEq] at h0
    have hRecIn : (vd.addInduct env).constants vIt.name.mkRec =
        some ⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩ := hLookup.2.2 0 hVd0
    have hleT : (vd.addIndTypes env).LE (vd.addInduct env) :=
      v2Ind_le_addInduct_from_types (vd := vd) rfl hle hIndIn
    have hReflL : ∀ nm ci, lkenv'.find? nm = some ci → lkenv'.find? nm = some ci :=
      fun _ _ h => h
    have hTrF : v2TrEnvFields (vd.addInduct env) lkenv' :=
      v2Ind_trEnvFields_of_lookups htr hle rfl hCtorsLen hQuotEq hPresOld hDomClosed
        hIndIn hCtorIn hRecIn
        (let ⟨iv, hf, hnd, huv, htrE⟩ := hIndTr0
         ⟨iv, hf, hnd, huv, trExprS_mono_env hleT hReflL htrE⟩)
        (fun ci lkC vC hlkC hvC =>
          let ⟨hcNm, cv, hf, hnd, huv, htrE⟩ := hCtorsTr0 ci lkC vC hlkC hvC
          ⟨hcNm, cv, hf, hnd, huv, trExprS_mono_env hleT hReflL htrE⟩)
        (let ⟨rv, hf, _, hnd, huv, htrE⟩ := hRecTr0
         ⟨rv, hf, hnd, huv, trExprS_mono_env hleT hReflL htrE⟩)
    have hstep : AddDeclCastB InBound budSub bud env oc (.induct vd)
        (addInductBudget (InBound := InBound) budSub vd okInd)
        (addInductBudget (InBound := InBound) bud vd okInd) (vd.addInduct env) :=
      .induct hwfb hstd
    have hwf' : WFStd3CastB InBound
        (addInductBudget (InBound := InBound) budSub vd okInd)
        (addInductBudget (InBound := InBound) bud vd okInd) (vd.addInduct env) _ :=
      .decl htr.wf_cast hstep
    have hFresh' : EnvFreshAligned lkenv' (vd.addInduct env) :=
      v2Ind_envFreshAligned_addInduct hFresh (vd := vd) rfl rfl hCtorNames hPresOld
        hIndDecl hCtorsDecl hRecDecl
    exact ⟨hwfb, hstd, hstep, hwf', ⟨hwf', hTrF.1, hTrF.2.1, hTrF.2.2⟩, hle, hFresh'⟩
  · -- Regime D: Polymorphic `Box.{u}` via `v2CanLargeElimSem`
    right; left
    have hle : env.LE (vd.addInduct env) := v2InductWFSem_le_addInduct hwfbSem.1 (Or.inr hLE)
    obtain ⟨vIt', vC', hSingle', hCtors', _, _⟩ := v2NotCanLargeElim_shape hCanSem hNoC
    have hItEq : vIt' = vIt := by
      simp only [List.cons.injEq, and_true] at hSingle'; exact hSingle'.symm
    subst hItEq
    have hnd : vd.allDeclaredNames.Nodup := hwfbSem.1.2.2.1
    obtain ⟨hIndIn, hCtor0In, hRecIn⟩ := v2AddInduct_single_lookup (env := env) hnd rfl hCtors'
    have hCtorIn : ∀ (ci : Nat) (vC : VInductCtor), vIt.ctors[ci]? = some vC →
        (vd.addInduct env).constants vC.name = some ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩ := by
      intro ci vC hvC
      rw [hCtors'] at hvC
      cases ci with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hvC; subst hvC; exact hCtor0In
      | succ k => simp at hvC
    have hleT : (vd.addIndTypes env).LE (vd.addInduct env) :=
      v2Ind_le_addInduct_from_types (vd := vd) rfl hle hIndIn
    have hReflL : ∀ nm ci, lkenv'.find? nm = some ci → lkenv'.find? nm = some ci :=
      fun _ _ h => h
    have hTrF : v2TrEnvFields (vd.addInduct env) lkenv' :=
      v2Ind_trEnvFields_of_lookups htr hle rfl hCtorsLen hQuotEq hPresOld hDomClosed
        hIndIn hCtorIn hRecIn
        (let ⟨iv, hf, hnd, huv, htrE⟩ := hIndTr0
         ⟨iv, hf, hnd, huv, trExprS_mono_env hleT hReflL htrE⟩)
        (fun ci lkC vC hlkC hvC =>
          let ⟨hcNm, cv, hf, hnd, huv, htrE⟩ := hCtorsTr0 ci lkC vC hlkC hvC
          ⟨hcNm, cv, hf, hnd, huv, trExprS_mono_env hleT hReflL htrE⟩)
        (let ⟨rv, hf, _, hnd, huv, htrE⟩ := hRecTr0
         ⟨rv, hf, hnd, huv, trExprS_mono_env hleT hReflL htrE⟩)
    have hFresh' : EnvFreshAligned lkenv' (vd.addInduct env) :=
      v2Ind_envFreshAligned_addInduct hFresh (vd := vd) rfl rfl hCtorNames hPresOld
        hIndDecl hCtorsDecl hRecDecl
    have hCl' : (vd.addInduct env).Closed :=
      v2InductWFSem_closed_addInduct hcl hwfbSem.1 (Or.inr hLE)
    refine ⟨hLE, hNoC, hCanSem, hwfbSem, hNR, hstd, hCl', hle, hFresh', hTrF, fun H => ?_⟩
    have hMod := wfStd3CastB_addInduct_canLargeElimSem_model_exists H htr.wf_cast hwfbSem
      (Or.inr ⟨hLE, hNR⟩) hstd
    exact ⟨hMod.2.1, hMod.2.2.2⟩
  · -- Regime C: Canonicalized `vdC` (`has_large_elim = 0` empty-rules OR `isK = 0` on `IsKTarget`)
    right; right
    refine ⟨hCanC, isKC, ?_⟩
    let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
    have hleC : env.LE (vdC.addInduct env) := VInductDecl.le_addInduct hwfbC.wf
    have hLookupC := addInduct_const_lookup hwfbC.wf
    have hVdC0 : 0 < vdC.types.length := by simp [vdC, vd]
    have hVdCEq : vdC.types[0] = vIt := rfl
    have hIndInC : (vdC.addInduct env).constants vIt.name =
        some ⟨vdC.uvars, vdC.indTypeExpr vIt⟩ := hLookupC.1 0 hVdC0
    have hCtorInC : ∀ (ci : Nat) (vC : VInductCtor), vIt.ctors[ci]? = some vC →
        (vdC.addInduct env).constants vC.name = some ⟨vdC.uvars, vdC.ctorTypeExpr vIt vC⟩ := by
      intro ci vC hvC
      have hcLt : ci < vIt.ctors.length := (List.getElem?_eq_some_iff.mp hvC).1
      have hcEq : vIt.ctors[ci] = vC := by
        rw [List.getElem?_eq_getElem hcLt] at hvC; exact Option.some.inj hvC
      have h0 := hLookupC.2.1 0 hVdC0 ci hcLt
      change (vdC.addInduct env).constants vIt.ctors[ci].name =
        some ⟨vdC.uvars, vdC.ctorTypeExpr vIt vIt.ctors[ci]⟩ at h0
      rwa [hcEq] at h0
    have hRecInC : (vdC.addInduct env).constants vIt.name.mkRec =
        some ⟨vdC.recUvars, vdC.recTypeExpr 0 vIt⟩ := hLookupC.2.2 0 hVdC0
    have hleTC : (vd.addIndTypes env).LE (vdC.addInduct env) :=
      v2Ind_le_addInduct_from_types (vd := vdC) rfl hleC hIndInC
    have hReflL : ∀ nm ci, lkenv'.find? nm = some ci → lkenv'.find? nm = some ci :=
      fun _ _ h => h
    have hstepC : AddDeclCastB InBound budSub bud env oc (.induct vdC)
        (addInductBudget (InBound := InBound) budSub vdC okInd)
        (addInductBudget (InBound := InBound) bud vdC okInd) (vdC.addInduct env) :=
      .induct hwfbC hstdC
    have hwfC' : WFStd3CastB InBound
        (addInductBudget (InBound := InBound) budSub vdC okInd)
        (addInductBudget (InBound := InBound) bud vdC okInd) (vdC.addInduct env) _ :=
      .decl htr.wf_cast hstepC
    have hFreshC' : EnvFreshAligned lkenv' (vdC.addInduct env) :=
      v2Ind_envFreshAligned_addInduct hFresh (vd := vdC) rfl rfl hCtorNames hPresOld
        hIndDecl hCtorsDecl hRecDecl
    refine ⟨hIsKCIff, hwfbC, hstdC, hstepC, hwfC', hleC, hFreshC', ?_⟩
    cases hleB : hasLEB with
    | true =>
      left
      refine ⟨hleB, ?_⟩
      have hRecEqU : vdC.recUvars = vd.recUvars := by
        simp [vdC, vd, VInductDecl.recUvars, hleB]
      have hRecEqT : vdC.recTypeExpr 0 vIt = vd.recTypeExpr 0 vIt := by
        have hEqDecl : vdC = { vd with isK := isKC } := by simp [vdC, vd, hleB]
        rw [hEqDecl]; exact v2RecTypeExpr_isK_irrel vd isKC 0 vIt
      have hTrFC : v2TrEnvFields (vdC.addInduct env) lkenv' :=
        v2Ind_trEnvFields_of_lookups htr hleC rfl hCtorsLen hQuotEq hPresOld hDomClosed
          hIndInC hCtorInC hRecInC
          (let ⟨iv, hf, hnd, huv, htrE⟩ := hIndTr0
           ⟨iv, hf, hnd, huv, trExprS_mono_env hleTC hReflL htrE⟩)
          (fun ci lkC vC hlkC hvC =>
            let ⟨hcNm, cv, hf, hnd, huv, htrE⟩ := hCtorsTr0 ci lkC vC hlkC hvC
            ⟨hcNm, cv, hf, hnd, huv, trExprS_mono_env hleTC hReflL htrE⟩)
          (let ⟨rv, hf, _, hnd, huv, htrE⟩ := hRecTr0
           ⟨rv, hf, hnd, hRecEqU.trans huv, hRecEqT ▸ trExprS_mono_env hleTC hReflL htrE⟩)
      exact ⟨hwfC', hTrFC.1, hTrFC.2.1, hTrFC.2.2⟩
    | false =>
      right
      refine ⟨hleB, fun H => ?_, fun vIt0 hvIt0 => ?_⟩
      · exact (wfStd3CastB_model_exists_cast H hwfC').2.2.2
      · simp only [vd, List.cons.injEq, and_true] at hvIt0; subst hvIt0
        obtain ⟨rv, hf, hEmpty, hnd, huv, htrE⟩ := hRecTr0
        obtain ⟨hRules, hK⟩ := hEmpty hleB
        have hRecInst := v2Ind_recTypeExpr_instZero (vd := vdC) (d := 0) (vIt := vIt) rfl hwfbC.wf
          (by simp [vdC, vd])
        have hRecSmall : ({ vdC with largeElim := false, isK := false }).recTypeExpr 0 vIt =
            vd.recTypeExpr 0 vIt := by
          have h1 : ({ vdC with largeElim := false, isK := false } : VInductDecl) =
              { vd with isK := false } := by simp [vdC, vd, hleB]
          rw [h1]; exact v2RecTypeExpr_isK_irrel vd false 0 vIt
        have hUvars : vdC.uvars = rv.toConstantVal.levelParams.length := by
          simpa [vdC, vd, VInductDecl.recUvars, hleB] using huv
        have hLenLs : (.zero :: VLevel.params vdC.uvars).length = vdC.recUvars := by
          simp [vdC, VInductDecl.recUvars, VLevel.params_length]
        have hWfLs : ∀ l ∈ (.zero :: VLevel.params vdC.uvars), l.WF vdC.uvars := by
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · trivial
          · exact VLevel.params_wf vdC.uvars l hl'
        refine ⟨rv, hf, hRules, hK, hnd, hUvars, ?_, fun v hok => ?_⟩
        · rw [hRecInst, hRecSmall]
          exact trExprS_mono_env hleTC hReflL htrE
        · exact .constDF hRecInC hLenLs hLenLs hWfLs hWfLs (VLevel.listEquiv_refl _)
            (by simpa [VLevel.eval] using hok)

/-- **Unconditional `Sort 0..8` Consistency Corollary of `v2IndExtractOutcome`**:
across ALL 3 regimes (Regime A, Regime D `Box.{u}`, Regime C canonicalized `vdC`), whenever
`stdFalseName` is already present in `env` OR introduced by this declaration, the resulting
environment admits NO term inhabiting `False : Prop` (`HasTypeCastB (fun k => k ≤ 8)`). -/
theorem v2IndExtractOutcome_consistent_sort8.{u} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {vd : VInductDecl} {okInd : List Nat → Prop}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hOut : v2IndExtractOutcome.{u} (fun k => k ≤ 8) budSub bud env oc vd okInd lkenv')
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩ ∨
      ∃ vIt, vd.types = [vIt] ∧ vIt.name = stdFalseName) :
    ∃ (vdEff : VInductDecl) (ocEff : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      env.LE (vdEff.addInduct env) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8) bud vdEff okInd)
        (vdEff.addInduct env) ocEff 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  have hFalseIn : ∀ {d : VInductDecl}, d.WF env → RespectsStdHooks (.induct d) →
      d.types = vd.types → (d.addInduct env).constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    intro d hwf hstd hts
    rcases hFalse with h0 | ⟨vIt, hvIt, hNm⟩
    · exact (VInductDecl.le_addInduct hwf).1 _ _ h0
    · have hMem : stdFalseName ∈ d.allDeclaredNames := by
        simp [VInductDecl.allDeclaredNames, hts, hvIt, hNm]
      have hEqV := hstd.2.2.2.2.2 hMem
      injection hEqV with hEq
      subst hEq
      have hL := (addInduct_const_lookup hwf).1 0 (by decide)
      simpa [canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, stdFalseName] using hL
  rcases hOut with ⟨hwfb, hstd, _, hwf', _, hle, _⟩ |
      ⟨hLE, hNoC, _, hwfbSem, hNR, hstd, _, hle, _, _, _⟩ |
      ⟨_, isKC, _, hwfbC, hstdC, _, hwfC', hleC, _, _⟩
  · exact ⟨vd, _, hle,
      wfStd3CastB_consistent_bounded hwf' (hFalseIn hwfb.wf hstd rfl)⟩
  · have hF0 : env.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
      rcases hFalse with h0 | ⟨vIt, hvIt, hNm⟩
      · exact h0
      · have hMem : stdFalseName ∈ vd.allDeclaredNames := by
          simp [VInductDecl.allDeclaredNames, hvIt, hNm]
        have hEqV := hstd.2.2.2.2.2 hMem
        injection hEqV with hEq
        subst hEq
        exact False.elim (hNoC (Or.inr (by simp [canonFalseDecl])))
    exact ⟨vd, _, hle, wfStd3CastB_addInduct_canLargeElimSem_consistent_sort8 htr.wf_cast
      hwfbSem (Or.inr ⟨hLE, hNR⟩) hstd hF0⟩
  · let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
    exact ⟨vdC, _, hleC,
      wfStd3CastB_consistent_bounded hwfC' (hFalseIn hwfbC.wf hstdC rfl)⟩

/-! ## 2. Zero-`hExec`-Cheat Compositional CPS Strengthening Walk (`v2AdAddInductiveSpec`) -/

private theorem v2Rd64_mono {p : BitVec 64} {k k' : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : v2Rd64 p k m) (hm : ∀ v m', k v m' → k' v m') : v2Rd64 p k' m :=
  let ⟨v, R, hc, hk⟩ := h; ⟨v, R, hc, hm v m hk⟩

private theorem v2Wr64_mono {p v : BitVec 64} {k k' : Mem 64 → Prop} {m : Mem 64}
    (h : v2Wr64 p v k m) (hm : ∀ m', k m' → k' m') : v2Wr64 p v k' m :=
  let ⟨old, R, hc, hk⟩ := h; ⟨old, R, hc, fun m' hc' => hm m' (hk m' hc')⟩

private theorem v2Wr32_mono {p : BitVec 64} {v : BitVec 32} {k k' : Mem 64 → Prop} {m : Mem 64}
    (h : v2Wr32 p v k m) (hm : ∀ m', k m' → k' m') : v2Wr32 p v k' m :=
  let ⟨old, R, hc, hk⟩ := h; ⟨old, R, hc, fun m' hc' => hm m' (hk m' hc')⟩

private theorem v2Call_mono {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k k' : Post bs} {m : Mem 64} (h : v2Call Γc f as bs xs k m)
    (hm : ∀ r m', k r m' → k' r m') : v2Call Γc f as bs xs k' m :=
  let ⟨Q', hQ, hImp⟩ := h; ⟨Q', hQ, fun r m' hq => hm r m' (hImp r m' hq)⟩

private theorem v2Call1_mono {Γc : Env} {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as}
    {k k' : Val b → Mem 64 → Prop} {m : Mem 64} (h : v2Call1 Γc f as b xs k m)
    (hm : ∀ v m', k v m' → k' v m') : v2Call1 Γc f as b xs k' m :=
  v2Call_mono h (fun r m' hk => hm r.1 m' hk)

private theorem v2Call0_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k k' : Mem 64 → Prop} {m : Mem 64} (h : v2Call0 Γc f as xs k m)
    (hm : ∀ m', k m' → k' m') : v2Call0 Γc f as xs k' m :=
  v2Call_mono h (fun _ m' hk => hm m' hk)

private theorem v2Call1_strengthen {Γc : Env} {f : Sym} {as : List Ty} {b : Ty}
    {xs : Tup Val as} {k : Val b → Mem 64 → Prop} {P : Post [b]} {m : Mem 64}
    (h : v2Call1 Γc f as b xs k m)
    (hObs : ∀ Q', Γc f as [b] xs m Q' (fun _ _ _ _ => False) →
      Γc f as [b] xs m (fun r m' => Q' r m' ∧ P r m') (fun _ _ _ _ => False)) :
    v2Call1 Γc f as b xs (fun v m' => k v m' ∧ P (v, ()) m') m :=
  let ⟨Q', hQ, hImp⟩ := h
  ⟨fun r m' => Q' r m' ∧ P r m', hObs Q' hQ,
    fun ⟨v, ⟨⟩⟩ m' ⟨hq, hp⟩ => ⟨hImp (v, ()) m' hq, hp⟩⟩

private theorem v2If_mono {c : Prop} [Decidable c] {a b a' b' : Prop}
    (h : if c then a else b) (ha : c → a → a') (hb : ¬ c → b → b') :
    if c then a' else b' := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact ha hc h
  · rw [ite_eq_right hc] at h ⊢; exact hb hc h

private theorem v2AdRetErr_mono {out_err : BitVec 64} {rc : BitVec 32} {Q Q' : Post [i32]}
    {m : Mem 64} (h : v2AdRetErr out_err rc Q m) (hm : ∀ m', Q (rc, ()) m' → Q' (rc, ()) m') :
    v2AdRetErr out_err rc Q' m :=
  v2If_mono h (fun _ h1 => v2Wr32_mono h1 hm) (fun _ h1 => hm m h1)

private theorem v2AdRetErr_nonzero_extract {out_err : BitVec 64} {rc : BitVec 32} {Q : Post [i32]}
    {P : Prop} {m : Mem 64} (hne : rc ≠ 0#32) (h : v2AdRetErr out_err rc Q m) :
    v2AdRetErr out_err rc (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) m :=
  v2AdRetErr_mono h (fun _ hq => ⟨hq, fun h0 => absurd h0 hne⟩)

private theorem v2AdFin_of_pure {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hP : rc = 0#32 → P)
    (h : v2AdFin Γc st rt envPtr out_err Q rc m) :
    v2AdFin Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m :=
  v2If_mono h
    (fun h0 h1 => v2Rd64_mono h1 fun _ _ h2 => v2Rd64_mono h2 fun _ _ h3 =>
      v2Call_mono h3 fun _ _ h4 => v2Call0_mono h4 fun _ h5 =>
        v2AdRetErr_mono h5 fun _ hq => ⟨hq, fun _ => hP h0⟩)
    (fun hne h1 => v2Call0_mono h1 fun _ h2 => v2AdRetErr_nonzero_extract hne h2)

private theorem v2AdFin_nonzero_extract {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q : Post [i32]} {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdFin Γc st rt envPtr out_err Q rc m) :
    v2AdFin Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m :=
  v2AdFin_of_pure (fun h0 => absurd h0 hne) h

private theorem v2AdStage6_nonzero_extract {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q : Post [i32]} {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage6 Γc st rt envPtr out_err Q rc m) :
    v2AdStage6 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage6 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact v2AdFin_nonzero_extract hne h

private theorem v2AdStage5_nonzero_extract {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q : Post [i32]} {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage5 Γc st rt envPtr out_err Q rc m) :
    v2AdStage5 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage5 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact v2AdStage6_nonzero_extract hne h

private theorem v2AdStage4_nonzero_extract {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q : Post [i32]} {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage4 Γc st rt envPtr out_err Q rc m) :
    v2AdStage4 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage4 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact v2AdStage5_nonzero_extract hne h

private theorem v2AdStage3_nonzero_extract {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q : Post [i32]} {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage3 Γc st rt envPtr out_err Q rc m) :
    v2AdStage3 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage3 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact v2AdStage4_nonzero_extract hne h

private theorem v2AdStage2_nonzero_extract {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q : Post [i32]} {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage2 Γc st rt envPtr out_err Q rc m) :
    v2AdStage2 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage2 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact v2AdStage3_nonzero_extract hne h

private theorem v2AdInitFields_of_tail {Γc : Env}
    {st tc_ctx rt pool envPtr lps np it ct nc out_err : BitVec 64}
    {P1 P2 : Post [i32]} {m : Mem 64}
    (hTail : ∀ m27, v2AdInitTail Γc st tc_ctx rt pool envPtr out_err P1 m27 →
      v2AdInitTail Γc st tc_ctx rt pool envPtr out_err P2 m27)
    (h : v2AdInitFields Γc st tc_ctx rt pool envPtr lps np it ct nc out_err P1 m) :
    v2AdInitFields Γc st tc_ctx rt pool envPtr lps np it ct nc out_err P2 m := by
  unfold v2AdInitFields at h ⊢
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Rd64_mono h; intro _ _ h
  apply v2Wr64_mono h; intro _ h; apply v2Rd64_mono h; intro _ _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Call1_mono h; intro _ _ h; apply v2Wr64_mono h; intro _ h
  apply v2Call1_mono h; intro _ _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr32_mono h; intro _ h
  apply v2Wr32_mono h; intro _ h; apply v2Wr32_mono h; intro _ h
  apply v2Wr32_mono h; intro _ h; apply v2Wr32_mono h; intro _ h
  apply v2Wr32_mono h; intro _ h; apply v2Wr32_mono h; intro _ h
  apply v2Wr32_mono h; intro m27 h; exact hTail m27 h

private theorem v2CanonΓ_ad_post_mono {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {ro : RoState} {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X : XPost} (himp : ∀ r m', Q1 r m' → Q2 r m')
    (h : sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] xs m Q1 X) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] xs m Q2 X := by
  unfold sfV2IndCanonΓ sfV2SimpleIndEnv at h ⊢
  have hx : EnvXFree (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  rw [sfV2Ind_split32_eq, foldFnEnv_append _ _ hx, foldFnEnv, foldFnEnv] at h ⊢
  dsimp only [extendFnEnv] at h ⊢
  have hnm : "lk_sf_v2_ad_add_inductive" = lk_sf_v2_ad_add_inductive.name := rfl
  rw [ite_eq_left hnm] at h ⊢
  rcases h with ⟨ha, hr, hwp⟩
  exact ⟨ha, hr, wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun r m' hq => by cases hr; exact himp r m' hq) (fun _ _ _ _ h => h) _ m hwp⟩

/-- **Zero-`hExec`-Cheat 6-Stage Compiled Pipeline Extraction Walk (`v2AdPipeline_extract`)**:
walks `v2AdPipeline Γc st rt envPtr out_err Q m0` (where `Q` is completely arbitrary!) through
ALL 6 compiled pipeline stages and `v2AdFin`, closing all 6 error paths automatically and
extracting `∃ vd okInd lkenv', v2IndExtractOutcome ...` ONLY on `rc = 0#32` — with ZERO `hwfb`
input hyp! -/
theorem v2AdPipeline_extract.{u} {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hLpsNodup : lps.Nodup)
    (hStages : v2IndStagesObs InBound budSub env lkenv Γc St0 St1 St2 St3 St4 St5)
    {m0 : Mem 64} {Q : Post [i32]}
    (hSt0 : St0 st lps lkIt m0)
    (hPipe : v2AdPipeline Γc st rt envPtr out_err Q m0) :
    v2AdPipeline Γc st rt envPtr out_err
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv')) m0 := by
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩ := hStages
  let PRes : Prop :=
    ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
      v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv'
  unfold v2AdPipeline at hPipe ⊢
  apply v2Call1_mono (v2Call1_strengthen hPipe (fun Q0 hq => hS1 st lps lkIt m0 Q0 hSt0 hq))
  intro rc1 m1 ⟨h2, h1Ok⟩
  by_cases hrc1 : rc1 = 0#32
  · subst hrc1
    obtain ⟨params, indices, resLvl, okInd, h1Chk, hSt1⟩ := h1Ok rfl
    unfold v2AdStage2 at h2 ⊢; rw [ite_eq_left rfl] at h2 ⊢
    apply v2Call1_mono (v2Call1_strengthen h2
      (fun Q1 hq => hS2 st lps lkIt params indices resLvl okInd m1 Q1 hSt1 hq))
    intro rc2 m2 ⟨h3, h2Ok⟩
    by_cases hrc2 : rc2 = 0#32
    · subst hrc2
      obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Chk, hSt2⟩ :=
        h2Ok rfl
      unfold v2AdStage3 at h3 ⊢; rw [ite_eq_left rfl] at h3 ⊢
      apply v2Call1_mono (v2Call1_strengthen h3
        (fun Q2 hq => hS3 st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB
          hasEtaB hasLEB isNotZeroB m2 Q2 hSt2 hq))
      intro rc3 m3 ⟨h4, h3Ok⟩
      by_cases hrc3 : rc3 = 0#32
      · subst hrc3
        obtain ⟨vCtors, h3Chk, hSt3⟩ := h3Ok rfl
        unfold v2AdStage4 at h4 ⊢; rw [ite_eq_left rfl] at h4 ⊢
        apply v2Call1_mono (v2Call1_strengthen h4
          (fun Q3 hq => hS4 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB
            hasProjsB hasEtaB hasLEB isNotZeroB m3 Q3 hSt3 hq))
        intro rc4 m4 ⟨h5, h4Ok⟩
        by_cases hrc4 : rc4 = 0#32
        · subst hrc4
          have hSt4 := h4Ok rfl
          unfold v2AdStage5 at h5 ⊢; rw [ite_eq_left rfl] at h5 ⊢
          apply v2Call1_mono (v2Call1_strengthen h5
            (fun Q4 hq => hS5 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB
              hasProjsB hasEtaB hasLEB isNotZeroB m4 Q4 hSt4 hq))
          intro rc5 m5 ⟨h6, h5Ok⟩
          by_cases hrc5 : rc5 = 0#32
          · subst hrc5
            have hSt5 := h5Ok rfl
            unfold v2AdStage6 at h6 ⊢; rw [ite_eq_left rfl] at h6 ⊢
            apply v2Call1_mono (v2Call1_strengthen h6
              (fun Q5 hq => hS6 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB
                isKB hasProjsB hasEtaB hasLEB isNotZeroB m5 Q5 hSt5 hq))
            intro rc6 m6 ⟨hFin, h6Ok⟩
            refine v2AdFin_of_pure (P := PRes) (fun hrc6 => ?_) hFin
            obtain ⟨lkenv', h6Decl⟩ := h6Ok hrc6
            have hOut := v2Ind_extract_sound_all_regimes.{u} lps lkIt params indices resLvl vCtors
              isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB okInd
              htr hFresh hLpsNodup h1Chk h2Chk h3Chk h6Decl
            exact ⟨_, okInd, lkenv', hOut.2⟩
          · exact v2AdStage6_nonzero_extract hrc5 h6
        · exact v2AdStage5_nonzero_extract hrc4 h5
      · exact v2AdStage4_nonzero_extract hrc3 h4
    · exact v2AdStage3_nonzero_extract hrc2 h3
  · exact v2AdStage2_nonzero_extract hrc1 h2

private theorem v2AdInitTail_extract.{u} {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {Γc : Env} {st tc_ctx rt pool envPtr lpsPtr out_err : BitVec 64} {lps : List LkName}
    {LpsOk : BitVec 64 → List LkName → Prop}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hLpsNd : lps.Nodup) (hLpsOk : LpsOk lpsPtr lps)
    (hNgenInit : ∀ (st lpsPtr : BitVec 64) (lps : List LkName) (m42 : Mem 64) (Q0 : Post [i32]),
      LpsOk lpsPtr lps →
      Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42 Q0
        (fun _ _ _ _ => False) →
      Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42
        (fun r m43 => Q0 r m43 ∧ (r.1 ≠ 0#32 → ∃ lkIt : LkInductiveType, St0 st lps lkIt m43))
        (fun _ _ _ _ => False))
    (hStages : v2IndStagesObs InBound budSub env lkenv Γc St0 St1 St2 St3 St4 St5)
    {m : Mem 64} {Q : Post [i32]}
    (hTail : v2AdInitTail Γc st tc_ctx rt pool envPtr out_err Q m) :
    v2AdInitTail Γc st tc_ctx rt pool envPtr out_err
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv')) m := by
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  unfold v2AdInitTail at hTail ⊢
  apply v2Wr64_mono hTail; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Rd64_mono h; intro _ _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr64_mono h; intro _ h
  apply v2Wr64_mono h; intro _ h; apply v2Wr32_mono h; intro _ h
  apply v2Wr32_mono h; intro _ h; apply v2Call0_mono h; intro m42 h42
  apply v2Call1_mono (v2Call1_strengthen h42
    (fun Q0 hq => hNgenInit st lpsPtr lps m42 Q0 hLpsOk hq))
  intro ok _ ⟨h43, hNgOk⟩
  apply v2If_mono h43
  · intro _ h44
    apply v2Call0_mono h44; intro _ h45; apply v2Call0_mono h45; intro _ h46
    exact v2AdRetErr_nonzero_extract h15 h46
  · intro hok h44
    obtain ⟨lkIt, hSt0⟩ := hNgOk hok
    exact v2AdPipeline_extract.{u} htr hFresh hLpsNd hStages hSt0 h44

/-- **Full Zero-`hExec`-Cheat Entrypoint Extraction Walk (`v2AdAddInductiveSpec_extract`)**:
walks ALL 19 header/initialization steps of `v2AdAddInductiveSpec Γc xs m Q (fun _ _ _ _ => False)`
(closing all 13 early-exit error branches automatically) and delegates the post-init execution to
`v2AdPipeline_extract` — with ZERO `hwfb` input hyp and ZERO `hExec` cheat! -/
theorem v2AdAddInductiveSpec_extract.{u} {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {Γc : Env} {tc_ctx rt pool envPtr declPtr out_err : BitVec 64}
    {LpsOk : BitVec 64 → List LkName → Prop}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hHdr : v2IndHeaderObs Γc tc_ctx rt pool envPtr declPtr LpsOk St0)
    (hStages : v2IndStagesObs InBound budSub env lkenv Γc St0 St1 St2 St3 St4 St5)
    {m : Mem 64} {Q : Post [i32]}
    (hPre : v2AdAddInductiveSpec Γc (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m Q
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γc (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv'))
      (fun _ _ _ _ => False) := by
  obtain ⟨hDupLParams, hNgenInit⟩ := hHdr
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  apply v2If_mono hPre
  · intro _ h0; exact v2AdRetErr_nonzero_extract h13 h0
  · intro hNull h0
    have hTcNe : tc_ctx ≠ 0#64 := fun h => hNull (Or.inl h)
    have hRtNe : rt ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hEnvNe : envPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hDeclNe : declPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr h)))
    apply v2Call1_mono h0; intro _ _ h1
    apply v2If_mono h1 (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h1
    apply v2Call1_mono h1; intro _ _ h2
    apply v2If_mono h2 (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h2
    apply v2Call1_mono h2; intro _ _ h3
    apply v2If_mono h3 (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h3
    apply v2Call1_mono h3; intro _ _ h4; apply v2Call1_mono h4; intro _ _ h5
    apply v2If_mono h5 (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h5
    apply v2Call1_mono h5; intro _ _ h6
    apply v2If_mono h6 (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h6
    apply v2Call1_mono h6; intro _ _ h7
    apply v2If_mono h7 (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h7
    apply v2Call1_mono h7; intro _ _ h8; apply v2Call1_mono h8; intro _ _ h9
    apply v2If_mono h9 (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h9
    apply v2Call1_mono h9; intro lpsPtr m10 h10
    apply v2Call1_mono (v2Call1_strengthen h10
      (fun Q0 hq => hDupLParams lpsPtr m10 Q0 hTcNe hRtNe hEnvNe hDeclNe hq))
    intro drc _ ⟨h11, hDupOk⟩
    apply v2If_mono h11 (fun hdrc h => v2AdRetErr_nonzero_extract hdrc h); intro hdrc h11
    obtain ⟨lps, hLpsNd, hLpsOk⟩ := hDupOk (Classical.not_not.mp hdrc)
    apply v2Call1_mono h11; intro _ _ h12; apply v2Call1_mono h12; intro _ _ h13'
    apply v2Call1_mono h13'; intro _ _ h14
    apply v2If_mono h14 (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h14
    apply v2Rd64_mono h14; intro _ _ h15'
    apply v2If_mono h15' (fun _ h => v2AdRetErr_nonzero_extract h13 h); intro _ h15'
    apply v2Call1_mono h15'; intro _ _ h16
    apply v2If_mono h16 (fun _ h => v2AdRetErr_nonzero_extract h15 h); intro _ h16
    exact v2AdInitFields_of_tail
      (fun _ ht => v2AdInitTail_extract.{u} htr hFresh hLpsNd hLpsOk hNgenInit hStages ht) h16

/-! ## 3. Master Universal Extraction over `MR 123` Pass-1 Plain (`M = 0, fl = 128`) -/

/-- **Master True Universal `0`-`hwfb`, `0`-`hExec`-Cheat Extraction Theorem (`M = 0, fl = 128`)**:
for compiled `lk_sf_v2_ad_add_inductive` (`32/32` of `lkSfV2SimpleIndMod`) inside `sfV2IndCanonΓ`
over `MR 123` Pass-1 Plain `SfL2BudgetApi` (`minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost
≤ maxB`), starting ONLY from `TrEnvCastB`, `EnvFreshAligned`, `v2IndHeaderObs`, `v2IndStagesObs`
(ZERO `hwfb`, ZERO `vd`, ZERO `CanLargeElim`, ZERO open structures), and an HONEST execution
premise `hPre` with completely arbitrary `Q : Post [i32]`, proves:
`r.1 = 0#32 → ∃ vd okInd lkenv', v2IndExtractOutcome ...` covering ALL 3 regimes (standard
inductives, `Prop`-impredicative `has_large_elim = 0` empty-rules, AND polymorphic `Box.{u}` via
`v2CanLargeElimSem`)! -/
theorem lk_sf_v2_ad_add_inductive_univ_extract_m0_fl128.{u}
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {tc_ctx rt pool envPtr declPtr out_err : BitVec 64}
    {LpsOk : BitVec 64 → List LkName → Prop}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hHdr : v2IndHeaderObs (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))
      tc_ctx rt pool envPtr declPtr LpsOk St0)
    (hStages : v2IndStagesObs InBound budSub env lkenv
      (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)) St0 St1 St2 St3 St4 St5)
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hPre : v2AdAddInductiveSpec (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))
      (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv')) X := by
  have hHas := (sfV2IndCanonΓ_has_ad_add_inductive_and_stages deps api hL2Sub ro hL1Le hB128).1
  exact hHas (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m _ X
    (v2AdAddInductiveSpec_extract.{u} htr hFresh hHdr hStages hPre)

/-- **Master `Sort 0..8` Universal Extraction + Consistency Corollary (`M = 0, fl = 128`)**:
extends `lk_sf_v2_ad_add_inductive_univ_extract_m0_fl128` at `InBound := fun k => k ≤ 8` with
unconditional `Sort 0..8` consistency (`¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) ... False`) on EVERY
`r.1 = 0#32` return whenever `False : Prop` is already present in `env`! -/
theorem lk_sf_v2_ad_add_inductive_univ_extract_consistent_sort8_m0_fl128.{u}
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {tc_ctx rt pool envPtr declPtr out_err : BitVec 64}
    {LpsOk : BitVec 64 → List LkName → Prop}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hHdr : v2IndHeaderObs (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))
      tc_ctx rt pool envPtr declPtr LpsOk St0)
    (hStages : v2IndStagesObs (fun k => k ≤ 8) budSub env lkenv
      (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)) St0 St1 St2 St3 St4 St5)
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hPre : v2AdAddInductiveSpec (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))
      (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} (fun k => k ≤ 8) budSub bud env oc vd okInd lkenv' ∧
          ∃ (vdEff : VInductDecl) (ocEff : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            env.LE (vdEff.addInduct env) ∧
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8)
              (addInductBudget (InBound := fun k => k ≤ 8) bud vdEff okInd)
              (vdEff.addInduct env) ocEff 0 (fun _ => 0) [] t (.const stdFalseName []))) X := by
  refine v2CanonΓ_ad_post_mono ?_
    (lk_sf_v2_ad_add_inductive_univ_extract_m0_fl128.{u} deps api hL2Sub ro hL1Le hB128
      htr hFresh hHdr hStages hPre)
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hQ, hOk⟩
  refine ⟨hQ, fun h0 => ?_⟩
  obtain ⟨vd, okInd, lkenv', hOut⟩ := hOk h0
  exact ⟨vd, okInd, lkenv', hOut, v2IndExtractOutcome_consistent_sort8.{u} htr hOut (Or.inl hFalse)⟩

/-- **Combined `7/7` Cyclic TypeChecker (`M = 0, fl = 128`) + True Universal `0`-`hwfb` Extraction
Capstone**: jointly exports BOTH `sfTcAll7CicIn` (`fl = 128`) in `sfV2IndCanonΓ` AND compiled
`lk_sf_v2_ad_add_inductive` true `0`-`hwfb` extraction over `MR 123` Pass-1 Plain
`SfL2BudgetApi`! -/
theorem lk_sf_v2_ad_add_inductive_univ_extract_with_tc_all7_m0_fl128.{u}
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {rtTc poolTc stTc tc : BitVec 64}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rtTc poolTc stTc tc invH 0
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rtTc poolTc stTc tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rtTc poolTc stTc tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec))
    {tc_ctx rt pool envPtr declPtr out_err : BitVec 64}
    {LpsOk : BitVec 64 → List LkName → Prop}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hHdr : v2IndHeaderObs (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))
      tc_ctx rt pool envPtr declPtr LpsOk St0)
    (hStages : v2IndStagesObs InBound budSub env lkenv
      (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)) St0 St1 St2 St3 St4 St5)
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hPre : v2AdAddInductiveSpec (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))
      (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m Q (fun _ _ _ _ => False)) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128
      (sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro) ∧
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv')) X :=
  ⟨(sfV2IndCanonΓ_has_tc_all7_m0_fl128 deps api hL2Sub ro hL1Le hB128 hmE hs hdI hdE).2,
   lk_sf_v2_ad_add_inductive_univ_extract_m0_fl128.{u} deps api hL2Sub ro hL1Le hB128
     htr hFresh hHdr hStages hPre⟩

end

#assert_std3 v2TrEnvFields
#assert_std3 v2IndExtractOutcome
#assert_std3 v2Stage1CheckOk
#assert_std3 v2Stage2CheckOk
#assert_std3 v2Stage3CheckOk
#assert_std3 v2Stage6DeclOk
#assert_std3 v2IndStagesObs
#assert_std3 v2IndHeaderObs
#assert_std3 v2Ind_extract_sound_all_regimes
#assert_std3 v2IndExtractOutcome_consistent_sort8
#assert_std3 v2AdPipeline_extract
#assert_std3 v2AdAddInductiveSpec_extract
#assert_std3 lk_sf_v2_ad_add_inductive_univ_extract_m0_fl128
#assert_std3 lk_sf_v2_ad_add_inductive_univ_extract_consistent_sort8_m0_fl128
#assert_std3 lk_sf_v2_ad_add_inductive_univ_extract_with_tc_all7_m0_fl128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractTop
