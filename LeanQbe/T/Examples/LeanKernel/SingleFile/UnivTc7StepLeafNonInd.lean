/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonIndSteps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Arbitrary-File 5-Kind Non-Inductive Compiled Step (`SingleFile/UnivTc7StepLeafNonInd`)

Architecture-free (`0` ISA imports `#eval` guard, `framecalc.check true`, `autoImplicit false`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) compiled headroom-7
step soundness across ALL 5 supported non-inductive declaration kinds (`axDecl`, `defnDecl`,
`thmDecl`, `opaqueDecl`, `quotDecl`):

1. **`SfUnivNonIndSemStep`**: isolates ONLY the minimal per-declaration `GEnvIndState` /
   `SfMetaIndState7` side-conditions for `axDecl`, `thmDecl`, `defnDecl`, and `opaqueDecl`
   (with **ZERO** obligations for `.quotDecl`, which `sfUnivTc7_step_quot` discharges
   unconditionally for both `quotInit = true` and `quotInit = false`!).
2. **`addDeclStep_nonInd_castB7_sound`**: executes compiled `lk_env_add_decl.body` directly at
   headroom-7 `(budSub, bud)` via `lk_env_add_decl_full_wpRoInd`,
   `lkLeanCheckConstantValSpec_castB_sound`, `lkLeanCheckValHasTypeSpec_castB_sound`, and
   `lkEnvAddQuotSpec_cic_sound`, preserving `UnivLoopCastB7Base.DeclAddOutcomeCastB7` AND
   `sfUnivTc7ExtraInv` (`SfMetaIndState7 ∧ GEnvIndState boundedHierarchy8`) without widening!
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonInd

set_option autoImplicit false
set_option framecalc.check true

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2 (cSpec cCall)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert hiding envOr
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base hiding SfDeclLoopInvCastB7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonIndSteps
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Compile-Time Zero-ISA-Import Hygiene Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "Kraken.Arm64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError s!"UnivTc7StepLeafNonInd must be arch-free, found ISA imports: {arch}"

private abbrev t2 : List Ty := [i64, i64]
private abbrev t4 : List Ty := [i64, i64, i64, i64]

private abbrev stSpecU (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :=
  cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32]

private abbrev storeSpecU (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :=
  lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
    (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
    (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])

private theorem cSpec_mono_u {Γ : Env} {nm : String} {as bs : List Ty} :
    SpecMono (cSpec Γ nm as bs) :=
  fun _ _ _ _ _ _ ⟨Q', h', hq'⟩ hi => ⟨Q', h', fun r m' hx => hi r m' (hq' r m' hx)⟩

private theorem addStoreConst_u_walk {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {rt pool envPtr declPtr : BitVec 64} {lkenv : LkEnv} {ci : LkConstInfo}
    {m1 : Mem 64} {Q2 Q2' : Post [.bool, i32]}
    (hAddF : AddConstFaithful den rt pool envPtr declPtr lkenv ci)
    (hUpdF : CleanUpdFaithful den
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      rt pool envPtr declPtr)
    (hEnv1 : den.denEnv m1 envPtr lkenv) (hFresh : lkenv.find? ci.name = none)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' m', den.denEnv m' envPtr lkenv' → lkenv.addConst ci = some lkenv' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : storeSpecU Γext Ψ ro (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2
      (fun _ _ _ _ => False)) :
    storeSpecU Γext Ψ ro (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2'
      (fun _ _ _ _ => False) := by
  dsimp only [storeSpecU, lkEnvStoreConstSpec, lkCps, cSpec, cCall] at hSpec ⊢
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hSpec ⊢
  rcases hSpec with ⟨Qb, hAdd, hQb⟩
  obtain ⟨Q3, hIns, hQ3⟩ := lkFullLayer3Base_unwrap_add_const hAdd
  refine ⟨_, lkFullLayer3Base_enter_add_const (hAddF hEnv1 hFresh hIns), ?_⟩
  rintro ⟨rc, ⟨⟩⟩ m2 ⟨hq3, hres⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]
    exact hErr (lkQuotErrOfEnvRc rc) m2 (lkQuotErrOfEnvRc_ne_zero hrc)
      (by simpa only [ite_eq_left hrc] using hQb (rc, ()) m2 (hQ3 (rc, ()) m2 hq3))
  · have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    obtain ⟨lkenv', hDen', hAddLk⟩ := hres rfl
    have hUpd0 : cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]
        (rt, pool, envPtr, declPtr, ()) m2 (fun _ m3 => Q2 (true, 0#32, ()) m3)
        (fun _ _ _ _ => False) := by
      simpa only [cSpec, cCall,
        ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
        ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        using hQb (0#32, ()) m2 (hQ3 (0#32, ()) m2 hq3)
    exact cSpec_mono_u _ _ _ _ _ (fun _ _ _ _ => False) (hUpdF hDen' hUpd0)
      fun _ m3 ⟨hq2, hDen3⟩ => hOk lkenv' m3 hDen3 hAddLk hq2

private theorem addDecl_quot_props_u {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    (hal : EnvFreshAligned lkenv env) (hqi : lkenv.quotInit = false)
    (hqOk : lkEnvAddQuotPure lkenv = .ok lkenv') :
    (env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
      env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none) ∧
    (lkenv.find? (lkStrName1 "Quot") = none ∧ lkenv.find? (lkStrName2 "Quot" "mk") = none ∧
      lkenv.find? (lkStrName2 "Quot" "lift") = none ∧
      lkenv.find? (lkStrName2 "Quot" "ind") = none) ∧
    lkenv' = LkEnv.mk
      ((lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
       (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
       (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
       (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants)
      true lkenv.trustLevel := by
  unfold lkEnvAddQuotPure at hqOk; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
  cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
  simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
  by_cases hdup : lkenv.contains (lkStrName1 "Quot") || lkenv.contains (lkStrName2 "Quot" "mk") ||
      lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
  · simp [hdup] at hqOk
  simp only [hdup, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hqOk
  have hdupF := Bool.eq_false_iff.mpr hdup
  simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hdupF
  refine ⟨⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
           by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
           by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
           by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩,
          ⟨hdupF.1.1.1, hdupF.1.1.2, hdupF.1.2, hdupF.2⟩, hqOk.symm⟩

public section

/-! ## 1. Minimal Non-Inductive Semantic Step Slot (`SfUnivNonIndSemStep`) -/

/-- **Minimal Universal Non-Inductive Semantic Step Slot (`SfUnivNonIndSemStep`):**
isolates ONLY the minimal per-declaration `GEnvIndState`/`SfMetaIndState7` side-conditions for
`axDecl`, `thmDecl`, `defnDecl`, and `opaqueDecl` (with **ZERO** obligations for `.quotDecl`,
which `sfUnivTc7_step_quot` discharges unconditionally for BOTH `quotInit = true` and `false`!). -/
structure SfUnivNonIndSemStep : Prop where
  ax_sem : ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {av : LkAxiomVal} {ty' : VExpr} {u : VLevel} {okVal : List Nat → Prop},
    SfMetaIndState7 budSub bud env oc lkenv Msem →
    GEnvIndState boundedHierarchy8 bud env →
    lkenv.find? av.toConstantVal.name = none →
    env.constants (lkNameToVName av.toConstantVal.name) = none →
    av.isUnsafe = false → av.toConstantVal.levelParams.Nodup →
    TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' →
    ty'.WF av.toConstantVal.levelParams.length 0 →
    ty'.hasConst (fun n => (env.constants n).isNone) = false →
    VDecl.IsStd3Safe
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty') →
    (∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB InBound8 bud env oc av.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] ty' (.sort u)) →
    Spec.VEnv.AddDecl env
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
      (env.addConstRaw (lkNameToVName av.toConstantVal.name)
        ⟨av.toConstantVal.levelParams.length, ty'⟩) ∧
    (∀ (us : List Nat), us.length = av.toConstantVal.levelParams.length → (∀ u ∈ us, InBound7 u) →
      ∃ u', u'.WF av.toConstantVal.levelParams.length ∧ InBound8 (u'.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound8 bud env av.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u'))
  thm_sem : ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {tv : LkTheoremVal} {ty' val' : VExpr} {okVal : List Nat → Prop},
    SfMetaIndState7 budSub bud env oc lkenv Msem →
    GEnvIndState boundedHierarchy8 bud env →
    env.constants (lkNameToVName tv.toConstantVal.name) = none →
    RespectsStdHooks
      (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val') →
    ty'.WF tv.toConstantVal.levelParams.length 0 → val'.WF tv.toConstantVal.levelParams.length 0 →
    ty'.hasConst (fun n => (env.constants n).isNone) = false →
    val'.hasConst (fun n => (env.constants n).isNone) = false →
    (∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      HasTypeCastB InBound8 bud env oc tv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') →
    Spec.VEnv.AddDecl env
      (.ax (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty')
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩) ∧
    (∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = lkNameToVName tv.toConstantVal.name →
      ty' ≠ decl.indTypeExpr (decl.types[d]'hd)) ∧
    (∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      HasTypeB InBound8 bud env tv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') ∧
    (∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      ∃ u', u'.WF tv.toConstantVal.levelParams.length ∧ InBound8 (u'.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound8 bud env tv.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u')) ∧
    NatOpsEnvSoundCastB InBound8 (budAddConst bud (lkNameToVName tv.toConstantVal.name) okVal)
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩) oc ∧
    StdLitPreludeOk (budAddConst bud (lkNameToVName tv.toConstantVal.name) okVal)
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩)
  defn_sem : ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {dv : LkDefinitionVal} {ty' val' : VExpr} {okVal : List Nat → Prop},
    SfMetaIndState7 budSub bud env oc lkenv Msem →
    GEnvIndState boundedHierarchy8 bud env →
    env.constants (lkNameToVName dv.toConstantVal.name) = none →
    dv.safety = .safeDef →
    RespectsStdHooks
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val') →
    ty'.WF dv.toConstantVal.levelParams.length 0 → val'.WF dv.toConstantVal.levelParams.length 0 →
    ty'.hasConst (fun n => (env.constants n).isNone) = false →
    val'.hasConst (fun n => (env.constants n).isNone) = false →
    (∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
      HasTypeCastB InBound8 bud env oc dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') →
    lkExprNoLetProj dv.value ∧
    Spec.VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩) ∧
    (∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = lkNameToVName dv.toConstantVal.name →
      ty' ≠ decl.indTypeExpr (decl.types[d]'hd)) ∧
    (∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
      HasTypeB InBound8 bud env dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') ∧
    (∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
      ∃ u', u'.WF dv.toConstantVal.levelParams.length ∧ InBound8 (u'.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound8 bud env dv.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u')) ∧
    DefnRhsSynOk InBound8 bud env dv.toConstantVal.levelParams.length okVal val' ty' ∧
    NatOpsEnvSoundCastB InBound8
      (budDefn8 bud (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length
        ty' val' okVal)
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩) oc ∧
    StdLitPreludeOk
      (budDefn8 bud (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length
        ty' val' okVal)
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩)
  opaque_sem : ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {ov : LkOpaqueVal} {ty' val' : VExpr} {okVal : List Nat → Prop},
    SfMetaIndState7 budSub bud env oc lkenv Msem →
    GEnvIndState boundedHierarchy8 bud env →
    env.constants (lkNameToVName ov.toConstantVal.name) = none →
    ov.isUnsafe = false →
    RespectsStdHooks
      (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val') →
    ty'.WF ov.toConstantVal.levelParams.length 0 → val'.WF ov.toConstantVal.levelParams.length 0 →
    ty'.hasConst (fun n => (env.constants n).isNone) = false →
    val'.hasConst (fun n => (env.constants n).isNone) = false →
    (∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
      HasTypeCastB InBound8 bud env oc ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') →
    Spec.VEnv.AddDecl env
      (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩) ∧
    (∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = lkNameToVName ov.toConstantVal.name →
      ty' ≠ decl.indTypeExpr (decl.types[d]'hd)) ∧
    (∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
      HasTypeB InBound8 bud env ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') ∧
    (∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
      ∃ u', u'.WF ov.toConstantVal.levelParams.length ∧ InBound8 (u'.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound8 bud env ov.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u')) ∧
    DefnRhsSynOk InBound8 bud env ov.toConstantVal.levelParams.length okVal val' ty' ∧
    NatOpsEnvSoundCastB InBound8
      (budDefn8 bud (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length
        ty' val' okVal)
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩) oc ∧
    StdLitPreludeOk
      (budDefn8 bud (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length
        ty' val' okVal)
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩)

end

/-! ## 2. Per-Kind Private Compiled Walkers (`ax`, `defn`, `thm`, `opaque`) -/

private theorem addDecl7_ax {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {av : LkAxiomVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.axDecl av))
    (htc : TcSoundOpsBCast InBound8 bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound InBound8 bud env okVal (.axDecl av))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.axDecl av) m) (hSem : SfUnivNonIndSemStep) (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc (.axDecl av)
        budSub' bud' lkenv' env' oc' →
      sfUnivTc7ExtraInv budSub' bud' oc' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddAxiomSpec (Ψ ro) (stSpecU Γext Ψ ro) (storeSpecU Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddAxiomSpec (Ψ ro) (stSpecU Γext Ψ ro) (storeSpecU Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeFlag, hStd3Ax⟩ := hpol; obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddAxiomSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH, ite_eq_right (by decide)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide)] at hbr1 ⊢
  rcases hbr1 with ⟨cv, Rcv, hmcv, iu, Riu, hmiu, hCv⟩
  obtain ⟨hiu0, hfh⟩ := hfields v Rv cv Rcv iu Riu hmv hmcv hmiu
  refine ⟨cv, Rcv, hmcv, iu, Riu, hmiu, ?_⟩
  rw [hiu0 hsafeFlag, ite_eq_right (by decide)] at hCv ⊢
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_castB_sound cSpec_mono_u okVal htc hfh hLvlB hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_u
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', _, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  refine addStoreConst_u_walk hAddF hUpdF hEnv1 hFresh hErr
    (fun lkenv' m2 hDen' hadd hq2 => ?_) h1
  have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
  have hSafe3 := hStd3Ax ty' htrTy
  obtain ⟨haddV, hTySort⟩ :=
    hSem.ax_sem hS7 hG hFresh hFreshV hsafeFlag hnd htrTy hTyWf hTyUses hSafe3 hHasTy
  obtain ⟨hOut7, hEx'⟩ :=
    sfUnivTc7_step_ax hS7 hG hal hadd hsafeFlag hnd htrTy hFreshV hTyWf hTyUses hSafe3 haddV hTySort
  exact hOk _ _ lkenv' _ oc m2 hDen' hOut7 hEx' hq2

private theorem addDecl7_defn {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {dv : LkDefinitionVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.defnDecl dv))
    (htc : TcSoundOpsBCast InBound8 bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound InBound8 bud env okVal (.defnDecl dv))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.defnDecl dv) m) (hSem : SfUnivNonIndSemStep) (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc (.defnDecl dv)
        budSub' bud' lkenv' env' oc' →
      sfUnivTc7ExtraInv budSub' bud' oc' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddDefnSpec (Ψ ro) (stSpecU Γext Ψ ro) (storeSpecU Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddDefnSpec (Ψ ro) (stSpecU Γext Ψ ro) (storeSpecU Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeFlag, hHooksDf⟩ := hpol; obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddDefnSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH, ite_eq_right (by decide)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, cv, Rcv, hmcv, val, Rval, hmval, saf, Rsaf, hmsaf, hCv⟩
  obtain ⟨hsaf1, hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval saf Rsaf hmv hmcv hmval hmsaf
  refine ⟨v, Rv, hmv, cv, Rcv, hmcv, val, Rval, hmval, saf, Rsaf, hmsaf, ?_⟩
  rw [hsaf1 hsafeFlag, ite_eq_right (by decide), ite_eq_left (by decide)] at hCv ⊢
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_castB_sound cSpec_mono_u okVal htc hfh
    (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_u
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', _, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  have hVal' := lkLeanCheckValHasTypeSpec_castB_sound cSpec_mono_u okVal htc hfh hnd htrTy
    hHasTy (fun us hl hok => (hLvlB us hl hok).2) hEnv1 (hVal0 m1 hEnv1) h1
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_u _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_u_walk hAddF hUpdF hEnv2 hFresh hErr
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hFresh
  obtain ⟨hnoLP, haddV, hNotIndTy, hValTyB, hTySort, hRhsSyn, hNatOps', hLit'⟩ :=
    hSem.defn_sem hS7 hG hFreshV hsafeFlag (hHooksDf ty' val') hTyWf hValWf hTyUses hValUses hValB
  obtain ⟨hOut7, hEx'⟩ :=
    sfUnivTc7_step_defn hS7 hG hal hadd hsafeFlag hnoLP hnd htrTy htrVal hFreshV
      (hHooksDf ty' val') hTyWf hValWf hTyUses hValUses hValB haddV hNotIndTy hValTyB hTySort
      hRhsSyn hNatOps' hLit'
  exact hOk _ _ lkenv' _ oc m3 hDen' hOut7 hEx' hq3

private theorem addDecl7_thm {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {tv : LkTheoremVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.thmDecl tv))
    (htc : TcSoundOpsBCast InBound8 bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound InBound8 bud env okVal (.thmDecl tv))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.thmDecl tv) m) (hSem : SfUnivNonIndSemStep) (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc (.thmDecl tv)
        budSub' bud' lkenv' env' oc' →
      sfUnivTc7ExtraInv budSub' bud' oc' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddThmSpec (Ψ ro) (stSpecU Γext Ψ ro) (storeSpecU Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddThmSpec (Ψ ro) (stSpecU Γext Ψ ro) (storeSpecU Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddThmSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH, ite_eq_right (by decide)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide)] at hbr1 ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hbr1 ⊢; exact hErr 13#32 m (by decide) hbr1
  rw [ite_eq_right hops] at hbr1 ⊢
  rcases hbr1 with ⟨ipFn, Rip, hmip, hbr2⟩; refine ⟨ipFn, Rip, hmip, ?_⟩
  by_cases hip : ipFn = 0#64
  · rw [ite_eq_left hip] at hbr2 ⊢; exact hErr 13#32 m (by decide) hbr2
  rw [ite_eq_right hip] at hbr2 ⊢
  rcases hbr2 with ⟨cv, Rcv, hmcv, ty, Rty, hmty, val, Rval, hmval, hCv⟩
  obtain ⟨hTy0, hVal0, hfh⟩ := hfields v Rv cv Rcv ty Rty val Rval hmv hmcv hmty hmval
  refine ⟨cv, Rcv, hmcv, ty, Rty, hmty, val, Rval, hmval, ?_⟩
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_castB_sound cSpec_mono_u okVal htc hfh
    (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_u
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hLcTy, hEnv1, ty', _, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  have hTy1 := hTy0 m1 hEnv1; have hVal1 := hVal0 m1 hEnv1
  dsimp only [lkExpBoolCps, lkTcIsPropSpec, lkCps] at h1 ⊢
  rcases h1 with ⟨pFn, tcP, oeP, RP, hmP, hkP⟩
  obtain ⟨hpFns, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hmP
  have rflPFn : pFn = addrs.isPropFn := hpFns.2.2.1 rfl; subst rflPFn
  obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hmP)
  refine ⟨addrs.isPropFn, addrs.tcCtx, oeP, Eq mRP, by simpa only [sep_assoc] using hmPT,
    fun mwP hmwP => ?_⟩
  obtain ⟨hmwPR, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
  obtain ⟨hEnvW, _, hExprW, _, _⟩ := hfh.err_zero_stable hEnv1 hmOP hmwPO
  have hCallP := htc.is_prop_cast hEnvW (hExprW ty tv.toConstantVal.type hTy1) hLcTy htrTy hHasTy
    (hkP mwP (by simpa only [sep_assoc] using hmwPR))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCallP
    fun ⟨rP, ⟨⟩⟩ m2 ⟨⟨eP, ReP, hmeP, hbrP⟩, hSP⟩ => ?_
  refine ⟨eP, ReP, hmeP, ?_⟩
  by_cases heP : eP ≠ 0#32
  · rw [ite_eq_left heP] at hbrP ⊢; exact hErr eP m2 heP hbrP
  rw [ite_eq_right heP] at hbrP ⊢
  have heP0 : eP = 0#32 := Classical.not_not.mp heP; subst heP0
  by_cases hrP : rP = 0#32
  · subst hrP
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    exact hErr 12#32 m2 (by decide) hbrP
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
  obtain ⟨hPropTy, hEnv2, hExpr2Fn⟩ := hSP ⟨ReP, hmeP⟩ hrP
  have hVal' := lkLeanCheckValHasTypeSpec_castB_sound (u := .zero) cSpec_mono_u okVal htc hfh
    hnd htrTy (fun us hl hok => ⟨Nat.zero_le 8, hPropTy us hl hok⟩)
    (fun us hl hok => (hLvlB us hl hok).2) hEnv2
    (hExpr2Fn val tv.value (hExprW val tv.value hVal1)) hbrP
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_u _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m3 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m3 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv3, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_u_walk hAddF hUpdF hEnv3 hFresh hErr
    (fun lkenv' m4 hDen' hadd hq4 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
  obtain ⟨haddV, hNotIndTy, hValTyB, hTySort, hNatOps', hLit'⟩ :=
    hSem.thm_sem hS7 hG hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses hValB
  obtain ⟨hOut7, hEx'⟩ :=
    sfUnivTc7_step_thm hS7 hG hal hadd hnd htrTy htrVal hFreshV (hpol ty' val') hTyWf hValWf
      hTyUses hValUses hValB haddV hNotIndTy hValTyB hTySort hNatOps' hLit'
  exact hOk _ _ lkenv' _ oc m4 hDen' hOut7 hEx' hq4

private theorem addDecl7_opaque {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {ov : LkOpaqueVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.opaqueDecl ov))
    (htc : TcSoundOpsBCast InBound8 bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound InBound8 bud env okVal (.opaqueDecl ov))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.opaqueDecl ov) m) (hSem : SfUnivNonIndSemStep) (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc (.opaqueDecl ov)
        budSub' bud' lkenv' env' oc' →
      sfUnivTc7ExtraInv budSub' bud' oc' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddOpaqueSpec (Ψ ro) (stSpecU Γext Ψ ro) (storeSpecU Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddOpaqueSpec (Ψ ro) (stSpecU Γext Ψ ro) (storeSpecU Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  obtain ⟨hsafeOp, hHooksOp⟩ := hpol; obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddOpaqueSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH, ite_eq_right (by decide)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide)] at hbr1 ⊢
  rcases hbr1 with ⟨cv, Rcv, hmcv, val, Rval, hmval, hCv⟩
  obtain ⟨hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval hmv hmcv hmval
  refine ⟨cv, Rcv, hmcv, val, Rval, hmval, ?_⟩
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_castB_sound cSpec_mono_u okVal htc hfh
    (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_u
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', _, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  have hVal' := lkLeanCheckValHasTypeSpec_castB_sound cSpec_mono_u okVal htc hfh hnd htrTy
    hHasTy (fun us hl hok => (hLvlB us hl hok).2) hEnv1 (hVal0 m1 hEnv1) h1
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_u _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_u_walk hAddF hUpdF hEnv2 hFresh hErr
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName ov.toConstantVal.name) = none := hal _ hFresh
  obtain ⟨haddV, hNotIndTy, hValTyB, hTySort, hRhsSyn, hNatOps', hLit'⟩ :=
    hSem.opaque_sem hS7 hG hFreshV hsafeOp (hHooksOp ty' val') hTyWf hValWf hTyUses hValUses hValB
  obtain ⟨hOut7, hEx'⟩ :=
    sfUnivTc7_step_opaque hS7 hG hal hadd hsafeOp hnd htrTy htrVal hFreshV (hHooksOp ty' val')
      hTyWf hValWf hTyUses hValUses hValB haddV hNotIndTy hValTyB hTySort hRhsSyn hNatOps' hLit'
  exact hOk _ _ lkenv' _ oc m3 hDen' hOut7 hEx' hq3

public section

/-! ## 3. Direct Compiled `lk_env_add_decl.body` Headroom-7 5-Kind Non-Inductive Soundness -/

/-- **Compiled 5-Kind Non-Inductive Headroom-7 Step Soundness
(`addDeclStep_nonInd_castB7_sound`):**
executes compiled `lk_env_add_decl.body` directly at headroom-7 `(budSub, bud)` across ALL 5
supported non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, `opaqueDecl`,
`quotDecl`), preserving `UnivLoopCastB7Base.DeclAddOutcomeCastB7` AND `sfUnivTc7ExtraInv`
(`SfMetaIndState7 ∧ GEnvIndState boundedHierarchy8`) without widening to `budC`! -/
theorem addDeclStep_nonInd_castB7_sound
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    {okVal : List Nat → Prop}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hLvlB : LkDeclLevelsBound InBound8 bud env okVal decl)
    (htc : TcSoundOpsBCast InBound8 bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      decl m)
    (hSem : SfUnivNonIndSemStep)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            den.denEnv m' envPtr lkenv' ∧
            UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc decl
              budSub' bud' lkenv' env' oc' ∧
            sfUnivTc7ExtraInv budSub' bud' oc' lkenv' env'))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs (lkAddDeclIndFullEnv_enter_add_decl ?_)
  let Q2' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (if ok then 0#32 else err, ()) m' ∧
    ((if ok then 0#32 else err) = 0#32 →
      ∃ budSub' bud' lkenv' env' oc',
        den.denEnv m' envPtr lkenv' ∧
        UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc decl
          budSub' bud' lkenv' env' oc' ∧
        sfUnivTc7ExtraInv budSub' bud' oc' lkenv' env')
  have hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => ⟨hQ2 false e m' hq, fun h => absurd h he⟩
  have hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc decl
        budSub' bud' lkenv' env' oc' →
      sfUnivTc7ExtraInv budSub' bud' oc' lkenv' env' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m' :=
    fun a b c d e m' hD' ho hx hq => ⟨hQ2 true 0#32 m' hq, fun _ => ⟨a, b, c, d, e, hD', ho, hx⟩⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; exact hErr 13#32 m (by decide) hDecl
  rw [ite_eq_right h0] at hDecl ⊢
  cases decl with
  | inductDecl lps np tys isU => exact False.elim (hNotInd lps np tys isU rfl)
  | axDecl av =>
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH, ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_17] at hFold ⊢
    obtain ⟨Q3, hAx, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_17_ni _ _) hFold
    exact ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_17_ni _ _)
      (addDecl7_ax hS7 hG hal hpol htc hLvlB hpay hSem hDen
        (fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq)))
        (fun a b c d e m' hD' ho hx hq => hOk a b c d e m' hD' ho hx (hQb _ _ (hQ3 _ _ hq)))
        hAx), fun _ _ hx => hx⟩
  | defnDecl dv =>
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)] at hbr ⊢
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_18] at hFold ⊢
    obtain ⟨Q3, hDf, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _) hFold
    exact ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _)
      (addDecl7_defn hS7 hG hal hpol htc hLvlB hpay hSem hDen
        (fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq)))
        (fun a b c d e m' hD' ho hx hq => hOk a b c d e m' hD' ho hx (hQb _ _ (hQ3 _ _ hq)))
        hDf), fun _ _ hx => hx⟩
  | thmDecl tv =>
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_19] at hFold ⊢
    obtain ⟨Q3, hTh, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _) hFold
    exact ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _)
      (addDecl7_thm hS7 hG hal hpol htc hLvlB hpay hSem hDen
        (fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq)))
        (fun a b c d e m' hD' ho hx hq => hOk a b c d e m' hD' ho hx (hQb _ _ (hQ3 _ _ hq)))
        hTh), fun _ _ hx => hx⟩
  | opaqueDecl ov =>
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_20] at hFold ⊢
    obtain ⟨Q3, hOp, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_20_ni _ _) hFold
    exact ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_20_ni _ _)
      (addDecl7_opaque hS7 hG hal hpol htc hLvlB hpay hSem hDen
        (fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq)))
        (fun a b c d e m' hD' ho hx hq => hOk a b c d e m' hD' ho hx (hQb _ _ (hQ3 _ _ hq)))
        hOp), fun _ _ hx => hx⟩
  | quotDecl =>
    obtain ⟨rfl, hqf⟩ := hpay
    rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true),
        ite_eq_left (by decide : (lkUnbox 9#64).setWidth 32 = 4#32),
        ite_eq_right (by decide : ¬ (9#64 : BitVec 64) ≠ 9#64)] at hDecl ⊢
    rcases hDecl with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_7] at hFold ⊢
    obtain ⟨Q3, hQt, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_7_ni _ _) hFold
    refine ⟨fun (rc, ()) m' => Q3 (rc, ()) m' ∧
        (rc = 0#32 → ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'),
      envFold_bind_at (lkQuotAddDeclCoreSteps_take22_7_ni _ _)
        (lkEnvAddQuotSpec_cic_sound hqf hDen hQt), ?_⟩
    rintro ⟨rc, ⟨⟩⟩ m' ⟨hq3, hres⟩
    have hExp := hQb (rc, ()) m' (hQ3 (rc, ()) m' hq3)
    dsimp only [lkCps, lkExpectOkRcSpec] at hExp ⊢
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hExp ⊢; exact hErr rc m' hrc hExp
    rw [ite_eq_right hrc] at hExp ⊢
    have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    obtain ⟨lkenv', hDen', hqOk⟩ := hres rfl
    cases hqi : lkenv.quotInit with
    | true =>
      have hEqLk : lkenv' = lkenv := by simp [lkEnvAddQuotPure, hqi] at hqOk; exact hqOk.symm
      subst lkenv'
      exact hOk budSub bud lkenv env oc m' hDen'
        ⟨hS7.wf7, sfMetaIndState7_to_trEnvCastB7 hS7, hal, Spec.VEnv.le_refl _,
          Or.inl ⟨hqi, rfl, rfl, rfl, rfl, rfl⟩⟩ ⟨⟨Msem, hS7⟩, hG⟩ hExp
    | false =>
      obtain ⟨hFreshEnv, hLkFresh, hLkEq⟩ := addDecl_quot_props_u hal hqi hqOk
      obtain ⟨budSub8, bud8, _, _, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 hS7.wf7
      have hTr8 : TrEnvCastB InBound8 budSub8 bud8 env oc lkenv :=
        (sfMetaIndState7_to_trEnvCastB7 hS7).to_trEnvCastB8 hwf8
      obtain ⟨hp, hAddQ, _, _, _⟩ :=
        lkEnvAddQuotPure_sound_trEnvCastB hTr8 hqi hpol hFreshEnv hqOk
      obtain ⟨hOut7, hEx'⟩ := sfUnivTc7_step_quot hS7 hG hal hp hqi hLkEq hLkFresh hAddQ
      exact hOk _ _ lkenv' env.addQuot oc m' hDen' hOut7 hEx' hExp
  | mutualDefnDecl vs =>
    obtain ⟨hns, htag, hmut⟩ := hpay
    rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)] at hbr ⊢
    have hSafeOrEmpty : ∀ vsP R0 hd R1 saf R2, (cell64 (declPtr + 8#64) vsP ⋆ R0) m →
        (vsP = 0#64 ∨ isTaggedScalar vsP = true) ∨
        ((cell64 (vsP + 8#64) hd ⋆ R1) m →
          (cell (t := i8) (hd + 40#64) saf ⋆ R2) m → saf.setWidth 32 = 1#32) := by
      cases vs with
      | nil => intro vsP R0 _ _ _ _ hm0; exact Or.inl (hmut vsP R0 hm0)
      | cons first _ =>
        intro vsP R0 hd R1 saf R2 hm0
        exact Or.inr fun hm1 hm2 => hmut vsP R0 hd R1 saf R2 hm0 hm1 hm2 hpol
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_21] at hFold ⊢
    obtain ⟨Q3, hMt, hQ3⟩ := envFold_extract_at (by simp) hFold
    refine ⟨_, envFold_bind_at (by simp) (lkLeanAddMutualSpec_rejects_safe hSafeOrEmpty hMt), ?_⟩
    rintro ⟨ok, err, ⟨⟩⟩ m' ⟨hq3, rfl, rfl⟩
    exact hErr 13#32 m' (by decide) (hQb _ _ (hQ3 _ _ hq3))

end

/-! ## 4. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 SfUnivNonIndSemStep
#assert_std3 addDeclStep_nonInd_castB7_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonInd
