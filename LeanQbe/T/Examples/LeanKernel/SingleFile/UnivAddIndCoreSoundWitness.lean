/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `0`-Hypothesis Concrete `core_phase1_sound` Witnesses
(`SingleFile/UnivAddIndCoreSoundWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` mocks, `0` `Env.override`
shadowing, compile-time `#eval`-verified **`isForall = false`**!) non-vacuity certification of
Wave-E6 `SF-E6-AddIndCore`:

1. **Concrete 3-Step Phase-1 Inductive Chain (`empty → False : Prop → Nat : Type 0 → 1-field
   struct String : Type 0`):**
   - Explicitly constructs `LkIndPhase1RunFacts InBound7` for `False : Prop`, `Nat : Type 0`, and
     1-field structure `String : Type 0` (`oc ≠ False`!), firing BOTH `lkIndPhase1_to_wfStd3CastB7`
     AND `lkIndPhase1_to_declAddOutcomeCastB` sequentially from `(VEnv.empty, {})` to produce:
     - `AddInduct`, `AddInductDomainClosed`, `InductWFB InBound7`, `RespectsStdHooks`,
     - `AddDeclCastB7` & `WFStd3CastB7` (headroom-7 `Sort 0..8`, `0` `OmegaInaccessible`!),
     - `TrEnvCastB (· ≤ 8)`, `EnvFreshAligned`, `DeclAddOutcomeCastB`, and unconditional
       consistency `¬ ∃ t, HasTypeCastB ... False`!
2. **Genuine Mapped `Mem 64` Executions of ALL Headline Theorems (`609`-fn `lkAddDeclIndFullMod` +
   `730`-fn `sfIndCbFullMod`):**
   - **Stage 1 (`sfInd_stage1_dupLParams_walk`)**: executes `lk_ind_check_dup_lparams` in
     `lkIndPreK 40 ⊥ ⊥ ro` on empty `lps = 1#64`, returning `rc = 0#32 ∧ nms.Nodup`,
   - **Stage 5 (`sfInd_largeElimSpec_sound`)**: executes `lk_ind_check_large_elim` on concrete
     mapped `Mem 64` for ALL THREE (`False : Prop` via the `isNotZ = 0#32, nCt = 0#64` 0-ctor
     `Prop` path on `nvMemLargeFalse`, plus `Nat : Type 0` and `String : Type 0` via `isNotZ =
     1#32`), all returning `rc = 0#32 ∧ vd.CanLargeElim`,
   - **Concrete Non-Vacuous `SfIndCore6CbSound` & `sfInd_6cb_tcOps_sound` (`[P0-1]`)**: inhabits
     `SfIndCore6CbSound InBound7` over real mapped `nvMem6Cb` with non-null `&m_s.lctx = 0x5030#64
     ≠ 0#64` and executes ALL `6/6` compiled wrapper specs returning non-null expression pointers
     (`0x6000#64`, `0x6010#64`) and `true` (`1#32`) with proved `IsDefEqCastB` / `HasTypeCastB`,
   - **Populated-Cache Clearing & Non-Null `lctx` (`Cb.lean`)**: directly executes
     `sfInd_exprMapClearLoop_populated` (`s.st = 1#32` → `empty`),
     `sfInd_exprPsetClearLoop_populated` (`s.st = 1#64` → `empty`), and
     `sfInd_alloc_tc_nonnull_lctx_twoZoneExt` (`2,024`-B `nvMemAllocPop`, non-null `ctx`, `st`,
     `envP`, non-null `lctx = 0x10780#64 ≠ 0#64`, populated `SfIndTcCaches7`, version mismatch),
   - **Zero-Shadowing `730`-Fn `sfIndCbClosedEnv_has_all6_ind_callbacks` & `sfIndCbClosedEnv_sound`
     (`Cb.lean`)**: ALL `6/6` `sfIndCbFns ∈ sfIndCbFullMod.fns ∩ lkSfFullMod.fns`,
     `sfIndExtra5Fns_disjoint_master`, ALL `6/6` `.Has` contracts in `sfIndCbClosedEnv`, AND real
     compiled `Func.wpRoInd` execution of `lk_sf_ind_whnf.body` over `nvMemAllocPop` (clearing
     populated caches, updating `st->env_ver`, writing `15#32` to `ctx->last_err`, returning `0`),
   - **Phase-1 Core & Wrapper Executions (`Run` / `Core` / `PostGuards` / `CastB7`)**: directly
     executes `sfInd_addIndRun_phase1_sound` on `nvMemRun` (`*(self + 176) = 0`, returning
     `(false, 2#32)`), `sfInd_addInductiveCore_phase1_sound` on `1,624`-B `nvMemCore` (non-null
     pointers, `tag = 6`, `rc = 2`, scalar `nparams = 1`, hitting `lk_ind_state_new` OOM →
     `(false, 1#32)`), `lkPhase1PostGuardsSpec_core_phase1_sound` on `nvMemCore`
     (`lean__add_inductive_core` → `lk_dec` decrementing `rc = 2#32 → 1#32` →
     `lk_nested_state_destroy`, returning `rc = 1#32`), AND
     `lk_env_add_inductive_core_phase1_sound_castB7` on REAL compiled `lk_env_add_inductive.body`
     inside `609`-fn `lkAddDeclIndFullMod` (`0` mocks!) over `1,624`-B `nvMemCoreBadNp` (non-null
     pointers, `tag = 6`, non-scalar `nparams = 2`, passing `rt/env/ops/decl ≠ 0`, `lk_is_scalar =
     0`, `lk_decl_kind = 6`, `lk_decl_induct_nparams = 2`, returning `rc = 2#32`),
   - **Both Honest `0`-Hypothesis (`isForall = false`) Sharpness Obstructions**:
     `obstruct_flag_largeElim_false_vs_wf` (concrete `vFalseNoLE`) and
     `obstruct_reflexive_inductVal_realizes` (concrete `ivRefl`).
3. **Compile-Time `#eval` `isForall = false` Guard** on `nv_addIndCore_phase1_sound_zero_hyp`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2 (lkIndCheckLargeElimSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3 (lkIndWpCertSpecs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4 (lkIndWp4CertEnv lkIndWp4CertSpecs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7 (lkIndSteps lkIndBaseEnv
  lkIndDecl6_fns lkIndRem37_fns)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested (lk_env_add_inductive)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp (lkEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  (LkExprMapSlot LkExprPsetSlot lkExprMapClearLoop lkExprPsetClearLoop lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkTwoZoneExtInv)
open LeanQbe.T.Std.Alloc.Spec (AllocMap)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel (lkSfFullMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCtxMem lkSfIndUnarySpec lkSfIndCheckSpec
  lkSfIndEnsureSortSpec lkSfIndIsDefEqSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon (sfIndCbFns)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitness (vEq_nat_recTypes_wt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv (vNatDecl_syn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreSoundWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete Phase-1 Inductives (`False`, `Nat`, & 1-Field Struct `String`) -/

/-- Concrete `LkInductiveType`, `LkInductiveVal`, `LkRecursorVal`, and `LkEnv` for `False : Prop`
using `lkStrName1 "False"` (exact definitional match with `stdFalseName = VName.mkStr1 "False"`!).
-/
@[expose] def lkFalseTypeK1 : LkInductiveType :=
  { name := lkStrName1 "False", type := .sort .zero, ctors := [], hasLargeElim := true }

@[expose] def lkFalseIndValK1 : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "False", [], .sort .zero⟩
  , numParams := 0, numIndices := 0, all := [lkStrName1 "False"], ctors := []
  , numNested := 0, isRec := false, isUnsafe := false, hasLargeElim := true
  , isReflexive := false }

@[expose] def lkFalseRecValK1 : LkRecursorVal :=
  let uN := lkStrName1 "u"; let bx := lkStrName1 "x"; let fNm := lkStrName1 "False"
  { toConstantVal :=
      ⟨lkStrName2 "False" "rec", [uN],
       .forallE bx (.forallE bx (.const fNm []) (.sort (.param uN)) .default)
         (.forallE bx (.const fNm []) (.app (.bvar 1) (.bvar 0)) .default) .default⟩
  , all := [fNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0
  , rules := [], k := false, isUnsafe := false }

@[expose] def lkEnvK1 : LkEnv :=
  { constants :=
      [(lkStrName2 "False" "rec", .recInfo lkFalseRecValK1),
       (lkStrName1 "False", .inductInfo lkFalseIndValK1)] }

/-- Concrete `LkInductiveType` for `Nat : Type 0`. -/
@[expose] def lkNatTypeW : LkInductiveType :=
  { name := lkStrName1 "Nat"
  , type := lkNatIndValW.toConstantVal.type
  , ctors :=
      [ { name := lkStrName2 "Nat" "zero", type := lkNatZeroValW.toConstantVal.type }
      , { name := lkStrName2 "Nat" "succ", type := lkNatSuccValW.toConstantVal.type } ]
  , hasLargeElim := true }

/-- Concrete `LkInductiveVal`, `LkConstructorVal`, `LkRecursorVal`, and `LkInductiveType` for
1-field non-recursive structure `String : Type 0` (`String.mk : Nat → String`). -/
@[expose] def lkStringIndValW : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "String", [], .sort (.succ .zero)⟩
  , numParams := 0, numIndices := 0, all := [lkStrName1 "String"]
  , ctors := [lkStrName2 "String" "mk"]
  , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
  , hasProjections := true, hasEta := false, hasLargeElim := true }

@[expose] def lkStringMkValW : LkConstructorVal :=
  { toConstantVal :=
      ⟨lkStrName2 "String" "mk", [],
       .forallE (lkStrName1 "x") (.const (lkStrName1 "Nat") [])
         (.const (lkStrName1 "String") []) .default⟩
  , induct := lkStrName1 "String", cidx := 0, numParams := 0, numFields := 1, isUnsafe := false }

@[expose] def lkStringRecValW : LkRecursorVal :=
  let uN := lkStrName1 "u"; let bx := lkStrName1 "x"
  let strNm := lkStrName1 "String"; let mkNm := lkStrName2 "String" "mk"
  let natNm := lkStrName1 "Nat"; let rNm := lkStrName2 "String" "rec"
  let mT : LkExpr := .forallE bx (.const strNm []) (.sort (.param uN)) .default
  let mkT : LkExpr := .forallE bx (.const natNm [])
    (.app (.bvar 1) (.app (.const mkNm []) (.bvar 0))) .default
  { toConstantVal :=
      ⟨rNm, [uN], .forallE bx mT (.forallE bx mkT
        (.forallE bx (.const strNm []) (.app (.bvar 2) (.bvar 0)) .default) .default) .default⟩
  , all := [strNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1
  , rules :=
      [ { ctor := mkNm, nfields := 1
        , rhs := .lam bx mT (.lam bx mkT (.lam bx (.const natNm [])
            (.app (.bvar 1) (.bvar 0)) .default) .default) .default } ]
  , k := false, isUnsafe := false }

@[expose] def lkStringTypeW : LkInductiveType :=
  { name := lkStrName1 "String"
  , type := lkStringIndValW.toConstantVal.type
  , ctors := [{ name := lkStrName2 "String" "mk", type := lkStringMkValW.toConstantVal.type }]
  , hasProjections := true, hasEta := false, hasLargeElim := true }

/-- Cumulative concrete `LkEnv`s matching `empty → False → Nat → String`. -/
@[expose] def lkEnvK2 : LkEnv :=
  { constants :=
      (lkStrName2 "Nat" "rec", .recInfo lkNatRecValW) ::
      (lkStrName2 "Nat" "succ", .ctorInfo lkNatSuccValW) ::
      (lkStrName2 "Nat" "zero", .ctorInfo lkNatZeroValW) ::
      (lkStrName1 "Nat", .inductInfo lkNatIndValW) :: lkEnvK1.constants }

@[expose] def lkEnvK3 : LkEnv :=
  { constants :=
      (lkStrName2 "String" "rec", .recInfo lkStringRecValW) ::
      (lkStrName2 "String" "mk", .ctorInfo lkStringMkValW) ::
      (lkStrName1 "String", .inductInfo lkStringIndValW) :: lkEnvK2.constants }

/-- Concrete `oc` after `False → Nat → String` (`oc ≠ False` on `String`!). -/
@[expose] def ocK3 : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
  fun I np ni nf nrecs curIdx =>
    DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx

/-- Concrete zero-mock `RoState`, `Γext := ⊥`, and `Ψ := ⊥` for `609`-fn `lkAddDeclIndFullMod`. -/
@[expose] def nvCoreRoState : RoState where
  addr := fun _ => none
  mem := ∅
  codeAddr := fun _ => none

@[expose] def nvBotEnv : Env := fun _ _ _ _ _ _ _ => False
@[expose] def nvBotPsi : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False

end

/-! ## 2. Private Proofs for `False → Nat → String` `LkIndPhase1RunFacts` & `WFStd3CastB7` -/

private theorem vFalseDecl_wf_empty : vFalseDecl.WF Spec.VEnv.empty :=
  { nonempty := vFalseDecl_wf.nonempty
  , level_wf := vFalseDecl_wf.level_wf
  , names_nodup := vFalseDecl_wf.names_nodup
  , names_fresh := fun _ _ => rfl
  , params_wf := .nil
  , indices_wf := fun it hit => (by simp [vFalseDecl] at hit; subst hit; exact .nil)
  , ctors_wf := fun it hit c hc => (by simp [vFalseDecl] at hit; subst hit; cases hc)
  , largeElim_iff := vFalseDecl_wf.largeElim_iff
  , isK_iff := vFalseDecl_wf.isK_iff
  , synth_closed := vFalseDecl_wf.synth_closed }

private theorem step1_false_facts :
    LkIndPhase1RunFacts InBound7 VBudget.empty {} lkEnvK1 Spec.VEnv.empty
      [] 0 [lkFalseTypeK1] vFalseDecl (fun _ => True) ∧
    lkInductPhase1NonNested [lkFalseTypeK1] = true ∧
    LkInductHookSafe {} Spec.VEnv.empty [] 0 [lkFalseTypeK1] ∧
    (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
      vdC.allDeclaredNames = vFalseDecl.allDeclaredNames → vFalseDecl = vdC) := by
  have hWfb7 : InductWFB InBound7 VBudget.empty Spec.VEnv.empty vFalseDecl (fun _ => True) :=
    vFalseDecl_inductWFB_gen_w inBoundWf_le7 vFalseDecl_wf_empty
  have hNms : vFalseDecl.allDeclaredNames = lkInductDeclaredNames [lkFalseTypeK1] := by
    simp [VInductDecl.allDeclaredNames, lkInductDeclaredNames, vFalseDecl, lkFalseTypeK1,
      vNameFalse, lkNameToVName_lkStrName1]
  have hR_F : (lkStrName2 "False" "rec" == lkStrName1 "False") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "False" "rec" "False")
  have hDom : AddInductDomainClosed {} lkEnvK1 [lkFalseTypeK1] := by
    intro nm ci hf; unfold lkEnvK1 LkEnv.find? at hf; simp only [List.find?_cons] at hf
    by_cases c0 : lkStrName2 "False" "rec" = nm
    · subst c0; simp at hf; subst hf
      exact Or.inr ⟨0, lkFalseTypeK1, rfl, Or.inr (Or.inr ⟨rfl, lkFalseRecValK1, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c0] at hf
    by_cases c1 : lkStrName1 "False" = nm
    · subst c1; simp at hf; subst hf
      exact Or.inr ⟨0, lkFalseTypeK1, rfl, Or.inl ⟨rfl, lkFalseIndValK1, rfl⟩⟩
    simp only [beq_eq_false_iff_ne.mpr c1, List.find?_nil, Option.map_none] at hf; cases hf
  have hFindF : envKissat1.constants vNameFalse = some ⟨0, .sort .zero⟩ := by
    simpa [envKissat1, vFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup vFalseDecl_wf_empty).1 0 (by decide)
  have hFalseTy : ∀ Γ, envKissat1.HasType 1 Γ (.const vNameFalse []) (.sort .zero) := fun Γ =>
    .constDF hFindF rfl rfl (fun _ hm => by cases hm) (fun _ hm => by cases hm) .nil
  have hFacts : LkIndPhase1RunFacts InBound7 VBudget.empty {} lkEnvK1 Spec.VEnv.empty
      [] 0 [lkFalseTypeK1] vFalseDecl (fun _ => True) := by
    refine ⟨vFalseDecl_wf_empty.nonempty, List.nodup_nil, rfl, rfl, rfl,
      vFalseDecl_wf_empty.level_wf, vFalseDecl_wf_empty.names_nodup,
      vFalseDecl_wf_empty.names_fresh, hNms, vFalseDecl_wf_empty.params_wf,
      vFalseDecl_wf_empty.indices_wf, vFalseDecl_wf_empty.largeElim_iff,
      vFalseDecl_wf_empty.isK_iff, vFalseDecl_wf_empty.ctors_wf,
      vFalseDecl_wf_empty.synth_closed, hWfb7.ok_valid, rfl, rfl,
      (fun _ _ hc => by cases hc), hDom, ?_⟩
    intro d lkIt vIt hlk hv
    cases d with
    | succ _ => cases hlk
    | zero =>
      simp only [vFalseDecl, List.getElem?_cons_zero, Option.some.injEq] at hlk hv
      subst hlk; subst hv
      have hFindRecF : lkEnvK1.find? (vNameToLkName vNameFalse.mkRec) =
          some (.recInfo lkFalseRecValK1) := by
        change lkEnvK1.find? (lkStrName2 "False" "rec") = _
        simp [lkEnvK1, LkEnv.find?]
      refine ⟨rfl, rfl,
        ⟨.sort .zero, .succ .zero, .sort rfl, .sortDF trivial trivial (fun _ => rfl)⟩,
        ⟨lkFalseIndValK1, by simp [lkEnvK1, LkEnv.find?, lkFalseTypeK1, hR_F],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ .zero, .sortDF trivial trivial (fun _ => rfl)⟩⟩⟩,
        (fun _ _ _ h1 => by cases h1),
        ⟨lkFalseRecValK1, hFindRecF,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ _ _ _ h => by cases h), ?_⟩⟩
      have hSortU : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) =
          some (.param 0) := by
        simp [lkLevelToVLevel, lkLookupParamIdx]
      refine ⟨by simp [lkFalseRecValK1, List.Nodup], rfl, ?_, ?_⟩
      · exact .forallE (.forallE (.const rfl) (.sort hSortU))
          (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))
      · exact ⟨.imax (.imax .zero (.succ (.param 0))) (.imax .zero (.param 0)),
          .forallEDF
            (.forallEDF (hFalseTy []) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)))
            (.forallEDF (hFalseTy _)
              (.appDF (A := .const vNameFalse []) (B := .sort (.param 0))
                (.bvar (.succ .zero)) (.bvar .zero)))⟩
  have hCanon : ∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
      vdC.allDeclaredNames = vFalseDecl.allDeclaredNames → vFalseDecl = vdC := by
    intro vdC hmem heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exfalso; have h1 := congrArg List.length heq
      simp [VInductDecl.allDeclaredNames, canonEqDecl, vFalseDecl] at h1
    · exfalso; have h1 := congrArg List.length heq
      simp [VInductDecl.allDeclaredNames, canonIffDecl, vFalseDecl] at h1
    · exfalso; have h1 := congrArg List.length heq
      simp [VInductDecl.allDeclaredNames, canonNonemptyDecl, vFalseDecl] at h1
    · rfl
  refine ⟨hFacts, by decide,
    Or.inr ⟨canonFalseDecl, by simp, rfl, rfl, hNms, lkEnvK1,
      (lkIndPhase1RunFacts_to_addInduct hFacts).1⟩, hCanon⟩

private theorem vNatDecl_wf_k1 : vNatDecl.WF envKissat1 := by
  refine
    { nonempty := vNatDecl_wf.nonempty
    , level_wf := vNatDecl_wf.level_wf
    , names_nodup := vNatDecl_wf.names_nodup
    , names_fresh := fun nm hnm => ?_
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vNatDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => ?_
    , largeElim_iff := vNatDecl_wf.largeElim_iff
    , isK_iff := vNatDecl_wf.isK_iff
    , synth_closed := vNatDecl_wf.synth_closed }
  · rw [envKissat1, addInduct_lookup_old (by
      intro hm
      simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hm with rfl | rfl <;> rcases hnm with h | h | h | h <;>
        exact vName_ne_of_root_w (ra := "False") (rb := "Nat") rfl rfl (by decide) h)]; rfl
  · simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, fun _ h => False.elim (List.not_mem_nil h), .nil⟩
    · refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) ?_ ?_ .nil,
        fun _ h => False.elim (List.not_mem_nil h), .nil⟩
      · have hNatT : (vNatDecl.addIndTypes envKissat1).constants vNameNat =
            some ⟨0, .sort (.succ .zero)⟩ := by
          simp [VInductDecl.addIndTypes, List.foldl_cons, List.foldl_nil,
            Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VExpr.foralls, vNatDecl]
        exact .constDF hNatT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      · right; simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
          VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]

private theorem step2_nat_facts :
    LkIndPhase1RunFacts InBound7 budKissat1 lkEnvK1 lkEnvK2 envKissat1
      [] 0 [lkNatTypeW] vNatDecl (fun _ => True) ∧
    lkInductPhase1NonNested [lkNatTypeW] = true ∧
    LkInductNoHookShadow [lkNatTypeW] ∧
    (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
      vdC.allDeclaredNames = vNatDecl.allDeclaredNames → vNatDecl = vdC) := by
  have hNatWf := vNatDecl_wf_k1
  have hWfb7 : InductWFB InBound7 budKissat1 envKissat1 vNatDecl (fun _ => True) :=
    vNatDecl_inductWFB_gen_w inBoundWf_le7 hNatWf
  have hNms : vNatDecl.allDeclaredNames = lkInductDeclaredNames [lkNatTypeW] := by
    simp [VInductDecl.allDeclaredNames, lkInductDeclaredNames, vNatDecl, lkNatTypeW,
      vNameNat, vNameNatZero, vNameNatSucc, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2]
  have hNoSh : LkInductNoHookShadow [lkNatTypeW] := by
    intro nm hnm hm
    rw [← hNms] at hm
    have hrt : vNameRoot nm = some "Nat".toUTF8.toList := by
      simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> rfl
    simp only [lkStdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Eq") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Iff") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Nonempty") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Quot") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Quot") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "False") hrt rfl (by decide) rfl
  have hNeF : ∀ nm, lkEnvK1.find? nm ≠ none →
      (lkStrName2 "Nat" "rec" == nm) = false ∧ (lkStrName2 "Nat" "succ" == nm) = false ∧
      (lkStrName2 "Nat" "zero" == nm) = false ∧ (lkStrName1 "Nat" == nm) = false := by
    intro nm hne
    have hRoot : vNameRoot (lkNameToVName nm) = some "False".toUTF8.toList := by
      unfold lkEnvK1 LkEnv.find? at hne; simp only [List.find?_cons, List.find?_nil] at hne
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; rfl
      exact False.elim (hne rfl)
    have hNR : ∀ k, vNameRoot (lkNameToVName k) = some "Nat".toUTF8.toList → (k == nm) = false :=
      fun k hk => lkName_eq_false_w fun heq => by
        rw [heq] at hk; rw [hRoot] at hk; injection hk with hs
        exact (by decide : "False" ≠ "Nat") (String.toUTF8_toList_inj hs)
    exact ⟨hNR _ rfl, hNR _ rfl, hNR _ rfl, hNR _ rfl⟩
  have hPres : ∀ nm ci, lkEnvK1.find? nm = some ci → lkEnvK2.find? nm = some ci := by
    intro nm ci hf
    obtain ⟨c1, c2, c3, c4⟩ := hNeF nm (by simp [hf])
    unfold lkEnvK2 LkEnv.find?; simp only [List.find?_cons, c1, c2, c3, c4]; exact hf
  have hDom : AddInductDomainClosed lkEnvK1 lkEnvK2 [lkNatTypeW] := by
    intro nm ci hf; unfold lkEnvK2 LkEnv.find? at hf; simp only [List.find?_cons] at hf
    by_cases c0 : lkStrName2 "Nat" "rec" = nm
    · subst c0; simp at hf; subst hf
      exact Or.inr ⟨0, lkNatTypeW, rfl, Or.inr (Or.inr ⟨rfl, lkNatRecValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c0] at hf
    by_cases c1 : lkStrName2 "Nat" "succ" = nm
    · subst c1; simp at hf; subst hf
      exact Or.inr ⟨0, lkNatTypeW, rfl, Or.inr (Or.inl ⟨1, _, rfl, rfl, lkNatSuccValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkStrName2 "Nat" "zero" = nm
    · subst c2; simp at hf; subst hf
      exact Or.inr ⟨0, lkNatTypeW, rfl, Or.inr (Or.inl ⟨0, _, rfl, rfl, lkNatZeroValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkStrName1 "Nat" = nm
    · subst c3; simp at hf; subst hf
      exact Or.inr ⟨0, lkNatTypeW, rfl, Or.inl ⟨rfl, lkNatIndValW, rfl⟩⟩
    simp only [beq_eq_false_iff_ne.mpr c3] at hf; exact Or.inl hf
  have hNatLk := addInduct_const_lookup hNatWf
  have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
  obtain ⟨hDmT, _, h0Rt, _, h1Rt⟩ :=
    vNatDecl_syn (InBound := fun _ => True) (bud := VBudget.top) hIBt
      (hNatLk.1 0 (by decide)) (hNatLk.2.1 0 (by decide) 0 (by decide))
      (hNatLk.2.1 0 (by decide) 1 (by decide)) (hNatLk.2.2 0 (by decide))
      ⟨trivial, trivial, trivial⟩ (uE := 0) trivial trivial
  have hIndN : (vNatDecl.addIndTypes envKissat1).constants vNameNat =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simpa [vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      addIndTypes_lookup_getElem (d := 0) hNatWf (by decide)
  have hNatIndC : ∀ (e0 : Spec.VEnv) (Γ : List VExpr) (U : Nat),
      e0.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ →
      e0.HasType U Γ (.const vNameNat []) (.sort (.succ .zero)) := fun e0 Γ U hN =>
    .constDF hN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hRecTy : envKissat2.HasType 1 [] (vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)))
      (.sort (.imax (.imax (.succ .zero) (.succ (.param 0)))
        (.imax (.param 0) (.imax (.imax (.succ .zero) (.imax (.param 0) (.param 0)))
          (.imax (.succ .zero) (.param 0)))))) := by
    have hEq' : vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) =
        .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
          (.forallE (.app (.bvar 0) (.const vNameNatZero []))
            (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
              (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
      simpa [VExpr.instL, VLevel.inst] using vEq_nat_recTypes_wt.2.1
    rw [hEq']
    have hZT : ∀ Γ, envKissat2.HasType 1 Γ (.const vNameNatZero []) (.const vNameNat []) := fun Γ =>
      .constDF (hNatLk.2.1 0 (by decide) 0 (by decide)) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil
    have hST : ∀ Γ, envKissat2.HasType 1 Γ (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) := fun Γ =>
      .constDF (hNatLk.2.1 0 (by decide) 1 (by decide)) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil
    refine .forallEDF hDmT.to_13 (.forallEDF
      (.appDF (A := .const vNameNat []) (B := .sort (.param 0)) (.bvar .zero) (hZT _))
      (.forallEDF
        (.forallEDF (hNatIndC _ _ 1 (hNatLk.1 0 (by decide)))
          (.forallEDF
            (.appDF (A := .const vNameNat []) (B := .sort (.param 0))
              (.bvar (.succ (.succ .zero))) (.bvar .zero))
            (.appDF (A := .const vNameNat []) (B := .sort (.param 0))
              (.bvar (.succ (.succ (.succ .zero)))) (.appDF (hST _) (.bvar (.succ .zero))))))
        (.forallEDF (hNatIndC _ _ 1 (hNatLk.1 0 (by decide)))
          (.appDF (A := .const vNameNat []) (B := .sort (.param 0))
            (.bvar (.succ (.succ (.succ .zero)))) (.bvar .zero)))))
  have hR_S : (lkStrName2 "Nat" "rec" == lkStrName2 "Nat" "succ") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_Z : (lkStrName2 "Nat" "rec" == lkStrName2 "Nat" "zero") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_N : (lkStrName2 "Nat" "rec" == lkStrName1 "Nat") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat")
  have hS_Z : (lkStrName2 "Nat" "succ" == lkStrName2 "Nat" "zero") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hS_N : (lkStrName2 "Nat" "succ" == lkStrName1 "Nat") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nat")
  have hZ_N : (lkStrName2 "Nat" "zero" == lkStrName1 "Nat") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Nat")
  have hNrec : vNatDecl.isRec = true := by
    unfold VInductDecl.isRec; dsimp only [vNatDecl]
    simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst]
  have hNrefl : vNatDecl.isReflexive = false := by
    unfold VInductDecl.isReflexive; dsimp only [vNatDecl]
    simp [VInductDecl.hasIndOcc, VInductDecl.indNames]
  have hFacts : LkIndPhase1RunFacts InBound7 budKissat1 lkEnvK1 lkEnvK2 envKissat1
      [] 0 [lkNatTypeW] vNatDecl (fun _ => True) := by
    refine ⟨hNatWf.nonempty, List.nodup_nil, rfl, rfl, rfl, hNatWf.level_wf, hNatWf.names_nodup,
      hNatWf.names_fresh, hNms, hNatWf.params_wf, hNatWf.indices_wf, hNatWf.largeElim_iff,
      hNatWf.isK_iff, hNatWf.ctors_wf, hNatWf.synth_closed, hWfb7.ok_valid, rfl, rfl,
      hPres, hDom, ?_⟩
    intro d lkIt vIt hlk hv
    cases d with
    | succ _ => cases hlk
    | zero =>
      simp only [vNatDecl, List.getElem?_cons_zero, Option.some.injEq] at hlk hv
      subst hlk; subst hv
      refine ⟨rfl, rfl,
        ⟨.sort (.succ .zero), .succ (.succ .zero), .sort rfl,
          .sortDF trivial trivial (fun _ => rfl)⟩,
        ⟨lkNatIndValW, by simp [lkEnvK2, LkEnv.find?, lkNatTypeW, hR_N, hS_N, hZ_N],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hNrec]; rfl, rfl, by rw [hNrefl]; rfl,
          ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ (.succ .zero), .sortDF trivial trivial (fun _ => rfl)⟩⟩⟩, ?_, ?_⟩
      · intro ci lkC vC hlkC hvC
        cases ci with
        | zero =>
          simp only [lkNatTypeW, List.getElem?_cons_zero, Option.some.injEq] at hlkC hvC
          subst hlkC; subst hvC
          refine ⟨rfl, ⟨.const vNameNat [], .succ .zero, .const rfl, hNatIndC _ [] 0 hIndN⟩,
            ⟨lkNatZeroValW, by simp [lkEnvK2, LkEnv.find?, hR_Z, hS_Z],
              rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ⟨List.nodup_nil, rfl, .const rfl,
                ⟨.succ .zero, hNatIndC _ [] 0 (hNatLk.1 0 (by decide))⟩⟩⟩⟩
        | succ ci' =>
          cases ci' with
          | succ _ => cases hlkC
          | zero =>
            simp only [lkNatTypeW, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hlkC hvC
            subst hlkC; subst hvC
            refine ⟨rfl, ⟨.forallE (.const vNameNat []) (.const vNameNat []),
                .imax (.succ .zero) (.succ .zero),
                .forallE (.const rfl) (.const rfl),
                .forallEDF (hNatIndC _ _ 0 hIndN) (hNatIndC _ _ 0 hIndN)⟩,
              ⟨lkNatSuccValW, by simp [lkEnvK2, LkEnv.find?, hR_S],
                rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                ⟨List.nodup_nil, rfl, .forallE (.const rfl) (.const rfl),
                  ⟨.imax (.succ .zero) (.succ .zero),
                    .forallEDF (hNatIndC _ _ 0 (hNatLk.1 0 (by decide)))
                      (hNatIndC _ _ 0 (hNatLk.1 0 (by decide)))⟩⟩⟩⟩
      · have hRecNm : vNameToLkName vNameNat.mkRec = lkStrName2 "Nat" "rec" := rfl
        have hLuU : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) =
            some (.param 0) := by
          simp [lkLevelToVLevel, lkLookupParamIdx]
        refine ⟨lkNatRecValW, by rw [hRecNm]; simp [lkEnvK2, LkEnv.find?],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro ci lkRule lkC vC hR hC hvC
          cases ci with
          | zero =>
            dsimp only [lkNatRecValW] at hR
            simp only [lkNatTypeW, List.getElem?_cons_zero,
              Option.some.injEq] at hR hC hvC
            subst hR; subst hC; subst hvC
            have hEqR0 : (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 0)
                ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs =
                .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
                  (.lam (.app (.bvar 0) (.const vNameNatZero []))
                    (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
                      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))) (.bvar 1))) := by
              simp [vNatDecl, VInductDecl.mkRecRule, VInductDecl.minorIdxOf, VInductDecl.recUvars,
                VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
                VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
                VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
                VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
                VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
                VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
                VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
                VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
                VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
                VExpr.liftN, VExpr.instL, VLevel.params]
            have hTyR0 : ∃ t, envKissat2.HasType 1 []
                (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 0)
                  ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs t := by
              rw [hEqR0]; exact ⟨_, .lamDF hDmT.to_13 h0Rt.to_13⟩
            obtain ⟨tR, htR⟩ := hTyR0
            refine ⟨rfl, rfl, _, tR, ?_, htR⟩
            rw [hEqR0]
            exact .lam (.forallE (.const rfl) (.sort hLuU))
              (.lam (.app (.bvar rfl) (.const rfl))
                (.lam (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
                  (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl))))) (.bvar rfl)))
          | succ ci' =>
            cases ci' with
            | succ _ => cases hR
            | zero =>
              dsimp only [lkNatRecValW] at hR
              simp only [lkNatTypeW, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.some.injEq] at hR hC hvC
              subst hR; subst hC; subst hvC
              have hEqR1 : (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 1)
                  ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs =
                  .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
                    (.lam (.app (.bvar 0) (.const vNameNatZero []))
                      (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
                        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
                        (.lam (.const vNameNat [])
                          (.app (.app (.bvar 1) (.bvar 0))
                            (VExpr.apps (.const vNameNat.mkRec [.param 0])
                              [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))) := by
                simp [vNatDecl, VInductDecl.mkRecRule, VInductDecl.minorIdxOf, VInductDecl.recUvars,
                  VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
                  VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
                  VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
                  VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
                  VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
                  VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
                  VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
                  VInductDecl.numParams, VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn,
                  VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps,
                  VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]
              have hTyR1 : ∃ t, envKissat2.HasType 1 []
                  (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 1)
                    ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs t := by
                rw [hEqR1]; exact ⟨_, .lamDF hDmT.to_13 h1Rt.to_13⟩
              obtain ⟨tR, htR⟩ := hTyR1
              refine ⟨rfl, rfl, _, tR, ?_, htR⟩
              rw [hEqR1]
              exact .lam (.forallE (.const rfl) (.sort hLuU))
                (.lam (.app (.bvar rfl) (.const rfl))
                  (.lam (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
                    (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
                    (.lam (.const rfl) (.app (.app (.bvar rfl) (.bvar rfl))
                      (.app (.app (.app (.app (.const (by simp [lkNatRecValW,
                          lkLevelsToVLevels, hLuU]))
                        (.bvar rfl)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))))
        · have hRecEqN : vNatDecl.recTypeExpr 0
              { name := vNameNat, indices := []
              , ctors :=
                  [ { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
                  , { name := vNameNatSucc, fields := [.const vNameNat []]
                    , fieldSorts := [.succ .zero], indices := [] } ] } =
              .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
                (.forallE (.app (.bvar 0) (.const vNameNatZero []))
                  (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
                    (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
                    (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
            change vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) = _
            simpa [VExpr.instL, VLevel.inst] using vEq_nat_recTypes_wt.2.1
          refine ⟨by simp [lkNatRecValW, List.Nodup], rfl, ?_, ⟨_, hRecTy⟩⟩
          change TrExprS _ _ _ _ _ (vNatDecl.recTypeExpr 0 _)
          rw [hRecEqN]
          exact .forallE (.forallE (.const rfl) (.sort hLuU))
            (.forallE (.app (.bvar rfl) (.const rfl))
              (.forallE (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
                (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
                (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))))
  refine ⟨hFacts, by decide, hNoSh, fun vdC hmem heq => by
      exfalso; have hrt : vNameRoot vNameNat = some "Nat".toUTF8.toList := rfl
      have hIn : vNameNat ∈ vdC.allDeclaredNames := by
        rw [heq]; simp [VInductDecl.allDeclaredNames, vNatDecl]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
      · simp only [VInductDecl.allDeclaredNames, canonEqDecl, canonIffDecl, canonNonemptyDecl,
          canonFalseDecl, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hIn
        rcases hIn with h | h | h <;>
          first
          | exact vName_ne_of_root_w (ra := "Nat") (rb := "Eq") hrt rfl (by decide) h
          | exact vName_ne_of_root_w (ra := "Nat") (rb := "Iff") hrt rfl (by decide) h
          | exact vName_ne_of_root_w (ra := "Nat") (rb := "Nonempty") hrt rfl (by decide) h
          | exact vName_ne_of_root_w (ra := "Nat") (rb := "False") hrt rfl (by decide) h⟩

private theorem step3_string_facts :
    LkIndPhase1RunFacts InBound7 budKissat2 lkEnvK2 lkEnvK3 envKissat2
      [] 0 [lkStringTypeW] vStringDeclKw (fun _ => True) ∧
    lkInductPhase1NonNested [lkStringTypeW] = true ∧
    LkInductNoHookShadow [lkStringTypeW] ∧
    (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
      vdC.allDeclaredNames = vStringDeclKw.allDeclaredNames → vStringDeclKw = vdC) := by
  have hNatWf := vNatDecl_wf_k1
  have hNatIn2 : envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    (addInduct_const_lookup hNatWf).1 0 (by decide)
  have hOkNat2 : budKissat2.okConst vNameNat [] := by
    dsimp only [budKissat2, addInductBudget]; simp [VInductDecl.indNames, vNatDecl]
  have hNS : vNameNat ≠ vNameString :=
    vName_ne_of_root_w (ra := "Nat") (rb := "String") rfl rfl (by decide)
  have hSynth : vStringDeclKw.SynthClosed := by
    apply VInductDecl.synthClosed_of_bool
    simp [VInductDecl.synthClosedBool, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
      VInductDecl.recTypeExpr, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.isRec,
      VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, VInductDecl.kDefEq?,
      VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
      mkStructProjs, mkStructProj, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
      VExpr.hasConst, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool, VLevel.wfBool,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VExpr.instList,
      VLevel.params, VLevel.inst, vStringDeclKw, hNS]
  have hStrWf : vStringDeclKw.WF envKissat2 :=
    { nonempty := by simp [vStringDeclKw]
    , level_wf := trivial
    , names_nodup := by
        simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨VName.mkStr1_ne_mkStr2 "String" "String" "mk",
            VName.mkStr1_ne_mkStr2 "String" "String" "rec"⟩,
          VName.mkStr2_ne_of_snd_ne (by decide)⟩
    , names_fresh := fun nm hnm => by
        have hrt : vNameRoot nm = some "String".toUTF8.toList := by
          simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl | rfl <;> rfl
        rw [envKissat2, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;>
            exact vName_ne_of_root_w (ra := "String") (rb := "Nat") hrt rfl (by decide) rfl)]
        rw [envKissat1, addInduct_lookup_old (by
          intro hm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
            exact vName_ne_of_root_w (ra := "String") (rb := "False") hrt rfl (by decide) rfl)]; rfl
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vStringDeclKw] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => by
        simp only [vStringDeclKw, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        have hNIn : (vStringDeclKw.addIndTypes envKissat2).constants vNameNat =
            some ⟨0, .sort (.succ .zero)⟩ := by
          simp only [VInductDecl.addIndTypes, vStringDeclKw, List.foldl_cons, List.foldl_nil,
            Spec.VEnv.addConstRaw, hNS, ↓reduceIte]; exact hNatIn2
        refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _)
          (.constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
          (Or.inl (by simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
            vStringDeclKw, hNS])) .nil,
          fun _ h => False.elim (List.not_mem_nil h), .nil⟩
    , largeElim_iff := ⟨fun _ => Or.inl (fun _ => Nat.zero_lt_succ 0), fun _ => rfl⟩
    , isK_iff := ⟨fun h => (by cases h),
        fun ⟨hz, _⟩ => by
          have h0 := hz (fun _ => 0); dsimp only [vStringDeclKw, VLevel.eval] at h0
          exact absurd h0 (by decide)⟩
    , synth_closed := hSynth }
  have hWfb7 : InductWFB InBound7 budKissat2 envKissat2 vStringDeclKw (fun _ => True) := by
    refine ⟨hStrWf, fun us hlen _ => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    refine ⟨by simp [vStringDeclKw, VLevel.eval, InBound7], .nil, fun it hit => by
      simp [vStringDeclKw] at hit; subst hit; exact .nil, fun it hit c hc => ?_⟩
    simp only [vStringDeclKw, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hNIn : (vStringDeclKw.addIndTypes envKissat2).constants vNameNat =
        some ⟨0, .sort (.succ .zero)⟩ := by
      simp only [VInductDecl.addIndTypes, vStringDeclKw, List.foldl_cons, List.foldl_nil,
        Spec.VEnv.addConstRaw, hNS, ↓reduceIte]; exact hNatIn2
    have hOkN : (addIndTypesBudget budKissat2 vStringDeclKw (fun _ => True)).okConst
        vNameNat [] := by
      simp [addIndTypesBudget, VInductDecl.indNames, vStringDeclKw, hNS, hOkNat2]
    exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by simp [VLevel.eval, InBound7])
      (.constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN)
      (Or.inl (by simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
        vStringDeclKw, hNS])) .nil, .nil⟩
  have hNms : vStringDeclKw.allDeclaredNames = lkInductDeclaredNames [lkStringTypeW] := by
    simp [VInductDecl.allDeclaredNames, lkInductDeclaredNames, vStringDeclKw, lkStringTypeW,
      vNameString, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2]
  have hNoSh : LkInductNoHookShadow [lkStringTypeW] := by
    intro nm hnm hm; rw [← hNms] at hm
    have hrt : vNameRoot nm = some "String".toUTF8.toList := by
      simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> rfl
    simp only [lkStdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vName_ne_of_root_w (ra := "String") (rb := "Eq") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "String") (rb := "Iff") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "String") (rb := "Nonempty") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "String") (rb := "Quot") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "String") (rb := "Quot") hrt rfl (by decide) rfl
    · exact vName_ne_of_root_w (ra := "String") (rb := "False") hrt rfl (by decide) rfl
  have hNeOld : ∀ nm, lkEnvK2.find? nm ≠ none →
      (lkStrName2 "String" "rec" == nm) = false ∧ (lkStrName2 "String" "mk" == nm) = false ∧
      (lkStrName1 "String" == nm) = false := by
    intro nm hne
    have hRoot : vNameRoot (lkNameToVName nm) = some "Nat".toUTF8.toList ∨
        vNameRoot (lkNameToVName nm) = some "False".toUTF8.toList := by
      unfold lkEnvK2 lkEnvK1 LkEnv.find? at hne
      simp only [List.find?_cons, List.find?_nil] at hne
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr rfl
      exact False.elim (hne rfl)
    have hNR : ∀ k, vNameRoot (lkNameToVName k) = some "String".toUTF8.toList → (k == nm) = false :=
      fun k hk => lkName_eq_false_w fun heq => by
        rw [heq] at hk; rcases hRoot with hr | hr <;> rw [hr] at hk <;> injection hk with hs
        · exact (by decide : "Nat" ≠ "String") (String.toUTF8_toList_inj hs)
        · exact (by decide : "False" ≠ "String") (String.toUTF8_toList_inj hs)
    exact ⟨hNR _ rfl, hNR _ rfl, hNR _ rfl⟩
  have hPres : ∀ nm ci, lkEnvK2.find? nm = some ci → lkEnvK3.find? nm = some ci := by
    intro nm ci hf; obtain ⟨c1, c2, c3⟩ := hNeOld nm (by simp [hf])
    unfold lkEnvK3 LkEnv.find?; simp only [List.find?_cons, c1, c2, c3]; exact hf
  have hDom : AddInductDomainClosed lkEnvK2 lkEnvK3 [lkStringTypeW] := by
    intro nm ci hf; unfold lkEnvK3 LkEnv.find? at hf; simp only [List.find?_cons] at hf
    by_cases c0 : lkStrName2 "String" "rec" = nm
    · subst c0; simp at hf; subst hf
      exact Or.inr ⟨0, lkStringTypeW, rfl, Or.inr (Or.inr ⟨rfl, lkStringRecValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c0] at hf
    by_cases c1 : lkStrName2 "String" "mk" = nm
    · subst c1; simp at hf; subst hf
      exact Or.inr ⟨0, lkStringTypeW, rfl, Or.inr (Or.inl ⟨0, _, rfl, rfl, lkStringMkValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkStrName1 "String" = nm
    · subst c2; simp at hf; subst hf
      exact Or.inr ⟨0, lkStringTypeW, rfl, Or.inl ⟨rfl, lkStringIndValW, rfl⟩⟩
    simp only [beq_eq_false_iff_ne.mpr c2] at hf; exact Or.inl hf
  have hStrLk := addInduct_const_lookup hStrWf
  have hStrC : ∀ (e0 : Spec.VEnv) (Γ : List VExpr) (U : Nat),
      e0.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ →
      e0.HasType U Γ (.const vNameString []) (.sort (.succ .zero)) := fun e0 Γ U hS =>
    .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hNatC : ∀ (e0 : Spec.VEnv) (Γ : List VExpr) (U : Nat),
      e0.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ →
      e0.HasType U Γ (.const vNameNat []) (.sort (.succ .zero)) := fun e0 Γ U hN =>
    .constDF hN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hNatIn3 : envKissat3.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    (VInductDecl.le_addInduct hStrWf).1 vNameNat _ hNatIn2
  have hIndS : (vStringDeclKw.addIndTypes envKissat2).constants vNameString =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simpa [vStringDeclKw, VInductDecl.indTypeExpr, VExpr.foralls] using
      addIndTypes_lookup_getElem (d := 0) hStrWf (by decide)
  have hIndN : (vStringDeclKw.addIndTypes envKissat2).constants vNameNat =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simp only [VInductDecl.addIndTypes, vStringDeclKw, List.foldl_cons, List.foldl_nil,
      Spec.VEnv.addConstRaw, hNS, ↓reduceIte]; exact hNatIn2
  have hR_M : (lkStrName2 "String" "rec" == lkStrName2 "String" "mk") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_S : (lkStrName2 "String" "rec" == lkStrName1 "String") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "String" "rec" "String")
  have hM_S : (lkStrName2 "String" "mk" == lkStrName1 "String") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "String" "mk" "String")
  have hSrec : vStringDeclKw.isRec = false := by
    unfold VInductDecl.isRec; dsimp only [vStringDeclKw]
    simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, hNS]
  have hSrefl : vStringDeclKw.isReflexive = false := by
    unfold VInductDecl.isReflexive; dsimp only [vStringDeclKw]
    simp [VInductDecl.hasIndOcc, VInductDecl.indNames]
  have hRecNil : vStringDeclKw.recFieldsOf
      { name := VName.mkStr2 "String" "mk", fields := [.const vNameNat []]
      , fieldSorts := [.succ .zero], indices := [] } = [] := by
    unfold VInductDecl.recFieldsOf VInductDecl.recFieldsOf.go
    rw [ite_eq_right (by simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
      vStringDeclKw, hNS])]; rfl
  have hFacts : LkIndPhase1RunFacts InBound7 budKissat2 lkEnvK2 lkEnvK3 envKissat2
      [] 0 [lkStringTypeW] vStringDeclKw (fun _ => True) := by
    refine ⟨hStrWf.nonempty, List.nodup_nil, rfl, rfl, rfl, hStrWf.level_wf, hStrWf.names_nodup,
      hStrWf.names_fresh, hNms, hStrWf.params_wf, hStrWf.indices_wf, hStrWf.largeElim_iff,
      hStrWf.isK_iff, hStrWf.ctors_wf, hStrWf.synth_closed, hWfb7.ok_valid, rfl, rfl,
      hPres, hDom, ?_⟩
    intro d lkIt vIt hlk hv
    cases d with
    | succ _ => cases hlk
    | zero =>
      simp only [vStringDeclKw, List.getElem?_cons_zero, Option.some.injEq] at hlk hv
      subst hlk; subst hv
      refine ⟨rfl, rfl,
        ⟨.sort (.succ .zero), .succ (.succ .zero), .sort rfl,
          .sortDF trivial trivial (fun _ => rfl)⟩,
        ⟨lkStringIndValW, by simp [lkEnvK3, LkEnv.find?, lkStringTypeW, hR_S, hM_S],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hSrec]; rfl, rfl, by rw [hSrefl]; rfl,
          ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ (.succ .zero), .sortDF trivial trivial (fun _ => rfl)⟩⟩⟩, ?_, ?_⟩
      · intro ci lkC vC hlkC hvC
        cases ci with
        | succ _ => cases hlkC
        | zero =>
          simp only [lkStringTypeW, List.getElem?_cons_zero, Option.some.injEq] at hlkC hvC
          subst hlkC; subst hvC
          refine ⟨rfl, ⟨.forallE (.const vNameNat []) (.const vNameString []),
              .imax (.succ .zero) (.succ .zero),
              .forallE (.const rfl) (.const rfl),
              .forallEDF (hNatC _ _ 0 hIndN) (hStrC _ _ 0 hIndS)⟩,
            ⟨lkStringMkValW, by simp [lkEnvK3, LkEnv.find?, hR_M],
              rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ⟨List.nodup_nil, rfl, .forallE (.const rfl) (.const rfl),
                ⟨.imax (.succ .zero) (.succ .zero),
                  .forallEDF (hNatC _ _ 0 hNatIn3) (hStrC _ _ 0 (hStrLk.1 0 (by decide)))⟩⟩⟩⟩
      · have hRecNm : vNameToLkName vNameString.mkRec = lkStrName2 "String" "rec" := rfl
        have hLuU : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) =
            some (.param 0) := by
          simp [lkLevelToVLevel, lkLookupParamIdx]
        have hMkT : ∀ Γ, envKissat3.HasType 1 Γ (.const (VName.mkStr2 "String" "mk") [])
            (.forallE (.const vNameNat []) (.const vNameString [])) := fun Γ =>
          .constDF (hStrLk.2.1 0 (by decide) 0 (by decide)) rfl rfl (fun _ h => nomatch h)
            (fun _ h => nomatch h) .nil
        have hMotTy : envKissat3.HasType 1 []
            (.forallE (.const vNameString []) (.sort (.param 0)))
            (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
          .forallEDF (hStrC _ _ 1 (hStrLk.1 0 (by decide)))
            (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        have hMinorTy : envKissat3.HasType 1
            [.forallE (.const vNameString []) (.sort (.param 0))]
            (.forallE (.const vNameNat [])
              (.app (.bvar 1) (.app (.const (VName.mkStr2 "String" "mk") []) (.bvar 0))))
            (.sort (.imax (.succ .zero) (.param 0))) :=
          .forallEDF (hNatC _ _ 1 hNatIn3)
            (.appDF (A := .const vNameString []) (B := .sort (.param 0))
              (.bvar (.succ .zero)) (.appDF (hMkT _) (.bvar .zero)))
        have hRuleEq : (vStringDeclKw.mkRecRule 0
            { name := VName.mkStr2 "String" "mk", fields := [.const vNameNat []]
            , fieldSorts := [.succ .zero], indices := [] }).rhs =
            .lam (.forallE (.const vNameString []) (.sort (.param 0)))
              (.lam (.forallE (.const vNameNat [])
                (.app (.bvar 1) (.app (.const (VName.mkStr2 "String" "mk") []) (.bvar 0))))
                (.lam (.const vNameNat []) (.app (.bvar 1) (.bvar 0)))) := by
          simp [VInductDecl.mkRecRule, VInductDecl.motiveTele, VInductDecl.motiveBase,
            VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
            VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
            VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, VInductDecl.shiftRec,
            VInductDecl.indLvlsInRec, VInductDecl.numParams,
            VInductDecl.elimLevel, VLevel.params, VExpr.foralls, VExpr.lams,
            VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, vStringDeclKw, hNS]
        have hRecTyEq : vStringDeclKw.recTypeExpr 0
            { name := vNameString, indices := []
            , ctors := [{ name := VName.mkStr2 "String" "mk", fields := [.const vNameNat []]
                        , fieldSorts := [.succ .zero], indices := [] }] } =
            .forallE (.forallE (.const vNameString []) (.sort (.param 0)))
              (.forallE (.forallE (.const vNameNat [])
                (.app (.bvar 1) (.app (.const (VName.mkStr2 "String" "mk") []) (.bvar 0))))
                (.forallE (.const vNameString []) (.app (.bvar 2) (.bvar 0)))) := by
          simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
            VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
            VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
            VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, VInductDecl.shiftRec,
            VInductDecl.indLvlsInRec, VInductDecl.numParams,
            VInductDecl.elimLevel, VLevel.params, VExpr.foralls,
            VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, vStringDeclKw, hNS]
        refine ⟨lkStringRecValW, by rw [hRecNm]; simp [lkEnvK3, LkEnv.find?],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro ci lkRule lkC vC hR hC hvC
          cases ci with
          | succ _ => cases hR
          | zero =>
            simp only [lkStringRecValW, lkStringTypeW, List.getElem?_cons_zero,
              Option.some.injEq] at hR hC hvC
            subst hR; subst hC; subst hvC
            have hRuleTy : ∃ t, envKissat3.HasType 1 []
                (vStringDeclKw.mkRecRule 0
                  { name := VName.mkStr2 "String" "mk", fields := [.const vNameNat []]
                  , fieldSorts := [.succ .zero], indices := [] }).rhs t := by
              rw [hRuleEq]
              exact ⟨_, .lamDF hMotTy (.lamDF hMinorTy
                (.lamDF (hNatC _ _ 1 hNatIn3) (.appDF (.bvar (.succ .zero)) (.bvar .zero))))⟩
            obtain ⟨tR, htR⟩ := hRuleTy
            refine ⟨rfl, rfl, _, tR, ?_, htR⟩
            rw [hRuleEq]
            exact .lam (.forallE (.const rfl) (.sort hLuU))
              (.lam (.forallE (.const rfl) (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl))))
                (.lam (.const rfl) (.app (.bvar rfl) (.bvar rfl))))
        · refine ⟨by simp [lkStringRecValW, List.Nodup], rfl, ?_, ?_⟩
          · rw [hRecTyEq]
            exact .forallE (.forallE (.const rfl) (.sort hLuU))
              (.forallE (.forallE (.const rfl) (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl))))
                (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl))))
          · rw [hRecTyEq]
            exact ⟨_, .forallEDF hMotTy (.forallEDF hMinorTy
              (.forallEDF (hStrC _ _ 1 (hStrLk.1 0 (by decide)))
                (.appDF (A := .const vNameString []) (B := .sort (.param 0))
                  (.bvar (.succ (.succ .zero))) (.bvar .zero))))⟩
  refine ⟨hFacts, by decide, hNoSh, fun vdC hmem heq => by
      exfalso; have hrt : vNameRoot vNameString = some "String".toUTF8.toList := rfl
      have hIn : vNameString ∈ vdC.allDeclaredNames := by
        rw [heq]; simp [VInductDecl.allDeclaredNames, vStringDeclKw]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
      · simp only [VInductDecl.allDeclaredNames, canonEqDecl, canonIffDecl, canonNonemptyDecl,
          canonFalseDecl, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hIn
        rcases hIn with h | h | h <;>
          first
          | exact vName_ne_of_root_w (ra := "String") (rb := "Eq") hrt rfl (by decide) h
          | exact vName_ne_of_root_w (ra := "String") (rb := "Iff") hrt rfl (by decide) h
          | exact vName_ne_of_root_w (ra := "String") (rb := "Nonempty") hrt rfl (by decide) h
          | exact vName_ne_of_root_w (ra := "String") (rb := "False") hrt rfl (by decide) h⟩

/-! ## 3. Private Sub-Witness Helpers (Chain, Stage 1, Stage 5 `Nat`/`String`) -/

private theorem nv_chain3_proof :
    lkInductPhase1NonNested [lkFalseTypeK1] = true ∧
    lkInductPhase1NonNested [lkNatTypeW] = true ∧
    lkInductPhase1NonNested [lkStringTypeW] = true ∧
    AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeK1] false lkEnvK1 envKissat1 ∧
    AddInduct lkEnvK1 envKissat1 [] 0 [lkNatTypeW] false lkEnvK2 envKissat2 ∧
    AddInduct lkEnvK2 envKissat2 [] 0 [lkStringTypeW] false lkEnvK3 envKissat3 ∧
    WFStd3CastB7 budKissat3 budKissat3 envKissat3 ocK3 ∧
    ocK3 vNameString 0 0 1 0 0 ∧
    TrEnvCastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8)
          (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
          vNatDecl (fun _ => True))
        vStringDeclKw (fun _ => True))
      (addInductBudget (InBound := fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8)
          (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
          vNatDecl (fun _ => True))
        vStringDeclKw (fun _ => True))
      envKissat3 ocK3 lkEnvK3 ∧
    EnvFreshAligned lkEnvK3 envKissat3 ∧
    (∀ t, ¬ HasTypeCastB InBound8 budKissat3 envKissat3 ocK3 0 (fun _ => 0) [] t
      (.const stdFalseName [])) := by
  obtain ⟨hF1, hNN1, hHk1, hCan1⟩ := step1_false_facts
  obtain ⟨hF2, hNN2, hNS2, _⟩ := step2_nat_facts
  obtain ⟨hF3, hNN3, hNS3, _⟩ := step3_string_facts
  obtain ⟨hAdd1, hDom1⟩ := lkIndPhase1RunFacts_to_addInduct hF1
  obtain ⟨hAdd2, hDom2⟩ := lkIndPhase1RunFacts_to_addInduct hF2
  obtain ⟨hAdd3, hDom3⟩ := lkIndPhase1RunFacts_to_addInduct hF3
  have hWfb1 := lkIndPhase1RunFacts_to_inductWFB hF1
  have hWfb2 := lkIndPhase1RunFacts_to_inductWFB hF2
  have hWfb3 := lkIndPhase1RunFacts_to_inductWFB hF3
  have hSh1 := lkInductHookSafe_to_respectsStdHooks hHk1 hF1.names_match hCan1
  have hSh2 := respectsStdHooks_of_noHookShadow hNS2 hF2.names_match
  have hSh3 := respectsStdHooks_of_noHookShadow hNS3 hF3.names_match
  have hWF0 : WFStd3CastB7 VBudget.empty VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) :=
    .empty rfl (fun _ _ h => h)
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} :=
    trEnvCastB_empty (InBound := fun k => k ≤ 8) rfl (fun _ _ h => h)
  obtain ⟨_, hWF1raw, hOut1⟩ :=
    lkIndPhase1_to_wfStd3CastB7 (isU := false) hWF0 hTr0 envFreshAligned_empty
      hAdd1 hDom1 hWfb1 hSh1
  have hOc1 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vFalseDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
      simp [vFalseDecl] at hts; subst hts; simp at hcs), Or.inl⟩
  have hWF1 : WFStd3CastB7 budKissat1 budKissat1 envKissat1 (fun _ _ _ _ _ _ => False) := by
    dsimp only [budKissat1, envKissat1]; simpa only [hOc1] using hWF1raw
  have hTr1 : TrEnvCastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
      (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
      envKissat1 (fun _ _ _ _ _ _ => False) lkEnvK1 := by
    dsimp only [envKissat1]; simpa only [hOc1] using hOut1.2.1
  have hAl1 : EnvFreshAligned lkEnvK1 envKissat1 := hOut1.2.2.1
  have hStep2_7 : AddDeclCastB7 budKissat1 budKissat1 envKissat1 (fun _ _ _ _ _ _ => False)
      (.induct vNatDecl) budKissat2 budKissat2 envKissat2 := .induct hWfb2 hSh2
  have hOc2 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _⟩ => by
      simp [vNatDecl] at hts; subst hts; simp at hcs), Or.inl⟩
  have hWF2 : WFStd3CastB7 budKissat2 budKissat2 envKissat2 (fun _ _ _ _ _ _ => False) := by
    have h0 := WFStd3CastB7.decl hWF1 hStep2_7; simpa only [hOc2] using h0
  have hWfb2_8 : InductWFB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
      envKissat1 vNatDecl (fun _ => True) :=
    vNatDecl_inductWFB_gen_w inBoundWf_le8 vNatDecl_wf_k1
  have hOut2 := lkIndPhase1_to_declAddOutcomeCastB (isU := false) hTr1 hAl1 hAdd2 hDom2 hWfb2_8 hSh2
  have hTr2 : TrEnvCastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
        vNatDecl (fun _ => True))
      (addInductBudget (InBound := fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
        vNatDecl (fun _ => True))
      envKissat2 (fun _ _ _ _ _ _ => False) lkEnvK2 := by
    dsimp only [envKissat2]; simpa only [hOc2] using hOut2.2.1
  have hAl2 : EnvFreshAligned lkEnvK2 envKissat2 := hOut2.2.2.1
  have hOc3 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) = ocK3 := by
    funext I np ni nf nrecs curIdx; exact propext ⟨fun h => h.elim False.elim id, Or.inr⟩
  have hWF3 : WFStd3CastB7 budKissat3 budKissat3 envKissat3 ocK3 := by
    dsimp only [budKissat3, envKissat3]
    have h0 := WFStd3CastB7.decl hWF2 (.induct hWfb3 hSh3); simpa only [hOc3] using h0
  have hWfb3_8 : InductWFB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
        vNatDecl (fun _ => True))
      envKissat2 vStringDeclKw (fun _ => True) := by
    have h8 := inductWFB_inBound7_to_inBound8 hWfb3
    refine ⟨h8.wf, fun us hlen hok => ?_⟩
    have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    obtain ⟨hL, _, _, _⟩ := h8.ok_valid [] rfl hok
    refine ⟨hL, .nil, fun it hit => by
      simp [vStringDeclKw] at hit; subst hit; exact .nil, fun it hit c hc => ?_⟩
    simp only [vStringDeclKw, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hNS : vNameNat ≠ vNameString :=
      vName_ne_of_root_w (ra := "Nat") (rb := "String") rfl rfl (by decide)
    have hNIn : (vStringDeclKw.addIndTypes envKissat2).constants vNameNat =
        some ⟨0, .sort (.succ .zero)⟩ := by
      simp only [VInductDecl.addIndTypes, vStringDeclKw, List.foldl_cons, List.foldl_nil,
        Spec.VEnv.addConstRaw, hNS, ↓reduceIte]
      exact (addInduct_const_lookup vNatDecl_wf_k1).1 0 (by decide)
    have hOkN8 : (addIndTypesBudget
        (addInductBudget (InBound := fun k => k ≤ 8)
          (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
          vNatDecl (fun _ => True))
        vStringDeclKw (fun _ => True)).okConst vNameNat [] := by
      simp [addIndTypesBudget, addInductBudget, VInductDecl.indNames, vStringDeclKw, vNatDecl, hNS]
    exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by simp [VLevel.eval])
      (.constDF hNIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN8)
      (Or.inl (by simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
        vStringDeclKw, hNS])) .nil, .nil⟩
  have hOut3 := lkIndPhase1_to_declAddOutcomeCastB (isU := false) hTr2 hAl2 hAdd3 hDom3 hWfb3_8 hSh3
  have hTr3 : TrEnvCastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8)
          (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
          vNatDecl (fun _ => True))
        vStringDeclKw (fun _ => True))
      (addInductBudget (InBound := fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8)
          (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
          vNatDecl (fun _ => True))
        vStringDeclKw (fun _ => True))
      envKissat3 ocK3 lkEnvK3 := by
    dsimp only [envKissat3]; simpa only [hOc3] using hOut3.2.1
  have hFalseIn3 : envKissat3.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have hF1c : envKissat1.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
      simpa [envKissat1, vFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, vNameFalse,
        stdFalseName] using (addInduct_const_lookup vFalseDecl_wf_empty).1 0 (by decide)
    have hF2c : envKissat2.constants stdFalseName = some ⟨0, .sort .zero⟩ :=
      (VInductDecl.le_addInduct vNatDecl_wf_k1).1 _ _ hF1c
    exact (VInductDecl.le_addInduct hWfb3.wf).1 _ _ hF2c
  exact ⟨hNN1, hNN2, hNN3, hAdd1, hAdd2, hAdd3, hWF3,
    obstruct_bs_kissat_string_structEta.2.2.2.1, hTr3, hOut3.2.2.1,
    fun t ht => wfStd3CastB7_consistent hWF3 hFalseIn3 ⟨t, ht⟩⟩

private theorem nv_stage1_proof :
    Env.InductiveWp6.cCall (lkIndPreK 40 nvBotEnv nvBotPsi nvCoreRoState)
      "lk_ind_check_dup_lparams" [i64, i64] [i32] (0#64, 1#64, ())
      (fun (rc, ()) m' => (rc = 0#32 ∧ m' = ∅) ∧
        (rc = 0#32 → m' = ∅ ∧
          ∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
            LkNatPairCompat NatAt ∅ ∧ LkNameMemDet NatAt ∅ ∧
            lkNameListMemAt NatAt ∅ nms 1#64 ∧ nms.Nodup)) ∅ := by
  have hStage1Call : Env.InductiveWp6.cCall (lkIndPreK 40 nvBotEnv nvBotPsi nvCoreRoState)
      "lk_ind_check_dup_lparams" [i64, i64] [i32] (0#64, 1#64, ())
      (fun (rc, ()) m' => rc = 0#32 ∧ m' = ∅) ∅ := by
    refine ⟨_, ?_, fun _ _ hx => hx⟩
    have hEmptyNoHdr : ∀ {q : BitVec 64} {hdr : LeanObjHdr} {R : Mem 64 → Prop},
        (LeanObjHdr.bytesRep.atPtr q hdr ⋆ R) ∅ → False := fun {q} {hdr} {_} h => by
      obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp h
      have hlen : (LeanObjHdr.toBytes hdr).length = 8 := LeanObjHdr.toBytes_length hdr
      have hmem : q ∈ m1 := by
        change ((LeanObjHdr.toBytes hdr).At q) = m1 at hm1
        rw [← hm1, mem_At_iff]; exact ⟨0, by omega, by simp⟩
      have h0 : q ∈ (∅ : Mem 64) := by
        rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hmem
      exact Std.ExtHashMap.not_mem_empty h0
    have hDetEmpty : LkNameMemDet (fun _ _ => False) ∅ := by
      intro n1 n2 p h1 h2
      cases n1 with
      | anonymous =>
        cases n2 with
        | anonymous => rfl
        | str _ _ =>
          obtain ⟨_, _, _, _, _, _, h3, _⟩ := h2
          exact False.elim (hEmptyNoHdr (by fperm h3))
        | num _ _ =>
          obtain ⟨_, _, _, _, _, _, h3, _⟩ := h2
          exact False.elim (hEmptyNoHdr (by fperm h3))
      | str _ _ =>
        obtain ⟨_, _, _, _, _, _, h3, _⟩ := h1
        exact False.elim (hEmptyNoHdr (by fperm h3))
      | num _ _ =>
        obtain ⟨_, _, _, _, _, _, h3, _⟩ := h1
        exact False.elim (hEmptyNoHdr (by fperm h3))
    have hSpec : lkIndCheckDupLParamsSpec (0#64, 1#64, ()) ∅
        (fun (rc, ()) m' => rc = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) :=
      ⟨fun _ _ => False, [],
        ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩,
        hDetEmpty, (by decide : isTaggedScalar 1#64 = true), ⟨rfl, rfl⟩⟩
    have hni40 : "lk_ind_check_dup_lparams" ∉
        ((lkIndSteps (nvBotPsi nvCoreRoState)).take 40).map (·.fn.name) := by
      have hEq : ((lkIndSteps (nvBotPsi nvCoreRoState)).take 40).map (·.fn.name) =
          ((lkIndDecl6_fns ++ lkIndRem37_fns).take 40).map Fn.name := by
        change ((lkIndSteps _).take 40).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map, List.map_take]; rfl
      rw [hEq]; decide
    dsimp only [lkIndPreK]
    rw [Env.InductiveWp5.envFold_notin _ _ "lk_ind_check_dup_lparams" [i64, i64] [i32] hni40]
    dsimp only [lkIndBaseEnv]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨_, fun _ _ _ _ => False, ?_, fun _ _ hx => hx, fun _ _ _ _ hf => False.elim hf⟩
    have hAppL : ∀ {t1 t2 : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
        {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
        Env.ofTable t1 f as bs xs m0 Q0 X0 → Env.ofTable (t1 ++ t2) f as bs xs m0 Q0 X0 := by
      intro t1; induction t1 with
      | nil => intro _ _ _ _ _ _ _ _ h; exact False.elim h
      | cons _ _ ih =>
        intro _ _ _ _ _ _ _ _ h
        rcases h with h1 | ⟨hne, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hne, ih h2⟩
    have hAppR : ∀ {t1 t2 : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
        {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
        f ∉ t1.map (·.name) →
        Env.ofTable t2 f as bs xs m0 Q0 X0 → Env.ofTable (t1 ++ t2) f as bs xs m0 Q0 X0 := by
      intro t1; induction t1 with
      | nil => intro _ _ _ _ _ _ _ _ _ h; exact h
      | cons _ _ ih =>
        intro _ _ _ _ _ _ _ _ hni h
        exact Or.inr ⟨fun heq => hni (by simp [heq.1]),
          ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h⟩
    dsimp only [lkIndWp4CertEnv, lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
    refine hAppL (hAppL (hAppL (hAppR (by decide) ?_)))
    have hsp : lkIndCoreOwnSpecs = lkIndCoreOwnSpecs.take 4 ++
        [⟨"lk_ind_check_dup_lparams", [i64, i64], [i32], lkIndCheckDupLParamsSpec, false⟩] := rfl
    rw [hsp]
    exact hAppR (by decide) (Or.inl ⟨⟨rfl, rfl, rfl⟩, hSpec⟩)
  exact sfInd_stage1_dupLParams_walk hStage1Call

private theorem nv_largeElim_nat_string_proof :
    let st : BitVec 64 := 0x5000#64
    let mSt : Mem 64 :=
      (Int.toBytes 4 (1#32 : BitVec 32).toInt ++ List.replicate 52 0 ++
       Int.toBytes 8 (1#64 : BitVec 64).toInt ++ List.replicate 80 0 ++
       Int.toBytes 4 (0#32 : BitVec 32).toInt ++
       Int.toBytes 4 (1#32 : BitVec 32).toInt).At (st + 120#64)
    lkIndCheckLargeElimSpec (st, ()) mSt
      (fun (rc, ()) m' => (rc = 0#32 ∧ m' = mSt) ∧ (rc = 0#32 → vNatDecl.CanLargeElim))
      (fun _ _ _ _ => False) ∧
    lkIndCheckLargeElimSpec (st, ()) mSt
      (fun (rc, ()) m' => (rc = 0#32 ∧ m' = mSt) ∧ (rc = 0#32 → vStringDeclKw.CanLargeElim))
      (fun _ _ _ _ => False) := by
  let st : BitVec 64 := 0x5000#64
  let b0 := Int.toBytes 4 (1#32 : BitVec 32).toInt
  let p1 := List.replicate 52 (0 : UInt8)
  let b1 := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let p2 := List.replicate 80 (0 : UInt8)
  let b2 := Int.toBytes 4 (0#32 : BitVec 32).toInt
  let b3 := Int.toBytes 4 (1#32 : BitVec 32).toInt
  let mSt : Mem 64 := (b0 ++ p1 ++ b1 ++ p2 ++ b2 ++ b3).At (st + 120#64)
  have hmSt : (cell (t := i32) (st + 268#64) 1#32 ⋆ cell (t := i32) (st + 264#64) 0#32 ⋆
      cell (t := i32) (st + 120#64) 1#32 ⋆ cell64 (st + 176#64) 1#64 ⋆
      (Eq (p1.At (st + 124#64)) ⋆ Eq (p2.At (st + 184#64)))) mSt := by
    have l0 : b0.length = 4 := Int.toBytes_length 4 _
    have lp1 : p1.length = 52 := List.length_replicate
    have l1 : b1.length = 8 := Int.toBytes_length 8 _
    have lp2 : p2.length = 80 := List.length_replicate
    have l2 : b2.length = 4 := Int.toBytes_length 4 _
    have l3 : b3.length = 4 := Int.toBytes_length 4 _
    have h0 : Eq ((b0 ++ (p1 ++ (b1 ++ (p2 ++ (b2 ++ b3))))).At (st + 120#64)) mSt := by
      simp [mSt, List.append_assoc]
    rw [eq_append_At (st + 120#64) b0 _ (by simp [l0, lp1, l1, lp2, l2, l3]), l0,
      show st + 120#64 + BitVec.ofNat 64 4 = st + 124#64 from rfl] at h0
    rw [eq_append_At (st + 124#64) p1 _ (by simp [lp1, l1, lp2, l2, l3]), lp1,
      show st + 124#64 + BitVec.ofNat 64 52 = st + 176#64 from rfl] at h0
    rw [eq_append_At (st + 176#64) b1 _ (by simp [l1, lp2, l2, l3]), l1,
      show st + 176#64 + BitVec.ofNat 64 8 = st + 184#64 from rfl] at h0
    rw [eq_append_At (st + 184#64) p2 _ (by simp [lp2, l2, l3]), lp2,
      show st + 184#64 + BitVec.ofNat 64 80 = st + 264#64 from rfl] at h0
    rw [eq_append_At (st + 264#64) b2 _ (by simp [l2, l3]), l2,
      show st + 264#64 + BitVec.ofNat 64 4 = st + 268#64 from rfl] at h0
    have hc0 : cell (t := i32) (st + 120#64) 1#32 = Eq (b0.At (st + 120#64)) := rfl
    have hc1 : cell64 (st + 176#64) 1#64 = Eq (b1.At (st + 176#64)) := rfl
    have hc2 : cell (t := i32) (st + 264#64) 0#32 = Eq (b2.At (st + 264#64)) := rfl
    have hc3 : cell (t := i32) (st + 268#64) 1#32 = Eq (b3.At (st + 268#64)) := rfl
    rw [← hc0, ← hc1, ← hc2, ← hc3] at h0; fperm h0
  have hBodyOk :
      (if (1#32 : BitVec 32) = 0#32 then (0#32 : BitVec 32) = 0#32 ∧ mSt = mSt
       else if (0#32 : BitVec 32) ≠ 0#32 then (18#32 : BitVec 32) = 0#32 ∧ mSt = mSt
       else if (1#32 : BitVec 32) ≠ 0#32 then (0#32 : BitVec 32) = 0#32 ∧ mSt = mSt
       else False) := by
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    exact ⟨rfl, rfl⟩
  have hDropHasLE : ∀ {vd : VInductDecl},
      lkIndCheckLargeElimSpec (st, ()) mSt
        (fun (rc, ()) m' =>
          (rc = 0#32 ∧ m' = mSt) ∧ (rc = 0#32 → (1#32 : BitVec 32) ≠ 0#32 → vd.CanLargeElim))
        (fun _ _ _ _ => False) →
      lkIndCheckLargeElimSpec (st, ()) mSt
        (fun (rc, ()) m' => (rc = 0#32 ∧ m' = mSt) ∧ (rc = 0#32 → vd.CanLargeElim))
        (fun _ _ _ _ => False) := by
    intro vd ⟨a, b, c, d, R, hm, hb⟩
    refine ⟨a, b, c, d, R, hm, ?_⟩
    by_cases h1 : a = 0#32
    · rw [ite_eq_left h1] at hb ⊢; exact ⟨hb.1, fun h0 => hb.2 h0 (by decide)⟩
    rw [ite_eq_right h1] at hb ⊢
    by_cases h2 : b ≠ 0#32
    · rw [ite_eq_left h2] at hb ⊢; exact ⟨hb.1, fun h0 => hb.2 h0 (by decide)⟩
    rw [ite_eq_right h2] at hb ⊢
    by_cases h3 : c ≠ 0#32
    · rw [ite_eq_left h3] at hb ⊢; exact ⟨hb.1, fun h0 => hb.2 h0 (by decide)⟩
    rw [ite_eq_right h3] at hb ⊢
    by_cases h4 : (1#64 : BitVec 64).ult d = true
    · rw [ite_eq_left h4] at hb ⊢; exact ⟨hb.1, fun h0 => hb.2 h0 (by decide)⟩
    rw [ite_eq_right h4] at hb ⊢
    rcases hb with ⟨id0, it0, R1, hm1, hc⟩
    refine ⟨id0, it0, R1, hm1,
      Env.QuotProofs.lkCps_mono (Env.QuotProofs.lkFieldGetSpec_mono 2) hc fun _ _ h1 =>
        Env.QuotProofs.lkCps_mono Env.InductiveWp.lkListLenSpec_mono h1 fun ⟨nCt, ⟨⟩⟩ _ h2 => ?_⟩
    dsimp only at h2 ⊢
    by_cases h5 : nCt = 0#64
    · rw [ite_eq_left h5] at h2 ⊢; exact ⟨h2.1, fun h0 => h2.2 h0 (by decide)⟩
    rw [ite_eq_right h5] at h2 ⊢
    by_cases h6 : nCt = 1#64
    · rw [ite_eq_left h6] at h2 ⊢
      rcases h2 with ⟨ep, e0, kt, R2, hm2, hq⟩
      exact ⟨ep, e0, kt, R2, hm2, ⟨hq.1, fun h0 => hq.2 h0 (by decide)⟩⟩
    rw [ite_eq_right h6] at h2 ⊢; exact ⟨h2.1, fun h0 => h2.2 h0 (by decide)⟩
  refine ⟨hDropHasLE (sfInd_largeElimSpec_sound (vd := vNatDecl)
      (Q := fun r m' => r.1 = 0#32 ∧ m' = mSt) hmSt
      (fun _ _ => Nat.zero_lt_succ 0) rfl (by simp [vNatDecl]) hBodyOk),
    hDropHasLE (sfInd_largeElimSpec_sound (vd := vStringDeclKw)
      (Q := fun r m' => r.1 = 0#32 ∧ m' = mSt) hmSt
      (fun _ _ => Nat.zero_lt_succ 0) rfl (by simp [vStringDeclKw]) hBodyOk)⟩

/-! ## 4. Master `0`-Hypothesis (`isForall = false`) Wave-E6 Certification Witness -/

public section

/-- **MASTER `0`-HYPOTHESIS (`isForall = false`!) WAVE-E6 WITNESS
(`nv_addIndCore_phase1_sound_zero_hyp`)**:
certifies with ZERO hypotheses, ZERO mocks, ZERO `Env.override` shadowing, and ZERO `→ False`
smuggling (every conjunct matched word-for-word):
1. **Concrete 3-Step Phase-1 Inductive Chain (`empty → False : Prop → Nat : Type 0 → 1-field
   struct String : Type 0`)** discharging `lkIndPhase1_to_wfStd3CastB7` and
   `lkIndPhase1_to_declAddOutcomeCastB` across all 3 inductives (including `ocK3 ≠ False` on
   `String`) and unconditional `Sort 0..8` consistency `wfStd3CastB7_consistent`,
2. **Real Compiled `lk_ind_check_dup_lparams` (`sfInd_stage1_dupLParams_walk`)** in `lkIndPreK 40`
   on empty `lps = 1#64`, returning `rc = 0#32 ∧ nms.Nodup`,
3. **Real Compiled `lk_ind_check_large_elim` (`sfInd_largeElimSpec_sound`)** on concrete mapped
   `Mem 64` for ALL THREE: `False : Prop` (`isNotZ = 0#32, nCt = 0#64` 0-ctor `Prop` branch on
   `nvMemLargeFalse`), `Nat : Type 0`, and `String : Type 0` (`isNotZ = 1#32`), all returning
   `rc = 0#32 ∧ vd.CanLargeElim`,
4. **Concrete Non-Vacuous `SfIndCore6CbSound InBound7` & `sfInd_6cb_tcOps_sound` (`[P0-1]`)** over
   real mapped `nvMem6Cb` (`&m_s.lctx = 0x5030#64 ≠ 0#64`), executing ALL `6/6` compiled wrapper
   contracts returning non-null expression pointers (`nv6E0`, `nv6Ty0`) and `true` (`1#32`) with
   `IsDefEqCastB` / `HasTypeCastB`,
5. **Genuine Mapped `Mem 64` Populated-Cache & Non-Null `lctx` Executions (`Cb.lean`)**:
   `sfInd_exprMapClearLoop_populated` (`s.st = 1#32` → `empty`),
   `sfInd_exprPsetClearLoop_populated` (`s.st = 1#64` → `empty`), and
   `sfInd_alloc_tc_nonnull_lctx_twoZoneExt` (`2,024`-B `nvMemAllocPop`, non-null `ctx`, `st`,
   `envP`, non-null `lctx = 0x10780#64 ≠ 0#64`, populated `SfIndTcCaches7`, version mismatch),
6. **Zero-Shadowing `730`-Fn `sfIndCbClosedEnv_has_all6_ind_callbacks` & `sfIndCbClosedEnv_sound`**:
   `sfIndCbFns ⊆ sfIndCbFullMod.fns ∩ lkSfFullMod.fns`, `sfIndExtra5Fns_disjoint_master`, ALL `6/6`
   `.Has` contracts in `sfIndCbClosedEnv`, AND real compiled `Func.wpRoInd` execution of
   `lk_sf_ind_whnf.body` over `nvMemAllocPop` (clearing populated caches, updating `st->env_ver`,
   writing `15#32` to `ctx->last_err`, returning `0#64`),
7. **Genuine Mapped `Mem 64` Phase-1 Executions (`Run` / `Core` / `PostGuards` / `CastB7`)**:
   - `sfInd_addIndRun_phase1_sound` on `nvMemRun` (`*(self + 176) = 0`, returning `(false, 2#32)`),
   - `sfInd_addInductiveCore_phase1_sound` on `nvMemCore` (non-null pointers, `tag = 6`, `rc = 2`,
     scalar `nparams = 1`, hitting `lk_ind_state_new` OOM → `(false, 1#32)`),
   - `lkPhase1PostGuardsSpec_core_phase1_sound` on `nvMemCore` (`lean__add_inductive_core` →
     `lk_dec` decrementing `decl'.hdr.rc` `2#32 → 1#32` → `lk_nested_state_destroy`, `rc = 1#32`),
   - `lk_env_add_inductive_core_phase1_sound_castB7` on REAL compiled `lk_env_add_inductive.body`
     inside `609`-fn `lkAddDeclIndFullMod` (`0` mocks!) over `nvMemCoreBadNp` (non-null pointers,
     `tag = 6`, non-scalar `nparams = 2`, returning `rc = 2#32`),
8. **Both Honest `0`-Hypothesis (`isForall = false`) Sharpness Obstructions**:
   `obstruct_flag_largeElim_false_vs_wf` (concrete `vFalseNoLE`) and
   `obstruct_reflexive_inductVal_realizes` (concrete `ivRefl`)! -/
theorem nv_addIndCore_phase1_sound_zero_hyp :
    -- (1) Concrete 3-step Phase-1 chain (`empty → False → Nat → String`), `WFStd3CastB7` +
    --     `DeclAddOutcomeCastB` + `oc ≠ False` + consistency (`<= std3`, `0` `OmegaInaccessible`):
    (lkInductPhase1NonNested [lkFalseTypeK1] = true ∧
     lkInductPhase1NonNested [lkNatTypeW] = true ∧
     lkInductPhase1NonNested [lkStringTypeW] = true ∧
     AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeK1] false lkEnvK1 envKissat1 ∧
     AddInduct lkEnvK1 envKissat1 [] 0 [lkNatTypeW] false lkEnvK2 envKissat2 ∧
     AddInduct lkEnvK2 envKissat2 [] 0 [lkStringTypeW] false lkEnvK3 envKissat3 ∧
     WFStd3CastB7 budKissat3 budKissat3 envKissat3 ocK3 ∧
     ocK3 vNameString 0 0 1 0 0 ∧
     TrEnvCastB (fun k => k ≤ 8)
       (addInductBudget (InBound := fun k => k ≤ 8)
         (addInductBudget (InBound := fun k => k ≤ 8)
           (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
           vNatDecl (fun _ => True))
         vStringDeclKw (fun _ => True))
       (addInductBudget (InBound := fun k => k ≤ 8)
         (addInductBudget (InBound := fun k => k ≤ 8)
           (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vFalseDecl (fun _ => True))
           vNatDecl (fun _ => True))
         vStringDeclKw (fun _ => True))
       envKissat3 ocK3 lkEnvK3 ∧
     EnvFreshAligned lkEnvK3 envKissat3 ∧
     (∀ t, ¬ HasTypeCastB InBound8 budKissat3 envKissat3 ocK3 0 (fun _ => 0) [] t
       (.const stdFalseName []))) ∧
    -- (2) Real compiled `lk_ind_check_dup_lparams` (`sfInd_stage1_dupLParams_walk`) on `1#64`:
    Env.InductiveWp6.cCall (lkIndPreK 40 nvBotEnv nvBotPsi nvCoreRoState)
      "lk_ind_check_dup_lparams" [i64, i64] [i32] (0#64, 1#64, ())
      (fun (rc, ()) m' => (rc = 0#32 ∧ m' = ∅) ∧
        (rc = 0#32 → m' = ∅ ∧
          ∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
            LkNatPairCompat NatAt ∅ ∧ LkNameMemDet NatAt ∅ ∧
            lkNameListMemAt NatAt ∅ nms 1#64 ∧ nms.Nodup)) ∅ ∧
    -- (3) Real compiled `lk_ind_check_large_elim` (`sfInd_largeElimSpec_sound`) on concrete
    --     mapped `Mem 64` for ALL THREE (`False : Prop`, `Nat : Type 0`, `String : Type 0`):
    (lkIndCheckLargeElimSpec (0x5000#64, ()) nvMemLargeFalse
       (fun (rc, ()) m' => (rc = 0#32 ∧ m' = nvMemLargeFalse) ∧
         (rc = 0#32 → vFalseDecl.CanLargeElim))
       (fun _ _ _ _ => False) ∧
     let st : BitVec 64 := 0x5000#64
     let mSt : Mem 64 :=
       (Int.toBytes 4 (1#32 : BitVec 32).toInt ++ List.replicate 52 0 ++
        Int.toBytes 8 (1#64 : BitVec 64).toInt ++ List.replicate 80 0 ++
        Int.toBytes 4 (0#32 : BitVec 32).toInt ++
        Int.toBytes 4 (1#32 : BitVec 32).toInt).At (st + 120#64)
     lkIndCheckLargeElimSpec (st, ()) mSt
       (fun (rc, ()) m' => (rc = 0#32 ∧ m' = mSt) ∧ (rc = 0#32 → vNatDecl.CanLargeElim))
       (fun _ _ _ _ => False) ∧
     lkIndCheckLargeElimSpec (st, ()) mSt
       (fun (rc, ()) m' => (rc = 0#32 ∧ m' = mSt) ∧ (rc = 0#32 → vStringDeclKw.CanLargeElim))
       (fun _ _ _ _ => False)) ∧
    -- (4) Concrete non-vacuous `SfIndCore6CbSound InBound7` & `6/6` `sfInd_6cb_tcOps_sound`
    --     executions over real mapped `nvMem6Cb` (`&m_s.lctx = 0x5030#64 ≠ 0#64`):
    (SfIndCore6CbSound InBound7 nv6CbPsi nv6CbDen nv6Ctx
       nv6PW nv6PI nv6PC nv6PS nv6PT nv6PD nv6Env nv6CbStateInv ∧
     Env.InductiveWp4.lkIndTcExpr5Spec nv6CbPsi 0#64 14#32 (nvRtAddr, nv6St, nv6E0, ()) nvMem6Cb
       (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6E0 ∧ m1 = nvMem6Cb ∧
         IsDefEqCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
           0 (fun _ => 0) [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)))
       (fun _ _ _ _ => False) ∧
     Env.InductiveWp4.lkIndTcExpr5Spec nv6CbPsi 8#64 14#32 (nvRtAddr, nv6St, nv6E0, ()) nvMem6Cb
       (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb ∧
         HasTypeCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
           0 (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)))
       (fun _ _ _ _ => False) ∧
     Env.InductiveWp4.lkIndTcCheckSpec nv6CbPsi (nvRtAddr, nv6St, nv6E0, 1#64, ()) nvMem6Cb
       (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb ∧
         HasTypeCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
           0 (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)))
       (fun _ _ _ _ => False) ∧
     Env.InductiveWp4.lkIndTcExpr5Spec nv6CbPsi 24#64 17#32 (nvRtAddr, nv6St, nv6E0, ()) nvMem6Cb
       (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6E0 ∧ m1 = nvMem6Cb ∧
         IsDefEqCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
           0 (fun _ => 0) [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)))
       (fun _ _ _ _ => False) ∧
     Env.InductiveWp4.lkIndTcExpr5Spec nv6CbPsi 32#64 17#32 (nvRtAddr, nv6St, nv6E0, ()) nvMem6Cb
       (fun (ok, r, _, ()) m1 => ok = true ∧ r = nv6Ty0 ∧ m1 = nvMem6Cb ∧
         HasTypeCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
           0 (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)))
       (fun _ _ _ _ => False) ∧
     Env.InductiveWp4.lkIndTcIsDefEqSpec nv6CbPsi (nvRtAddr, nv6St, nv6E0, nv6E0, ()) nvMem6Cb
       (fun (ok, eq, _, ()) m1 => ok = true ∧ eq = true ∧ m1 = nvMem6Cb ∧
         IsDefEqCastB InBound7 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
           0 (fun _ => 0) [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)))
       (fun _ _ _ _ => False)) ∧
    -- (5) Genuine mapped `Mem 64` executions of `sfInd_exprMapClearLoop_populated`,
    --     `sfInd_exprPsetClearLoop_populated`, and `sfInd_alloc_tc_nonnull_lctx_twoZoneExt`:
    (lkExprMapClearLoop nvRtAddr nvStAddr 0 nvPopMapSlots
       (fun m' =>
         (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
          lkExprMapSlotsMem nvStAddr 0 [LkExprMapSlot.empty, LkExprMapSlot.empty] ⋆ emp) m')
       nvMemMapPop ∧
     lkExprPsetClearLoop nvRtAddr nvStAddr 0 nvPopPsetSlots
       (fun m' =>
         (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
          lkExprPsetSlotsMem nvStAddr 0 [LkExprPsetSlot.empty] ⋆ emp) m')
       nvMemPsetPop ∧
     sfCbAllocTcSpec (nvCtxAddr, nvEnvAddr, nvLctxAddr, 1#32, ()) nvMemAllocPop
       (fun (tc, ()) m' =>
         ∃ cs1 : SfIndTcCaches7,
           (cs1 = nvPopCaches7 ∨ cs1 = nvPopCaches7.cleared) ∧
           (tc = 0#64 ∧
             (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
               lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 0#32 0#32 ⋆
               cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
               cell64 (nvStAddr + 16#64) nvEnvAddr ⋆
               cell64 (nvStAddr + 208#64) (lkTcEnvVerTag nvEnvAddr 0#64) ⋆
               cell64 (nvEnvAddr + 40#64) 0#64 ⋆
               cs1.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆
               (Eq ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64)) ⋆
                Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) ⋆
                Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64)))) m' ∨
            tc ≠ 0#64))
       (fun _ _ _ _ => False)) ∧
    -- (6) `730`-fn zero-shadowing `sfIndCbClosedEnv_has_all6_ind_callbacks` + real compiled
    --     `sfIndCbClosedEnv_sound` execution of `lk_sf_ind_whnf.body` on `nvMemAllocPop`:
    ((∀ f ∈ sfIndCbFns, f ∈ sfIndCbFullMod.fns) ∧
     (∀ f ∈ sfIndCbFns, f ∈ lkSfFullMod.fns) ∧
     (∀ f ∈ sfIndExtra5Fns, f.name ∉ sfMasterTcCbMod.fns.map Fn.name) ∧
     let Γ := sfIndCbClosedEnv nvExRo (nvExBotPsi nvExRo)
     let Γalg := UnivTcCicEnvWpCompiled.envOr (sfAlgAllCompiledEnv (nvExBotPsi nvExRo))
       sfMasterBotRemEnv
     (Γ.Has "lk_sf_ind_whnf"
        (lkSfIndUnarySpec sfCbAllocTcSpec
          (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_whnf" [i64, i64] [i64])
          sfCbFreeTcSpec) ∧
      Γ.Has "lk_sf_ind_infer"
        (lkSfIndUnarySpec sfCbAllocTcSpec
          (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_infer" [i64, i64] [i64])
          sfCbFreeTcSpec) ∧
      Γ.Has "lk_sf_ind_check"
        (lkSfIndCheckSpec sfCbAllocTcSpec
          (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_check" [i64, i64, i64] [i64])
          sfCbFreeTcSpec) ∧
      Γ.Has "lk_sf_ind_ensure_sort"
        (lkSfIndEnsureSortSpec sfCbAllocTcSpec
          (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_ensure_sort" [i64, i64, i64] [i64])
          sfCbFreeTcSpec) ∧
      Γ.Has "lk_sf_ind_ensure_type"
        (lkSfIndUnarySpec sfCbAllocTcSpec
          (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_ensure_type" [i64, i64] [i64])
          sfCbFreeTcSpec) ∧
      Γ.Has "lk_sf_ind_is_def_eq"
        (lkSfIndIsDefEqSpec sfCbAllocTcSpec
          (sfAsmCallSpec (nvExBotPsi nvExRo) Γalg "lk_tc_is_def_eq" [i64, i64, i64] [i32])
          sfCbFreeTcSpec)) ∧
     ∃ f ∈ sfIndCbFullMod.fns, f.name = "lk_sf_ind_whnf" ∧
       ∃ (has : f.as = [i64, i64, i64, i32, i64]) (hrs : f.rs = [i64]),
         Func.wpRoInd nvExRo Γ (nvExBotPsi nvExRo) f.body
           (has ▸ (nvCtxAddr, nvEnvAddr, nvLctxAddr, 1#32, 1#64, ())) nvMemAllocPop
           (fun r m' =>
             (hrs ▸ r).1 = 0#64 ∧
             (LkTwoZoneExtInv nvRtAddr LkHeapMap.empty LkPersistMap.empty AllocMap.empty ⋆
               lkSfCtxMem nvCtxAddr nvStAddr 0#64 100#64 100#64 15#32 0#32 ⋆
               cell64 nvStAddr nvRtAddr ⋆ cell64 (nvStAddr + 8#64) 0#64 ⋆
               cell64 (nvStAddr + 16#64) nvEnvAddr ⋆
               cell64 (nvStAddr + 208#64) (lkTcEnvVerTag nvEnvAddr 0#64) ⋆
               cell64 (nvEnvAddr + 40#64) 0#64 ⋆
               nvPopCaches7.cleared.mem nvStAddr ⋆ lkLocalCtxMem nvLctxAddr 1#64 0#64 0#64 ⋆
               (Eq ((bytes64 [0#64, 0#64]).At (nvStAddr + 24#64)) ⋆
                Eq ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]).At nvEnvAddr) ⋆
                Eq ((bytes64 [0#64, 0#64]).At (nvEnvAddr + 48#64)))) m')
           (fun _ _ _ _ => False)) ∧
    -- (7) Genuine mapped `Mem 64` Phase-1 executions (`sfInd_addIndRun_phase1_sound`,
    --     `sfInd_addInductiveCore_phase1_sound`, `lkPhase1PostGuardsSpec_core_phase1_sound`,
    --     and `lk_env_add_inductive_core_phase1_sound_castB7` on `609`-fn `lkAddDeclIndFullMod`!):
    (Env.InductiveWp6.lkAddIndRunSpec (lkIndPreK 40 nvExBotEnv nvExBotPsi nvExRo)
       (nvRtAddr, 0x5000#64, ()) nvMemRun
       (fun (ok, err, ()) m' =>
         (ok = false ∧ err = 2#32 ∧ m' = nvMemRun) ∧
         (ok = false → err ≠ 0#32) ∧
         (ok = true →
           ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
             AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeK1] false lkenv'
               (vd.addInduct Spec.VEnv.empty) ∧
             AddInductDomainClosed {} lkenv' [lkFalseTypeK1] ∧
             InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
             RespectsStdHooks (.induct vd)))
       (fun _ _ _ _ => False) ∧
     Env.InductiveNestedWp2.cCall (lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo)
       "lean__add_inductive_core" [i64, i64, i64, i64, i64, i64] [.bool, i32]
       (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0#64, 0x4000#64, ())
       (fun (okC, errC, ()) m' =>
         (okC = false ∧ errC = 1#32 ∧ nvCoreMemPred nvDeclHdr2 1#64 m') ∧
         (okC = false → errC ≠ 0#32) ∧
         (okC = true →
           ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
             AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeK1] false lkenv'
               (vd.addInduct Spec.VEnv.empty) ∧
             AddInductDomainClosed {} lkenv' [lkFalseTypeK1] ∧
             InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
             RespectsStdHooks (.induct vd)))
       nvMemCore ∧
     lkPhase1PostGuardsSpec (lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo)
       nvRtAddr 0x2000#64 nvEnvAddr 0#64 nvDeclAddr 0x4000#64 nvMemCore
       (fun (rc, ()) m' =>
         (rc = 1#32 ∧ nvCoreMemPred nvDeclHdr1 1#64 m') ∧
         (rc = 0#32 →
           ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
             AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeK1] false lkenv'
               (vd.addInduct Spec.VEnv.empty) ∧
             AddInductDomainClosed {} lkenv' [lkFalseTypeK1] ∧
             InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
             RespectsStdHooks (.induct vd))) ∧
     Func.wpRoInd nvExRo (lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo)
       (nvExBotPsi nvExRo) lk_env_add_inductive.body
       (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ()) nvMemCoreBadNp
       (fun (rc, ()) m' =>
         (rc = 2#32 ∧ m' = nvMemCoreBadNp) ∧
         (rc = 0#32 →
           ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
             let budSub7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
             let bud7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
             let oc' := fun I np0 ni nf nrecs curIdx =>
               False ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
             AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeK1] false lkenv'
               (vd.addInduct Spec.VEnv.empty) ∧
             AddInductDomainClosed {} lkenv' [lkFalseTypeK1] ∧
             InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
             RespectsStdHooks (.induct vd) ∧
             WFStd3CastB7 budSub7' bud7' (vd.addInduct Spec.VEnv.empty) oc'))
       (fun _ _ _ _ => False)) ∧
    -- (8) Both honest `0`-hypothesis (`isForall = false`!) sharpness obstructions:
    ((let vFalseNoLE : VInductDecl := { vFalseDeclWitness with largeElim := false }
      vFalseNoLE.CanLargeElim ∧ ¬ vFalseNoLE.WF Spec.VEnv.empty) ∧
     (let nmRefl : LkName := .str .anonymous [82, 101, 102, 108]
      let ivRefl : LkInductiveVal :=
        { toConstantVal := ⟨nmRefl, [], .sort (.succ .zero)⟩
        , numParams := 0, numIndices := 0, all := [nmRefl], ctors := []
        , numNested := 0, isRec := true, isUnsafe := false, isReflexive := true
        , hasLargeElim := true }
      ivRefl.isReflexive = true ∧
      ¬ ∃ (H : LkHeapMap) (P : LkPersistMap) (p : BitVec 64), ivRefl.Realizes H P p)) := by
  obtain ⟨hF1, hNN1, hHk1, hCan1⟩ := step1_false_facts
  exact ⟨nv_chain3_proof,
    nv_stage1_proof,
    ⟨nvExec_largeElim_false, nv_largeElim_nat_string_proof⟩,
    nvExec_6cb_sound_and_wrappers,
    ⟨nvExec_exprMapClearLoop_populated, nvExec_exprPsetClearLoop_populated,
      nvExec_alloc_tc_nonnull_lctx_populated⟩,
    ⟨sfIndCbFns_sub_both_mods.1, sfIndCbFns_sub_both_mods.2, sfIndExtra5Fns_disjoint_master,
      nvExec_sfIndCbClosedEnv_all6_and_whnf⟩,
    ⟨nvExec_addIndRun_phase1_sound ⟨hF1, hHk1, hCan1⟩,
      nvExec_addInductiveCore_phase1_sound hHk1,
      nvExec_postGuards_core_phase1_sound hHk1,
      nvExec_envAddInductive_core_phase1_sound_castB7 hNN1 hHk1⟩,
    ⟨obstruct_flag_largeElim_false_vs_wf, obstruct_reflexive_inductVal_realizes⟩⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``nv_addIndCore_phase1_sound_zero_hyp
    | throwError "missing nv_addIndCore_phase1_sound_zero_hyp"
  if info.type.isForall then
    throwError "nv_addIndCore_phase1_sound_zero_hyp must have isForall = false, got: {info.type}"

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkFalseTypeK1
#assert_std3 lkFalseIndValK1
#assert_std3 lkFalseRecValK1
#assert_std3 lkEnvK1
#assert_std3 lkNatTypeW
#assert_std3 lkStringIndValW
#assert_std3 lkStringMkValW
#assert_std3 lkStringRecValW
#assert_std3 lkStringTypeW
#assert_std3 lkEnvK2
#assert_std3 lkEnvK3
#assert_std3 ocK3
#assert_std3 nvCoreRoState
#assert_std3 nvBotEnv
#assert_std3 nvBotPsi
#assert_std3 nv_addIndCore_phase1_sound_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitness
