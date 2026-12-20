/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-Residual `MetaB` & `StructEta` Foundation for `725`-Fn `CtxWfCastB` TypeChecker
(`SingleFile/UnivTcCtxWfMetaBBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Wave-E6 upgrade of `#75`
`SF-E6-TcBridgeCtxWf` onto:
- **`#69 HStr2`** (`UnivMetaHStr2Bounds`): `CrMetaBaseWfB`, `SfMetaIndWfMetaBundleB`,
  `TrExprSB`, and `.letE`-inclusive `StrengthenLcUninhWfB` (**ZERO `hStr2` residual**!),
- **`#72 WaveDCtxWf`** (`UnivWaveDCtxWfWhnf`, `UnivWaveDCtxWfDefEq`): `WhnfRecCicRulesCastBWf`,
  `BetaOneSoundCastBWf`, `UnivWaveDCtxWfDefEq.TcDefEqStructCastBMetaCoreWf`, and
  `TcInferCastBMetaWf`, AND
- **`#73 StructEta`** (`UnivMetaStructEtaCore`): `SfMetaStructEtaWfMetaBundle`,
  `TcDeltaCastMetaWf`, `TcEnvProjCastBMetaWf`, `UnivMetaStructEtaCore.TcDefEqStructCastBMetaCoreWf`,
  and `TrProjCastBCohWf` with LIVE **`oc ≠ False`** on 1-field structs (`String`, `ByteArray`)!

## Contents
1. **`SfUnifiedCicMetaWfB`**: exact `CtxWfCastB` + positive-valuation (`∀ i, 1 ≤ v i`) CIC
   metatheory matching `#69`'s `GEnvModel` / `CrMetaBaseWfB` / `SfMetaIndWfMetaBundleB` (**ZERO**
   `hStr2` residual, **ZERO** unguarded-`Γ` `→ False`), with direct projections from
   `SfMetaIndWfMetaBundleB`, `SfMetaIndState7` + `CrMetaBaseWfB`, and `SfMetaIndState7` +
   `GEnvModel`, plus lossless `to_cicMetaWf_of_noNat` / `to_cicMetaWf_of_succAll` bridges to
   `SfUnifiedCicMetaWf` and full `47/47` `SfStrictCtxWfAll47Discharged`!
2. **`SfCtxWfTcMetaBundleB` & `SfCtxWfWaveDPackB`**: zero-`hStr2`-residual `CtxWfCastB`-guarded
   TypeChecker metatheory bundle consuming `SfMetaIndWfMetaBundleB`, `SfMetaIndState`, and
   headroom-7 `SfMetaIndState7` + `GEnvModel` + `DefEqsSynInvB` + `(hPiInd, hSortInd, hQuotInj,
   hIndInj)` at `Sort 0..8` (`<= std3`), plus full `#72 WaveDCtxWf` discharge pack!
3. **`SfCtxWfStructEtaTcMetaBundleB` (`oc ≠ False` on 1-field structs)**: zero-legacy `#73`
   `StructEta` metatheory bundle + Wave-D bridge contract `SfCtxWfStructEtaWaveDBridgeH`!
4. **Zero-`hStr2` Strict Bridge & Wave-D Contract (`SfStrictCtxWfMetaB43Discharged`,
   `SfCtxWfWaveDBridgeHB`)**: `43/47` valuation-agnostic strict bridge specs (plus full `47/47`
   `SfStrictCtxWfAll47Discharged` when `env.constants vNameNat = none` or `hSuccAll` holds) and
   clean `SfCtxWfWaveDBridgeHB` targeting closed `725`-fn `sfMasterTcCbClosedEnv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
  (lkExprLC_instantiateLParamsPure lkExprNoProj_instantiateLParamsPure)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
  (lkExprInstantiateLParamsRaw lkLevelToVLevel_substParamsRaw
   lkLevelsToVLevels_map_substParamsRaw lkExpr_instantiateLParamsPure_levelEquiv_raw
   trExprS_levelsValid)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2 (trExprS_bvr_le_entries)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
  (lkExprNoLetProj lkExprNoLetProj_to_noProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
  (TcDeltaCastMeta TcDeltaLowerOpsCastH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (TcDefEqStructCastBMetaCore PiSpineBoundCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeDelta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf
  hiding SfStrictPolyInstBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
  (pi_spine_bound_of_dEnvModel_oc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfRules
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq
  hiding TcDefEqStructCastBMetaCoreWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
  hiding TcDefEqStructCastBMetaCoreWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfMetaBBase leaked arch imports: {arch.toList}"

private theorem vLevel_params_inst_eq_mb {n : Nat} {ls : List VLevel} (hl : ls.length = n) :
    (VLevel.params n).map (VLevel.inst ls) = ls := by
  apply List.ext_getElem (by simp [VLevel.params, hl])
  intro i _ hi2
  simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]

private theorem lkExprNoLetProj_instantiateLParamsRaw_mb (ps : List LkName) (us : List LkLevel)
    {e : LkExpr} (h : lkExprNoLetProj e) :
    lkExprNoLetProj (lkExprInstantiateLParamsRaw e ps us) := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | mdata _ _ ih => exact ih h
  | letE _ _ _ _ _ | proj _ _ _ => exact False.elim h

private theorem trExprS_instantiateLParamsRaw_noLetProj_mb {env : Spec.VEnv} {lkenv : LkEnv}
    {ps lps : List LkName} {us : List LkLevel} {us' : List VLevel}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us') :
    ∀ {e : LkExpr} {e' : VExpr}, lkExprNoLetProj e →
      TrExprS env lkenv ps .empty e e' →
      TrExprS env lkenv lps .empty (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  have haux : ∀ (Δ0 : VLCtx) (e : LkExpr) (e' : VExpr), lkExprNoLetProj e → Δ0.NoFVars →
      TrExprS env lkenv ps Δ0 e e' →
      TrExprS env lkenv lps
        ⟨Δ0.entries.map fun p =>
          match p.2 with
          | .vlam ty => (p.1, .vlam (ty.instL us'))
          | .vlet ty val => (p.1, .vlet (ty.instL us') (val.instL us'))⟩
        (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
    intro Δ0 e e' hnp hnf htr
    induction htr with
    | @bvar Δ1 i x' hlu =>
      apply TrExprS.bvar
      have hbv : ∀ (es : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          vLCtxLookupBVar es j = some r →
          vLCtxLookupBVar (es.map fun p =>
            match p.2 with
            | .vlam ty => (p.1, .vlam (ty.instL us'))
            | .vlet ty val => (p.1, .vlet (ty.instL us') (val.instL us'))) j =
            some (r.instL us') := fun es => by
        induction es with
        | nil => intro _ _ h; cases h
        | cons entry rest ih =>
          intro j r hv; rcases entry with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero => simp [vLCtxLookupBVar] at hv; subst hv; rfl
            | succ k =>
              simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at hv
              obtain ⟨r0, hr0, rfl⟩ := hv
              simp [vLCtxLookupBVar, ih k r0 hr0, VExpr.instL_liftN]
          | vlet _ _ =>
            cases j with
            | zero => simp [vLCtxLookupBVar] at hv; subst hv; rfl
            | succ k => exact ih k r hv
      exact hbv Δ1.entries i x' hlu
    | @fvar Δ1 id _ hlu =>
      rw [VLCtx.lookupFVar, vLCtxLookupFVar_none_of_noFVars hnf] at hlu; cases hlu
    | sort hu => exact .sort (lkLevelToVLevel_substParamsRaw hlen hus hu)
    | const hlv => exact .const (lkLevelsToVLevels_map_substParamsRaw hlen hus hlv)
    | app _ _ ihf iha => exact .app (ihf hnp.1 hnf) (iha hnp.2 hnf)
    | lam _ _ iht ihb =>
      exact .lam (iht hnp.1 hnf)
        (ihb hnp.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | forallE _ _ iht ihb =>
      exact .forallE (iht hnp.1 hnf)
        (ihb hnp.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | lit =>
      rename_i l
      have hnl : ∀ m : Nat, (trNatLit m).instL us' = trNatLit m := fun m => by
        induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]
      have hll : (trLit l).instL us' = trLit l := by
        cases l with
        | natVal m => exact hnl m
        | strVal bs =>
          unfold trLit trStrLit; simp only [VExpr.instL, List.map_nil]; congr 1
          generalize lkUtf8CodePoints bs = cps
          induction cps with
          | nil => rfl
          | cons _ _ ih => simp [VExpr.instL, VLevel.inst, hnl, ih]
      rw [hll]; exact .lit
    | mdata _ ih => exact .mdata (ih hnp hnf)
    | letE _ _ _ _ _ | proj _ _ _ => exact False.elim hnp
  intro e e' hnp htr
  simpa [VLCtx.empty] using haux .empty e e' hnp (fun _ h => nomatch h) htr

public section

/-! ## 1. Zero-`hStr2`-Residual `SfUnifiedCicMetaWfB` & `SfMetaIndWfMetaBundleB` Projections -/

/-- **Zero-`hStr2`-Residual `CtxWfCastB`-Guarded Unified CIC Metatheory (`SfUnifiedCicMetaWfB`):**
Matches `#69 HStr2`'s `GEnvModel` / `CrMetaBaseWfB` / `SfMetaIndWfMetaBundleB` by guarding
`nat_succ_arg_ty_wf_pos` with BOTH `CtxWfCastB` AND positive universe valuations (`∀ i, 1 ≤ v i`)
— **ZERO** unguarded-`Γ` dependencies and **ZERO** `hStr2` residual! -/
structure SfUnifiedCicMetaWfB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  castMeta : TcCastMeta InBound bud env oc lkenv
  trEnv : TrEnv' lkenv env
  defEqs_const_inv : DefEqsConstInvB bud env
  safe_defns : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  nat_const_of_lit : ∀ {U v Γ n A},
    HasTypeCastB InBound bud env oc U v Γ (trNatLit n) A → env.constants vNameNat ≠ none
  nat_const_of_succ : ∀ {U v Γ a A},
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A → env.constants vNameNat ≠ none
  nat_lit_ty : env.constants vNameNat ≠ none →
    ∀ n v, HasTypeCastB InBound bud env oc 0 v [] (trNatLit n) (.const vNameNat [])
  str_lit_ty : env.constants vNameString ≠ none →
    ∀ bs v, HasTypeCastB InBound bud env oc 0 v [] (trStrLit bs) (.const vNameString [])
  nat_type : env.constants vNameNat ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameNat []) (.sort u)
  str_type : env.constants vNameString ≠ none →
    ∀ v, ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameString []) (.sort u)
  nat_succ_ty : env.constants vNameNat ≠ none →
    ∀ v, HasTypeCastB InBound bud env oc 0 v [] vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat []))
  nat_succ_arg_ty_wf_pos : ∀ {U v Γ a A},
    (∀ i, 1 ≤ v i) →
    CtxWfCastB InBound bud env oc U v Γ →
    HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A →
    HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat [])
  bool_true_no_us : ∀ {U v Γ us' A},
    HasTypeCastB InBound bud env oc U v Γ (.const vNameBoolTrue us') A → us' = []
  delta_defn_castB : ∀ {lps v nm dv us us' A},
    lkenv.find? nm = some (.defnInfo dv) →
    us.length = dv.toConstantVal.levelParams.length →
    lkLevelsToVLevels lps us = some us' →
    HasTypeCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') A →
    ∃ r', lkExprLC (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      (∀ Δ, TrExprCohSub InBound bud env oc lkenv lps v Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us)) ∧
      TrExprS env lkenv lps .empty
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      IsDefEqCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') r' A

/-- Lossless lift from `#75` `SfUnifiedCicMetaWf` to `SfUnifiedCicMetaWfB`. -/
theorem SfUnifiedCicMetaWf.to_metaB {InBound bud env oc lkenv}
    (hm : SfUnifiedCicMetaWf InBound bud env oc lkenv) :
    SfUnifiedCicMetaWfB InBound bud env oc lkenv where
  castMeta := hm.castMeta
  trEnv := hm.trEnv
  defEqs_const_inv := hm.defEqs_const_inv
  safe_defns := hm.safe_defns
  nat_const_of_lit := hm.nat_const_of_lit
  nat_const_of_succ := hm.nat_const_of_succ
  nat_lit_ty := hm.nat_lit_ty
  str_lit_ty := hm.str_lit_ty
  nat_type := hm.nat_type
  str_type := hm.str_type
  nat_succ_ty := hm.nat_succ_ty
  nat_succ_arg_ty_wf_pos := fun _ hWf h => hm.nat_succ_arg_ty_wf hWf h
  bool_true_no_us := hm.bool_true_no_us
  delta_defn_castB := hm.delta_defn_castB

/-- Automatic 1-line upgrade `SfUnifiedCicMetaWfB → SfUnifiedCicMetaWf` whenever `Nat` is not yet
declared (`env.constants vNameNat = none`), discharging `nat_succ_arg_ty_wf` vacuously for ALL `v`!
-/
theorem SfUnifiedCicMetaWfB.to_cicMetaWf_of_noNat {InBound bud env oc lkenv}
    (hm : SfUnifiedCicMetaWfB InBound bud env oc lkenv)
    (hNoNat : env.constants vNameNat = none) :
    SfUnifiedCicMetaWf InBound bud env oc lkenv where
  castMeta := hm.castMeta
  trEnv := hm.trEnv
  defEqs_const_inv := hm.defEqs_const_inv
  safe_defns := hm.safe_defns
  nat_const_of_lit := hm.nat_const_of_lit
  nat_const_of_succ := hm.nat_const_of_succ
  nat_lit_ty := hm.nat_lit_ty
  str_lit_ty := hm.str_lit_ty
  nat_type := hm.nat_type
  str_type := hm.str_type
  nat_succ_ty := hm.nat_succ_ty
  nat_succ_arg_ty_wf := fun _ h => False.elim (hm.nat_const_of_succ h hNoNat)
  bool_true_no_us := hm.bool_true_no_us
  delta_defn_castB := hm.delta_defn_castB

/-- General upgrade `SfUnifiedCicMetaWfB → SfUnifiedCicMetaWf` given full-valuation
`nat_succ_arg_ty_wf`. -/
theorem SfUnifiedCicMetaWfB.to_cicMetaWf_of_succAll {InBound bud env oc lkenv}
    (hm : SfUnifiedCicMetaWfB InBound bud env oc lkenv)
    (hSuccAll : ∀ {U v Γ a A},
      CtxWfCastB InBound bud env oc U v Γ →
      HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A →
      HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat [])) :
    SfUnifiedCicMetaWf InBound bud env oc lkenv where
  castMeta := hm.castMeta
  trEnv := hm.trEnv
  defEqs_const_inv := hm.defEqs_const_inv
  safe_defns := hm.safe_defns
  nat_const_of_lit := hm.nat_const_of_lit
  nat_const_of_succ := hm.nat_const_of_succ
  nat_lit_ty := hm.nat_lit_ty
  str_lit_ty := hm.str_lit_ty
  nat_type := hm.nat_type
  str_type := hm.str_type
  nat_succ_ty := hm.nat_succ_ty
  nat_succ_arg_ty_wf := hSuccAll
  bool_true_no_us := hm.bool_true_no_us
  delta_defn_castB := hm.delta_defn_castB

/-- Direct `TcCastMeta` projection from `#69`'s zero-`hStr2`-residual `SfMetaIndWfMetaBundleB`. -/
theorem SfMetaIndWfMetaBundleB.to_castMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  ⟨B.hIB, tcEnvMetaCastB_of_wfStd3CastB_exact B.htrEnv.wf_cast B.hPi B.hApp B.hConst,
   @B.htrEnv.wf_cast.curIdx_lt, fun h => isDefEqCastB_sort_inv B.hSort h⟩

/-- Direct `TcDeltaCastMeta` projection from `SfMetaIndWfMetaBundleB` (`0` Church-Rosser!). -/
theorem SfMetaIndWfMetaBundleB.to_deltaMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  tcDeltaCastMeta_of_noMultiFieldStruct_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp B.hConst
    B.hSort B.hnm

/-- Direct `TcDefEqStructCastBMetaCore` projection from `SfMetaIndWfMetaBundleB`. -/
theorem SfMetaIndWfMetaBundleB.to_structMetaCore {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  tcDefEqStructCastBMetaCore_of_noEta_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp
    B.hConst B.hSort B.hLam B.hnm B.hnoEta

/-- Direct zero-`hStr2`-residual `SfUnifiedCicMetaWfB` projection from `SfMetaIndWfMetaBundleB`. -/
theorem SfMetaIndWfMetaBundleB.to_cicMetaWfB {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    SfUnifiedCicMetaWfB InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  let hwf := B.htrEnv.wf_cast
  let hmE := SfMetaIndWfMetaBundleB.to_castMeta B
  { castMeta := hmE
  , trEnv := B.hTrEnv'
  , defEqs_const_inv := B.hConst
  , safe_defns := B.hSafe
  , nat_const_of_lit := fun h =>
      nat_const_of_lit_of_stdNat hwf.closed B.hApp B.hConst (@hwf.curIdx_lt) B.hLit.1 h
  , nat_const_of_succ := fun h =>
      nat_const_of_succ_of_stdNat hwf.closed B.hApp B.hConst (@hwf.curIdx_lt) B.hLit.1 h
  , nat_lit_ty := fun hne n v0 => nat_lit_ty_of_stdNat B.hLit.1 hne n v0
  , str_lit_ty := fun hne bs v0 => str_lit_ty_of_stdString B.hLit.2.1 hne bs v0
  , nat_type := fun hne v0 => nat_type_of_stdNat B.hIB B.hLit.1 hne v0
  , str_type := fun hne v0 => str_type_of_stdString B.hIB B.hLit.2.1 hne v0
  , nat_succ_ty := fun hne v0 => nat_succ_ty_of_stdNat B.hLit.1 hne v0
  , nat_succ_arg_ty_wf_pos := fun hvPos hWf h => B.hSuccArgWf hvPos hWf h
  , bool_true_no_us := fun h => bool_true_no_us_of_constInv B.hConst B.hLit.2.2 h
  , delta_defn_castB := fun hfind hlen hus hT =>
      delta_defn_castB_of_trEnvCastB hmE B.htrEnv B.hConst B.hLam B.hDefnBud B.hSafe B.hNoLP
        hfind hlen hus hT }

/-- Direct `#72 WaveDCtxWf` `WhnfRecCicRulesCastBWf ∧ BetaOneSoundCastBWf` projection from `#69`'s
zero-`hStr2`-residual `SfMetaIndWfMetaBundleB`! -/
theorem SfMetaIndWfMetaBundleB.to_whnfRecCicRulesCastBWf {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  have hmE := SfMetaIndWfMetaBundleB.to_castMeta B
  have hL := whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB B.hIB B.htrEnv hmE B.hApp B.hConst
    B.hQSync B.hEtaBud B.hNatOps B.hRecWf B.hProjAr B.hSpineWf
  exact ⟨whnfRecCicRulesCastBWf_of_linkedWf hL B.hKLink B.hNoEtaEnv, B.hBetaOneWf⟩

/-- Direct zero-`hStr2`-residual `SfUnifiedCicMetaWfB` from headroom-7 `SfMetaIndState7` +
`CrMetaBaseWfB` (`Sort 0..8`, `<= std3`, ZERO `defn` upgrade needed!). -/
theorem sfMetaIndState7_to_cicMetaWfB {budSub bud env lkenv Msem}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hCrB : ∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 bud env v0) :
    SfUnifiedCicMetaWfB InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv :=
  let hmE := sfMetaIndState7_to_castMeta S
  { castMeta := hmE
  , trEnv := S.hTrEnv'
  , defEqs_const_inv := S.hConst
  , safe_defns := S.hSafe
  , nat_const_of_lit := fun h =>
      nat_const_of_lit_of_stdNat S.hCl S.hApp S.hConst (@S.wf7.curIdx_lt) S.hLit.1 h
  , nat_const_of_succ := fun h =>
      nat_const_of_succ_of_stdNat S.hCl S.hApp S.hConst (@S.wf7.curIdx_lt) S.hLit.1 h
  , nat_lit_ty := fun hne n v0 => nat_lit_ty_of_stdNat S.hLit.1 hne n v0
  , str_lit_ty := fun hne bs v0 => str_lit_ty_of_stdString S.hLit.2.1 hne bs v0
  , nat_type := fun hne v0 => nat_type_of_stdNat S.hIB S.hLit.1 hne v0
  , str_type := fun hne v0 => str_type_of_stdString S.hIB S.hLit.2.1 hne v0
  , nat_succ_ty := fun hne v0 => nat_succ_ty_of_stdNat S.hLit.1 hne v0
  , nat_succ_arg_ty_wf_pos := fun {_ v0 _ _ _} hv0 hWf h =>
      (hCrB v0 hv0).to_succArgWf S.hCl S.hApp S.hConst S.hLit.1 hWf h
  , bool_true_no_us := fun h => bool_true_no_us_of_constInv S.hConst S.hLit.2.2 h
  , delta_defn_castB := fun {lps v0 nm dv us us' A} hfind hlen hus hT => by
      have hfd : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; rw [hfind]
      obtain ⟨vc, val', hvc, htrVal, hdf⟩ := S.hDefnsTr nm dv hfd (S.hSafe nm dv hfd)
      obtain ⟨vc3, hvc3, hlen3, hokC⟩ := isDefEqCastB_const_inv S.hConst hT
      rw [hvc] at hvc3; injection hvc3 with hvceq; subst hvceq
      have hokDf := S.hDefnBud _ _ _ _ _ hdf hokC
      have hex := IsDefEqCastB.extra (InBound := InBound8) (bud := bud) (env := env)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := lps.length) (v := v0) (Γ := [])
        hdf hlen3 (lkLevelsToVLevels_wf hus).2 hokDf
      simp only [VExpr.instL, vLevel_params_inst_eq_mb hlen3] at hex
      have hdef1 := hmE.metaCast.defeq_cast (Δ := .empty) hex hT
      have hlc0 : lkExprLC dv.value := Nat.le_zero.mp (trExprS_bvr_le_entries htrVal)
      have hlcInst := lkExprLC_instantiateLParamsPure dv.toConstantVal.levelParams us hlc0
      have hnpVal := S.hNoLP nm dv hfind
      have hnpInst := lkExprNoProj_instantiateLParamsPure dv.toConstantVal.levelParams us
        (lkExprNoLetProj_to_noProj hnpVal)
      have htrRaw : TrExprS env lkenv lps .empty
          (lkExprInstantiateLParamsRaw dv.value dv.toConstantVal.levelParams us)
          (val'.instL us') :=
        trExprS_instantiateLParamsRaw_noLetProj_mb hlen hus hnpVal htrVal
      have hleEq :=
        lkExpr_instantiateLParamsPure_levelEquiv_raw hlen hus (trExprS_levelsValid htrVal)
      have hnpRaw := lkExprNoLetProj_instantiateLParamsRaw_mb dv.toConstantVal.levelParams us hnpVal
      obtain ⟨r', hrTr, hrDef⟩ := trExprS_of_levelEquiv_noLetProj hmE S.hConst S.hLam hnpRaw
        (VLCtxDefEqCastB.refl .empty) hleEq htrRaw (IsDefEqCastB.refl_r hdef1)
      exact ⟨r', hlcInst, fun _ => trExprCohSub_of_noProj hnpInst, hrTr, .trans hdef1 hrDef⟩ }

/-- Direct `#72 WaveDCtxWf` `WhnfRecCicRulesCastBWf ∧ BetaOneSoundCastBWf` from headroom-7
`SfMetaIndState7` + `#69` `CrMetaBaseWfB` (`Sort 0..8`, `<= std3`, ZERO `hStr2` residual!). -/
theorem sfMetaIndState7_to_whnfRecCicRulesCastBWf_of_crMetaBaseWfB
    {budSub bud env lkenv Msem v}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hNZI : NoZeroIndexOneCtor lkenv)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False)
    (C : CrMetaBaseWfB InBound8 bud env v) :
    WhnfRecCicRulesCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) v := by
  have hSpine := C.to_whnfRecSpineWf boundedHierarchy8 S.hCl S.hApp S.hConst S.hLam S.hDModel
    S.hRecWf.to_lkEnvRecWf hNZI
  have hL := whnfRecCicRulesCastBLinkedWf_of_sfMetaIndState7 S hSpine
  exact ⟨whnfRecCicRulesCastBWf_of_linkedWf hL hKLink hNoEtaEnv, C.to_betaOneWf S.hCl S.hApp S.hLam⟩

/-- Monotonic `Sort 0..8` `TrEnvCastB` embedding of headroom-7 `SfMetaIndState7` via
`wfStd3CastB7_to_wfStd3CastB8` (`0` extra hypotheses!). -/
theorem sfMetaIndState7_to_wf8_trEnvCastB {budSub bud env oc lkenv Msem}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem) :
    ∃ budSub8 bud8 : VBudget,
      budSub.LE budSub8 ∧ bud.LE bud8 ∧
      TrEnvCastB InBound8 budSub8 bud8 env oc lkenv := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 S.wf7
  exact ⟨budSub8, bud8, hSubLE, hBudLE, ⟨hwf8, S.hConstsTr, S.hQuotTr, S.hDefnsTr⟩⟩

/-! ## 2. Zero-`hStr2`-Residual `SfCtxWfTcMetaBundleB` & `#72 WaveDCtxWf` Pack -/

/-- **Wave-E6 Zero-`hStr2`-Residual `CtxWfCastB`-Guarded TypeChecker Metatheory Bundle
(`SfCtxWfTcMetaBundleB`):**
Upgrades `#75`'s `SfCtxWfTcMetaBundle` directly onto `#69 HStr2`'s `CrMetaBaseWfB` /
`SfMetaIndWfMetaBundleB` (`TrExprSB`, `.letE`-inclusive `StrengthenLcUninhWfB`,
`SfUnifiedCicMetaWfB`) — **ZERO** `hStr2` residual AND **ZERO** unguarded-`Γ` `→ False` fields! -/
structure SfCtxWfTcMetaBundleB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  castMeta : TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv
  deltaMeta : TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv
  cicMetaWfB : SfUnifiedCicMetaWfB InBound bud env (fun _ _ _ _ _ _ => False) lkenv
  structMetaCore : TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  spineWf : WhnfRecSpineMetaCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  betaOneWf : BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v
  castBTypeTo13Wf : CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v
  strengthenLcUninhWfB : StrengthenLcUninhWfB InBound bud env lkenv v
  pi_spine_bound_wf : ∀ {U Γ T w},
    CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
    InBound (w.eval v) →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ T (.sort w) →
    ∃ d : Nat, PiSpineBoundCastB InBound bud env (fun _ _ _ _ _ _ => False) U v d Γ T
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false

/-- Complete `#72 WaveDCtxWf` metatheory discharge pack (`WhnfRecCicRulesCastBWf`,
`BetaOneSoundCastBWf`, `UnivWaveDCtxWfDefEq.TcDefEqStructCastBMetaCoreWf`, and
`TcInferCastBMetaWf`) with **ZERO** `hStr2` residual! -/
structure SfCtxWfWaveDPackB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  whnfRulesWf : WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  betaOneWf : BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v
  structCoreWf :
    UnivWaveDCtxWfDefEq.TcDefEqStructCastBMetaCoreWf InBound bud env
      (fun _ _ _ _ _ _ => False) lkenv v
  inferMetaWf : TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v

/-- Direct zero-`hStr2`-residual projection `SfMetaIndWfMetaBundleB → SfCtxWfTcMetaBundleB`! -/
theorem SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem) :
    SfCtxWfTcMetaBundleB InBound bud env lkenv v where
  castMeta := SfMetaIndWfMetaBundleB.to_castMeta B
  deltaMeta := SfMetaIndWfMetaBundleB.to_deltaMeta B
  cicMetaWfB := SfMetaIndWfMetaBundleB.to_cicMetaWfB B
  structMetaCore := SfMetaIndWfMetaBundleB.to_structMetaCore B
  spineWf := B.hSpineWf
  betaOneWf := B.hBetaOneWf
  castBTypeTo13Wf := B.h13Wf
  strengthenLcUninhWfB := B.hUninhWfB
  pi_spine_bound_wf := fun _ _ _ =>
    pi_spine_bound_of_dEnvModel_oc Hsem B.htrEnv.wf_cast.closed B.hDModel (fun h => False.elim h)
  hnoEta := B.hnoEta

/-- Direct zero-`hStr2`-residual projection from headroom-7 `SfMetaIndState7` + `CrMetaBaseWfB` +
`GEnvModel` + `DefEqsSynInvB` → `SfCtxWfTcMetaBundleB InBound8` (`Sort 0..8`, `<= std3`)! -/
theorem sfMetaIndState7_to_ctxWfTcMetaB_of_crMetaBaseWfB
    {budSub bud env lkenv Msem v}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hMG : ∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U v M)
    (hSyn : DefEqsSynInvB InBound8 bud env)
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hCrB : ∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 bud env v0) :
    SfCtxWfTcMetaBundleB InBound8 bud env lkenv v where
  castMeta := sfMetaIndState7_to_castMeta S
  deltaMeta := tcDeltaCastMeta_of_sfMetaIndState7 S hnm
  cicMetaWfB := sfMetaIndState7_to_cicMetaWfB S hCrB
  structMetaCore := tcDefEqStructCastBMetaCore_of_sfMetaIndCore S.toSfMetaIndCore hnm hnoEta
  spineWf := (hCrB v hvPos).to_whnfRecSpineWf boundedHierarchy8 S.hCl S.hApp S.hConst S.hLam
    S.hDModel S.hRecWf.to_lkEnvRecWf hNZI
  betaOneWf := (hCrB v hvPos).to_betaOneWf S.hCl S.hApp S.hLam
  castBTypeTo13Wf := (hCrB v hvPos).to_castBTypeTo13Wf
  strengthenLcUninhWfB := fun hwf hnp hlc htr hT =>
    strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel boundedHierarchy8 S.hCl hvPos hMG hSyn
      hwf hnp hlc htr hT
  pi_spine_bound_wf := fun _ _ _ => S.pi_spine_bound
  hnoEta := hnoEta

/-- **Zero-Residual Master Discharge of `SfCtxWfTcMetaBundleB` + `#72` `SfCtxWfWaveDPackB`**
directly from headroom-7 `SfMetaIndState7` + `GEnvModel` + `DefEqsSynInvB` + `(hPiInd, hSortInd,
hQuotInj, hIndInj)` at `Sort 0..8` (`<= std3`, ZERO `hStr2` residual, ZERO unguarded-`Γ` `→ False`)!
-/
theorem sfMetaIndState7_to_ctxWfTcMetaB_and_waveDPackB_of_gEnvModel
    {budSub bud env lkenv Msem v}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hMG : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U v0 M)
    (hSyn : DefEqsSynInvB InBound8 bud env)
    (hPiInd : ∀ {v0 U Γ e A B I ls args},
      (∀ i, 1 ≤ v0 i) →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ e (.forallE A B) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ e
        (VExpr.apps (.const I ls) args) → False)
    (hSortInd : ∀ {v0 U Γ u' I ls args},
      (∀ i, 1 ≤ v0 i) →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False)
    (hQuotInj : ∀ {v0 U Γ x u1 u2 α1 α2 r1 r2},
      (∀ i, 1 ≤ v0 i) →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ → QuotInitialized env →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ α1 (.sort u1) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ α2 (.sort u2) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))))
    (hIndInj : ∀ {v0 U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      (∀ i, 1 ≤ v0 i) →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False) :
    (∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 bud env v0) ∧
    SfCtxWfTcMetaBundleB InBound8 bud env lkenv v ∧
    SfCtxWfWaveDPackB InBound8 bud env lkenv v := by
  have hCrBAll : ∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 bud env v0 := fun v0 hv0 =>
    crMetaBaseWfB_of_gEnvModel boundedHierarchy8 S.hCl hv0 (hMG v0 hv0) hSyn
      (fun hwf hi h1 h2 => hPiInd hv0 hwf hi h1 h2)
      (fun hwf hi h1 => hSortInd hv0 hwf hi h1)
      (fun hwf hq h1 h2 h3 h4 h5 h6 => hQuotInj hv0 hwf hq h1 h2 h3 h4 h5 h6)
      (fun hwf hd hc hp1 hi1 hp2 hi2 hps his h1 h2 =>
        hIndInj hv0 hwf hd hc hp1 hi1 hp2 hi2 hps his h1 h2)
  have hMetaB := sfMetaIndState7_to_ctxWfTcMetaB_of_crMetaBaseWfB S hvPos (hMG v hvPos) hSyn
    hnm hNZI hnoEta hCrBAll
  obtain ⟨hWhnf, hBeta⟩ :=
    sfMetaIndState7_to_whnfRecCicRulesCastBWf_of_crMetaBaseWfB S hNZI hKLink hNoEtaEnv
      (hCrBAll v hvPos)
  have hStruct := tcDefEqStructCastBMetaCoreWf_of_gEnvModel boundedHierarchy8
    hMetaB.structMetaCore S.hDModel hnm hvPos (hMG v hvPos) hSyn
  have hInfer := tcInferCastBMetaWf_of_gEnvModel boundedHierarchy8
    hMetaB.castMeta S.hConst S.hLam hnm hvPos (hMG v hvPos) hSyn
  exact ⟨hCrBAll, hMetaB, ⟨hWhnf, hBeta, hStruct, hInfer⟩⟩

/-! ## 3. `#73 StructEta` Integration (`oc ≠ False` on 1-Field Structs, ZERO `hnoEta`!) -/

/-- Direct `TcCastMeta` projection from `#73`'s `SfMetaStructEtaWfMetaBundle` (supports LIVE
`oc ≠ False` on 1-field structs like `String` / `ByteArray` in `bs_kissat`!). -/
theorem SfMetaStructEtaWfMetaBundle.to_castMeta {InBound budSub bud env oc lkenv v Hsem Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem) :
    TcCastMeta InBound bud env oc lkenv :=
  B.to_deltaMetaWf.castMeta

/-- **Wave-E6 `CtxWfCastB` TypeChecker Metatheory Bundle for `#73 StructEta` (`oc ≠ False`!):**
Consumes `#73`'s `SfMetaStructEtaWfMetaBundle` with LIVE `hasEta = true`, `hasProjections = true`,
and `¬ NoMultiFieldStruct` on 1-field structs — **ZERO** `NoMultiFieldStruct`, **ZERO** `hnoEta`,
**ZERO** `NoZeroIndexOneCtor`, **ZERO** unguarded-`Γ` `→ False`! -/
structure SfCtxWfStructEtaTcMetaBundleB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  castMeta : TcCastMeta InBound bud env oc lkenv
  deltaMetaWf : TcDeltaCastMetaWf InBound bud env oc lkenv
  envProjMetaWf : TcEnvProjCastBMetaWf InBound bud env oc lkenv
  structMetaCoreWf : UnivMetaStructEtaCore.TcDefEqStructCastBMetaCoreWf InBound bud env oc lkenv v
  trProjCohWf : TrProjCastBCohWf InBound bud env oc lkenv
  castBTypeTo13Wf : CastBTypeTo13Wf InBound bud env oc v
  structOk : StructProjEtaEnvOk InBound bud env oc lkenv
  all1Field : AllFieldStructsNonRec1Field InBound bud env oc lkenv
  allEta1Field : AllEtaStructsNonRec1Field InBound bud env oc lkenv
  pi_spine_bound_wf : ∀ {U Γ T w},
    CtxWfCastB InBound bud env oc U v Γ →
    InBound (w.eval v) →
    HasTypeCastB InBound bud env oc U v Γ T (.sort w) →
    ∃ d : Nat, PiSpineBoundCastB InBound bud env oc U v d Γ T

/-- Direct zero-legacy projection `SfMetaStructEtaWfMetaBundle → SfCtxWfStructEtaTcMetaBundleB`
supporting LIVE `oc ≠ False`! -/
theorem SfMetaStructEtaWfMetaBundle.to_ctxWfStructEtaTcMetaB
    {InBound budSub bud env oc lkenv v Hsem Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem) :
    SfCtxWfStructEtaTcMetaBundleB InBound bud env oc lkenv v where
  castMeta := SfMetaStructEtaWfMetaBundle.to_castMeta B
  deltaMetaWf := B.to_deltaMetaWf
  envProjMetaWf := B.to_envProjMetaWf
  structMetaCoreWf := B.to_structMetaCoreWf
  trProjCohWf := B.to_trProjCastBCohWf
  castBTypeTo13Wf := (B.hCr v).to_castBTypeTo13Wf
  structOk := B.hStructOk
  all1Field := B.h1F
  allEta1Field := B.hEta1
  pi_spine_bound_wf := fun _ _ _ => B.to_pi_spine_bound

/-! ## 4. Zero-`hStr2` Strict Bridge Discharges & Clean Wave-D `MetaB` Contracts -/

/-- Valuation-agnostic `43/47` zero-`Γrem` strict bridge core (`delta` 8 + `deltaOps` + `whnf` 8 +
`struct` 15 + 12/16 `cic` requiring ONLY `TcCastMeta`, ZERO `nat_succ_arg_ty`!). -/
structure SfStrictCtxWfMetaB43Discharged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  delta : SfStrictDeltaAlgDischarged cfg Ψ
  deltaOps : TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
    (SfStrictCtxWfInvH cfg Ψ) (sfFullCompiledTcEnv Ψ)
  whnf : SfStrictWhnfAlgDischarged cfg Ψ
  struct : SfStrictCtxWfStructAlgDischarged cfg Ψ
  mapFind_infer_sound : ∀ H S Fr Δ lps k (io : Bool) e eE m (Q : Post [i64]),
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m →
    LiveExprIn H e eE → LkExprFVarsIn Δ eE → UnivTcFullCicBase.lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE →
    (∀ hit H' m', BorrowStepH S H H' → SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        SfTcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE hit) →
      Q (hit, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool,
        if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ fvSt H R S Fr Δ lps k e e' m (Q : Post [i64]),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H' = H.incAtN r 1 ∧ LkLiveObjAtH H r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r e') → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_whnf_fvar" [i64, i64] [i64] (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False)

/-- Direct zero-`hStr2` discharge of `SfStrictCtxWfMetaB43Discharged` directly from ANY
`TcCastMeta` (works for `SfMetaIndWfMetaBundleB`, `SfMetaIndState7`, AND `#73 StructEta` with
`oc ≠ False`!). -/
theorem sfStrictCtxWf_metaB43_of_castMeta {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hmE : TcCastMeta InBound bud env oc lkenv) :
    SfStrictCtxWfMetaB43Discharged cfg Ψ where
  delta := sfStrict_deltaAlgDischarged_of_fullCompiled cfg Ψ
  deltaOps := by
    rw [sfStrictCtxWfInvH_eq_strict]; exact sfStrict_tcDeltaLowerOpsCastH_of_compiled cfg Ψ
  whnf := sfStrict_whnfAlgDischarged_of_fullCompiled cfg Ψ
  struct := sfStrictCtxWf_structAlgDischarged_of_fullCompiled cfg Ψ
  mapFind_infer_sound := fun _ _ _ _ _ _ _ _ _ _ _ hm he hfv hlc hpre hQ =>
    sfStrict_mapFind_infer_sound hmE.inBound_wf hm.1 he hfv hlc hpre
      fun hit H' m' hb hm' hr => hQ hit H' m' hb (.of_strict hm') hr
  lctxWhnfFvar_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfCtxWf_lctxWhnfFvar_ok hmE

/-- Direct full `47/47` (`51/51`) `SfStrictCtxWfAll47Discharged` discharge from
`SfUnifiedCicMetaWfB` whenever `env.constants vNameNat = none` (ZERO `hStr2` residual!). -/
theorem sfStrictCtxWf_all47_of_cicMetaWfB_noNat {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hMetaB : SfUnifiedCicMetaWfB InBound bud env oc lkenv)
    (hNoNat : env.constants vNameNat = none) :
    SfStrictCtxWfAll47Discharged cfg Ψ :=
  sfStrictCtxWf_all47_of_cicMetaWf cfg Ψ (hMetaB.to_cicMetaWf_of_noNat hNoNat)

/-- Direct full `47/47` (`51/51`) `SfStrictCtxWfAll47Discharged` from `SfMetaIndWfMetaBundleB`
whenever `env.constants vNameNat = none` (ZERO `hStr2` residual!). -/
theorem sfStrictCtxWf_all47_of_metaIndWfB_noNat {InBound budSub bud env lkenv v okV Hsem Msem}
    (cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV) (Ψ : CodeSpecEnv)
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hNoNat : env.constants vNameNat = none) :
    SfStrictCtxWfAll47Discharged cfg Ψ :=
  sfStrictCtxWf_all47_of_cicMetaWfB_noNat cfg Ψ (SfMetaIndWfMetaBundleB.to_cicMetaWfB B) hNoNat

/-- **Clean Wave-D `MetaB` Body Contract (`SfCtxWfWaveDBridgeHB`):**
Zero-`hStr2`-residual counterpart of `SfCtxWfWaveDBridgeH`, parameterized cleanly over
`SfCtxWfTcMetaBundleB` + `SfStrictCtxWfMetaB43Discharged` → `SfCtxWfLowerTriadH` on
`SfStrictCtxWfInvH` + closed zero-mock `sfFullTcExtEnv Ψ sfMasterBotRemEnv`! -/
abbrev SfCtxWfWaveDBridgeHB {InBound bud env lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV)
    (Ψ : CodeSpecEnv) : Prop :=
  SfCtxWfTcMetaBundleB InBound bud env lkenv v →
  SfStrictCtxWfMetaB43Discharged cfg Ψ →
  SfCtxWfLowerTriadH cfg Ψ

/-- **Clean Wave-D `#73 StructEta` Body Contract (`SfCtxWfStructEtaWaveDBridgeH`, `oc ≠ False`!):**
Parameterized over `SfCtxWfStructEtaTcMetaBundleB` + `SfStrictCtxWfMetaB43Discharged` →
`SfCtxWfLowerTriadH` for 1-field-struct environments (`String`, `ByteArray`, `bs_kissat`)! -/
abbrev SfCtxWfStructEtaWaveDBridgeH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
  SfCtxWfStructEtaTcMetaBundleB InBound bud env oc lkenv v →
  SfStrictCtxWfMetaB43Discharged cfg Ψ →
  SfCtxWfLowerTriadH cfg Ψ

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfUnifiedCicMetaWfB
#assert_std3 SfUnifiedCicMetaWf.to_metaB
#assert_std3 SfUnifiedCicMetaWfB.to_cicMetaWf_of_noNat
#assert_std3 SfUnifiedCicMetaWfB.to_cicMetaWf_of_succAll
#assert_std3 SfMetaIndWfMetaBundleB.to_castMeta
#assert_std3 SfMetaIndWfMetaBundleB.to_deltaMeta
#assert_std3 SfMetaIndWfMetaBundleB.to_structMetaCore
#assert_std3 SfMetaIndWfMetaBundleB.to_cicMetaWfB
#assert_std3 SfMetaIndWfMetaBundleB.to_whnfRecCicRulesCastBWf
#assert_std3 sfMetaIndState7_to_cicMetaWfB
#assert_std3 sfMetaIndState7_to_whnfRecCicRulesCastBWf_of_crMetaBaseWfB
#assert_std3 sfMetaIndState7_to_wf8_trEnvCastB
#assert_std3 SfCtxWfTcMetaBundleB
#assert_std3 SfCtxWfWaveDPackB
#assert_std3 SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB
#assert_std3 sfMetaIndState7_to_ctxWfTcMetaB_of_crMetaBaseWfB
#assert_std3 sfMetaIndState7_to_ctxWfTcMetaB_and_waveDPackB_of_gEnvModel
#assert_std3 SfMetaStructEtaWfMetaBundle.to_castMeta
#assert_std3 SfCtxWfStructEtaTcMetaBundleB
#assert_std3 SfMetaStructEtaWfMetaBundle.to_ctxWfStructEtaTcMetaB
#assert_std3 SfStrictCtxWfMetaB43Discharged
#assert_std3 sfStrictCtxWf_metaB43_of_castMeta
#assert_std3 sfStrictCtxWf_all47_of_cicMetaWfB_noNat
#assert_std3 sfStrictCtxWf_all47_of_metaIndWfB_noNat
#assert_std3 SfCtxWfWaveDBridgeHB
#assert_std3 SfCtxWfStructEtaWaveDBridgeH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
