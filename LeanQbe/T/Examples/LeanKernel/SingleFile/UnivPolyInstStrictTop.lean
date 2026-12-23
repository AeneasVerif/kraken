/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictExpr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.Core.Cert
import LeanQbe.T.Examples.LeanKernel.Core.FullCert
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
import LeanQbe.T.Examples.LeanKernel.Env.CertSegs
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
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
# Wave-E6 Polymorphic `instantiate_lparams`: `725`-Fn Closed Soundness, Strict/Unified Discharges,
& Legacy `LkBaseWorld` Refutation (`SingleFile/UnivPolyInstStrictTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Wave-E6 capstone wiring
real compiled exact-RC polymorphic `lk_expr_instantiate_lparams` (`0` `LkBaseWorld`, `0` mocks!)
directly onto `SfStrictTcInvHAt` / `SfStrictTcInvH` / `SfUnifiedTcInvAt` inside the EXACT SAME
`725`-unique-fn closed module `sfMasterTcCbMod.fns`:

1. **Closed `725`-Fn Zero-Shadowing Environments (`sfPolyInstCompiledEnv Ψ`,
   `sfPolyInstMasterEnv ro Ψ`):**
   - Extends `sfFullCompiledTcEnv Ψ` and `sfMasterTcCbClosedEnv ro Ψ` strictly via `envOr` (`0`
     `Env.override`, `0` mocks, `0` new functions added to `sfMasterTcCbMod.fns`!) with all `10`
     exact-RC `LkHeapPin` polymorphic instantiation & unfold specs (`lk_level_lookup_param`,
     `lk_level_mk_max`, `lk_level_mk_imax`, `lk_level_instantiate`, `lk_level_list_instantiate`,
     `lk_expr_instantiate_lparams`, `lk_tc_unfold_definition_core`, `lk_tc_unfold_definition`,
     `lk_sf_tc_unfold_app_spine`, `lk_sf_tc_unfold_definition`).
   - Proves `sfPolyInstCompiledEnv_sound` (backed by `sfFullCompiledTcMod.fns`) and
     `sfPolyInstMasterEnv_sound` (backed by the EXACT SAME `725`-fn `sfMasterTcCbMod.fns`!).
2. **Zero-Bridge Exact-RC Polymorphic Discharges on `SfStrictTcInvHAt`, `SfStrictTcInvH`, &
   `SfUnifiedTcInvAt`:**
   - Unconditionally discharges exact-RC pin-preserving `SfStrictPolyInstPinBridge` &
     `SfUnifiedPolyInstPinBridge` (`0` `LkBaseWorld`, `0` `LkAllStuck`!).
   - Directly discharges full polymorphic + fast-path `lk_expr_instantiate_lparams` (plus
     `lk_level_instantiate` & `lk_level_list_instantiate`) on `SfStrictTcInvHAt`,
     `SfStrictTcInvH`, and `SfUnifiedTcInvAt` inside `sfPolyInstCompiledEnv Ψ` and `725`-fn
     `sfPolyInstMasterEnv ro Ψ`, plus complete `18/18` `SfStrictWhnfPolyDischarged` (`0` bridges!).
3. **Candid Mathematical Refutation (`→ False`) of Legacy `LkBaseWorld`-Based Bridges:**
   - Proves `obstruct_legacy_lkBaseWorld_rcAdd1_false`,
     `obstruct_legacy_sfStrictPolyInstBridge_false`, and
     `obstruct_legacy_sfUnifiedPolyInstBridge_false`: the legacy `lkExprInstantiateLParamsSpec`
     conclusion forces `Q (e, ()) m` at UNCHANGED memory `m` on `.sort (.param u)` with
     `[u] ↦ [.param u]`, contradicting `rcAdd1 R e` on ANY exact-RC tight `hdr.rc = 1#32` object!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName (lkNameEqSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
  (lkLevelEqSpec lkLevelSubsumesSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprGetAppFnSpec lkExprGetAppNumArgsSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
  (lkExprInstantiateLParamsSpec lkExprLevelsReduced)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv (lkEnvFindSlot)
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs (lkEnvDeclFullSpecs)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
  (lkTypeCheckerMem lkTcSetErrSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp lkInDeg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkLiveObjAtH LiveFootprint BorrowStepH LiveLevelsIn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
  (LkAlgRcState LkHeapPin lkLevelMkBinExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictLevel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictExprBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictExpr
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivPolyInstStrictTop leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

local macro "mem_spec_p" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

/-! ## 1. Exact-RC Polymorphic Specs & Closed `725`-Fn `sfPolyInstMasterEnv` -/

public section

/-- Exact-RC `LkHeapPin` compiled unfold-core spec using `lkExprInstantiateLParamsPinRcSpec`
(`0` `LkBaseWorld`, `0` mocks!). -/
abbrev SfPolyUnfoldCoreSpec : Spec t2 t1 :=
  lkTcUnfoldCoreLiveSpec (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) lkExprMapFindRcLiveSpec
    lkExprInstantiateLParamsPinRcSpec (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec) lkDecExtCoreSpec

/-- Exact-RC `LkHeapPin` compiled plain unfold-definition spec (`lk_tc_unfold_definition`). -/
abbrev SfPolyUnfoldDefPlainSpec : Spec t2 t1 :=
  lkTcUnfoldDefinitionLiveSpec SfPolyUnfoldCoreSpec lkDecExtCoreSpec
    (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)

/-- Exact-RC `LkHeapPin` compiled app-spine unfold spec (`lk_sf_tc_unfold_app_spine`). -/
abbrev SfPolyUnfoldAppSpineSpec : Spec t2 t1 :=
  lkSfTcUnfoldAppSpineSpec SfPolyUnfoldCoreSpec lkDecExtCoreSpec
    (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)

/-- The `6` core polymorphic instantiation C0 functions (ALL `∈ lkSfFullMod.fns` and ALREADY
`∈ sfFullCompiledTcMod.fns ⊆ sfMasterTcCbMod.fns`!). -/
@[expose] def sfPolyInstCoreFns : List Fn :=
  [ lk_level_lookup_param, lk_level_mk_max, lk_level_mk_imax
  , lk_level_instantiate, lk_level_list_instantiate, lk_expr_instantiate_lparams ]

/-- All `9` real compiled C0 polymorphic instantiation + unfold functions (ALL ALREADY
`∈ sfFullCompiledTcMod.fns ⊆ sfMasterTcCbMod.fns`, `0` new functions added!). -/
@[expose] def sfPolyInstExtraFns : List Fn :=
  sfPolyInstCoreFns ++
    [ lk_tc_unfold_definition_core, lk_tc_unfold_definition, lk_sf_tc_unfold_app_spine ]

/-- Exact-RC `LkHeapPin` specification table matching `sfPolyInstExtraFns` 1-to-1 (`0` mocks,
`0` `LkBaseWorld`!). -/
@[expose] def sfPolyInstExtraSpecs : List SpecEntry :=
  [ ⟨"lk_level_lookup_param", t4, t1, lkLevelLookupParamLiveSpec, false⟩
  , ⟨"lk_level_mk_max", t4, t1, lkLevelMkMaxPinRcSpec, false⟩
  , ⟨"lk_level_mk_imax", t4, t1, lkLevelMkIMaxPinRcSpec, false⟩
  , ⟨"lk_level_instantiate", t5, t1, lkLevelInstantiatePinRcSpec, false⟩
  , ⟨"lk_level_list_instantiate", t5, t1, lkLevelListInstantiatePinRcSpec, false⟩
  , ⟨"lk_expr_instantiate_lparams", t5, t1, lkExprInstantiateLParamsPinRcSpec, false⟩
  , ⟨"lk_tc_unfold_definition_core", t2, t1, SfPolyUnfoldCoreSpec, false⟩
  , ⟨"lk_tc_unfold_definition", t2, t1, SfPolyUnfoldDefPlainSpec, false⟩
  , ⟨"lk_sf_tc_unfold_app_spine", t2, t1, SfPolyUnfoldAppSpineSpec, false⟩ ]

/-- **Zero-Shadowing Polymorphic Compiled Environment (`sfPolyInstCompiledEnv Ψ`)**:
extends `sfFullCompiledTcEnv Ψ` strictly via `envOr` (`0` mocks, `0` `Env.override`, `0` new
functions added to `sfFullCompiledTcMod.fns`!) with exact-RC `LkHeapPin` polymorphic
`lk_expr_instantiate_lparams` + unfold specs! -/
abbrev sfPolyInstCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfFullCompiledTcEnv Ψ) (Env.ofTable sfPolyInstExtraSpecs)

/-- **Closed `725`-Fn Polymorphic Master Environment (`sfPolyInstMasterEnv ro Ψ`)**:
extends closed `725`-fn `sfMasterTcCbClosedEnv ro Ψ` strictly via `envOr` (`0` mocks, `0`
`Env.override`, backed 100% by the EXACT SAME `725`-fn `sfMasterTcCbMod.fns`!) with exact-RC
`LkHeapPin` polymorphic `lk_expr_instantiate_lparams` + unfold specs! -/
abbrev sfPolyInstMasterEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  envOr (sfMasterTcCbClosedEnv ro Ψ) (Env.ofTable sfPolyInstExtraSpecs)

theorem sfPolyInstCoreFns_sub_lkSfFullMod :
    ∀ f ∈ sfPolyInstCoreFns, f ∈ lkSfFullMod.fns := by
  intro f hf; dsimp only [sfPolyInstCoreFns] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_level_lookup_param_mem_lkSfFullMod
  · exact lk_level_mk_max_mem_lkSfFullMod
  · exact lk_level_mk_imax_mem_lkSfFullMod
  · exact lk_level_instantiate_mem_lkSfFullMod
  · exact lk_level_list_instantiate_mem_lkSfFullMod
  · exact lk_expr_instantiate_lparams_mem_lkSfFullMod

theorem sfPolyInstExtraFns_sub_sfFullCompiledTcMod :
    ∀ f ∈ sfPolyInstExtraFns, f ∈ sfFullCompiledTcMod.fns := by
  have hOfLow : ∀ {f : Fn}, f ∈ sfLowerCompiledMod.fns → f ∈ sfFullCompiledTcMod.fns := fun hf =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hf)))))
  have hOfCore : ∀ {f : Fn}, f ∈ lkCoreFullCertMod.fns → f ∈ sfFullCompiledTcMod.fns := fun hf =>
    hOfLow (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
  have hOfEx : ∀ {f : Fn}, f ∈ sfLowerExtraFns → f ∈ sfFullCompiledTcMod.fns := fun hf =>
    hOfLow (List.mem_append_right _ hf)
  have hOfStr : ∀ {f : Fn}, f ∈ lkCoreStrUpdaters_fns → f ∈ sfFullCompiledTcMod.fns := fun hf =>
    hOfCore (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hf)))))
  have hOfLvl : ∀ {f : Fn}, f ∈ lkCoreAlgLevelInst_fns → f ∈ sfFullCompiledTcMod.fns := fun hf =>
    hOfCore (List.mem_append_left _ (List.mem_append_right _ hf))
  intro f hf; dsimp only [sfPolyInstExtraFns, sfPolyInstCoreFns] at hf
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hOfStr (List.mem_of_getElem? (i := 35) rfl)
  · exact hOfLvl (List.mem_of_getElem? (i := 1) rfl)
  · exact hOfLvl (List.mem_of_getElem? (i := 2) rfl)
  · exact hOfLvl (List.mem_of_getElem? (i := 7) rfl)
  · exact hOfLvl (List.mem_of_getElem? (i := 8) rfl)
  · exact hOfLvl (List.mem_of_getElem? (i := 22) rfl)
  · exact hOfEx (List.mem_of_getElem? (i := 39) rfl)
  · exact hOfEx (List.mem_of_getElem? (i := 40) rfl)
  · exact hOfEx (List.mem_of_getElem? (i := 41) rfl)

theorem sfPolyInstExtraFns_sub_sfMasterTcCbMod :
    ∀ f ∈ sfPolyInstExtraFns, f ∈ sfMasterTcCbMod.fns := fun f hf => by
  dsimp only [sfMasterTcCbMod]
  exact List.mem_append_right _ (sfPolyInstExtraFns_sub_sfFullCompiledTcMod f hf)

theorem sfFullCompiledTcEnv_sub_polyInst (Ψ : CodeSpecEnv) :
    EnvSub (sfFullCompiledTcEnv Ψ) (sfPolyInstCompiledEnv Ψ) :=
  fun _ _ _ _ _ _ _ h => Or.inl h

theorem sfMasterTcCbClosedEnv_sub_polyInst (ro : RoState) (Ψ : CodeSpecEnv) :
    EnvSub (sfMasterTcCbClosedEnv ro Ψ) (sfPolyInstMasterEnv ro Ψ) :=
  fun _ _ _ _ _ _ _ h => Or.inl h

theorem sfPolyInstCompiledEnv_sub_master (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    EnvSub (sfPolyInstCompiledEnv Ψ) (sfPolyInstMasterEnv ro Ψ) := fun f as bs xs m Q X h =>
  match h with
  | Or.inl hC =>
    Or.inl (sfFullCompiledTcEnv_sub_master ro Ψ hΨM sfMasterBotRemEnv f as bs xs m Q X hC)
  | Or.inr hE => Or.inr hE

end

/-! ## 2. Private `SpecMono` & Closed `Func.wpRoInd` Soundness Proofs -/

private theorem func_wp_to_wpRoInd_p {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0, fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem wpRoInd_env_lift_p {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hsub : EnvSub Γ1 Γ2) (h : Func.wpRoInd ro Γ1 Ψ f xs m Q X) :
    Func.wpRoInd ro Γ2 Ψ f xs m Q X :=
  wpRoInd_conseq ⟨⟨fun _ _ h0 => h0, fun _ _ h0 => h0⟩, fun _ _ h0 => h0⟩
    hsub (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

private theorem envOfTable_impl_sound_p {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fs : List Fn} {tbl : List SpecEntry} (hok : TableImplRoInd ro Γ Ψ fs tbl) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ fs, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  induction tbl generalizing fs with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim hok
    | cons f fs' =>
      obtain ⟨⟨hnm, has0, hrs0, hwp⟩, hrest⟩ := hok
      intro nm as bs xs m Q X h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, htail⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X heff⟩
      · obtain ⟨f', hf', hfn, has', hrs', hwp'⟩ := ih hrest nm as bs xs m Q X htail
        exact ⟨f', List.mem_cons_of_mem _ hf', hfn, has', hrs', hwp'⟩

private theorem sat_append_split_p {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_p {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem lkUnivRtCoreSpecs_nodup_p : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem lkTcStateFullCertSpecs_nodup_p :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem sfLowerExtraSpecs_nodup_p (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem sfUnifiedExtraSpecs_nodup_p (Ψ : CodeSpecEnv) :
    ((sfUnifiedExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfUnifiedExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_expr_eq_core", "lk_expr_eqv", "lk_nat_sub", "lk_tc_is_nat_succ"
      , "lk_expr_map_rehash", "lk_expr_map_insert", "lk_expr_map_find"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine", "lk_expr_pset_rehash", "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem sfAlgExprExtraSpecs_nodup_p :
    (sfAlgExprExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgExprExtraSpecs.map SpecEntry.name =
      [ "lk_expr_mk_bvar", "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let"
      , "lk_expr_mk_mdata", "lk_expr_mk_proj", "lk_level_mk_max_raw", "lk_level_mk_imax_raw"
      , "lk_level_get_level_offset", "lk_level_mk_max", "lk_level_mk_imax"
      , "lk_tc_mk_dont_care", "lk_tc_obj_vec_free", "lk_tc_mk_app_slice"
      , "lk_expr_update_app", "lk_expr_update_lam", "lk_expr_update_forall", "lk_expr_update_let"
      , "lk_expr_update_mdata", "lk_expr_update_proj"
      , "lk_rep_cache_destroy", "lk_rep_cache_grow", "lk_rep_cache_insert"
      , "lk_expr_shift_loose_bvars_core", "lk_expr_lift_loose_bvars"
      , "lk_expr_instantiate_from", "lk_expr_instantiate_core"
      , "lk_expr_instantiate", "lk_expr_instantiate_rev", "lk_expr_instantiate1"
      , "lk_expr_cheap_beta_reduce" ] := rfl
  rw [hEq]; decide

private theorem sfPolyInstExtraSpecs_nodup_p :
    (sfPolyInstExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfPolyInstExtraSpecs.map SpecEntry.name =
      [ "lk_level_lookup_param", "lk_level_mk_max", "lk_level_mk_imax"
      , "lk_level_instantiate", "lk_level_list_instantiate", "lk_expr_instantiate_lparams"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine" ] := rfl
  rw [hEq]; decide

private theorem lkSfEnvFindRtLocalSpec_mono_p : SpecMono lkSfEnvFindRtLocalSpec := by
  rintro ⟨rt, pool, envP, nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases h0 : envP = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨es, cap, R, hm, hbr⟩; refine ⟨es, cap, R, hm, ?_⟩
    by_cases hne : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hne] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, hQ⟩
      refine ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, ?_⟩
      cases hfl : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat <;> (rw [hfl] at hQ; exact himp _ _ hQ)
    · rw [ite_eq_right hne] at hbr ⊢; exact himp _ _ hbr

private theorem lkTcIsDeltaSpec_mono_p {SF : Spec t4 t1} (hSF : SpecMono SF) :
    SpecMono (lkTcIsDeltaSpec SF) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkTcIsDeltaSpec] at h ⊢
  refine lkCps_mono lkExprGetAppFnSpec_mono h fun (f, ()) _ h1 => ?_
  refine lkCps_mono lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right ht] at h2 ⊢; rcases h2 with ⟨st, envP, R1, hm1, h3⟩
    refine ⟨st, envP, R1, hm1, ?_⟩
    by_cases he : envP = 0#64
    · rw [ite_eq_left he] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right he] at h3 ⊢; rcases h3 with ⟨rt, pool, R2, hm2, h4⟩
      refine ⟨rt, pool, R2, hm2, ?_⟩
      refine lkCps_mono lkCtorGetSpec_mono h4 fun (nm, ()) _ h5 => ?_
      refine lkCps_mono hSF h5 fun (ci, ()) _ h6 => ?_; dsimp only at h6 ⊢
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h6 ⊢; exact himp _ _ h6
      · rw [ite_eq_right hci] at h6 ⊢
        refine lkCps_mono lkCinfoHasValueSpec_mono h6 fun (hv, ()) _ h7 => ?_; dsimp only at h7 ⊢
        by_cases hhv : hv = 0#32
        · rw [ite_eq_left hhv] at h7 ⊢; exact himp _ _ h7
        · rw [ite_eq_right hhv] at h7 ⊢
          refine lkCps_mono lkCtorGetSpec_mono h7 fun (us, ()) _ h8 => ?_
          refine lkCps_mono lkListLengthSpec_mono h8 fun (ul, ()) _ h9 => ?_
          refine lkCps_mono lkCinfoNumLParamsSpec_mono h9 fun (nl, ()) _ h10 => ?_
          dsimp only at h10 ⊢
          by_cases hne : ul ≠ nl
          · rw [ite_eq_left hne] at h10 ⊢; exact himp _ _ h10
          · rw [ite_eq_right hne] at h10 ⊢; exact himp _ _ h10

private theorem lkExprMapFindRcLiveSpec_mono_p : SpecMono lkExprMapFindRcLiveSpec := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
      hwf, hm0, hmR, hk, hSlots, hQ⟩ himp
  exact ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hm0, hmR, hk, hSlots, fun r regs' m' hg hm' hr => himp _ _ (hQ r regs' m' hg hm' hr)⟩

private theorem lkExprMapInsertAfterRcLiveSpec_mono_p {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) {rt pool p key val m Q1 Q2}
    (h : lkExprMapInsertAfterRcLiveSpec SDec rt pool p key val m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMapInsertAfterRcLiveSpec SDec rt pool p key val m Q2 := by
  rcases h with ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R,
    mR, hwf, hcap, hent, hes, hlt, hm1, hmR, hk, hSlots, hOom, hEmp, hUpd⟩
  exact ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hcap, hent, hes, hlt, hm1, hmR, hk, hSlots,
    fun regs' m' hg hm' => himp _ _ (hOom regs' m' hg hm'),
    fun dst hdst regs' m2 hs hg hm2 =>
      lkCps_mono lkIncSpec_mono (hEmp dst hdst regs' m2 hs hg hm2) fun () m3 ⟨R3, hm3, hI2⟩ =>
        ⟨R3, hm3, lkCps_mono lkIncSpec_mono hI2 fun () m4 ⟨R4, hm4, hFin⟩ =>
          ⟨R4, hm4, fun m5 hm5 => himp _ _ (hFin m5 hm5)⟩⟩,
    fun dst hdst regs' m2 hs hkh heq hg hm2 =>
      lkCps_mono lkIncSpec_mono (hUpd dst hdst regs' m2 hs hkh heq hg hm2)
        fun () m3 ⟨R3, hm3, hD⟩ =>
          ⟨R3, hm3, fun m4 hm4 => lkCps_mono hDecM (hD m4 hm4) fun _ m5 hq => himp _ _ hq⟩⟩

private theorem lkExprMapInsertRcLiveSpec_mono_p {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) : SpecMono (lkExprMapInsertRcLiveSpec SDec) := by
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m Q1 Q2 _ _ ⟨entries, cap, len, R0, hm0, hbr⟩ himp
  refine ⟨entries, cap, len, R0, hm0, ?_⟩
  by_cases hc0 : cap = 0#64
  · rw [ite_eq_left hc0] at hbr ⊢
    refine lkCps_mono lkExprMapRehashRcSpec_mono hbr fun (ok, ()) m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hok : ok = 0#64
    · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hok] at h1 ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_p hDecM h1 himp
  · rw [ite_eq_right hc0] at hbr ⊢
    by_cases hgr : cap.ult ((len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr] at hbr ⊢
      refine lkCps_mono lkExprMapRehashRcSpec_mono hbr fun (ok, ()) m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hok : ok = 0#64
      · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
      · rw [ite_eq_right hok] at h1 ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_p hDecM h1 himp
    · rw [ite_eq_right hgr] at hbr ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_p hDecM hbr himp

private theorem lkExprInstantiateLParamsPinRcSpec_mono_p :
    SpecMono lkExprInstantiateLParamsPinRcSpec := by
  rintro ⟨rt, pool, ep, psp, vsp, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, F, e, lps, lvs, hFr, hSt, he, hps, hvs, hred, hdb, hm, hQ⟩ himp
  exact ⟨M, H, R, ext, F, e, lps, lvs, hFr, hSt, he, hps, hvs, hred, hdb, hm,
    fun r H' m' hP hS hm' hr => himp _ _ (hQ r H' m' hP hS hm' hr)⟩

private theorem lkTcUnfoldCoreLiveSpec_mono_p {SDelta : Spec t2 t1} {SMapFind : Spec t4 t1}
    {SInstLp : Spec t5 t1} {SMapIns : Spec t5 [i32]} {SDec : Spec t2 [i32]}
    (hDeltaM : SpecMono SDelta) (hMapFindM : SpecMono SMapFind) (hInstLpM : SpecMono SInstLp)
    (hMapInsM : SpecMono SMapIns) (hDecM : SpecMono SDec) :
    SpecMono (lkTcUnfoldCoreLiveSpec SDelta SMapFind SInstLp SMapIns SDec) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkTcUnfoldCoreLiveSpec] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) _ h1 => ?_; dsimp only at h1 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right ht] at h1 ⊢
    refine lkCps_mono hDeltaM h1 fun (ci, ()) _ h2 => ?_; dsimp only at h2 ⊢
    by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right hci] at h2 ⊢; rcases h2 with ⟨st, rt, pool, R, hm, h3⟩
      refine ⟨st, rt, pool, R, hm, lkCps_mono lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_⟩
      dsimp only at h4 ⊢
      by_cases hsc : (us &&& 1#64) = 0#64
      · rw [ite_eq_left hsc] at h4 ⊢
        refine lkCps_mono lkTcSyncEnvSpec_mono h4 fun () _ h4' => ?_
        refine lkCps_mono hMapFindM h4' fun (hit, ()) _ h5 => ?_; dsimp only at h5 ⊢
        by_cases h2 : hit = 2#64
        · rw [ite_eq_left h2] at h5 ⊢
          exact lkCps_mono lkTcSetErrSpec_mono h5 fun () _ hQ => himp _ _ hQ
        · rw [ite_eq_right h2] at h5 ⊢
          by_cases hne0 : hit ≠ 0#64
          · rw [ite_eq_left hne0] at h5 ⊢
            exact lkCps_mono lkIncSpec_mono h5 fun () _ hQ => himp _ _ hQ
          · rw [ite_eq_right hne0] at h5 ⊢
            refine lkCps_mono lkCinfoValueOrNullSpec_mono h5 fun (val, ()) _ h6 => ?_
            refine lkCps_mono (lkCinfoCValFieldSpec_mono 1) h6 fun (lps, ()) _ h7 => ?_
            refine lkCps_mono hInstLpM h7 fun (res, ()) _ h8 => ?_; dsimp only at h8 ⊢
            by_cases hr0 : res = 0#64
            · rw [ite_eq_left hr0] at h8 ⊢
              exact lkCps_mono lkTcSetErrSpec_mono h8 fun () _ hQ => himp _ _ hQ
            · rw [ite_eq_right hr0] at h8 ⊢
              refine lkCps_mono hMapInsM h8 fun (ins, ()) _ h9 => ?_; dsimp only at h9 ⊢
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2] at h9 ⊢
                exact lkCps_mono hDecM h9 fun _ _ h10 =>
                  lkCps_mono lkTcSetErrSpec_mono h10 fun () _ hQ => himp _ _ hQ
              · rw [ite_eq_right hi2] at h9 ⊢; exact himp _ _ h9
      · rw [ite_eq_right hsc] at h4 ⊢
        exact lkCps_mono lkCinfoValueOrNullSpec_mono h4 fun (val, ()) _ h5 =>
          lkCps_mono lkIncSpec_mono h5 fun () _ hQ => himp _ _ hQ

private theorem sfPolyInstExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfPolyInstCompiledEnv Ψ) Ψ
      sfPolyInstExtraFns sfPolyInstExtraSpecs := by
  let Γ := sfPolyInstCompiledEnv Ψ
  have hLFull : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfFullCompiledTcEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLExpr : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfAlgExprCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLFull (fun xs m Q X hs => Or.inr (Or.inl (Or.inl (Or.inr (h xs m Q X hs)))))
  have hLUni : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLExpr (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLUni (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfUnifiedExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLUni (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExExpr : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgExprExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h => hLExpr (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExP : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfPolyInstExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_p
  obtain ⟨hsatFull, _⟩ := sat_append_split_p hSatCoreAll
  obtain ⟨hF0, _⟩ := sat_append_split_p hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_p hF0
  obtain ⟨hF2, _⟩ := sat_append_split_p hF1
  obtain ⟨hsatCore, _⟩ := sat_append_split_p hF2
  obtain ⟨hC0, hsatStrUp⟩ := sat_append_split_p hsatCore
  obtain ⟨hC1, hsatExpr⟩ := sat_append_split_p hC0
  obtain ⟨hC2, hsatNl⟩ := sat_append_split_p hC1
  obtain ⟨hsatMh, hsatObj⟩ := sat_append_split_p hC2
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_p
  obtain ⟨hT0, hsatSt⟩ := sat_append_split_p hSatTcAll
  obtain ⟨hT1, _⟩ := sat_append_split_p hT0
  obtain ⟨hT2, _⟩ := sat_append_split_p hT1
  obtain ⟨hsatEnv, _⟩ := sat_append_split_p hT2
  obtain ⟨hE0, _⟩ := sat_append_split_p hsatEnv
  obtain ⟨hE1, _⟩ := sat_append_split_p hE0
  obtain ⟨hE2, _⟩ := sat_append_split_p hE1
  obtain ⟨_, hsatDecl⟩ := sat_append_split_p hE2
  have hSatExLow := Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_p Ψ)
  have hSatExU := Env.Sat.ofTable_self (sfUnifiedExtraSpecs_nodup_p Ψ)
  have hSatExExpr := Env.Sat.ofTable_self sfAlgExprExtraSpecs_nodup_p
  have hSatExP := Env.Sat.ofTable_self sfPolyInstExtraSpecs_nodup_p
  -- Core & Runtime callees
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hLCore (has_of_sat_mem_p hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_p mheapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec := hLCore (has_of_sat_mem_p hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_p mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hLCore (has_of_sat_mem_p hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_p mheapSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hLCore lkUnivRtCoreEnv_specs.tag_has
  have hInc : Γ.Has "lk_inc" lkIncSpec := hLCore lkUnivRtCoreEnv_specs.inc_has
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hLCore lkUnivRtCoreEnv_specs.ctorGet_has
  have hGetAppFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec :=
    hLCore lkUnivRtCoreEnv_specs.getAppFn_has
  have hGetAppN : Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec :=
    hLCore lkUnivRtCoreEnv_specs.exprGetAppNumArgs_has
  have hNEq : Γ.Has "lk_name_eq" lkNameEqSpec := hLCore lkUnivRtCoreEnv_specs.nameEq_has
  have hLEq : Γ.Has "lk_level_eq" lkLevelEqSpec := hLCore lkUnivRtCoreEnv_specs.levelEq_has
  have hLSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec :=
    hLCore (has_of_sat_mem_p hsatStrUp (by mem_spec_p lkCoreStrUpdatersSpecs))
  have hIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec :=
    hLCore (has_of_sat_mem_p hsatStrUp (by mem_spec_p lkCoreStrUpdatersSpecs))
  have hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    hLCore (has_of_sat_mem_p hsatStrUp (by mem_spec_p lkCoreStrUpdatersSpecs))
  have hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec :=
    hLCore (has_of_sat_mem_p hsatStrUp (by mem_spec_p lkCoreStrUpdatersSpecs))
  have hLHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    hLCore (has_of_sat_mem_p hsatNl (by mem_spec_p lkCoreNameLevelSpecs))
  have hHLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec :=
    hLCore (has_of_sat_mem_p hsatExpr (by mem_spec_p lkCoreExprReplaceSpecs))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    hLCore (has_of_sat_mem_p hsatExpr (by mem_spec_p lkCoreExprReplaceSpecs))
  have hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    hLCore (has_of_sat_mem_p hsatExpr (by mem_spec_p lkCoreExprReplaceSpecs))
  have hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    hLCore (has_of_sat_mem_p hsatExpr (by mem_spec_p lkCoreExprReplaceSpecs))
  -- TypeChecker State & Lower / AlgExpr exact-RC callees
  have hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec :=
    hLTc (has_of_sat_mem_p hsatSt (by mem_spec_p lkTcStateClosedSpecs))
  have hSyncEnv : Γ.Has "lk_tc_sync_env" lkTcSyncEnvSpec :=
    hLTc (has_of_sat_mem_p hsatSt (by mem_spec_p lkTcStateClosedSpecs))
  have hVAlloc : Γ.Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec :=
    hLTc (has_of_sat_mem_p hsatSt (by mem_spec_p lkTcStateClosedSpecs))
  have hVFree : Γ.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec :=
    hLTc (has_of_sat_mem_p hsatSt (by mem_spec_p lkTcStateClosedSpecs))
  have hVFill : Γ.Has "lk_tc_u64_vec_fill_rev" lkTcU64VecFillRevSpec :=
    hLTc (has_of_sat_mem_p hsatSt (by mem_spec_p lkTcStateClosedSpecs))
  have hCinfoVal : Γ.Has "lk_cinfo_value_or_null" lkCinfoValueOrNullSpec :=
    hLTc (has_of_sat_mem_p hsatDecl (by mem_spec_p lkEnvDeclFullSpecs))
  have hCinfoLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) :=
    hLTc (has_of_sat_mem_p hsatDecl (by mem_spec_p lkEnvDeclFullSpecs))
  have hDec : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (has_of_sat_mem_p hSatExLow (by mem_spec_p sfLowerExtraSpecs))
  have hCons : Γ.Has "lk_list_cons" lkListConsExtSpec :=
    hLExLow (has_of_sat_mem_p hSatExLow (by mem_spec_p sfLowerExtraSpecs))
  have hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec :=
    hLExLow (has_of_sat_mem_p hSatExLow (by mem_spec_p sfLowerExtraSpecs))
  have hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec :=
    hLExLow (has_of_sat_mem_p hSatExLow (by mem_spec_p sfLowerExtraSpecs))
  have hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec :=
    hLExLow (has_of_sat_mem_p hSatExLow (by mem_spec_p sfLowerExtraSpecs))
  have hIsDelta : Γ.Has "lk_tc_is_delta" (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) :=
    hLExLow (has_of_sat_mem_p hSatExLow (by mem_spec_p sfLowerExtraSpecs))
  have hRevApp : Γ.Has "lk_apply_rev_args" (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
    hLExLow (has_of_sat_mem_p hSatExLow (by mem_spec_p sfLowerExtraSpecs))
  have hMapFind : Γ.Has "lk_expr_map_find" lkExprMapFindRcLiveSpec :=
    hLExU (has_of_sat_mem_p hSatExU (by mem_spec_p sfUnifiedExtraSpecs))
  have hMapIns : Γ.Has "lk_expr_map_insert" (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec) :=
    hLExU (has_of_sat_mem_p hSatExU (by mem_spec_p sfUnifiedExtraSpecs))
  have hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hMkMaxR : Γ.Has "lk_level_mk_max_raw" (lkLevelMkBinExtSpec 2 2251#64) :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hMkIMaxR : Γ.Has "lk_level_mk_imax_raw" (lkLevelMkBinExtSpec 3 2267#64) :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32) :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32) :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  have hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec :=
    hLExExpr (has_of_sat_mem_p hSatExExpr (by mem_spec_p sfAlgExprExtraSpecs))
  -- Self-table exact-RC `LkHeapPin` polymorphic callees
  have hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamLiveSpec :=
    hLExP (has_of_sat_mem_p hSatExP (by mem_spec_p sfPolyInstExtraSpecs))
  have hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxPinRcSpec :=
    hLExP (has_of_sat_mem_p hSatExP (by mem_spec_p sfPolyInstExtraSpecs))
  have hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxPinRcSpec :=
    hLExP (has_of_sat_mem_p hSatExP (by mem_spec_p sfPolyInstExtraSpecs))
  have hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiatePinRcSpec :=
    hLExP (has_of_sat_mem_p hSatExP (by mem_spec_p sfPolyInstExtraSpecs))
  have hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiatePinRcSpec :=
    hLExP (has_of_sat_mem_p hSatExP (by mem_spec_p sfPolyInstExtraSpecs))
  have hInstLp : Γ.Has "lk_expr_instantiate_lparams" lkExprInstantiateLParamsPinRcSpec :=
    hLExP (has_of_sat_mem_p hSatExP (by mem_spec_p sfPolyInstExtraSpecs))
  have hUCore : Γ.Has "lk_tc_unfold_definition_core" SfPolyUnfoldCoreSpec :=
    hLExP (has_of_sat_mem_p hSatExP (by mem_spec_p sfPolyInstExtraSpecs))
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd_p (h xs m Q X hs)⟩
  have hDecM : SpecMono lkDecExtCoreSpec := fun _ _ _ _ _ _ h himp => lkDecExtCoreSpec_mono h himp
  have hUCoreM : SpecMono SfPolyUnfoldCoreSpec :=
    lkTcUnfoldCoreLiveSpec_mono_p (lkTcIsDeltaSpec_mono_p lkSfEnvFindRtLocalSpec_mono_p)
      lkExprMapFindRcLiveSpec_mono_p lkExprInstantiateLParamsPinRcSpec_mono_p
      (lkExprMapInsertRcLiveSpec_mono_p hDecM) hDecM
  have hRevAppM : SpecMono (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
    lkApplyRevArgsLiveSpec_mono (fun _ _ _ _ _ _ h himp => lkExprMkAppExtSpec_mono h himp)
  dsimp only [TableImplRoInd, sfPolyInstExtraFns, sfPolyInstCoreFns, sfPolyInstExtraSpecs,
    List.cons_append, List.nil_append, SpecEntry.eff]
  refine ⟨wpRow (lk_level_lookup_param_live_wp Γ hGet hNEq),
    wpRow (lk_level_mk_max_pin_wp Γ hInc hLEq hLSub hGOff hGLOff hMkMaxR),
    wpRow (lk_level_mk_imax_pin_wp Γ hInc hIsOne hNZ hMkMax hLEq hMkIMaxR),
    wpRow (lk_level_instantiate_pin_wp Γ hMalloc hRealloc hFree hTag hGet hInc hDec
      hLHP hLkP hMkSucc hMkMax hMkIMax),
    wpRow (lk_level_list_instantiate_pin_wp Γ hMalloc hFree hGet hInc hDec hCons hLvlInst),
    wpRow (lk_expr_instantiate_lparams_pin_wp Γ hMalloc hRealloc hFree hTag hInc hDec hGet hHLP
      hMkSort hMkConst hLvlInst hLvlListInst hUnsh hRepInit hRepLk hRepIns hRepDes
      hUpdApp hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj),
    wpRow (lk_tc_unfold_definition_core_live_wp Γ
      (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec)
      (lkTcIsDeltaSpec_mono_p lkSfEnvFindRtLocalSpec_mono_p)
      lkExprMapFindRcLiveSpec lkExprMapFindRcLiveSpec_mono_p
      lkExprInstantiateLParamsPinRcSpec lkExprInstantiateLParamsPinRcSpec_mono_p
      (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec) (lkExprMapInsertRcLiveSpec_mono_p hDecM)
      lkDecExtCoreSpec hDecM
      hTag hIsDelta hGet hSyncEnv hMapFind hSetErr hInc hCinfoVal hCinfoLps hInstLp
      hMapIns hDec),
    wpRow (lk_tc_unfold_definition_live_wp Γ SfPolyUnfoldCoreSpec hUCoreM lkDecExtCoreSpec hDecM
      (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) hRevAppM
      hTag hGetAppFn hUCore hGetAppN hVAlloc hVFill hSetErr hVFree hDec hRevApp),
    wpRow (lk_sf_tc_unfold_app_spine_wp Γ SfPolyUnfoldCoreSpec hUCoreM lkDecExtCoreSpec hDecM
      (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) hRevAppM
      hGetAppFn hUCore hGetAppN hVAlloc hVFill hSetErr hVFree hDec hRevApp),
    trivial⟩

public section

/-- **Closed Zero-Mock Compiled Soundness (`sfPolyInstCompiledEnv_sound`)**:
100% backed by the EXACT SAME `sfFullCompiledTcMod.fns` (`0` new fns, `0` mocks, `0` `Env.override`,
`0` `LkBaseWorld`!)! -/
theorem sfPolyInstCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfPolyInstCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfPolyInstCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hFull | hPoly
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM nm as bs xs m Q X hFull
    exact ⟨f, hf, hfn, has, hrs, wpRoInd_env_lift_p (sfFullCompiledTcEnv_sub_polyInst Ψ) hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_p (sfPolyInstExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hPoly
    exact ⟨f, sfPolyInstExtraFns_sub_sfFullCompiledTcMod f hf, hfn, has, hrs, hwp⟩

/-- **Closed `725`-Fn Master Soundness (`sfPolyInstMasterEnv_sound`)**:
EVERY call accepted by `sfPolyInstMasterEnv ro Ψ` is implemented by a real compiled function
`f ∈ sfMasterTcCbMod.fns` (the EXACT SAME `725`-unique-fn module, `0` mocks, `0` `Env.override`,
`0` externs, `0` exits, `0` `LkBaseWorld`!)! -/
theorem sfPolyInstMasterEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfPolyInstMasterEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfPolyInstMasterEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hMas | hPoly
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfMasterTcCbEnv_sound ro Ψ hΨM nm as bs xs m Q X hMas
    exact ⟨f, hf, hfn, has, hrs, wpRoInd_env_lift_p (sfMasterTcCbClosedEnv_sub_polyInst ro Ψ) hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_p (sfPolyInstExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hPoly
    exact ⟨f, sfPolyInstExtraFns_sub_sfMasterTcCbMod f hf, hfn, has, hrs,
      wpRoInd_env_lift_p (sfPolyInstCompiledEnv_sub_master ro Ψ hΨM) hwp⟩

end

/-! ## 3. Zero-Bridge Exact-RC Polymorphic Discharges on `SfStrictTcInvHAt` / `SfUnifiedTcInvAt` -/

private theorem rcAdd1_full_sum_p (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (if r = 0#64 then (fun p => R_loc p + rcFull R_env R p)
     else rcAdd1 (fun p => R_loc p + rcFull R_env R p) r) =
    (fun p => R_loc p + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
  funext p; by_cases hr : r = 0#64 <;> simp only [hr, ↓reduceIte, rcFull, rcAdd1]
  omega

private theorem sfPolyInst_lift_has {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hmem : ⟨nm, as, bs, S, false⟩ ∈ sfPolyInstExtraSpecs) :
    (sfPolyInstCompiledEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inr
    (has_of_sat_mem_p (Env.Sat.ofTable_self sfPolyInstExtraSpecs_nodup_p) hmem xs m Q X hs)

private theorem heapReach_mono_p {H H' : LkHeapMap} {S : BitVec 64 → Prop} (hle : H ⊆_heap H') :
    ∀ {p : BitVec 64}, HeapReach H S p → HeapReach H' S p := by
  intro p h; induction h with
  | root hr => exact TwoZoneReach.root hr
  | step _ he ih =>
    refine TwoZoneReach.step ih ?_
    rcases he with ⟨t, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · exact Or.inl ⟨t, objs, sc, lkTwoZoneCtor_mono hle.to_lkHeapMono hc, hmem⟩
    · refine Or.inr ⟨elems, ⟨ha.1, ha.2.1, ha.2.2.imp (fun ⟨e, hc, he, ht, hp⟩ => ?_) id⟩, hmem⟩
      obtain ⟨e', he', ht', _, hp'⟩ := hle.to_lkHeapMono _ e he
      exact ⟨e', hc, he', by rw [ht']; exact ht, hp'.trans hp⟩

public section

/-- **Exact-RC `LkHeapPin` Replacement for `SfStrictPolyInstBridge`** (replacing uninhabitable
legacy `LkBaseWorld` `lkExprInstantiateLParamsSpec` with real compiled exact-RC
`lkExprInstantiateLParamsPinRcSpec`, preserving `LkHeapPin`, `lkNameGenMem`, and `Fr.headPin`!). -/
@[expose] def SfStrictPolyInstPinBridge {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
  ∀ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    lkExprLevelsReduced eE → (∀ u ∈ us, u.DepthBounded) →
    (∀ r H' m', LkHeapPin H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    lkExprInstantiateLParamsPinRcSpec (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q
      (fun _ _ _ _ => False)

/-- **Exact-RC `LkHeapPin` Replacement for `SfUnifiedPolyInstBridge`** on `SfUnifiedTcInvAt`
(`0` `LkBaseWorld`, `0` `LkAllStuck`!). -/
@[expose] def SfUnifiedPolyInstPinBridge {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
  ∀ fvSt H R A F Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    lkExprLevelsReduced eE → (∀ u ∈ us, u.DepthBounded) →
    (∀ r H' m', LkHeapPin H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    lkExprInstantiateLParamsPinRcSpec (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q
      (fun _ _ _ _ => False)

/-- **Unconditional Exact-RC Discharge of `SfStrictPolyInstPinBridge`** (`0` extra hypotheses,
`0` `LkBaseWorld`, `0` `LkAllStuck`!) directly on `SfStrictTcInvHAt`! -/
theorem sfStrictPolyInstPinBridge_ok {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictPolyInstPinBridge cfg Ψ := by
  intro fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m Q hm he hlps hus hred hdb hQ
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hFr, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  refine ⟨cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p,
    allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, eE, lps0, us,
    hFr, hSt, he, hlps, hus, hred, hdb, hmTZ, fun r H' m' hPin hSt' hm' hr => ?_⟩
  have hSt'' : LkAlgRcState cfg.base.M H'
      (fun p => R_loc p + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    rw [← rcAdd1_full_sum_p R_loc cfg.R_env R r]; exact hSt'
  obtain ⟨hb', hPres⟩ := hRepack (if r = 0#64 then R else rcAdd1 R r) H' m' hPin.1.to_on hSt'' hm'
  exact hQ r H' m' hPin ⟨hb', fun h hh => hPres h (hp h hh)⟩ hr

/-- **Unconditional Exact-RC Discharge of `SfUnifiedPolyInstPinBridge`** (`0` extra hypotheses,
`0` `LkBaseWorld`, `0` `LkAllStuck`!) directly on `SfUnifiedTcInvAt`! -/
theorem sfUnifiedPolyInstPinBridge_ok {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfUnifiedPolyInstPinBridge cfg Ψ := by
  intro fvSt H R A F Δ lps k e eE lpsP lps0 usP us m Q hm he hlps hus hred hdb hQ
  rcases hm with ⟨hFrA, dyn, cs, R_pin, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hm0⟩
  let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
  let Grest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
      cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
      dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ
  let Frest : Mem 64 → Prop := Grest ⋆ cs.mem cfg.base.st ⋆ F
  have hFrExt : LkExtFramed (allocMapUnion cs.bufLive A) Frest :=
    sfu_extFramed (cfg := cfg) (G := Grest) hFrA hcs
  have hSt0 : LkAlgRcState cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) :=
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive⟩
  refine ⟨cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p,
    allocMapUnion cs.bufLive A, Frest, eE, lps0, us, hFrExt, hSt0, he, hlps, hus, hred, hdb,
    by dsimp only [Frest, Grest]; fperm hm0, fun r H' m' hPin hSt' hm' hr => ?_⟩
  rw [rcAdd1_full_sum_p R_loc cfg.R_env R r] at hSt'
  have hle := hPin.1
  have hcs' := sfUnifiedCachesWf_mono_on hnd (fun q hq => hRlive q (by
    unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega)) hle.to_on hcs
  have hch' := liveVLCtxChainWfCastB_mono_on hle.to_on (fun _ _ _ _ => trivial) trivial hch
  have hlp' := liveLpsIn_mono hle hlp
  have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun h => heapReach_mono_p hle h
  have hEnv' : ∀ mE, lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv mE →
      lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv mE := fun _ hE =>
    lkEnvLiveMemVerCov_mono_on hnd (fun q hq => hRlive q (by
      unfold rcSupp at hq ⊢; unfold rcFull; dsimp only [R_loc] at hq ⊢; omega)) hle.to_on hE
  have hm'U : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m' := by
    let GnoEnv : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F
    have h1 : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ GnoEnv) m' :=
      sep_mono (P := lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv)
        hEnv' (by dsimp only [Frest, Grest] at hm'; dsimp only [GnoEnv]; fperm hm')
    dsimp only [GnoEnv] at h1; fperm h1
  exact hQ r H' m' hPin ⟨hFrA, dyn, cs, R_pin, hdisj, hSt'.1, hSt'.2.1, hSt'.2.2.1, hSt'.2.2.2.1,
    hSt'.2.2.2.2.1, hSt'.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.2,
    hcs', hfl, hcompat, hndV, hch', hlp', hrlp', hm'U⟩ hr

/-- **Direct Zero-Bridge Polymorphic `lk_expr_instantiate_lparams` on `SfStrictTcInvHAt`** inside
`sfPolyInstCompiledEnv Ψ` (handles BOTH `0`-param fast path AND full polymorphic
`eE.structHasLevelParam = true ∧ lps0 ≠ [] ∧ us ≠ []` with exact-RC `LkHeapPin`!). -/
theorem sfPolyInst_exprInstLparams_strictAt_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m} {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (he : LiveExprIn H e eE) (hlps : LiveLpsIn H lpsP lps0) (hus : LiveLevelsIn H usP us)
    (hred : lkExprLevelsReduced eE) (hdb : ∀ u ∈ us, u.DepthBounded)
    (hQ : ∀ r H' m', LkHeapPin H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') :
    sfPolyInstCompiledEnv Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False) :=
  sfPolyInst_lift_has (by mem_spec_p sfPolyInstExtraSpecs) _ _ _ _
    (sfStrictPolyInstPinBridge_ok cfg Ψ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m Q
      hm he hlps hus hred hdb hQ)

/-- **Direct Zero-Bridge Polymorphic `lk_expr_instantiate_lparams` on `SfStrictTcInvHAt`** inside
closed `725`-fn **`sfPolyInstMasterEnv ro Ψ`**! -/
theorem sfPolyInst_exprInstLparams_strictAt_master_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {ro : RoState}
    {Ψ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m} {Q : Post t1}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (he : LiveExprIn H e eE) (hlps : LiveLpsIn H lpsP lps0) (hus : LiveLevelsIn H usP us)
    (hred : lkExprLevelsReduced eE) (hdb : ∀ u ∈ us, u.DepthBounded)
    (hQ : ∀ r H' m', LkHeapPin H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') :
    sfPolyInstMasterEnv ro Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False) :=
  sfPolyInstCompiledEnv_sub_master ro Ψ hΨM _ _ _ _ _ _ _
    (sfPolyInst_exprInstLparams_strictAt_ok hm he hlps hus hred hdb hQ)

/-- **Direct Zero-Bridge Polymorphic `lk_expr_instantiate_lparams` on `SfStrictTcInvH`** inside
closed `725`-fn `sfPolyInstMasterEnv ro Ψ`! -/
theorem sfPolyInst_exprInstLparams_strict_master_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {ro : RoState}
    {Ψ H Fr Δ lps k e eE lpsP lps0 usP us m} {Q : Post t1}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H e eE) (hlps : LiveLpsIn H lpsP lps0) (hus : LiveLevelsIn H usP us)
    (hred : lkExprLevelsReduced eE) (hdb : ∀ u ∈ us, u.DepthBounded)
    (hQ : ∀ r H' m', LkHeapPin H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') :
    sfPolyInstMasterEnv ro Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hmAt⟩ := hm
  exact sfPolyInst_exprInstLparams_strictAt_master_ok hΨM hmAt he hlps hus hred hdb
    fun r H' m' hPin hm' hr => hQ r H' m' hPin ⟨fvSt, _, hm'⟩ hr

/-- **`LkAllStuck` Upgrade (`LkHeapExt` + `BorrowStepH`)** of polymorphic
`lk_expr_instantiate_lparams` on `SfStrictTcInvH` inside `725`-fn `sfPolyInstMasterEnv ro Ψ`! -/
theorem sfPolyInst_exprInstLparams_strict_stuck_master_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {ro : RoState}
    {Ψ H S Fr Δ lps k e eE lpsP lps0 usP us m} {Q : Post t1}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hStuck : LkAllStuck H) (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H e eE) (hlps : LiveLpsIn H lpsP lps0) (hus : LiveLevelsIn H usP us)
    (hred : lkExprLevelsReduced eE) (hdb : ∀ u ∈ us, u.DepthBounded)
    (hQ : ∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') :
    sfPolyInstMasterEnv ro Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False) :=
  sfPolyInst_exprInstLparams_strict_master_ok hΨM hm he hlps hus hred hdb
    fun r H' m' hPin hm' hr =>
      hQ r H' m' (lkHeapExt_of_allStuck_pin hStuck hPin)
        (borrowStepH_of_allStuck_pin hStuck hPin) hm' hr

/-- **Direct Zero-Bridge Polymorphic `lk_expr_instantiate_lparams` on `SfUnifiedTcInvAt`** inside
closed `725`-fn `sfPolyInstMasterEnv ro Ψ`! -/
theorem sfPolyInst_exprInstLparams_unifiedAt_master_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {ro : RoState}
    {Ψ fvSt H R A F Δ lps k e eE lpsP lps0 usP us m} {Q : Post t1}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (he : LiveExprIn H e eE) (hlps : LiveLpsIn H lpsP lps0) (hus : LiveLevelsIn H usP us)
    (hred : lkExprLevelsReduced eE) (hdb : ∀ u ∈ us, u.DepthBounded)
    (hQ : ∀ r H' m', LkHeapPin H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') :
    sfPolyInstMasterEnv ro Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False) :=
  sfPolyInstCompiledEnv_sub_master ro Ψ hΨM _ _ _ _ _ _ _
    (sfPolyInst_lift_has (by mem_spec_p sfPolyInstExtraSpecs) _ _ _ _
      (sfUnifiedPolyInstPinBridge_ok cfg Ψ fvSt H R A F Δ lps k e eE lpsP lps0 usP us m Q
        hm he hlps hus hred hdb hQ))

/-- **Direct Real Compiled `lk_level_instantiate` on `SfStrictTcInvHAt`** inside closed `725`-fn
`sfPolyInstMasterEnv ro Ψ`! -/
theorem sfPolyInst_levelInst_strictAt_master_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {ro : RoState}
    {Ψ fvSt H R Fr Δ lps k u uL lpsP lps0 usP us m} {Q : Post t1}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hu : LiveLevelIn H u uL) (hlps : LiveLpsIn H lpsP lps0) (hus : LiveLevelsIn H usP us)
    (hdbU : uL.DepthBounded) (hredU : uL.IsReduced) (hdb : ∀ v ∈ us, v.DepthBounded)
    (hQ : ∀ r H' m', LkHeapPin H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (uL.substParams lps0 us) ∧
        (uL.substParams lps0 us).DepthBounded) → Q (r, ()) m') :
    sfPolyInstMasterEnv ro Ψ "lk_level_instantiate" t5 t1
      (cfg.base.rt, cfg.base.pool, u, lpsP, usP, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hFr, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  refine sfPolyInstCompiledEnv_sub_master ro Ψ hΨM _ _ _ _ _ _ _
    (sfPolyInst_lift_has (S := lkLevelInstantiatePinRcSpec) (by mem_spec_p sfPolyInstExtraSpecs)
      _ _ _ _ ⟨cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p,
        allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, uL, lps0, us,
        hFr, hSt, hu, hlps, hus, hdbU, hredU, hdb, hmTZ, fun r H' m' hPin hSt' hm' hr => ?_⟩)
  rw [rcAdd1_full_sum_p R_loc cfg.R_env R r] at hSt'
  obtain ⟨hb', hPres⟩ := hRepack (if r = 0#64 then R else rcAdd1 R r) H' m' hPin.1.to_on hSt' hm'
  exact hQ r H' m' hPin ⟨hb', fun h hh => hPres h (hp h hh)⟩ hr

/-- **Complete `18/18` Zero-Bridge WHNF Algebraic Bundle (`SfStrictWhnfPolyDischarged`)**:
upgrades `SfStrictWhnfAlgDischarged` onto `sfPolyInstCompiledEnv Ψ` by replacing the legacy
`SfStrictPolyInstBridge`-parameterized `exprInstLparams_ok` with unconditional exact-RC
polymorphic `sfPolyInst_exprInstLparams_strictAt_ok`! -/
structure SfStrictWhnfPolyDischarged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  base18 : SfStrictWhnfAlgDischarged cfg Ψ
  embed : EnvSub (sfFullCompiledTcEnv Ψ) (sfPolyInstCompiledEnv Ψ)
  exprInstLparams_poly_ok : ∀ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    lkExprLevelsReduced eE → (∀ u ∈ us, u.DepthBounded) →
    (∀ r H' m', LkHeapPin H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    sfPolyInstCompiledEnv Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False)

theorem sfStrict_whnfPolyDischarged_of_polyInst {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictWhnfPolyDischarged cfg Ψ where
  base18 := sfStrict_whnfAlgDischarged_of_fullCompiled cfg Ψ
  embed := sfFullCompiledTcEnv_sub_polyInst Ψ
  exprInstLparams_poly_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    sfPolyInst_exprInstLparams_strictAt_ok

end

/-! ## 4. Candid Mathematical Refutation (`→ False`) of Legacy `LkBaseWorld` Bridges -/

private theorem sep_l4_p {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ (B ⋆ C ⋆ D)) m := by fperm h

private theorem liveHeap_obj_hdr_sep_p {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (ho : H p = some o) :
    ∃ R, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R) m := by
  rcases hinv with ⟨F, hsep⟩
  obtain ⟨m1, m2, hu, hd, hcore, hF⟩ := sep_iff.mp hsep
  obtain ⟨F0, hF0⟩ := lkLiveHeapInvCore_obj_sep hcore ho
  have h1 : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap ⋆ F0) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, by unfold LkHeapObj.atPtr at hF0; fperm hF0, hF⟩
  exact ⟨o.pay.atPtr p o.cap ⋆ F0 ⋆ F, by fperm h1⟩

private theorem hdr_bytesRep_det_p {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  have hw : h1.toWord = h2.toWord :=
    Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))
  rw [← LeanObjHdr.fromWord_toWord h1, hw, LeanObjHdr.fromWord_toWord h2]

private theorem ctor_get0_val_eq_p {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (cell64 (p + 8#64) v1 ⋆ R1) m)
    (hm2 : (cell64 (p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3)) v2 ⋆ R2) m) :
    v1 = v2 := by
  have h0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
    rw [show ((0#32 : BitVec 32).setWidth 64 <<< 3) = 0#64 from by decide, BitVec.add_zero]
  rw [h0] at hm2
  exact Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

private theorem ctor_get1_val_eq_p {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (cell64 (p + 16#64) v1 ⋆ R1) m)
    (hm2 : (cell64 (p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3)) v2 ⋆ R2) m) :
    v1 = v2 := by
  have h1 : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h1] at hm2
  exact Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

public section

/-- **Candid Mathematical Obstruction 1 (`obstruct_legacy_lkBaseWorld_rcAdd1_false`):**
For ANY memory `m` containing a live polymorphic `.sort (.param u)` at `ep` (with parameter list
`[u]` at `lpsP` and level list `[.param u]` at `usP` sharing the level pointer `up`), ANY
satisfaction of legacy `LkBaseWorld`-based `lkExprInstantiateLParamsSpec` FORCES **`Q (ep, ()) m`**
at the **EXACT SAME UNCHANGED MEMORY `m`** (without incrementing `ep`'s RC word in `m`!)! -/
theorem obstruct_legacy_lkBaseWorld_rcAdd1_false {rt pool ep up np lpsP usP : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {u : LkName} {m : Mem 64}
    {Q : Post t1} {X : XPost}
    (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hmTZ : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (heC : LkTwoZoneCtor H LkPersistMap.empty ep 3 [up]
      (scalarToBytes i64 (LkExpr.sort (.param u)).data))
    (huC : LkTwoZoneCtor H LkPersistMap.empty up 4 [np] (scalarToBytes i64 (LkLevel.param u).data))
    (hlpsC : LkTwoZoneCtor H LkPersistMap.empty lpsP 1 [np, 1#64] [])
    (husC : LkTwoZoneCtor H LkPersistMap.empty usP 1 [up, 1#64] [])
    (hSpec : lkExprInstantiateLParamsSpec (rt, pool, ep, lpsP, usP, ()) m Q X) :
    Q (ep, ()) m := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hmTZ hcs0
  rcases hSpec with ⟨σ, W, L, E, s0, extW, e', lps', lvs', FW, hDetL, _, _, _, _,
    hRe, hRlps, hRlvs, hmW, hPost⟩
  -- 1. `expr_tag_ok` forces `e' = .sort u'`
  have hTagE : Core.ProofsCoreAlgCommon.lkExprTag e' = 3#32 := by
    have ht := E.expr_tag_ok hRe hmW
      (Q := fun (t, ()) _ => t = Core.ProofsCoreAlgCommon.lkExprTag e') (X := X) rfl
    dsimp only [lkObjTagSpec] at ht; rw [heC.2.1] at ht
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    rcases ht with ⟨hdrW, RW, hmHW, hEq⟩
    obtain ⟨hdr0, R0, htag0, _, _, hmH0⟩ := liveCtor_sep hinv heC
    have hh := hdr_bytesRep_det_p (sep_l4_p hmH0) hmHW; subst hh
    have ht3 : hdr0.tag.setWidth 32 = 3#32 := by
      apply BitVec.eq_of_toNat_eq; simp [htag0]
    exact hEq.symm.trans ht3
  have heSort : ∃ u', e' = .sort u' := by
    cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag] at hTagE; exact ⟨_, rfl⟩
  obtain ⟨u', rfl⟩ := heSort
  -- 2. `expr_sort_level_ok` forces `W.RealL s0 u' up`
  have hRu' : W.RealL s0 u' up := by
    have hg := E.expr_sort_level_ok hRe hmW (Q := fun (v, ()) _ => W.RealL s0 u' v) (X := X)
      fun _ h => h
    rcases hg with ⟨v, Rv, hmv, hvR⟩
    obtain ⟨F0, hF0⟩ := liveCtor_field_cell64 hinv heC (i := 0) (by simp)
    have hF0' : (cell64 (ep + 8#64) up ⋆ F0) m := by simpa [List.getElem_cons_zero] using hF0
    rw [ctor_get0_val_eq_p hF0' hmv]; exact hvR
  -- 3. `level_tag_ok` forces `u' = .param nm'`
  have hTagU : lkLevelTag u' = 4#32 := by
    have ht := L.level_tag_ok hRu' hmW (Q := fun (t, ()) _ => t = lkLevelTag u') (X := X) rfl
    dsimp only [lkObjTagSpec] at ht; rw [huC.2.1] at ht
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    rcases ht with ⟨hdrW, RW, hmHW, hEq⟩
    obtain ⟨hdr0, R0, htag0, _, _, hmH0⟩ := liveCtor_sep hinv huC
    have hh := hdr_bytesRep_det_p (sep_l4_p hmH0) hmHW; subst hh
    have ht4 : hdr0.tag.setWidth 32 = 4#32 := by
      apply BitVec.eq_of_toNat_eq; simp [htag0]
    exact hEq.symm.trans ht4
  have huParam : ∃ nm', u' = .param nm' := by
    cases u' <;> simp [lkLevelTag] at hTagU; exact ⟨_, rfl⟩
  obtain ⟨nm', rfl⟩ := huParam
  -- 4. `list_name_nil_iff` + `list_name_tl_ok` force `lps' = [nm1']`
  have hlpsNe : lps' ≠ [] := fun h => by
    have hsc := (L.list_name_nil_iff hRlps).mpr h; rw [hlpsC.2.1] at hsc; cases hsc
  cases lps' with
  | nil => exact absurd rfl hlpsNe
  | cons nm1' lpsTl =>
    have hlpsTlNil : lpsTl = [] := by
      have hg := L.list_name_tl_ok hRlps hmW (Q := fun (tp, ()) _ => W.RealNList s0 lpsTl tp)
        (X := X) fun _ h => h
      rcases hg with ⟨tp, Rtp, hmtp, htpR⟩
      obtain ⟨F1, hF1⟩ := liveCtor_field_cell64 hinv hlpsC (i := 1) (by simp)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF1
      have htp1 : tp = 1#64 := (ctor_get1_val_eq_p (by simpa using hF1) hmtp).symm
      rw [htp1] at htpR
      exact (L.list_name_nil_iff htpR).mp (by decide)
    subst hlpsTlNil
    -- 5. `list_level_nil_iff` + `list_level_hd_ok` + `list_level_tl_ok` force `lvs' = [v']`
    have hlvsNe : lvs' ≠ [] := fun h => by
      have hsc := (L.list_level_nil_iff hRlvs).mpr h; rw [husC.2.1] at hsc; cases hsc
    cases lvs' with
    | nil => exact absurd rfl hlvsNe
    | cons v' lvsTl =>
      have hlvsTlNil : lvsTl = [] := by
        have hg := L.list_level_tl_ok hRlvs hmW (Q := fun (tp, ()) _ => W.RealLList s0 lvsTl tp)
          (X := X) fun _ h => h
        rcases hg with ⟨tp, Rtp, hmtp, htpR⟩
        obtain ⟨F1, hF1⟩ := liveCtor_field_cell64 hinv husC (i := 1) (by simp)
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF1
        have htp1 : tp = 1#64 := (ctor_get1_val_eq_p (by simpa using hF1) hmtp).symm
        rw [htp1] at htpR
        exact (L.list_level_nil_iff htpR).mp (by decide)
      subst hlvsTlNil
      have hRv' : W.RealL s0 v' up := by
        have hg := L.list_level_hd_ok hRlvs hmW (Q := fun (vp, ()) _ => W.RealL s0 v' vp)
          (X := X) fun _ h => h
        rcases hg with ⟨vp, Rvp, hmvp, hvpR⟩
        obtain ⟨F0, hF0⟩ := liveCtor_field_cell64 hinv husC (i := 0) (by simp)
        have hF0' : (cell64 (usP + 8#64) up ⋆ F0) m := by simpa [List.getElem_cons_zero] using hF0
        rw [ctor_get0_val_eq_p hF0' hmvp]; exact hvpR
      have hvEq : v' = .param nm' := hDetL s0 up v' (.param nm') hRv' hRu'
      subst hvEq
      -- 6. For any `nm1' == nm'`, `instantiateLParamsPure [nm1'] [.param nm']` is identity!
      have hId : (LkExpr.sort (.param nm')).instantiateLParamsPure [nm1'] [.param nm'] =
          .sort (.param nm') := by
        unfold LkExpr.instantiateLParamsPure LkLevel.substParams lkLookupParam
        simp only [LkLevel.structHasParam, List.isEmpty_cons, Bool.false_eq_true, Bool.or_false]
        by_cases hnm : (nm1' == nm') = true
        · simp [hnm]
        · simp [Bool.eq_false_iff.mpr hnm, lkLookupParam]
      exact hPost ep s0 m (W.step_refl s0) hmW (Or.inr ⟨heC.1, hId.symm ▸ hRe⟩)

/-- **Candid Mathematical Obstruction 2 (`obstruct_legacy_sfStrictPolyInstBridge_false`):**
For ANY `cfg, Ψ` admitting a tight exact-RC (`o.hdr.rc = 1#32`, `R ep = 1`) `SfStrictTcInvHAt`
state realizing `.sort (.param u)` with `[u] ↦ [.param u]`, legacy
`UnivTcStrictBridgeWhnf.SfStrictPolyInstBridge cfg Ψ` is **PROVABLY FALSE (`→ False`)** — proving
mathematically why exact-RC `SfStrictPolyInstPinBridge` (`lkExprInstantiateLParamsPinRcSpec`) is
essential! -/
theorem obstruct_legacy_sfStrictPolyInstBridge_false {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {fvSt H R Fr Δ lps k ep up np lpsP usP u o m}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hH : H ep = some o) (hrc1 : o.hdr.rc = 1#32) (hR1 : R ep = 1)
    (heC : LkTwoZoneCtor H LkPersistMap.empty ep 3 [up]
      (scalarToBytes i64 (LkExpr.sort (.param u)).data))
    (huC : LkTwoZoneCtor H LkPersistMap.empty up 4 [np] (scalarToBytes i64 (LkLevel.param u).data))
    (hlpsC : LkTwoZoneCtor H LkPersistMap.empty lpsP 1 [np, 1#64] [])
    (husC : LkTwoZoneCtor H LkPersistMap.empty usP 1 [up, 1#64] [])
    (hnm : LiveNameIn H np u) :
    ¬ UnivTcStrictBridgeWhnf.SfStrictPolyInstBridge cfg Ψ := by
  intro hBr
  have huL : LiveLevelIn H up (.param u) := ⟨np, huC, hnm⟩
  have heL : LiveExprIn H ep (.sort (.param u)) :=
    ⟨up, heC, huL, by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hlpsL : LiveLpsIn H lpsP [u] := ⟨np, 1#64, hlpsC, hnm, rfl⟩
  have husL : LiveLevelsIn H usP [.param u] := ⟨up, 1#64, husC, huL, rfl⟩
  let Q0 : Post t1 := fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧
    SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' ∧
    (r ≠ 0#64 → LiveExprIn H' r ((LkExpr.sort (.param u)).instantiateLParamsPure [u] [.param u]))
  have hSpec := hBr fvSt H R Fr Δ lps k ep (.sort (.param u)) lpsP [u] usP [.param u] m Q0
    rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hm heL hlpsL husL
    fun r H' m' hle hm' hr => ⟨H', hle, hm', hr⟩
  obtain ⟨_, _, _, _, _, _, hSt0, hmTZ0, _⟩ := sfStrictBodyAt_unpack hm.1
  have hQep :=
    obstruct_legacy_lkBaseWorld_rcAdd1_false hSt0.2.2.2.2.2.1 hmTZ0 heC huC hlpsC husC hSpec
  rcases hQep with ⟨H', hle, hm', _⟩
  rw [ite_eq_right heC.1] at hm'
  obtain ⟨dyn', cs', R_pin', ngPfx', _, _, hSt', hmTZ', _⟩ := sfStrictBodyAt_unpack hm'.1
  obtain ⟨o', hH', _, _, _, _⟩ := hle ep o trivial hH
  have hinv0 := lkTwoZoneExt_to_liveHeapInv hmTZ0 hSt0.2.2.2.2.2.1
  have hinv' := lkTwoZoneExt_to_liveHeapInv hmTZ' hSt'.2.2.2.2.2.1
  obtain ⟨R0, hmH0⟩ := liveHeap_obj_hdr_sep_p hinv0 hH
  obtain ⟨R', hmH'⟩ := liveHeap_obj_hdr_sep_p hinv' hH'
  have hHdrEq := hdr_bytesRep_det_p hmH0 hmH'
  obtain ⟨addrs', _, _, hAcc'⟩ := hSt'.2.2.2.2.2.2.1
  have hrc' := hAcc' ep o' hH'
  rw [← hHdrEq, hrc1] at hrc'
  rcases hrc' with hStuck | ⟨hleRc, _, _⟩
  · exact absurd hStuck (by decide)
  · dsimp only [rcFull, rcAdd1] at hleRc
    rw [ite_eq_left rfl, hR1] at hleRc
    change _ ≤ (1#32 : BitVec 32).toNat at hleRc
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    omega

/-- **Candid Mathematical Obstruction 3 (`obstruct_legacy_sfUnifiedPolyInstBridge_false`):**
Same refutation for legacy `UnivTcCicUnifiedWpUnfold.SfUnifiedPolyInstBridge cfg Ψ` whenever
`lkenv` has a polymorphic definition whose value is `.sort (.param u)` with tight `o.hdr.rc = 1#32`
and `R valp = 1` (or `cfg.R_env valp = 1`)! -/
theorem obstruct_legacy_sfUnifiedPolyInstBridge_false {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {fvSt H R A F Δ lps k valp up np clp usp u o m}
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hDef : ∃ nm dv, lkenv.find? nm = some (.defnInfo dv) ∧
      dv.value = .sort (.param u) ∧ dv.toConstantVal.levelParams = [u])
    (hH : H valp = some o) (hrc1 : o.hdr.rc = 1#32) (hRsum : cfg.R_env valp + R valp ≥ 1)
    (heC : LkTwoZoneCtor H LkPersistMap.empty valp 3 [up]
      (scalarToBytes i64 (LkExpr.sort (.param u)).data))
    (huC : LkTwoZoneCtor H LkPersistMap.empty up 4 [np] (scalarToBytes i64 (LkLevel.param u).data))
    (hlpsC : LkTwoZoneCtor H LkPersistMap.empty clp 1 [np, 1#64] [])
    (husC : LkTwoZoneCtor H LkPersistMap.empty usp 1 [up, 1#64] [])
    (hnm : LiveNameIn H np u) :
    ¬ SfUnifiedPolyInstBridge cfg Ψ := by
  intro hBr
  have huL : LiveLevelIn H up (.param u) := ⟨np, huC, hnm⟩
  have heL : LiveExprIn H valp (.sort (.param u)) :=
    ⟨up, heC, huL, by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hlpsL : LiveLpsIn H clp [u] := ⟨np, 1#64, hlpsC, hnm, rfl⟩
  have husL : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty)
      [.param u] usp := ⟨up, 1#64, husC, huL, rfl⟩
  let Q0 : Post t1 := fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧
    SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' ∧
    (r ≠ 0#64 → LiveExprIn H' r ((LkExpr.sort (.param u)).instantiateLParamsPure [u] [.param u]))
  have hSpec := hBr fvSt H R A F Δ lps k valp clp usp (.sort (.param u)) [u] [.param u] m Q0
    rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hDef heL hlpsL husL hm
    fun r H' m' hle hm' hr => ⟨H', hle, hm', hr⟩
  have hinv0 := hm.to_liveHeapInv
  rcases hm with ⟨_, dyn, cs, _, _, _, _, _, _, _, hcs0, _, _, _, _, _, _, _, _, _, hm0⟩
  have hm0_tz : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F)) m := by fperm hm0
  have hQval := obstruct_legacy_lkBaseWorld_rcAdd1_false hcs0 hm0_tz heC huC hlpsC husC hSpec
  rcases hQval with ⟨H', hle, hm', _⟩
  rw [ite_eq_right heC.1] at hm'
  have hinv' := hm'.to_liveHeapInv
  rcases hm' with ⟨_, _, _, _, _, _, _, _, _, _, _, hrc', _, _, _, _, _, _, _, _, _⟩
  obtain ⟨o', hH', _, _, _, _⟩ := hle valp o trivial hH
  obtain ⟨R0, hmH0⟩ := liveHeap_obj_hdr_sep_p hinv0 hH
  obtain ⟨R', hmH'⟩ := liveHeap_obj_hdr_sep_p hinv' hH'
  have hHdrEq := hdr_bytesRep_det_p hmH0 hmH'
  obtain ⟨addrs', _, _, hAcc'⟩ := hrc'
  have hrcV := hAcc' valp o' hH'
  rw [← hHdrEq, hrc1] at hrcV
  rcases hrcV with hStuck | ⟨hleRc, _, _⟩
  · exact absurd hStuck (by decide)
  · dsimp only [rcFull, rcAdd1] at hleRc
    rw [ite_eq_left rfl] at hleRc
    change _ ≤ (1#32 : BitVec 32).toNat at hleRc
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    omega

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfPolyUnfoldCoreSpec
#assert_std3 SfPolyUnfoldDefPlainSpec
#assert_std3 SfPolyUnfoldAppSpineSpec
#assert_std3 sfPolyInstCoreFns
#assert_std3 sfPolyInstExtraFns
#assert_std3 sfPolyInstExtraSpecs
#assert_std3 sfPolyInstCompiledEnv
#assert_std3 sfPolyInstMasterEnv
#assert_std3 sfPolyInstCoreFns_sub_lkSfFullMod
#assert_std3 sfPolyInstExtraFns_sub_sfFullCompiledTcMod
#assert_std3 sfPolyInstExtraFns_sub_sfMasterTcCbMod
#assert_std3 sfFullCompiledTcEnv_sub_polyInst
#assert_std3 sfMasterTcCbClosedEnv_sub_polyInst
#assert_std3 sfPolyInstCompiledEnv_sub_master
#assert_std3 sfPolyInstCompiledEnv_sound
#assert_std3 sfPolyInstMasterEnv_sound
#assert_std3 SfStrictPolyInstPinBridge
#assert_std3 SfUnifiedPolyInstPinBridge
#assert_std3 sfStrictPolyInstPinBridge_ok
#assert_std3 sfUnifiedPolyInstPinBridge_ok
#assert_std3 sfPolyInst_exprInstLparams_strictAt_ok
#assert_std3 sfPolyInst_exprInstLparams_strictAt_master_ok
#assert_std3 sfPolyInst_exprInstLparams_strict_master_ok
#assert_std3 sfPolyInst_exprInstLparams_strict_stuck_master_ok
#assert_std3 sfPolyInst_exprInstLparams_unifiedAt_master_ok
#assert_std3 sfPolyInst_levelInst_strictAt_master_ok
#assert_std3 SfStrictWhnfPolyDischarged
#assert_std3 sfStrict_whnfPolyDischarged_of_polyInst
#assert_std3 obstruct_legacy_lkBaseWorld_rcAdd1_false
#assert_std3 obstruct_legacy_sfStrictPolyInstBridge_false
#assert_std3 obstruct_legacy_sfUnifiedPolyInstBridge_false

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
