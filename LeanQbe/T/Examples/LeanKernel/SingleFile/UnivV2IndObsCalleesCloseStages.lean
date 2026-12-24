/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Callees Close — Stage-1, Stage-3Closed, & Pass-5 Compiled Callee Discharges
(`SingleFile/UnivV2IndObsCalleesCloseStages`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Stage-1 Compiled Callee Discharge (`v2Obs_stage1Callees_of_canon`):**
   discharges ALL `26` L1/L2/`sfV2IndPreFns` compiled callee obligations (+ `2` env properties
   `PostMono`/`All` = `28` conjuncts) of `V2IndObsStage1Callees` (including
   `lk_v2_ind_check_type` BOTH specs,
   `lk_v2_ind_tc_{check,whnf,ensure_sort}` BOTH specs, `lk_env_contains`, value-preserving
   `lk_mk_rec_name`, `lk_expr_check_structural`, `lk_expr_has_loose_bvars`,
   `lk_v2_ind_check_no_mvar_fvar`, `lk_level_lparams_to_levels`, `lk_v2_ind_mk_local_for`,
   `lk_expr_instantiate1`, `lk_level_is_never_zero`, `lk_expr_mk_const`,
   `v2ObsMkLocalForValSpec`, `v2ObsWhnfEasySpec`, and `v2ObsEnsureSortEasySpec`), leaving ONLY
   the semantic TC family (`V2IndObsTcFamily`), `TrExprCohSub`, `lctxOk`, and
   `lk_sf_v2_alloc_tc`/`lk_sf_v2_free_tc` `invH` bridge!
2. **Stage-3Closed Compiled Callee Discharge (`v2Obs_stage3ClosedCallees_of_canon`):**
   plugs MR 189's `13/13` `V2IndObsPosHelperCallees` + `v2Obs_stage1Callees_of_canon` + ALL
   compiled Stage-3 callees (`lk_v2_ind_check_ctors` BOTH, `lk_v2_ind_tc_infer` BOTH,
   `lk_v2_ind_tc_is_def_eq`, `lk_v2_ind_check_positivity` BOTH, `lk_expr_eqv`,
   `lk_level_is_geq` BOTH, `lk_level_normalizes_to_zero`, `lk_cval_mk`, `lk_ax_val_mk`,
   `lk_cinfo_mk_ax`, `lk_env_add_const`, `lk_env_erase`, `lk_lctx_get_type`,
   `lk_ctor_decl_{name,type}`) AND BOTH table-aligned compiled env mutators (`hAddAl` + `hErAl`
   using `lkenv.find? lkIt.name = none` from `v2Stage1CheckOk`!)!
3. **Pass-5 Compiled Callee Discharge (`v2Obs_pass5Callees_of_canon`):**
   plugs `22/22` `V2IndObsStage4Callees` (`v2Obs_stage4Callees_of_canon`) + ALL `18` compiled
   Pass-5 callees (`lk_v2_ind_declare_rec`, `lk_list_cons` BOTH, `lk_v2_ind_dec_arr`,
   `lk_rec_val_mk`, MR 189 `v2ObsRecValFinishSpec`, `lk_cinfo_mk_rec`, `lk_expr_instantiate1`,
   `v2ObsMkAppNValSpec`, `lk_v2_ind_mk_short_{name,str}`, `lk_expr_mk_sort`, `lk_expr_mk_app`,
   `v2ObsPass5WhnfSpec`, `v2ObsMkLocalForValSpec`, `v2ObsLctxMkCdeclValSpec`,
   `v2ObsLctxMkPiValSpec`, and `v2ObsInferImplicitSpec`), leaving ONLY `v2ObsBuildRuleSpec`
   and `v2ObsBuildMinorSpec`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2 Core.Cert
open Core.FullCert
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase
open UnivTcFullCicBase (TcInferPreCastB TrExprCohSub LkExprLevelsBound lkExprLC)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivTcCicRuntimeWp (lkUnivRtCoreEnv lkUnivRtCoreSpecsTable lkUnivRtCoreExtraSpecs)
open UnivTcCicEnvWpCompiled (sfLowerBaseEnv)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivMpzBoundLeLvlGeq (lkLevelIsGeqLeSpec)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLeExtraSpecs sfMpzBoundLe_lift_extra
  sfMpzBoundLe_lift_asm)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsStage1 UnivV2IndObsStage3Base UnivV2IndObsStage3Walk
open UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Main UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsDischargePos UnivV2IndObsDischargePass5Base UnivV2IndObsDischargeTop
open UnivV2SoundStepLeafCloseInd
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsFullyClosedTcEasy
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsCalleesCloseStages leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Private Helpers: L1 & `sfMpzBoundLeCompiledEnv` Lifting to `sfV2IndCanonPreEnv` -/

private theorem st_l1_to_base {ro : RoState} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) : (sfV2IndL1L2Base ro).Has nm S := by
  intro xs m Q X hs
  have h0 := hHas xs m Q X hs
  have hBoth : nm ∈ lkSfRtLiveMod.fns.map Fn.name ∧
      sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
    unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
    have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns
      nm as bs xs m Q X (fun _ _ _ _ => False) h0
    have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
        (fns.map Fn.name) := by
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
    exact ⟨hDom nm as bs xs m Q _ h1, h1⟩
  exact Or.inl hBoth

private theorem st_lift_l1_to_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
  fun xs m Q X hs =>
    sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X
      (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X (st_l1_to_base hHas xs m Q X hs))

private theorem st_sfCanonΓL1_has_reachL1_sig (ro : RoState) {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hSig : (sfTcReachL1Fns.map Fn.sig).contains (nm, as, bs) = true)
    (hHas : (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has nm S) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S := by
  intro xs m Q X hs
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
  cases f with
  | mk fn fa fr fb =>
    dsimp only [Fn.sig] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
      (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf (hHas xs m Q X hs)

private theorem st_sfCanonΓL1_xFree (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

private theorem st_sat_append_split {Γ : Env} {l1 l2 : List SpecEntry}
    (h : Γ.Sat (l1 ++ l2)) : Γ.Sat l1 ∧ Γ.Sat l2 :=
  ⟨fun e he => h e (List.mem_append_left l2 he), fun e he => h e (List.mem_append_right l1 he)⟩

private theorem st_sfCanonΓL1_has_level_is_never_zero (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec := by
  have hSig : (sfTcReachL1Fns.map Fn.sig).contains
      ("lk_level_is_never_zero", [i64, i64], [i32]) = true := by t_kernel_rfl
  have hnd : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
    have h1 : (lkCoreFullCertSpecs.map SpecEntry.name).Nodup := lkCoreFullCertSpecs_nodup
    have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by
      change (["lk_nat_size_in_bytes", "lk_nat_to_u64_sat"] : List Sym).Nodup; decide
    have hdisj : ∀ nm ∈ lkCoreFullCertSpecs.map SpecEntry.name,
        nm ∉ lkUnivRtCoreExtraSpecs.map SpecEntry.name := by
      intro nm hmem hin
      have hin' : nm = "lk_nat_size_in_bytes" ∨ nm = "lk_nat_to_u64_sat" := by
        simpa [lkUnivRtCoreExtraSpecs] using hin
      rcases hin' with rfl | rfl
      · exact absurd hmem (by decide)
      · exact absurd hmem (by decide)
    rw [lkUnivRtCoreSpecsTable, List.map_append]
    exact List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hsatUniv : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable := Env.Sat.ofTable_self hnd
  obtain ⟨hsatFull, _⟩ := st_sat_append_split hsatUniv
  obtain ⟨hF0, _⟩ := st_sat_append_split hsatFull
  obtain ⟨hF1, _⟩ := st_sat_append_split hF0
  obtain ⟨hF2, _⟩ := st_sat_append_split hF1
  obtain ⟨hsatCore, _⟩ := st_sat_append_split hF2
  obtain ⟨_, hsatStr⟩ := st_sat_append_split hsatCore
  have hIn : (⟨"lk_level_is_never_zero", [i64, i64], [i32], lkLevelIsNeverZeroSpec, false⟩ :
      SpecEntry) ∈ lkCoreStrUpdatersSpecs := by
    dsimp only [lkCoreStrUpdatersSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hCoreHas : lkUnivRtCoreEnv.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    Env.Sat.has_of_noExit_false hsatStr hIn rfl
  exact st_sfCanonΓL1_has_reachL1_sig ro hSig (sfMpzBoundLe_lift_asm fun xs m Q X hs =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hCoreHas xs m Q X hs))))))

private theorem st_sfCanonΓL1_has_level_norm_zero (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec :=
  st_sfCanonΓL1_has_reachL1_sig ro (by t_kernel_rfl)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hRtCore.normZero_has)

private theorem st_sfCanonΓL1_has_expr_eqv_heap (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" lkExprEqvHeapSpec :=
  st_sfCanonΓL1_has_reachL1_sig ro (by t_kernel_rfl)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hExprEqvHeap)

private theorem st_sfCanonΓL1_has_level_is_geq_le (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_is_geq" lkLevelIsGeqLeSpec := by
  refine st_sfCanonΓL1_has_reachL1_sig ro (by t_kernel_rfl)
    (sfMpzBoundLe_lift_extra (nm := "lk_level_is_geq") (as := [i64, i64, i64, i64])
      (bs := [i32]) (S := lkLevelIsGeqLeSpec) ?_)
  dsimp only [sfMpzBoundLeExtraSpecs]
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

/-! ## 1. Compiled Stage-1 Callee Discharge (`v2Obs_stage1Callees_of_canon`) -/

public section

/-- **Compiled Stage-1 Callee Discharge (`v2Obs_stage1Callees_of_canon`):**
discharges ALL `26` L1/L2/`sfV2IndPreFns` compiled callee obligations (+ `2` env properties
`PostMono`/`All` = `28` conjuncts, including `v2ObsMkLocalForValSpec`, `v2ObsWhnfEasySpec`, and
`v2ObsEnsureSortEasySpec`) of `V2IndObsStage1Callees` directly on
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with ZERO extern hypotheses,
leaving ONLY the semantic TC family (`hTcFam`), `TrExprCohSub` (`hCoh`), `lctxOk` invariants
(`hLctxEmpty`, `hLctxMono`, `hMkLocalFresh`), and `lk_sf_v2_alloc_tc`/`lk_sf_v2_free_tc` `invH`
bridge (`hAllocBr`)! -/
theorem v2Obs_stage1Callees_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {rt pool : BitVec 64} {lps : List LkName}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    (hTcFam : V2IndObsTcFamily InBound budSub env (fun _ _ _ _ _ _ => False) lkenv lps okInd okV
      invH (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hCoh : ∀ us, us.length = lps.length → okInd us →
      ∀ Δ e, TrExprCohSub InBound budSub env (fun _ _ _ _ _ _ => False) lkenv lps
        (fun i => us.getD i 0) Δ e)
    (hLctxEmpty : ∀ H, lctxOk H [] 1#64 .empty)
    (hLctxMono : ∀ {S H H' lctxN lh Δ}, LkHeapLeOn S H H' → HeapClosed H S → S lh →
      lctxOk H lctxN lh Δ → lctxOk H' lctxN lh Δ)
    (hMkLocalFresh : ∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
      st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
      LiveLctxChainMemSafe H lctxN lh → lctxOk H lctxN lh Δ →
      LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
      HeapReach H (rcSupp R) piExpr →
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
      LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
        (fun fv m' => fv ≠ 0#64 →
          ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
            LiveLctxChainMemSafe H' lctxN' lh' →
            (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
              cell64 (st + 168#64) lh' ⋆ R') m') →
            vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m)
    (hAllocBr : ∀ {st envRaw stRaw lh ln H ext envData td lctxN rest Δ F m0},
      v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxN rest F m0 →
      lctxOk H lctxN lh Δ →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
        (st + 4912#64, envRaw, st + 168#64, 1#32, ())
        (fun tc m1 =>
          (tc = 0#64 → ∃ v1 R1, (cell (t := i32) (st + 164#64) v1 ⋆ R1) m1) ∧
          (tc ≠ 0#64 →
            (∀ us, us.length = lps.length → okInd us →
              ∃ Fr, invH (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
            ∀ (r : BitVec 64) (m2 : Mem 64) (errFallback : BitVec 32),
              (∃ us H_tc Fr, us.length = lps.length ∧ okInd us ∧
                invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2) →
              ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) m2 ∧
              v2Call0 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
                ((r = 0#64 ∨ te ≠ 0#32) →
                  v2IndTcExprTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                    st r te errFallback (fun r' _ => r'.1 = 0#64) m3) ∧
                (¬ (r = 0#64 ∨ te ≠ 0#32) →
                  ∀ (us : List Nat) (H_tc : LkHeapMap) (Fr : Frame),
                    us.length = lps.length → okInd us →
                    invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
                    ∀ (rE : LkExpr), LiveExprIn H_tc r rE →
                      ∀ (H' : LkHeapMap) (rE' : LkExpr),
                        LkLiveHeapInv rt H' m3 → LiveExprIn H' r rE' → rE' = rE)) m2)) m0) :
    V2IndObsStage1Callees InBound budSub env (fun _ _ _ _ _ _ => False) lkenv rt pool lps okInd
      okV invH lctxOk (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  obtain ⟨_, _, _, hNoMf, hWhnfS, _, hChkS, hEsS, _, hMkLocS, _, hChkTyS, _⟩ :=
    v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  obtain ⟨hWhnfC, _, hChkC, hEsC, _, hChkTyC, _, _⟩ :=
    v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
    fun h => st_lift_l1_to_canon deps api hL2Sub ro hL1Le hB128 h
  refine ⟨sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM,
    sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA,
    hTcFam, hChkTyC, hChkTyS,
    liftL1 (sfCanonΓL1_has_env_contains_local ro hnd),
    hRt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_,
    hEL.2.2.2.2.2.2.2.2.2.2.1,
    hEL.2.2.2.2.2.2.2.2.1,
    hNoMf, hChkC, hChkS, hWhnfC, hWhnfS, hEsC, hEsS,
    hEL.2.2.1, hRt.2.2.2.1, hRt.2.2.2.2.1,
    ⟨hMkLocS,
      v2Obs_mkLocalForVal_of_canon deps api hL2Sub ro hL1Le hB128,
      v2Obs_whnfEasy_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA,
      v2Obs_ensureSortEasy_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA⟩,
    hEL.2.2.2.2.2.2.2.2.2.2.2.1,
    hRt.2.2.2.2.2.1, hRt.2.2.2.2.2.2.1,
    liftL1 (st_sfCanonΓL1_has_level_is_never_zero ro),
    hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hCoh, hLctxEmpty, hLctxMono, hMkLocalFresh, hAllocBr⟩
  intro m H ext R indName indNm F hInv hFr hNm hNmR hm
  obtain ⟨P, hP, hK⟩ := sfCanonΓL1_has_v2Obs_mkRecName ro hnd hInv hFr hNm hNmR hm
  exact ⟨P, liftL1 (S := fun xs m0 Q _ => sfCanonΓL1 lkSfRtLiveMod ro "lk_mk_rec_name"
    [i64, i64] [i64] xs m0 Q (fun _ _ _ _ => False))
    (fun _ _ _ _ h => st_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ _ h) _ m P _ hP, hK⟩

/-! ## 2. Compiled Stage-3Closed Callee Discharge (`v2Obs_stage3ClosedCallees_of_canon`) -/

/-- **Compiled Stage-3Closed Callee Discharge (`v2Obs_stage3ClosedCallees_of_canon`):**
plugs MR 189's `13/13` `V2IndObsPosHelperCallees` + `v2Obs_stage1Callees_of_canon` + ALL `19`
compiled Stage-3 L1/L2/`sfV2IndPreFns` callees + BOTH compiled table-aligned env mutators
(`hAddAl` + `hErAl` using `hIndAbs : lkenv.find? lkIt.name = none` from `v2Stage1CheckOk`!)! -/
theorem v2Obs_stage3ClosedCallees_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {rt pool : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel}
    {okInd : List Nat → Prop} {okV : List LkName → Prop} {isKB hasLEB : Bool}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hTcFamInd :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsTcFamily InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        (fun _ _ _ _ _ _ => False)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps okInd okV invHInd
        (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hCohInd :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        ∀ Δ e, TrExprCohSub InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          (fun _ _ _ _ _ _ => False)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
          (fun i => us.getD i 0) Δ e)
    (hLctxEmptyInd : ∀ H, lctxOkInd H [] 1#64 .empty)
    (hLctxMonoInd : ∀ {S H H' lctxN lh Δ}, LkHeapLeOn S H H' → HeapClosed H S → S lh →
      lctxOkInd H lctxN lh Δ → lctxOkInd H' lctxN lh Δ)
    (hMkLocalFreshInd :
      ∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
        st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
        LiveLctxChainMemSafe H lctxN lh → lctxOkInd H lctxN lh Δ →
        LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
        HeapReach H (rcSupp R) piExpr →
        v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
        LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
         sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
        v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
          "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
          (fun fv m' => fv ≠ 0#64 →
            ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
              LiveLctxChainMemSafe H' lctxN' lh' →
              (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
                cell64 (st + 168#64) lh' ⋆ R') m') →
              vLCtxFreshFVar Δ fid ∧ lctxOkInd H' lctxN' lh' (Δ.pushLam (some fid) A)) m)
    (hAllocBrInd : ∀ {st envRaw stRaw lh ln H ext envData td lctxN rest Δ F m0},
      v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxN rest F m0 →
      lctxOkInd H lctxN lh Δ →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
        (st + 4912#64, envRaw, st + 168#64, 1#32, ())
        (fun tc m1 =>
          (tc = 0#64 → ∃ v1 R1, (cell (t := i32) (st + 164#64) v1 ⋆ R1) m1) ∧
          (tc ≠ 0#64 →
            (∀ us, us.length = lps.length → okInd us →
              ∃ Fr, invHInd (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
            ∀ (r : BitVec 64) (m2 : Mem 64) (errFallback : BitVec 32),
              (∃ us H_tc Fr, us.length = lps.length ∧ okInd us ∧
                invHInd (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2) →
              ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) m2 ∧
              v2Call0 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
                ((r = 0#64 ∨ te ≠ 0#32) →
                  v2IndTcExprTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                    st r te errFallback (fun r' _ => r'.1 = 0#64) m3) ∧
                (¬ (r = 0#64 ∨ te ≠ 0#32) →
                  ∀ (us : List Nat) (H_tc : LkHeapMap) (Fr : Frame),
                    us.length = lps.length → okInd us →
                    invHInd (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
                    ∀ (rE : LkExpr), LiveExprIn H_tc r rE →
                      ∀ (H' : LkHeapMap) (rE' : LkExpr),
                        LkLiveHeapInv rt H' m3 → LiveExprIn H' r rE' → rE' = rE)) m2)) m0)
    (hWhnfPos :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
        (v2ObsWhnfPosSpec (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps vd0 rt pool))
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' e e' →
        vd0.hasIndOcc e' = false →
        TrProj (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps.length Δ'.toVCtx
          sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false)
    (hLctxPar : ∀ {H lctxN lh Δpar},
      LiveLctxChainMemSafe H lctxN lh → Δpar.toVCtx = params.reverse →
      (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      lctxOkInd H lctxN lh Δpar)
    (hCtorLvls :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      ∀ c ∈ lkIt.ctors,
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound InBound budInd envInd lps (fun i => us.getD i 0) c.type) ∧
        (∀ Δ e, lkExprLC e →
          (∀ us, us.length = lps.length → okInd us →
            ∃ e' T, TrExprS envInd lkenvTmp lps Δ e e' ∧
              HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length
                (fun i => us.getD i 0) Δ.toVCtx e' T) →
          ∀ us, us.length = lps.length → okInd us →
            TcInferPreCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
              (fun i => us.getD i 0) Δ true e))
    (hCanonHooks : ∀ (vCtors : List VInductCtor),
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd) :
    V2IndObsStage3ClosedCallees InBound budSub env lkenv rt pool lps lkIt params indices resLvl
      okInd okV isKB hasLEB invHInd lctxOkInd
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  obtain ⟨_, hEL, hDC, hET⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  obtain ⟨_, _, _, _, _, hInfS, _, _, hDeqS, _, hPosS, _, hCtorsS⟩ :=
    v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  obtain ⟨_, hInfC, _, _, hPosC, _, hCtorsC, _⟩ :=
    v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
    fun h => st_lift_l1_to_canon deps api hL2Sub ro hL1Le hB128 h
  refine ⟨v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA,
    v2Obs_stage1Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
      hTcFamInd hCohInd hLctxEmptyInd hLctxMonoInd hMkLocalFreshInd hAllocBrInd,
    hCtorsC, hCtorsS, hInfC, hInfS, hDeqS, hPosS, hPosC, hWhnfPos,
    liftL1 (st_sfCanonΓL1_has_expr_eqv_heap ro),
    hEL.2.2.2.1,
    liftL1 (st_sfCanonΓL1_has_level_is_geq_le ro),
    liftL1 (st_sfCanonΓL1_has_level_norm_zero ro),
    hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hET.2.2.1, hET.2.2.2.1,
    hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hNonLit, hProjNoOcc, ?_, ?_, hLctxPar, hCtorLvls, hCanonHooks⟩
  · intro envRaw ciPtr H ext R ci envData F m hrtNe hEnv hAr hRecAr hCi hCiR hInv hSp hm hAl
    obtain ⟨P, hP, hK⟩ := sfCanonΓL1_has_v2Obs_envAddConst_aligned ro hnd hrtNe hEnv hAr hRecAr hCi
      hCiR hInv hSp hm hAl
    exact ⟨P, liftL1 (S := fun xs m0 Q _ => sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_const"
      [i64, i64, i64, i64] [i32] xs m0 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ h => st_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ _ h) _ m P _ hP, hK⟩
  · intro envRaw nmPtr H ext R nm envData F m hEnv hAr hNm hNmR hInv hFr hm hAl hNmEq
    subst hNmEq
    obtain ⟨P, hP, hK⟩ := sfCanonΓL1_has_v2Obs_envErase_aligned ro hnd
      (ci := .axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) rfl hIndAbs hEnv hAr hNm hNmR hInv hFr
      hm hAl
    exact ⟨P, liftL1 (S := fun xs m0 Q _ => sfCanonΓL1 lkSfRtLiveMod ro "lk_env_erase"
      [i64, i64, i64, i64] [i32] xs m0 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ h => st_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ _ h) _ m P _ hP, hK⟩

/-! ## 3. Compiled Pass-5 Callee Discharge (`v2Obs_pass5Callees_of_canon`) -/

/-- **Compiled Pass-5 Callee Discharge (`v2Obs_pass5Callees_of_canon`):**
plugs `22/22` `V2IndObsStage4Callees` (`v2Obs_stage4Callees_of_canon`) + ALL `18` compiled
Pass-5 callees (including `v2ObsPass5WhnfSpec`, `v2ObsMkLocalForValSpec`,
`v2ObsLctxMkCdeclValSpec`, `v2ObsLctxMkPiValSpec`, and `v2ObsInferImplicitSpec`!),
leaving ONLY `v2ObsBuildRuleSpec` and `v2ObsBuildMinorSpec`! -/
theorem v2Obs_pass5Callees_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {lps : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    (hBuildRule : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_build_rule" (v2ObsBuildRuleSpec rt pool))
    (hBuildMinor : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_minor"
      (v2ObsBuildMinorSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool)) :
    V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  obtain ⟨hRt, hEL, hDC, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  obtain ⟨hDecArr, hMkStr, hMkNm, _⟩ :=
    v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  obtain ⟨_, _, _, _, _, _, _, hDeclRec⟩ :=
    v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
    fun h => st_lift_l1_to_canon deps api hL2Sub ro hL1Le hB128 h
  exact ⟨v2Obs_stage4Callees_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA,
    hDeclRec,
    hRt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hRt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hDecArr, hBuildRule,
    hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    liftL1 (sfCanonΓL1_has_v2Obs_recValFinish ro hnd),
    hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    v2Obs_pass5Whnf_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA,
    v2Obs_mkLocalForVal_of_canon deps api hL2Sub ro hL1Le hB128,
    hEL.2.2.2.2.2.2.2.2.2.2.2.1,
    v2Obs_mkAppNVal_of_canon deps api hL2Sub ro hL1Le hB128,
    hMkNm, hMkStr,
    v2Obs_lctxMkCdeclVal_of_canon deps api hL2Sub ro hL1Le hB128,
    hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    v2Obs_lctxMkPiVal_of_canon deps api hL2Sub ro hL1Le hB128,
    hBuildMinor,
    v2Obs_inferImplicit_of_canon deps api hL2Sub ro hL1Le hB128⟩

end

#assert_std3 v2Obs_stage1Callees_of_canon
#assert_std3 v2Obs_stage3ClosedCallees_of_canon
#assert_std3 v2Obs_pass5Callees_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
