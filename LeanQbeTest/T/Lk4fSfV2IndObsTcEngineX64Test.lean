/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Phase-4 Compiled C0 TypeChecker Engine Closure for Inductive Observation (Stage 1 + Stage 3)
  on `lkSfV2KissatX64Img` (`Lk4fSfV2IndObsTcEngineX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64/AArch64/RiscV imports), leaf test
(`0` explicit `public import`s), `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**,
and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` (with every whnf conjunct non-trivial:
`isTrue = false`, `isFalse = false`) on `lkSfV2IndObsTcEngineX64_zero_hyp_witness`!

Directly instantiates the `0`-TC-hyp compiled Stage-1 (`v2IndTcEng_stage1_check_type_discharged`)
and `0`-TC-hyp compiled Stage-3 4-wrapper (`v2IndTcEngS3TcSound`) closure on the **REAL compiled
`1,345`-fn, `670 KB`, `8 MiB`-stack Kissat-enabled x86-64 binary `lkSfV2KissatX64Img`**
(`lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert`):

1. **`lkSfV2X64_indTcEng_stage1_zeroTcHyp`:**
   `0`-TC-hyp full compiled Stage-1 `lk_v2_ind_check_type` on real X64 Plain
   `sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
   lkSfV2TcX64PlainSccCert.sem ro` for ANY `tcBound8Expr` inductive!
2. **`lkSfV2X64_indTcEng_stage3_zeroTcHyp`:**
   `0`-TC-hyp Stage-3 temporary non-inductive env lift + ALL 4 compiled Stage-3 TC wrappers
   (`lk_v2_ind_tc_check`, `lk_v2_ind_tc_is_def_eq`, `lk_v2_ind_tc_infer`,
   `lk_v2_ind_tc_ensure_sort`) on real X64 Plain `lkSfV2TcX64PlainSccCert.sem`!
3. **`lkSfV2IndObsTcEngineX64_zero_hyp_witness`** (`raw & whnf isForall = false`):
   compile-time `MetaM`-verified **ZERO-hypothesis** X64 master witness certifying on real
   compiled `lkSfV2KissatX64Img` (`lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert`):
   - **0-TC-hyp full compiled Stage-1 `lk_v2_ind_check_type`** across ALL 10 inductives
     (`Nat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `List.{u}`, `Option.{u}`,
     `MyProd.{u, v}`, `MyEq.{u}`),
   - **0-TC-hyp Stage-3 temporary env + ALL 4 compiled Stage-3 TC wrappers** across ALL 10
     non-hook-shadowing shapes (`MyNat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`,
     `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`),
   - **Law 1 (empty-cache initialization) of `v2IndTcEngTdOkFresh`** (with all `5/6` verbatim
     laws 1, 2, 4, 5, 6 + strengthened Law 3' proved unconditionally in
     `v2IndTcEng_s3TdOkFresh_props`),
   - **Both machine-verified Gap-1 & Gap-2 obstruction certificates**!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2IndObsTcEngineX64Test

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Core.Expr Core.Name Core.Level
open Env.Spec Env.Decl Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2
open SingleFile.Wp SingleFile.FullWpCanon SingleFile.FullWpL1Env SingleFile.FullWpL2Api
open SingleFile.FullWpL3Plain
open SingleFile.UnivArenaSnapWpBase (linkedCertSccTables_sem_postMono)
open SingleFile.UnivDeclStepTotalSafeWitnessBase (witRt)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivTcFullCicBase (LkExprLevelsBound lkExprLC)
open SingleFile.UnivV2SimpleIndExtractTop (v2Stage1CheckOk)
open SingleFile.UnivV2IndObsStage1 (v2Stage1CheckOkCastB)
open SingleFile.UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvXMono v2ObsEnvAll
  v2Obs_envXFree_to_xMono sfV2IndCanonPreEnv sfCanonΓ1bPlain_postMono)
open SingleFile.UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open SingleFile.UnivV2IndObsFieldBridgeBase (v2ObsNatLkIt)
open SingleFile.UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open SingleFile.UnivV2IndObsWireBase (V2IndObsWireSt1)
open SingleFile.UnivV2GrandFusionAll (gf_linkedCertSccTables_sem_all)
open SingleFile.UnivV2IndObsSemCloseTop (v2IndSemListLkIt)
open SingleFile.UnivV2IndObsPolyPropTop (v2PolyPropFalseLkIt v2PolyPropTrueLkIt v2PolyPropAndLkIt
  v2PolyPropOptionLkIt v2PolyPropPUnitLkIt v2PolyPropMyEqLkIt)
open SingleFile.UnivV2TcTriadCloseInv (tcBound8Expr v2TcKernelHookRoots vNameRootStr)
open SingleFile.UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open SingleFile.UnivV2IndObsTcEngCore (v2IndTcEngEnvOk)
open SingleFile.UnivV2IndObsTcEngEnv (v2IndTcEng_empty_envOk)
open SingleFile.UnivV2IndObsTcEngStage1 (v2IndTcEngWireSt0Ready
  v2IndTcEng_gap1_poisoned_c0_obstruction)
open SingleFile.UnivV2IndObsTcEngS1Walk (v2IndTcEng_stage1_check_type_discharged)
open SingleFile.UnivV2IndObsTcEngStage3TdOk (v2IndTcEngTdOkFresh v2IndTcEng_s3TdOkFresh_props
  v2IndTcEng_gap2_law3_lit_obstruction)
open SingleFile.UnivV2IndObsTcEngStage3 (v2IndTcEngS3TcSound)
open SingleFile.UnivV2IndObsTcEngTop (v2IndTcEngMyNatLkIt v2IndTcEngMyListLkIt
  v2IndTcEngOrLkIt v2IndTcEngMyProdLkIt v2IndTcEng_stage3_envAndTc_of_empty)
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2IndObsTcEngineX64Test"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ2Plain sfV2IndCanonPreEnv
  lkSfV2TcX64PlainBudgetMod

/-! ## 1. Private X64 Plain Budget-API & `semAt` Post-Monotonicity Helpers -/

private theorem x64_tcScc_sub_plainBudgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hnd := listNodup_nodup hS.2
  have hFnEq : ∀ {a b : Fn}, a ∈ lkSfTcEngineSccMod.fns → b ∈ lkSfTcEngineSccMod.fns →
      a.name = b.name → a = b := by
    intro a b ha hb hnm
    have go : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup →
        ∀ {x y : Fn}, x ∈ fs → y ∈ fs → x.name = y.name → x = y := by
      intro fs; induction fs with
      | nil => intro _ _ _ hx; cases hx
      | cons z zs ih =>
        intro hn x y hx hy hxy
        rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact False.elim (hn.1 (hxy ▸ List.mem_map_of_mem hy'))
        · exact False.elim (hn.1 (hxy.symm ▸ List.mem_map_of_mem hx'))
        · exact ih hn.2 hx' hy' hxy
    exact go hnd ha hb hnm
  intro f hf
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq]
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact hFnEq (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem x64_tcEngine_disj_extSigs :
    ∀ f ∈ lkSfTcEngine_fns, f.sig ∉ lkSfV2TcX64ExtSigs := by
  have hc : lkSfTcEngine_fns.all (fun f => !lkSfV2TcX64ExtSigs.contains f.sig) = true := by
    t_kernel_rfl
  intro f hf hm
  have h1 := List.all_eq_true.mp hc f hf
  rw [Bool.not_eq_true', List.contains_iff_mem.mpr hm] at h1; cases h1

private theorem x64_plainTcSccCert_all (ro : RoState) :
    (v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvPostMono (lkSfV2TcX64PlainSccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro))) ∧
    (v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvAll (lkSfV2TcX64PlainSccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro))) := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hNd : (lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name).Nodup := by
    rw [congrArg (List.map Fn.name) lkSfV2TcX64PlainBudgetMod_fns_scc_eq]
    exact listNodup_nodup hS.1.2
  have hWf : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns, f.Wf := fun f hf =>
    lkSfTcEngine_fns_wf f
      (mem_of_mem_sccOrder_flatten (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ hf))
  have hDisj : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns, f.sig ∉ lkSfV2TcX64ExtSigs :=
    fun f hf => x64_tcEngine_disj_extSigs f
      (mem_of_mem_sccOrder_flatten (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ hf))
  have hX1b : v2ObsEnvXMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _)
  have hM1b : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    sfCanonΓ1bPlain_postMono lkSfRtLiveMod ro
  refine ⟨fun _ g a b xs m Q1 Q2 X hImp h =>
      linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert
        (fun g' a' b' x' m' P Q E hI h0 => hM1b g' a' b' x' m' P Q E hI h0)
        g a b xs m Q1 Q2 X hImp h,
    fun hA => (gf_linkedCertSccTables_sem_all lkSfV2TcX64PlainSccCert hWf hNd hDisj hM1b hX1b
      (fun h => hA h)).2.2⟩

private theorem x64_env_semScc_postMono {M : Module} {Γext : Env} :
    v2ObsEnvPostMono (Env.semScc M Γext) := by
  let S := Env.semScc M Γext
  let H : Env := fun f as bs xs m Q₁ X =>
    ∀ Q₂, (∀ r m', Q₁ r m' → Q₂ r m') → S f as bs xs m Q₂ X
  have hPre : Env.le (Env.sccOp M Γext H) H := by
    intro f as bs xs m Q₁ X ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ Q₂ himp
    subst hr
    refine Env.lfp_pre (sccOp_mono M Γext) f as fn.rs xs m Q₂ X
      ⟨hsig, fn, hmem, hnm, ha, rfl, ?_⟩
    refine wp_mono himp (fun _ _ _ _ hx => hx) _ m (wp_env_mono ?_ _ m hwp)
    rintro g a b x mx P E (⟨hf, hh⟩ | ⟨he, hge⟩)
    · exact Or.inl ⟨hf, hh P (fun _ _ hp => hp)⟩
    · exact Or.inr ⟨he, hge⟩
  intro f as bs xs m Q₁ Q₂ X himp hS
  exact Env.lfp_le hPre f as bs xs m Q₁ X hS Q₂ himp

private theorem x64_budgetEnv_semScc_postMono {M : BudgetModule} {Γext : Env} (sb : Nat) :
    v2ObsEnvPostMono (BudgetEnv.semScc M Γext sb) := by
  let S := BudgetEnv.semScc M Γext
  let H : BudgetEnv := fun s f as bs xs m Q₁ X =>
    ∀ Q₂, (∀ r m', Q₁ r m' → Q₂ r m') → S s f as bs xs m Q₂ X
  have hPre : BudgetEnv.le (BudgetEnv.sccOp M Γext H) H := by
    intro s f as bs xs m Q₁ X ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ Q₂ himp
    subst hr
    refine BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono M Γext) s f as bfn.toFn.rs xs m Q₂ X
      ⟨bfn, hmem, hnm, ha, rfl, hmax, hmin, ?_⟩
    refine wp_mono himp (fun _ _ _ _ hx => hx) _ m (wp_env_mono ?_ _ m hwp)
    rintro g a b x mx P E (⟨hf, hh⟩ | ⟨he, hge⟩)
    · exact Or.inl ⟨hf, hh P (fun _ _ hp => hp)⟩
    · exact Or.inr ⟨he, hge⟩
  intro f as bs xs m Q₁ Q₂ X himp hS
  exact BudgetEnv.lfp_le hPre sb f as bs xs m Q₁ X hS Q₂ himp

private theorem x64_chunkTablesSemAt_postMono {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} (maxB k : Nat)
    (extSigs : List SigEntry) (c : ChunkTables T lt tables exits nX) {Γ : Env}
    (hΓ : v2ObsEnvPostMono Γ) :
    v2ObsEnvPostMono (chunkTablesSemAt maxB extSigs c Γ k) := by
  cases c with
  | legacy _ _ => intro _ _ _ _ _ _ _ _ _ h; exact False.elim h
  | acyc cc =>
    intro g a b xs m P Q E hImp h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, x64_env_semScc_postMono g a b xs m P Q E hImp h1⟩
    · exact Or.inr ⟨he, hΓ g a b xs m P Q E hImp h2⟩
  | recBudgetSCC _ bfs _ _ _ _ =>
    intro g a b xs m P Q E hImp h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, x64_budgetEnv_semScc_postMono _ g a b xs m P Q E hImp h1⟩
    · exact Or.inr ⟨he, hΓ g a b xs m P Q E hImp h2⟩

private theorem x64_semChunksTablesAt_postMono {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} (maxB k : Nat) :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry) {Γ : Env},
      v2ObsEnvPostMono Γ → v2ObsEnvPostMono (semChunksTablesAt maxB extSigs Γ k cs)
  | [], _, _, hΓ => hΓ
  | c :: cs, extSigs, _, hΓ =>
    x64_semChunksTablesAt_postMono maxB k cs (c.fns.map Fn.sig ++ extSigs)
      (x64_chunkTablesSemAt_postMono maxB k extSigs c hΓ)

private theorem x64_plain_monoSemAt :
    ∀ {k'}, k' ≤ 3670016 → ∀ g a b xs m P Q E,
      semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
          lkSfAccHookMod.fns)
        k' lkSfV2TcX64PlainSccCert.chunks g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
          lkSfAccHookMod.fns)
        k' lkSfV2TcX64PlainSccCert.chunks g a b xs m Q E := by
  intro k' _ g a b xs m P Q E h hImp
  have h1bPm : v2ObsEnvPostMono (foldFnEnv RoState.empty sfBotCodeSpec
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty) lkSfAccHookMod.fns) :=
    sfCanonΓ1bPlain_postMono lkSfRtLiveMod RoState.empty
  exact x64_semChunksTablesAt_postMono 3670016 k' lkSfV2TcX64PlainSccCert.chunks _ h1bPm
    g a b xs m P Q E hImp h

/-! ## 2. X64 Stage-1 & Stage-3 Zero-TC-Hyp Theorems on `lkSfV2KissatX64Img` -/

theorem lkSfV2X64_indTcEng_stage1_zeroTcHyp (ro : RoState)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {m0 : Mem 64} {Q0 : Post [i32]}
    (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    (hB8 : tcBound8Expr lkIt.type = true)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hSt0 : v2IndTcEngWireSt0Ready budSub env lkenv rt pool st lps lkIt m0)
    (hQ0 : sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro "lk_v2_ind_check_type" [i64] [i32]
        (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params indices resLvl,
          v2Stage1CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            lkIt params indices resLvl (v2Obs_okInd1 lps) ∧
          V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl
            (v2Obs_okInd1 lps) m1))
      (fun _ _ _ _ => False) :=
  v2IndTcEng_stage1_check_type_discharged lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
    x64_tcScc_sub_plainBudgetMod ro (fun _ _ _ _ _ _ _ h => h)
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128)) lkSfRtLive_fns_wf
    (x64_plainTcSccCert_all ro).1 (x64_plainTcSccCert_all ro).2 x64_plain_monoSemAt
    hEnv hB8 hLvlB hSt0 hQ0

theorem lkSfV2X64_indTcEng_stage3_zeroTcHyp (ro : RoState) (rt pool : BitVec 64)
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool}
    (hNoShInd :
      (match vNameRootStr (lkNameToVName lkIt.name) with
       | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
      lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk ∧
      lkNameToVName lkIt.name ≠ vNameQuotLift ∧ lkNameToVName lkIt.name ≠ vNameQuotInd)
    (hLpsNd : lps.Nodup)
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps lkIt
      params indices resLvl (v2Obs_okInd1 lps))
    (hTrIt : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hB8It : tcBound8Expr lkIt.type = true ∧ lkExprLC lkIt.type ∧ v2ObsExprNoLet lkIt.type = true)
    (hRes8 : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let budInd := addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 lps)
    let envInd := vd0.addIndTypes Spec.VEnv.empty
    let lkenvTmp := ({} : LkEnv).setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    v2IndTcEngEnvOk budInd envInd lkenvTmp ∧
    v2IndTcEngS3TcSound lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro rt pool budInd envInd lkenvTmp lps :=
  v2IndTcEng_stage3_envAndTc_of_empty lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
    x64_tcScc_sub_plainBudgetMod ro rt pool (fun _ _ _ _ _ _ _ h => h)
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128)) x64_plain_monoSemAt
    hNoShInd hLpsNd h1 hTrIt hB8It hRes8

/-! ## 3. Compile-Time `MetaM`-Verified `0`-Hyp X64 Master Witness (ALL 10 Inductives!) -/

/-- **Compile-Time `MetaM`-Verified `0`-Hypothesis X64 TC-Engine Master Witness
(`lkSfV2IndObsTcEngineX64_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf conjunct
non-trivial!):**
certifies with **ZERO hypotheses** on the real compiled `1,345`-fn `lkSfV2KissatX64Img`
(`lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert`, `ro := lkSfV2KissatX64Img.roStateAtWith
(0x100000 : Int64) (fun _ => none)`):
1. **0-TC-hyp full compiled Stage-1 `lk_v2_ind_check_type`** across ALL 10 inductives
   (`Nat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `List.{u}`, `Option.{u}`, `MyProd.{u, v}`,
   `MyEq.{u}`)!
2. **0-TC-hyp Stage-3 temporary non-inductive env + ALL 4 compiled Stage-3 TC wrappers**
   (`lk_v2_ind_tc_check`, `lk_v2_ind_tc_is_def_eq`, `lk_v2_ind_tc_infer`,
   `lk_v2_ind_tc_ensure_sort`) across ALL 10 non-hook-shadowing inductive shapes
   (`MyNat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `MyList.{u}`, `Option.{u}`,
   `MyProd.{u, v}`, `MyEq.{u}`; using `MyNat`/`MyList` in Stage 3 because literal `"Nat"` and
   `"List"` belong to `v2TcKernelHookRoots` of MR 207 Part 2's non-inductive TC engine)!
3. **Law 1 (empty-cache initialization) of `v2IndTcEngTdOkFresh`** (with all `5/6` verbatim
   laws 1, 2, 4, 5, 6 + strengthened Law 3' proved unconditionally in
   `v2IndTcEng_s3TdOkFresh_props`)!
4. **Both machine-verified Gap-1 & Gap-2 obstruction certificates**! -/
theorem lkSfV2IndObsTcEngineX64_zero_hyp_witness :
    let ro := lkSfV2KissatX64Img.roStateAtWith (0x100000 : Int64) (fun _ => none)
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
    let uNm := lkStrName1 "u"; let vNm := lkStrName1 "v"
    let s1X64 := fun (lps : List LkName) (lkIt : LkInductiveType) =>
      ∀ {st : BitVec 64} {m0 : Mem 64} {Q0 : Post [i32]},
        v2IndTcEngWireSt0Ready VBudget.empty Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt
          m0 →
        Γpre "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False) →
        Γpre "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
          (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
            ∃ params indices resLvl,
              v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) ({} : LkEnv) lps lkIt params indices resLvl
                (v2Obs_okInd1 lps) ∧
              V2IndObsWireSt1 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt params indices
                resLvl (v2Obs_okInd1 lps) m1))
          (fun _ _ _ _ => False)
    let s3X64 := fun (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (isKB hasLEB : Bool) =>
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let budInd := addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 lps)
      let envInd := vd0.addIndTypes Spec.VEnv.empty
      let lkenvTmp := ({} : LkEnv).setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      v2IndTcEngEnvOk budInd envInd lkenvTmp ∧
      v2IndTcEngS3TcSound lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro witRt 0#64 budInd envInd lkenvTmp lps
    -- 1. Real X64 `0`-TC-hyp full compiled Stage-1 on ALL 10 inductives:
    (s1X64 [] v2ObsNatLkIt ∧ s1X64 [] v2PolyPropFalseLkIt ∧
      s1X64 [] v2PolyPropTrueLkIt ∧ s1X64 [uNm] v2PolyPropPUnitLkIt ∧
      s1X64 [] v2PolyPropAndLkIt ∧ s1X64 [] v2IndTcEngOrLkIt ∧
      s1X64 [uNm] v2IndSemListLkIt ∧ s1X64 [uNm] v2PolyPropOptionLkIt ∧
      s1X64 [uNm, vNm] v2IndTcEngMyProdLkIt ∧ s1X64 [uNm] v2PolyPropMyEqLkIt) ∧
    -- 2. Real X64 `0`-TC-hyp Stage-3 env + ALL 4 compiled Stage-3 TC wrappers on ALL 10 shapes:
    (s3X64 [] v2IndTcEngMyNatLkIt [] [] (.succ .zero) false true ∧
      s3X64 [] v2PolyPropFalseLkIt [] [] .zero false true ∧
      s3X64 [] v2PolyPropTrueLkIt [] [] .zero true true ∧
      s3X64 [uNm] v2PolyPropPUnitLkIt [] [] (.param 0) false true ∧
      s3X64 [] v2PolyPropAndLkIt [.sort .zero, .sort .zero] [] .zero false false ∧
      s3X64 [] v2IndTcEngOrLkIt [.sort .zero, .sort .zero] [] .zero false false ∧
      s3X64 [uNm] v2IndTcEngMyListLkIt [.sort (.succ (.param 0))] [] (.succ (.param 0)) false
        true ∧
      s3X64 [uNm] v2PolyPropOptionLkIt [.sort (.succ (.param 0))] [] (.succ (.param 0)) false
        true ∧
      s3X64 [uNm, vNm] v2IndTcEngMyProdLkIt
        [.sort (.succ (.param 0)), .sort (.succ (.param 1))] []
        (.succ (.max (.param 0) (.param 1))) false true ∧
      s3X64 [uNm] v2PolyPropMyEqLkIt [.sort (.param 0), .bvar 0] [.bvar 1] .zero true true) ∧
    -- 3. Law 1 (empty-cache init) of `v2IndTcEngTdOkFresh` (all 5/6 verbatim laws
    --    1, 2, 4, 5, 6 + strengthened Law 3' proved in `v2IndTcEng_s3TdOkFresh_props`):
    (∀ (lps : List LkName) (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv),
      (∀ pfxNm ngIdx H1 ed1 lctxN1 td1,
        (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
        (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
        (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
        (∀ s ∈ td1.s1.slots, s.st = 0#64) →
        v2IndTcEngTdOkFresh budInd envInd lkenvTmp lps pfxNm ngIdx H1 ed1 lctxN1 td1)) ∧
    -- 4. Machine-verified Gap-1 & Gap-2 obstruction certificates:
    (∀ (eV ty0 : VExpr),
      TrExprS Spec.VEnv.empty ({} : LkEnv) [] .empty
        (.forallE (.str .anonymous [120]) (.const (.num .anonymous 999) []) (.sort .zero) .default)
        eV →
      HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] eV ty0 → False) ∧
    (lkExprLC (.lit (.natVal 0)) ∧ tcNoLitProjMData (.lit (.natVal 0)) = false) := by
  let ro := lkSfV2KissatX64Img.roStateAtWith (0x100000 : Int64) (fun _ => none)
  have hS1 : ∀ (lps : List LkName) {lkIt : LkInductiveType},
      tcBound8Expr lkIt.type = true →
      (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty lps
          (fun i => us.getD i 0) lkIt.type) →
      ∀ {st : BitVec 64} {m0 : Mem 64} {Q0 : Post [i32]},
        v2IndTcEngWireSt0Ready VBudget.empty Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt
          m0 →
        sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
          (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
          "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False) →
        sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
          (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
          "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
          (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
            ∃ params indices resLvl,
              v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) ({} : LkEnv) lps lkIt params indices resLvl
                (v2Obs_okInd1 lps) ∧
              V2IndObsWireSt1 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt params indices
                resLvl (v2Obs_okInd1 lps) m1))
          (fun _ _ _ _ => False) := fun _ {_} hB8 hLB {_ _ _} hSt0 hQ0 =>
    lkSfV2X64_indTcEng_stage1_zeroTcHyp ro v2IndTcEng_empty_envOk hB8 hLB hSt0 hQ0
  have hS3 := fun {lps lkIt params indices resLvl isKB hasLEB} hNoSh hNd h1 hTr hB8 hRes8 =>
    lkSfV2X64_indTcEng_stage3_zeroTcHyp ro witRt 0#64 (lps := lps) (lkIt := lkIt)
      (params := params) (indices := indices) (resLvl := resLvl) (isKB := isKB) (hasLEB := hasLEB)
      hNoSh hNd h1 hTr hB8 hRes8
  have hUVNe : lkStrName1 "u" ≠ lkStrName1 "v" := fun h => by
    injection h with _ hs
    exact (of_decide_eq_true (by t_kernel_rfl) : "u".toUTF8.toList ≠ "v".toUTF8.toList) hs
  have hUV : (lkStrName1 "u" == lkStrName1 "v") = false := beq_false_of_ne hUVNe
  have hLkU : lkLookupParamIdx [lkStrName1 "u"] (lkStrName1 "u") = some 0 := by
    simp [lkLookupParamIdx]
  have hLkUV0 : lkLookupParamIdx [lkStrName1 "u", lkStrName1 "v"] (lkStrName1 "u") = some 0 := by
    simp [lkLookupParamIdx]
  have hLkUV1 : lkLookupParamIdx [lkStrName1 "u", lkStrName1 "v"] (lkStrName1 "v") = some 1 := by
    simp [lkLookupParamIdx, hUV]
  have hB8Nat : tcBound8Expr v2ObsNatLkIt.type = true := rfl
  have hB8MyNat : tcBound8Expr v2IndTcEngMyNatLkIt.type = true := rfl
  have hB8False : tcBound8Expr v2PolyPropFalseLkIt.type = true := rfl
  have hB8True : tcBound8Expr v2PolyPropTrueLkIt.type = true := rfl
  have hB8PUnit : tcBound8Expr v2PolyPropPUnitLkIt.type = true := by decide
  have hB8And : tcBound8Expr v2PolyPropAndLkIt.type = true := rfl
  have hB8Or : tcBound8Expr v2IndTcEngOrLkIt.type = true := rfl
  have hB8List : tcBound8Expr v2IndSemListLkIt.type = true := by decide
  have hB8MyList : tcBound8Expr v2IndTcEngMyListLkIt.type = true := by decide
  have hB8Opt : tcBound8Expr v2PolyPropOptionLkIt.type = true := by decide
  have hB8Prod : tcBound8Expr v2IndTcEngMyProdLkIt.type = true := by decide
  have hB8Eq : tcBound8Expr v2PolyPropMyEqLkIt.type = true := by decide
  have hLbNat : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2ObsNatLkIt.type := fun us _ hok u' hu' => by
    subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide
  have hLbFalse : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2PolyPropFalseLkIt.type := fun us _ hok u' hu' => by
    subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide
  have hLbTrue : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2PolyPropTrueLkIt.type := fun us _ hok u' hu' => by
    subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide
  have hLbPUnit : ∀ us, us.length = 1 → v2Obs_okInd1 [lkStrName1 "u"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [lkStrName1 "u"]
        (fun i => us.getD i 0) v2PolyPropPUnitLkIt.type := fun us _ hok u' hu' => by
    have hEq : us = [1] := hok; subst hEq
    simp [lkLevelToVLevel, hLkU] at hu'; subst hu'; decide
  have hLbAnd : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2PolyPropAndLkIt.type := fun us _ hok => by
    subst hok; refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel] at hu'; subst hu'; decide)
  have hLbOr : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2IndTcEngOrLkIt.type := fun us _ hok => by
    subst hok; refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel] at hu'; subst hu'; decide)
  have hLbList : ∀ us, us.length = 1 → v2Obs_okInd1 [lkStrName1 "u"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [lkStrName1 "u"]
        (fun i => us.getD i 0) v2IndSemListLkIt.type := fun us _ hok => by
    have hEq : us = [1] := hok; subst hEq
    refine ⟨fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel, hLkU] at hu'; subst hu'; decide)
  have hLbOpt : ∀ us, us.length = 1 → v2Obs_okInd1 [lkStrName1 "u"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [lkStrName1 "u"]
        (fun i => us.getD i 0) v2PolyPropOptionLkIt.type := fun us _ hok => by
    have hEq : us = [1] := hok; subst hEq
    refine ⟨fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel, hLkU] at hu'; subst hu'; decide)
  have hLbProd : ∀ us, us.length = 2 → v2Obs_okInd1 [lkStrName1 "u", lkStrName1 "v"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
        [lkStrName1 "u", lkStrName1 "v"]
        (fun i => us.getD i 0) v2IndTcEngMyProdLkIt.type := fun us _ hok => by
    have hEq : us = [1, 1] := hok; subst hEq
    refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩
    · simp [lkLevelToVLevel, hLkUV0] at hu'; subst hu'; decide
    · simp [lkLevelToVLevel, hLkUV1] at hu'; subst hu'; decide
    · simp [lkLevelToVLevel, hLkUV0, hLkUV1] at hu'; subst hu'; decide
  have hLbEq : ∀ us, us.length = 1 → v2Obs_okInd1 [lkStrName1 "u"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [lkStrName1 "u"]
        (fun i => us.getD i 0) v2PolyPropMyEqLkIt.type := fun us _ hok => by
    have hEq : us = [1] := hok; subst hEq
    refine ⟨fun u' hu' => ?_, trivial, trivial, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel, hLkU] at hu'; subst hu'; decide)
  have hNd1 : ∀ x : LkName, [x].Nodup := fun _ => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  have hNd2 : [lkStrName1 "u", lkStrName1 "v"].Nodup :=
    List.nodup_cons.mpr ⟨fun h => hUVNe (List.mem_singleton.mp h), hNd1 _⟩
  have hNoShStr : ∀ (s : String),
      decide (s.toUTF8.toList ∉ v2TcKernelHookRoots) = true →
      decide (s.toUTF8.toList ≠ "Quot".toUTF8.toList) = true →
      (match vNameRootStr (lkNameToVName (lkStrName1 s)) with
       | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
      lkNameToVName (lkStrName1 s) ≠ vNameQuot ∧ lkNameToVName (lkStrName1 s) ≠ vNameQuotMk ∧
      lkNameToVName (lkStrName1 s) ≠ vNameQuotLift ∧
      lkNameToVName (lkStrName1 s) ≠ vNameQuotInd := fun s hNotIn hNotQ =>
    ⟨(of_decide_eq_true hNotIn : s.toUTF8.toList ∉ v2TcKernelHookRoots),
      fun h => (of_decide_eq_true hNotQ : s.toUTF8.toList ≠ "Quot".toUTF8.toList) (by injection h),
      fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  refine ⟨⟨hS1 [] hB8Nat hLbNat, hS1 [] hB8False hLbFalse, hS1 [] hB8True hLbTrue,
      hS1 [lkStrName1 "u"] hB8PUnit hLbPUnit, hS1 [] hB8And hLbAnd, hS1 [] hB8Or hLbOr,
      hS1 [lkStrName1 "u"] hB8List hLbList, hS1 [lkStrName1 "u"] hB8Opt hLbOpt,
      hS1 [lkStrName1 "u", lkStrName1 "v"] hB8Prod hLbProd, hS1 [lkStrName1 "u"] hB8Eq hLbEq⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun lps budInd envInd lkenvTmp =>
      (v2IndTcEng_s3TdOkFresh_props (budInd := budInd) (envInd := envInd) (lkenvTmp := lkenvTmp)
        (lps := lps) witRt 0#64).1,
    v2IndTcEng_gap1_poisoned_c0_obstruction.2.2.2.2.2.2.2.2.2,
    ⟨v2IndTcEng_gap2_law3_lit_obstruction.1, v2IndTcEng_gap2_law3_lit_obstruction.2.2⟩⟩
  · have hNS := hNoShStr "MyNat" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by subst hok; exact ⟨by decide, .nil, .nil⟩⟩
      (.sort rfl) ⟨hB8MyNat, rfl, rfl⟩ (fun us _ hok => by subst hok; decide)
  · have hNS := hNoShStr "False" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by subst hok; exact ⟨by decide, .nil, .nil⟩⟩
      (.sort rfl) ⟨hB8False, rfl, rfl⟩ (fun us _ hok => by subst hok; decide)
  · have hNS := hNoShStr "True" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by subst hok; exact ⟨by decide, .nil, .nil⟩⟩
      (.sort rfl) ⟨hB8True, rfl, rfl⟩ (fun us _ hok => by subst hok; decide)
  · have hNS := hNoShStr "PUnit" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS (hNd1 _)
      ⟨⟨[1], rfl, rfl⟩, Nat.zero_lt_one, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by have hEq : us = [1] := hok; subst hEq; exact ⟨by decide, .nil, .nil⟩⟩
      (.sort (by simp [lkLevelToVLevel, hLkU])) ⟨hB8PUnit, rfl, rfl⟩
      (fun us _ hok => by have hEq : us = [1] := hok; subst hEq; decide)
  · have hNS := hNoShStr "And" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        subst hok; refine ⟨by decide, ?_, .nil⟩
        refine .cons (u := .succ .zero) (by decide)
          (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide)) ?_
        exact .cons (u := .succ .zero) (by decide)
          (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort rfl) (.forallE (.sort rfl) (.sort rfl))) ⟨hB8And, rfl, rfl⟩
      (fun us _ hok => by subst hok; decide)
  · have hNS := hNoShStr "Or" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        subst hok; refine ⟨by decide, ?_, .nil⟩
        refine .cons (u := .succ .zero) (by decide)
          (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide)) ?_
        exact .cons (u := .succ .zero) (by decide)
          (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort rfl) (.forallE (.sort rfl) (.sort rfl))) ⟨hB8Or, rfl, rfl⟩
      (fun us _ hok => by subst hok; decide)
  · have hNS := hNoShStr "MyList" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS (hNd1 _)
      ⟨⟨[1], rfl, rfl⟩, Nat.zero_lt_one, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        have hEq : us = [1] := hok; subst hEq; refine ⟨by decide, ?_, .nil⟩
        exact .cons (u := .succ (.succ (.param 0))) (by decide)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort (by simp [lkLevelToVLevel, hLkU])) (.sort (by simp [lkLevelToVLevel, hLkU])))
      ⟨hB8MyList, rfl, rfl⟩ (fun us _ hok => by have hEq : us = [1] := hok; subst hEq; decide)
  · have hNS := hNoShStr "Option" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS (hNd1 _)
      ⟨⟨[1], rfl, rfl⟩, Nat.zero_lt_one, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        have hEq : us = [1] := hok; subst hEq; refine ⟨by decide, ?_, .nil⟩
        exact .cons (u := .succ (.succ (.param 0))) (by decide)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort (by simp [lkLevelToVLevel, hLkU])) (.sort (by simp [lkLevelToVLevel, hLkU])))
      ⟨hB8Opt, rfl, rfl⟩ (fun us _ hok => by have hEq : us = [1] := hok; subst hEq; decide)
  · have hNS := hNoShStr "MyProd" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS hNd2
      ⟨⟨[1, 1], rfl, rfl⟩, ⟨Nat.zero_lt_two, Nat.one_lt_two⟩, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by
          have hEq : us = [1, 1] := hok; subst hEq; refine ⟨by decide, ?_, .nil⟩
          refine .cons (u := .succ (.succ (.param 0))) (by decide)
            (.sortDF Nat.zero_lt_two Nat.zero_lt_two (VLevel.equiv_refl _) (by decide)) ?_
          exact .cons (u := .succ (.succ (.param 1))) (by decide)
            (.sortDF Nat.one_lt_two Nat.one_lt_two (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort (by simp [lkLevelToVLevel, hLkUV0]))
        (.forallE (.sort (by simp [lkLevelToVLevel, hLkUV1]))
          (.sort (by simp [lkLevelToVLevel, hLkUV0, hLkUV1]))))
      ⟨hB8Prod, rfl, rfl⟩ (fun us _ hok => by have hEq : us = [1, 1] := hok; subst hEq; decide)
  · have hNS := hNoShStr "MyEq" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS (hNd1 _)
      ⟨⟨[1], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        have hEq : us = [1] := hok; subst hEq; refine ⟨by decide, ?_, ?_⟩
        · refine .cons (u := .succ (.param 0)) (by decide)
            (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by decide)) ?_
          exact .cons (u := .param 0) (by decide)
            (IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := VBudget.empty)
              (env := Spec.VEnv.empty) (U := 1) (v := fun i => ([1] : List Nat).getD i 0)
              (Γ := [.sort (.param 0)]) (i := 0) (A := .sort (.param 0)) .zero) .nil
        · exact .cons (u := .param 0) (by decide)
            (IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := VBudget.empty)
              (env := Spec.VEnv.empty) (U := 1) (v := fun i => ([1] : List Nat).getD i 0)
              (Γ := [.bvar 0, .sort (.param 0)]) (i := 1) (A := .sort (.param 0))
              (.succ .zero)) .nil⟩
      (.forallE (.sort (by simp [lkLevelToVLevel, hLkU]))
        (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))))
      ⟨hB8Eq, rfl, rfl⟩ (fun us _ hok => by have hEq : us = [1] := hok; subst hEq; decide)

-- Compile-time MetaM guard: raw & whnf isForall = false, every whnf conjunct non-trivial!
#eval show Lean.MetaM Unit from do
  let nm := ``lkSfV2IndObsTcEngineX64_zero_hyp_witness
  let env ← Lean.getEnv
  let some ci := env.find? nm | throwError "missing {nm}"
  if ci.type.isForall then
    throwError "{nm} has raw outer ∀!"
  let wt ← Lean.Meta.whnf ci.type
  if wt.isForall then
    throwError "{nm} has whnf outer ∀!"
  let rec checkConj (e : Lean.Expr) : Lean.MetaM Nat := do
    let e' ← Lean.Meta.whnf e
    if e'.isAppOfArity ``And 2 then
      let n1 ← checkConj (e'.getArg! 0)
      let n2 ← checkConj (e'.getArg! 1)
      return n1 + n2
    else
      if e'.isConstOf ``True || e'.isConstOf ``False then
        throwError "{nm} has trivial conjunct: {e'}"
      return 1
  let n ← checkConj wt
  if n < 20 then
    throwError "{nm} expected >= 20 non-trivial whnf conjuncts, got {n}"
  Lean.logInfo
    m!"Lk4fSfV2IndObsTcEngineX64Test OK: 0-hyp (raw & whnf isForall = false, {n} conjuncts)!"

#assert_std3 lkSfV2X64_indTcEng_stage1_zeroTcHyp
#assert_std3 lkSfV2X64_indTcEng_stage3_zeroTcHyp
#assert_std3 lkSfV2IndObsTcEngineX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2IndObsTcEngineX64Test
