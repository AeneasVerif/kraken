/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3Loop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage3Qi
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 3: Full `0`-TC-Hyp Compiled Stage-3
  `lk_v2_ind_check_ctors` (`SingleFile/UnivV2IndObsFull0TcStage3`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

- **`v2IndFull0Tc_stage3_check_ctors_castB` (`0` TC hyps!):**
  constructively discharges compiled Stage 3 (`lk_v2_ind_check_ctors`) directly on real compiled
  `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`, delivering:
  1. `v2Stage3CheckOkCastB`,
  2. `V2IndObsWireSt3` (ready to plug verbatim into Stages 4–6 of `UnivV2IndObsLiveCore*`!), AND
  3. `∀ envRaw H3 ext3 ed3 R_c R_e, ... → v2ObsEnvMetaMatch ed3 lkenv` (for Stage 4 `qiBit`!),
  with **ZERO** TC wrapper hypotheses, **ZERO** `v2IndSemS3Stage3Only`, **ZERO** `v2ObsTcWhnfReady`!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFull0TcStage3 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundCtors
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Main
open UnivV2IndObsCalleesCloseSafe UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase UnivV2IndObsWireEnv UnivV2IndObsWireTcVer
open UnivV2TcTriadCloseInv (tcBound8Expr)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2FvStSort7 v2Sort6Bound_of_tcBound8)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open UnivV2IndObsFull0TcPlan
open UnivV2IndObsFull0TcPosBase
open UnivV2IndObsFull0TcStage3a
open UnivV2IndObsFull0TcStage3b (f0_s3PlanFieldLoop_le)
open UnivV2IndObsFull0TcStage3c
open UnivV2IndObsFull0TcStage3Loop
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Public Master `0`-TC-Hyp Compiled Stage-3 Theorem
  (`v2IndFull0Tc_stage3_check_ctors_castB`) -/

private theorem f0_stage3_ver_ne {envRaw v : BitVec 64} {d : BitVec 64}
    (henvNe : envRaw ≠ 0#64) (hd : d = 1#64 ∨ d = 2#64) :
    lkTcEnvVerTag envRaw v ≠ lkTcEnvVerTag envRaw (v + d) := by
  rcases hd with rfl | rfl
  · exact Ne.symm (v2ObsWire_envVer_add_ne (k := 1) henvNe (by decide) (by decide))
  · exact Ne.symm (v2ObsWire_envVer_add_ne (k := 2) henvNe (by decide) (by decide))

private theorem f0_stage3_arrPrefix_pos :
    ∀ (n k : Nat) (arr : List (BitVec 64)), k < n → (hk : k < arr.length) →
      arr[k]'hk ≠ 0#64 → 0 < v2BagOfArrPrefix n arr (arr[k]'hk)
  | 0, _, _, hk, _, _ => by omega
  | n + 1, k, [], _, hkl, _ => by simp at hkl
  | n + 1, 0, a :: tl, _, _, hne => by
    simp only [List.getElem_cons_zero] at hne ⊢
    simp only [v2BagOfArrPrefix, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
    omega
  | n + 1, k + 1, a :: tl, hk, hkl, hne => by
    simp only [List.getElem_cons_succ] at hne ⊢; simp only [v2BagOfArrPrefix, bagAdd]
    have := f0_stage3_arrPrefix_pos n k tl (by omega) (by simp at hkl; omega) hne; omega

private theorem f0_stage3_build_plan {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {params : List VExpr}
    {parDomEs : List LkExpr} {H2 : LkHeapMap} {lctxN' : List (BitVec 64)} {lh' ngIdx' : BitVec 64}
    (hFidsL : parFids.length = params.length) (hDomEsL : parDomEs.length = params.length)
    (hFidsNd : parFids.Nodup) (hncLe : lkIt.ctors.length ≤ 64)
    (hngLe : ngIdx'.toNat + 2700000 + lkIt.ctors.length * (64 * 257) ≤ 0xFFFFFFFF)
    (hB8Ctors : ∀ c ∈ lkIt.ctors, tcBound8Expr c.type = true ∧ v2ObsExprNoLet c.type = true)
    (hLctxOk2 : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H2 lctxN' lh'
      ⟨((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2))⟩)
    (hLctxInPar2 : ∀ id tyE, v2ObsLctxFvarTy H2 lctxN' id tyE →
      ∃ k, ∃ (hk : k < parFids.length) (hkd : k < parDomEs.length),
        id = parFids[k]'hk ∧ tyE = parDomEs[k]'hkd)
    (hParRng2 : ∀ j (hj : j < parFids.length),
      ∃ n, parFids[j]'hj = .num lkKernelFreshName n ∧ n < ngIdx'.toNat)
    (hParS6_2 : ∀ j (hj : j < parDomEs.length),
      lkExprLC (parDomEs[j]'hj) ∧
      UnivV2Tc4Part2Meta.v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0)
        (parDomEs[j]'hj)) :
    let plan := s3PlanFull lkKernelFreshName lkIt.name (parFids.zip parDomEs) ngIdx'.toNat
      lkIt.ctors
    (∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan) ∧
    v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan ∧
    plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)) ∧
    v2ObsLctxMatchesPlan plan H2 lctxN' ∧
    (∀ p ∈ (s3PlanCtors lkKernelFreshName lkIt.name parFids ngIdx'.toNat lkIt.ctors).1,
      plan p.1 = some (.cdecl p.2)) ∧
    (∀ (k : Nat) (hk : k < params.length) (hkf : k < parFids.length) (ptyE : LkExpr),
      plan (parFids[k]'hkf) = some (.cdecl ptyE) →
      lkExprLC ptyE ∧ TrExprS envInd lkenvTmp lps
        ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        ptyE (params[k]'hk)) := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun j => us1.getD j 0
  let parPairs := parFids.zip parDomEs
  let plan := s3PlanFull lkKernelFreshName lkIt.name parPairs ngIdx'.toNat lkIt.ctors
  have hHv3 : ∀ j, v1 j ≤ 3 := fun j => by
    dsimp only [v1, us1, List.getD]; by_cases hj : j < lps.length <;> simp [hj]
  have hParFstEq : parPairs.map Prod.fst = parFids := by
    dsimp only [parPairs]; rw [List.map_fst_zip (by omega)]
  have ⟨hAllNd, hPlanWf, hPlanS7⟩ := s3Plan_full_wf (pfxNm := lkKernelFreshName)
    (indNm := lkIt.name) (parPairs := parPairs) (ngBase := ngIdx'.toNat) (ctors := lkIt.ctors)
    (lps := lps) (v := v1)
    (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hjL : j < parFids.length := by simp [parPairs] at hj; omega
      simpa [parPairs] using hParRng2 j hjL)
    (hParFstEq ▸ hFidsNd)
    (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hjL : j < parDomEs.length := by simp [parPairs] at hj; omega
      exact UnivV2Tc4Part2Meta.v2Sort6Bound_to_sort7Type
        (by simpa [parPairs, v1, us1] using (hParS6_2 j hjL).2))
    (fun c hc => v2Sort6Bound_of_tcBound8 hHv3 (hB8Ctors c hc).1)
  have hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)) := by
    refine s3Plan_ofList_sentinel fun p hp hEq => ?_
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨n, hn, hlt⟩ := hParRng2 j (by simp [parPairs] at hj; omega)
      simp only [parPairs, List.getElem_zip] at hEq; rw [hn] at hEq; injection hEq with _ hkn; omega
    · obtain ⟨_, hRngC, _, _⟩ := s3Plan_ctors_spec lkKernelFreshName lkIt.name
        (parPairs.map Prod.fst) (lps := lps) (v := v1) lkIt.ctors ngIdx'.toNat
      obtain ⟨k, hk, _, hhi⟩ := hRngC p h2
      rw [hk] at hEq; injection hEq with _ hkn
      have hCtorB : (s3PlanCtors lkKernelFreshName lkIt.name (parPairs.map Prod.fst)
          ngIdx'.toNat lkIt.ctors).2 ≤ ngIdx'.toNat + lkIt.ctors.length * (64 * 257) := by
        have goC : ∀ (cs : List LkConstructor) (n0 : Nat),
            (s3PlanCtors lkKernelFreshName lkIt.name (parPairs.map Prod.fst) n0 cs).2 ≤
              n0 + cs.length * (64 * 257) := by
          intro cs; induction cs with
          | nil => intro n0; exact Nat.le_refl _
          | cons c cs ihc =>
            intro n0; dsimp only [s3PlanCtors]
            have hF := f0_s3PlanFieldLoop_le lkKernelFreshName lkIt.name 64 n0
              (s3PlanPeelParams (parPairs.map Prod.fst) c.type)
            have := ihc (s3PlanFieldLoop lkKernelFreshName lkIt.name n0 64
              (s3PlanPeelParams (parPairs.map Prod.fst) c.type)).2
            simp only [List.length_cons]; omega
        exact goC lkIt.ctors ngIdx'.toNat
      omega
  have hMatchP2 : v2ObsLctxMatchesPlan plan H2 lctxN' := fun id tyE hTy => by
    obtain ⟨k, hk, hkd, rfl, rfl⟩ := hLctxInPar2 id tyE hTy
    exact s3Plan_ofList_lookup hAllNd (List.mem_append_left _
      (by have hlt : k < parPairs.length := by simp [parPairs]; omega
          have hmem := List.getElem_mem hlt; simpa [parPairs] using hmem))
  have hPlanCtors : ∀ p ∈ (s3PlanCtors lkKernelFreshName lkIt.name parFids ngIdx'.toNat
      lkIt.ctors).1, plan p.1 = some (.cdecl p.2) := fun p hp =>
    s3Plan_ofList_lookup hAllNd (List.mem_append_right _ (hParFstEq.symm ▸ hp))
  refine ⟨hPlanWf, hPlanS7, hPlanSent, hMatchP2, hPlanCtors, fun k hk hkf ptyE hPlanK => ?_⟩
  have hPlanDom : plan (parFids[k]'hkf) = some (.cdecl (parDomEs[k]'(by omega))) :=
    s3Plan_ofList_lookup hAllNd (List.mem_append_left _
      (by have hlt : k < parPairs.length := by simp [parPairs]; omega
          simpa [parPairs] using List.getElem_mem hlt))
  dsimp only [plan] at hPlanDom
  rw [hPlanDom] at hPlanK; injection hPlanK with hcd; injection hcd with hEqE; subst hEqE
  have hSplK : (⟨((parFids.zip params).reverse).map
      (fun p => (some p.1, .vlam p.2))⟩ : VLCtx).entries =
      ((((parFids.drop (k + 1)).zip (params.drop (k + 1))).reverse).map
        (fun p => (some p.1, .vlam p.2))) ++
      (some (parFids[k]'hkf), .vlam (params[k]'hk)) ::
      (((parFids.take k).zip (params.take k)).reverse).map
        (fun p => (some p.1, .vlam p.2)) := by
    have h1 := f0_parEntries_split (xs := parFids) (ys := params) (by omega) (k := k + 1)
    rw [List.take_succ_eq_append_getElem hkf,
      List.take_succ_eq_append_getElem hk,
      List.zip_append (by simp; omega)] at h1
    simpa using h1
  obtain ⟨tyE0, hTy0, hTr0⟩ := hLctxOk2.1.2.2.2.1 _ _ _ _ hSplK
  have hEq0 : tyE0 = parDomEs[k]'(by omega) := by
    have hP0 := hMatchP2 _ _ hTy0; dsimp only [plan] at hP0; rw [hPlanDom] at hP0
    injection hP0 with hcd0; injection hcd0 with heq0; exact heq0.symm
  exact ⟨(hParS6_2 k (by omega)).1, hEq0 ▸ hTr0⟩

private theorem f0_stage3_after_addConst_pre8
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx'
      lh' ln' ic' nindices lv' rl' rn' elimLvl' aci : BitVec 64}
    {isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32}
    {par' ta seen0 added0 idx0 min0 lctxN' : List (BitVec 64)}
    {H2 H6 H7 H8 : LkHeapMap} {ext1 ext7 : AllocMap}
    {ed2 ed7 : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkenv : LkEnv} {lkIt : LkInductiveType}
    {F : Mem 64 → Prop} {m7 m8 : Mem 64}
    (hLc2 : LiveLctxChainMemSafe H2 lctxN' lh')
    (hRt6 : rt ≠ 0#64) (hCtx6 : st + 4912#64 ≠ 0#64) (hLcI6 : st + 168#64 ≠ 0#64)
    (hTc6 : sfSafeTcInv (H6, ext1) stRaw envRaw td1) (hNg6 : td1.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hSp6 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed2 td1
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
             cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
             cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
             cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
             cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
             array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
             v2ObsRecScratchMem st F)))))
    (hLe26 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed2.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))))) H2 H6)
    (hSub67 : H6 ⊆_heap H7)
    (hKeep7 : ∀ q c,
      (∀ mx, (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
          (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
            (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
               cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
               cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
               cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
               cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
               cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
               cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
               array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
               v2ObsRecScratchMem st F)))) mx → q ∈ mx) → ext1 q = some c → ext7 q = some c)
    (hExtNew7 : ∀ q c, ext7 q = some c →
      (ed7.es ≠ 0#64 ∧ q = ed7.es) ∨ ((ed2.es ≠ 0#64 → q ≠ ed2.es) ∧ ext1 q = some c))
    (hEnv7 : sfSafeEnvInv (H7, ext7) envRaw ed7) (hAr7 : v2EnvRecArityOk (H7, ext7) ed7)
    (hInv7 : v2HeapInv H7 (bagAdd ed7.bag (bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))))))
    (hm7 : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext7 ⋆ ed7.mem (H7, ext7) envRaw ⋆
      td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
             cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
             cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
             cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
             cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
             array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
             v2ObsRecScratchMem st F)))) m7)
    (hAl7 : V2IndObsEnvTableAligned m7 ed7
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot7 : v2ObsEnvSlotsMatch H7 ed7
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hLe78 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd ed7.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))))))))) H7 H8)
    (hInv8 : v2HeapInv H8 (bagAdd td1.bag (bagAdd ed7.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))))))))
    (hm8 : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆ ed7.mem (H7, ext7) envRaw ⋆
      td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
             cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
             cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
             cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
             cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
             array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
             v2ObsRecScratchMem st F)))) m8) :
    let Rrest := bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
      (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
        (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
    let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
    let Fcc := v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
      (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
        (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
         cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
         cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
         cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
         cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
         cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
         cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
         cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
         array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
         v2ObsRecScratchMem st F))
    LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag Rkeep))) H6 H8 ∧
    LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H8 ∧
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H8 ext7 ed7 td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest) Fcc m8 ∧
    V2IndObsEnvTableAligned m8 ed7
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) ∧
    v2ObsEnvSlotsMatch H8 ed7
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) := by
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
    (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
      (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added0 ⋆ v2ObsRecScratchMem st F
  let Fcc := v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
    (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Ftail)
  have hLe68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd td1.bag Rkeep))) H6 H8 :=
    f0_leOn_s3 (hSub67.to_on.anti fun _ _ => trivial) hLe78
      (fun _ => Nat.le_refl _) (fun q => by simp only [Rkeep, Rrest, bagAdd]; omega)
  have hLe28 : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H8 :=
    f0_leOn_s3 (hLe26.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, Rrest, rcSupp, bagAdd] at hq ⊢; omega) hLe68
      (fun _ => Nat.le_refl _) (fun q => by simp only [Rkeep, Rrest, bagAdd]; omega)
  have hWf8 := hInv8.1.1
  have hSp8 : v2ExtFramedSplit ext7 0#64 stRaw envRaw ed7 td1
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr' Fcc) := fun q c hq => by
    rcases hExtNew7 q c hq with ⟨hes7, rfl⟩ | ⟨hne0, hq1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes7, rfl⟩)))
    · rcases hSp6 q c hq1 with h | h | h | ⟨h0, rfl⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd rfl (hne0 h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hLc8 : LiveLctxChainMemSafe H8 lctxN' lh' := by
    cases hLc2 with
    | nil => exact .nil
    | cons hnin hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLe28 (heapClosed_reach H2 _) (TwoZoneReach.root
        (by simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1,
              bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent htl)
  have hm8' : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' H8 ext7 ed7 td1 Fcc) m8 := by
    have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H7) (HB := H8))
      (by fperm hm8 : (ed7.mem (H7, ext7) envRaw ⋆ _) m8)
    have h2 := sep_mono (fun _ => v2_tc_mem_mono_ext (HB := H8) (extB := ext7)
      (fun q c hmem hq =>
        hKeep7 q c (fun mx hmx => sep_mem_of_left hmx fun _ => hmem _) hq))
      (by fperm h1 : (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆ _) m8)
    unfold v2IndTcSliceMem; fperm h2
  refine ⟨hLe68, hLe28,
    ⟨hRt6, hCtx6, hLcI6,
     sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv7
       (lkDecodePreservesOn_of_heapLeOn
         (hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
           simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)) hWf8,
     sfSafeTcInv_preserve (KeepRaw := fun q =>
       ∀ mx, td1.mem (H6, ext1) stRaw rt pool envRaw mx → q ∈ mx) hTc6
       (lkDecodePreservesOn_of_heapLeOn
         (hLe68.anti fun _ => heapReach_mono_roots fun q hq => by
           simp only [rcSupp, bagAdd] at hq ⊢; omega)
         (fun q c hK hq => hKeep7 q c
           (fun mx hmx => sep_mem_of_left hmx fun _ => hK _) hq)),
     v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv7 hAr7 hWf8
       (hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
         simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega),
     hNg6, hLc8, hInv8, hSp8,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H8) (rt := rt) (pool := pool) hSp8
       q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm8'⟩,
    v2Obs_envTableAligned_of_leOn hEnv7
      (hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      hInv7
      (by have hB : bagAdd ed7.bag (bagAdd td1.bag Rkeep) =
            bagAdd td1.bag (bagAdd ed7.bag Rkeep) := by funext q; simp only [bagAdd]; omega
          exact hB ▸ hInv8)
      (by fperm hm7) (by unfold v2IndTcSliceMem at hm8'; fperm hm8') hAl7,
    v2Obs_envSlotsMatch_mono (R := bagAdd td1.bag Rkeep) hEnv7 hWf8
      (hLe78.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, Rrest, rcSupp, bagAdd] at hq ⊢; omega) hSlot7⟩

private theorem f0_stage3_after_addConst
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {plan : SfFVarStore} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {parDomEs : List LkExpr} {resLvl : VLevel} {uRes : LkLevel}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx'
      lh' ln' ic' nindices lv' rl' rn' elimLvl' aci : BitVec 64}
    {isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32}
    {par' ta seen0 added0 idx0 min0 lctxN' : List (BitVec 64)}
    {H2 H6 H7 H8 : LkHeapMap} {ext1 ext7 : AllocMap}
    {ed2 ed7 : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {rest : Bag}
    {F : Mem 64 → Prop} {m7 m8 : Mem 64}
    (hFresh : EnvFreshAligned lkenv env) (hNd : lps.Nodup)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hPiSort : v2ObsIsPiSort lkIt.type = true) (hClean2 : v2ObsCtorFieldsClean lkenv lkIt = true)
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hMatchP2 : v2ObsLctxMatchesPlan plan H2 lctxN')
    (hPlanCtors : ∀ p ∈ (s3PlanCtors lkKernelFreshName lkIt.name parFids ngIdx'.toNat
      lkIt.ctors).1, plan p.1 = some (.cdecl p.2))
    (hParLen : nparams.toNat = params.length)
    (hParDomTr : ∀ (k : Nat) (hk : k < nparams.toNat) (hkf : k < parFids.length) (ptyE : LkExpr),
      plan (parFids[k]'hkf) = some (.cdecl ptyE) →
      lkExprLC ptyE ∧
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        ptyE (params[k]'(by omega)))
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
    (hB8Ctors : ∀ c ∈ lkIt.ctors, tcBound8Expr c.type = true ∧ v2ObsExprNoLet c.type = true)
    (hCtorLvls :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
          (vd0.addIndTypes env) lps (fun j => us.getD j 0) c.type)
    (hCanonHooks : ∀ (vCtors : List VInductCtor),
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hPosWhnfAll :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 lkIt)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hniEq : nindices.toNat = indices.length) (hniLe : nindices.toNat ≤ 16)
    (hparL : par'.length = 16) (htaL : ta.length = 32) (hseen0L : seen0.length = 64)
    (hadded0L : added0.length = 68) (hidx0L : idx0.length = 16) (hmin0L : min0.length = 64)
    (hFidsL : parFids.length = params.length) (hDomEsL : parDomEs.length = params.length)
    (hFidsNd : parFids.Nodup) (hΔparToV :
      (VLCtx.toVCtx ⟨((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2))⟩) =
        params.reverse)
    (hngLe : ngIdx'.toNat + 2700000 + lkIt.ctors.length * (64 * 257) ≤ 0xFFFFFFFF)
    (hRecIff : (isRec' ≠ 0#32) ↔ isRecB = true) (hImpIff : (isImp' ≠ 0#32) ↔ isImpredB = true)
    (hKIff : (isK' ≠ 0#32) ↔ isKB = true) (hPrjIff : (hasPrj' ≠ 0#32) ↔ hasProjsB = true)
    (hEtaIff : (hasEta' ≠ 0#32) ↔ hasEtaB = true) (hLEIff : (hasLE' ≠ 0#32) ↔ hasLEB = true)
    (hNzIff : (isNz ≠ 0#32) ↔ isNotZeroB = true)
    (hKeq : isKB = lkIt.isK) (hLEeq : hasLEB = lkIt.hasLargeElim)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hIsKArity : isKB = true → ∀ c ∈ lkIt.ctors, v2ForallArity c.type ≤ nparams.toNat)
    (hNoRecDom : isRecB = false → ∀ c ∈ lkIt.ctors, ∀ d, v2Obs_inForallDom c.type d →
      v2Obs_lkExprHasOcc lkIt.name d = false)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hRnNe : rn' ≠ 0#64) (hLvNe : lv' ≠ 0#64) (hRlNe : rl' ≠ 0#64) (hIcNe : ic' ≠ 0#64)
    (hElNe : elimLvl' ≠ 0#64) (_haci0 : aci ≠ 0#64)
    (hLps2 : LiveLpsIn H2 lparams lps)
    (hLpsRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) lparams)
    (hIndT2 : LkInductiveType.Realizes H2 LkPersistMap.empty lkIt indType)
    (hIndTRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) indType)
    (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) indName)
    (hOrig2 : LiveExprIn H2 origTy lkIt.type)
    (hOrigRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) origTy)
    (hCtors2 : LkListRealizes H2 LkPersistMap.empty (LkConstructor.Realizes H2 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) ctors)
    (hPfx2 : LiveNameIn H2 ngPfx lkKernelFreshName)
    (hRn2 : LiveNameIn H2 rn' (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) rn')
    (hLv2 : LiveLevelsIn H2 lv' (lps.map LkLevel.param))
    (hLvRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) lv')
    (hRl2 : LiveLevelIn H2 rl' uRes)
    (hRlRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) rl')
    (hIc2 : LiveExprIn H2 ic' (.const lkIt.name (lps.map LkLevel.param)))
    (hIcRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) ic')
    (hElLive2 : (hasLEB = false ∧ elimLvl' = 1#64 ∧ LiveLevelIn H2 elimLvl' .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H2 elimLvl' (.param uNm)))
    (hElRk : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
        (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
          (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) elimLvl')
    (hParEach : ∀ k (hk : k < params.length) (hkl : k < par'.length) (hkf : k < parFids.length)
      (hkd : k < parDomEs.length),
      LiveExprIn H2 (par'[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H2 lctxN' (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
      TrExprS env lkenv lps
        ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        (parDomEs[k]'hkd) (params[k]'hk))
    (hParRk : ∀ j (_hj : j < nparams.toNat) (hjl : j < par'.length),
      HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))) (par'[j]'hjl))
    (hEnv2Ne : envRaw ≠ 0#64) (hLc2 : LiveLctxChainMemSafe H2 lctxN' lh')
    (hCd2 : v2ObsLctxAllCdecl H2 lctxN')
    (hFrL2 : v2ObsLctxFreshAt lkKernelFreshName ngIdx' H2 lctxN')
    (hNdL2 : v2ObsLctxNoDup H2 lctxN')
    (hTdVer2 : td1.envVer = lkTcEnvVerTag envRaw ed2.ver)
    (hMeta2 : v2ObsEnvMetaMatch ed2 lkenv)
    (hLctxOk2 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H2 lctxN' lh' ⟨((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2))⟩)
    (hTdNgOk2 : ∃ tdPfxNm, LiveNameIn H2 td1.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td1.ngIdx.toNat)
    (hRt6 : rt ≠ 0#64) (hCtx6 : st + 4912#64 ≠ 0#64) (hLcI6 : st + 168#64 ≠ 0#64)
    (hTc6 : sfSafeTcInv (H6, ext1) stRaw envRaw td1) (hNg6 : td1.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hSp6 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed2 td1
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
             cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
             cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
             cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
             cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
             array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
             v2ObsRecScratchMem st F)))))
    (hLe26 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed2.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))))) H2 H6)
    (hLe26Td : LkHeapLeOn (HeapReach H2 (rcSupp td1.bag)) H2 H6) (hSub67 : H6 ⊆_heap H7)
    (hKeep7 : ∀ q c,
      (∀ mx, (td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
          (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
            (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
               cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
               cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
               cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
               cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
               cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
               cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
               array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
               v2ObsRecScratchMem st F)))) mx → q ∈ mx) → ext1 q = some c → ext7 q = some c)
    (hExtNew7 : ∀ q c, ext7 q = some c →
      (ed7.es ≠ 0#64 ∧ q = ed7.es) ∨ ((ed2.es ≠ 0#64 → q ≠ ed2.es) ∧ ext1 q = some c))
    (hEnv7 : sfSafeEnvInv (H7, ext7) envRaw ed7) (hAr7 : v2EnvRecArityOk (H7, ext7) ed7)
    (hInv7 : v2HeapInv H7 (bagAdd ed7.bag (bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr aci) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest))))))))))))
    (hm7 : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext7 ⋆ ed7.mem (H7, ext7) envRaw ⋆
      td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
             cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
             cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
             cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
             cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
             array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
             v2ObsRecScratchMem st F)))) m7)
    (hVer7 : ed7.ver = ed2.ver + 1#64 ∨ ed7.ver = ed2.ver + 2#64)
    (hAl7 : V2IndObsEnvTableAligned m7 ed7
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlot7 : v2ObsEnvSlotsMatch H7 ed7
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hQi7 : ed7.qi = ed2.qi) (hTl7 : ed7.tl = ed2.tl)
    (hLe78 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd ed7.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))))))))) H7 H8)
    (hInv8 : v2HeapInv H8 (bagAdd td1.bag (bagAdd ed7.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))))))))
    (hm8 : (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext7 ⋆ ed7.mem (H7, ext7) envRaw ⋆
      td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
             cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
             cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
             cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
             cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
             array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
             v2ObsRecScratchMem st F)))) m8) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2Rd64 (st + 80#64) (fun ctors0 m9 =>
      ∃ k, v2IndCheckCtorsLoop Γc st rt
        (v2IndCheckCtorsEnd Γc st rt
          (fun r m3 => r.1 = 0#32 →
            (∃ vCtors : List VInductCtor,
              v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
                lkIt params indices resLvl vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB
                hasLEB ∧
              V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
                (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) ∧
            (∀ envRaw' H3' ext3' ed3' R_c R_e,
              (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 → sfSafeEnvInv (H3', ext3') envRaw' ed3' →
              (ed3'.mem (H3', ext3') envRaw' ⋆ R_e) m3 → v2ObsEnvMetaMatch ed3' lkenv)))
        k ctors0 0#64 0#32 m9) m8 := by
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
  let envInd := vd0.addIndTypes env; let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
    (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
      (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  obtain ⟨hLe68, hLe28, hPre8, hAl8, hSlot8⟩ :=
    f0_stage3_after_addConst_pre8 hLc2 hRt6 hCtx6 hLcI6 hTc6 hNg6 hSp6 hLe26 hSub67 hKeep7
      hExtNew7 hEnv7 hAr7 hInv7 hm7 hAl7 hSlot7 hLe78 hInv8 hm8
  have hWf8 := hInv8.1.1; have hm8' := hPre8.2.2.2.2.2.2.2.2.2.2.2
  have hShRk : lh' ≠ 1#64 → HeapReach H2 (rcSupp Rkeep) lh' :=
    pl_lctx_lh_reach hLc2 fun q hq => by simp only [Rkeep, bagAdd]; omega
  have hCd8 := v2Obs_lctxAllCdecl_mono hLe28 hLc2 hShRk hCd2
  have hFr8 := v2ObsLctxFreshAt_mono hLe28 hWf8 hLc2 hShRk (Nat.le_refl _) hFrL2
  have hNd8 := v2ObsLctxNoDup_mono hLe28 hWf8 hLc2 hShRk hNdL2
  have hLctx8 := pl_s3LctxOk_mono (R := bagAdd (v2BagOfOptPtr ngPfx) Rrest) hWf8
    (hLe28.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rrest, rcSupp, bagAdd] at hq ⊢; omega) hLctxOk2
  have hMatchP8 : v2ObsLctxMatchesPlan plan H8 lctxN' := fun id tyE hTy =>
    hMatchP2 id tyE (pl_lctxFvarTy_back hLc2 hWf8 hShRk hLe28 hTy)
  have hLe28_td : LkHeapLeOn (HeapReach H2 (rcSupp td1.bag)) H2 H8 :=
    f0_leOn_s3 hLe26Td
      (hLe68.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
  have hTdNg8 : ∃ tdPfxNm, LiveNameIn H8 td1.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td1.ngIdx.toNat := by
    obtain ⟨p0, hP0, hOk0⟩ := hTdNgOk2
    exact ⟨p0, liveNameIn_mono_on hLe28_td (heapClosed_reach H2 _) (TwoZoneReach.root (by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega))
      hP0, hOk0⟩
  have hRdy8 : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps
      lkKernelFreshName H8 envRaw ed7 lctxN' td1 :=
    ⟨⟨v2ObsWire_lkKernelFreshName_ne_num,
      v2ObsWire_lctxAllFvarPfx_mono hLe28 hLc2 hShRk hLctxOk2.2.2.2.1,
      let ⟨p0, hP0, hOk0⟩ := hTdNg8; ⟨p0, hP0, hOk0.1⟩⟩,
     hTdNg8,
     Or.inl (hTdVer2 ▸ hVer7.elim
       (fun h => h ▸ f0_stage3_ver_ne hEnv2Ne (Or.inl rfl))
       (fun h => h ▸ f0_stage3_ver_ne hEnv2Ne (Or.inr rfl)))⟩
  have hMeta8Base : v2ObsEnvMetaMatch ed7 lkenv := ⟨hQi7 ▸ hMeta2.1, hTl7 ▸ hMeta2.2⟩
  have hMeta8Tmp : v2ObsEnvMetaMatch ed7 lkenvTmp := hMeta8Base
  refine ⟨ctors, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm8'
      fperm hm8',
    ⟨lkIt.ctors.length, f0_checkCtors_loop deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf
      hSemM hSemA hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hFresh hNd hIndAbs hRecAbs
      hPiSort hClean2 hMeta8Base hMeta8Tmp hst192 hst2352 hst2480 hnpLe hniLe hParLen
      hniEq hncEq hncLe hparL hadded0L hidx0L hmin0L (by omega) hFidsNd rfl hΔparToV
      hRecIff hImpIff hKIff hPrjIff hEtaIff hLEIff hNzIff hKeq hLEeq hResTr hImpZero
      hIsKArity hNoRecDom hIndTr hHook hNonLit hProjNoOcc hB8Ctors hCtorLvls hParamAl
      hPosWhnfAll hCanonHooks hParDomTr hRnNe hLvNe hRlNe hIcNe hElNe
      lkIt.ctors.length (cs := ctors) (seen_n := 0#64) (ngIdx := ngIdx') (rc := 0#32)
      (te := tmpErr') (ta := ta) (seen := seen0) (H := H8) (ext := ext7) (td := td1)
      (csRem := lkIt.ctors) (vDone := []) (m := m8)
      rfl (by simp) (by simp) htaL hseen0L
      (v2Obs_listRealizes_monoOn_s1
        (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
        hLe28 (heapClosed_reach H2 _)
        (fun _ _ hS => v2Obs_ctor_realizes_monoOn_s1 hLe28 (heapClosed_reach H2 _) hS)
        hCtorsRk hCtors2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) ctors hCtorsRk)
      (liveLpsIn_mono_on hLe28 (heapClosed_reach H2 _) hLpsRk hLps2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) lparams hLpsRk)
      (v2Obs_indType_realizes_monoOn_s1 hLe28 (heapClosed_reach H2 _) hIndTRk hIndT2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) indType hIndTRk)
      (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) hIndNmRk hIndNm2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmRk)
      (liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) hOrigRk hOrig2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) origTy hOrigRk)
      (v2Obs_listRealizes_monoOn_s1
        (P := fun Hx => LkConstructor.Realizes Hx LkPersistMap.empty)
        hLe28 (heapClosed_reach H2 _)
        (fun _ _ hS => v2Obs_ctor_realizes_monoOn_s1 hLe28 (heapClosed_reach H2 _) hS)
        hCtorsRk hCtors2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) ctors hCtorsRk)
      (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx2
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
        omega)) hPfx2)
      (liveNameIn_mono_on hLe28 (heapClosed_reach H2 _) hRnRk hRn2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) rn' hRnRk)
      (liveLevelsIn_mono_on hLe28 (heapClosed_reach H2 _) hLvRk hLv2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) lv' hLvRk)
      (liveLevelIn_mono_on hLe28 (heapClosed_reach H2 _) hRlRk hRl2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) rl' hRlRk)
      (liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) hIcRk hIc2)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) ic' hIcRk)
      (hElLive2.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, liveLevelIn_mono_on hLe28
          (heapClosed_reach H2 _) hElRk h3⟩)
        (fun ⟨h1, uNm, h2, h3⟩ => ⟨h1, uNm, h2, liveLevelIn_mono_on hLe28
          (heapClosed_reach H2 _) hElRk h3⟩))
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
        (fun _ hq => TwoZoneReach.root hq) elimLvl' hElRk)
      (fun j hj hjl hjf =>
        let ⟨hFvJ, hTyJ, _⟩ := hParEach j (by omega) hjl (by omega) (by omega)
        ⟨liveExprIn_mono_on hLe28 (heapClosed_reach H2 _) (hParRk j hj hjl) hFvJ,
         v2FvarInLctx_mono hLe28 hLc2 hShRk
           (let ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hc, hcd, hi, hf, hu, ht⟩ := hTyJ
            ⟨p, dp, np, hp, hc,
              Or.inl ⟨ip, fp, up, tp, idx, un, _, bi, hcd, hi, hf, hu, ht⟩⟩),
         heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe28
           (fun _ hq => TwoZoneReach.root hq) _ (hParRk j hj hjl)⟩)
      (v2Obs_parLctxOk_mono hLe28 hLc2 hShRk
        (fun j hj hjl => hParRk j (by omega) hjl)
        ⟨parFids, parDomEs, hFidsL, hDomEsL, hFidsNd, hParEach⟩)
      (fun _ hj => by simp at hj)
      (fun _ => ⟨by omega, hPlanCtors, rfl, .nil, fun _ h => by simp at h,
        fun _ h => by simp at h, hAl8, hSlot8, hCd8, hFr8, hNd8, hLctx8, hMatchP8, hRdy8,
        ⟨ed2.ver, if ed7.ver = ed2.ver + 1#64 then 1 else 2,
          by split <;> omega,
          by rcases hVer7 with h1 | h2
             · simp [h1]
             · by_cases h1 : ed7.ver = ed2.ver + 1#64
               · simp [h1]
               · simp [h2],
          hTdVer2⟩⟩)
      hAl8 hSlot8 hCd8 hPre8⟩⟩

private theorem f0_stage3_perm_preCc
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx'
      lh' ln' ic' nindices lv' rl' rn' elimLvl' : BitVec 64}
    {isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32}
    {par' ta seen0 added0 idx0 min0 lctxN' : List (BitVec 64)}
    {H2 : LkHeapMap} {ext1 : AllocMap} {ed2 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m2 : Mem 64}
    (hPre2 : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H2 ext1 ed2 td1 lctxN'
      (bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx)
        rest))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
           cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
           cell (t := i32) (st + 160#64) isRec' ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m2) :
    v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H2 ext1 ed2 td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2BagOfArrPrefix nparams.toNat par')
          (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
            (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
           cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
           cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆
           cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
           cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
           cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆
           array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) added0 ⋆
           v2ObsRecScratchMem st F))) m2 := by
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
    (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
      (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added0 ⋆ v2ObsRecScratchMem st F
  let Fcc := v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
    (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Ftail)
  have hRownEq : bagAdd (v2BagOfOptPtr ngPfx) Rrest =
      bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest) := by
    funext q; simp only [Rrest, v2CtOwnedBag, bagAdd]; omega
  have hPerm2 : ∀ mx, v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr' Fcc mx ↔
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
          (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
             cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
             cell (t := i32) (st + 160#64) isRec' ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
        mx := by
    intro mx; unfold v2IndTcOuterMem Fcc v2IndPosExtraMem v2CtExtraMem v2CcExtraMem
      v2ObsStage36TailMem; dsimp only [Ftail]
    constructor <;> intro h <;> fperm h
  obtain ⟨hRt2, hCtx2, hLctxI2, hEnv2, hTc2, hAr2, hNg2B, hLc2, hInv2, hSp2, _, hm2⟩ := hPre2
  have hSpCc := v2Obs_extSplit_dom_eq hSp2 (fun q mx hmx h0 => h0 mx ((hPerm2 mx).mp hmx))
  exact ⟨hRt2, hCtx2, hLctxI2, hEnv2, hTc2, hAr2, hNg2B, hLc2, hRownEq.symm ▸ hInv2, hSpCc,
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool) hSpCc q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    sep_mono_r (fun mx hmx => by
      unfold v2IndTcSliceMem at hmx ⊢
      exact sep_mono (fun my hmy => sep_mono (fun mz hmz => (hPerm2 mz).mpr hmz) hmy) hmx) hm2⟩

public section

/-- **Zero-TC-Hyp Compiled Stage-3 Extraction (`v2IndFull0Tc_stage3_check_ctors_castB`):**
discharges compiled `lk_v2_ind_check_ctors` directly on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` with **ZERO TC hypotheses**, delivering:
- `v2Stage3CheckOkCastB`,
- `V2IndObsWireSt3` (plugs directly into Stages 4–6 of `UnivV2IndObsLiveCore*`!), AND
- `∀ envRaw H3 ext3 ed3 R_c R_e, ... → v2ObsEnvMetaMatch ed3 lkenv` (for Stage 4 `qiBit`!). -/
theorem v2IndFull0Tc_stage3_check_ctors_castB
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
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {m2 : Mem 64} {Q2 : Post [i32]}
    (hFresh : EnvFreshAligned lkenv env)
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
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
    (hB8Ctors : ∀ c ∈ lkIt.ctors, tcBound8Expr c.type = true ∧ v2ObsExprNoLet c.type = true)
    (hCtorLvls :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
          (vd0.addIndTypes env) lps (fun j => us.getD j 0) c.type)
    (hCanonHooks : ∀ (vCtors : List VInductCtor),
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hPosWhnfAll :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ parFids : List LkName, parFids.length = params.length →
        f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 lkIt)
    (hSt2 : V2IndObsWireSt2 env lkenv rt pool st lps lkIt params indices resLvl (v2Obs_okInd1 lps)
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
    (hParChain :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ envRaw stRaw lh ngIdx H2 ext2 td2 lctxN2 par parFids parDomEs R_c R_t,
        (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆ cell64 (st + 200#64) ngIdx ⋆
         cell64 (st + 4912#64) stRaw ⋆ array64 (st + 272#64) par ⋆ R_c) m2 →
        LkLiveHeapInv rt H2 m2 → sfSafeTcInv (H2, ext2) stRaw envRaw td2 →
        LiveLctxChainMemSafe H2 lctxN2 lh →
        (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R_t) m2 →
        par.length = 16 → parFids.length = params.length → parDomEs.length = params.length →
        parFids.Nodup →
        (∀ k (hk : k < params.length) (hkl : k < par.length) (hkf : k < parFids.length)
            (hkd : k < parDomEs.length),
          LiveExprIn H2 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
          v2ObsLctxFvarTy H2 lctxN2 (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
          TrExprS env lkenv lps
            ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
            (parDomEs[k]'hkd) (params[k]'hk)) →
        f0Stage3ParChainOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)) (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps H2 lctxN2 lh
          parFids parDomEs
          ⟨((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2))⟩ ngIdx td2)
    (hQ2 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_ctors" [i64] [i32]
      (st, ()) m2 Q2 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_ctors" [i64] [i32]
      (st, ()) m2
      (fun r m3 => Q2 r m3 ∧ (r.1 = 0#32 →
        (∃ vCtors : List VInductCtor,
          v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            lkIt params indices resLvl vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB
            hasLEB ∧
          V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
            (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) ∧
        (∀ envRaw H3 ext3 ed3 R_c R_e,
          (cell64 (st + 16#64) envRaw ⋆ R_c) m3 → sfSafeEnvInv (H3, ext3) envRaw ed3 →
          (ed3.mem (H3, ext3) envRaw ⋆ R_e) m3 → v2ObsEnvMetaMatch ed3 lkenv)))
      (fun _ _ _ _ => False) := by
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl := ⟨lps.length, params, resLvl, hasLEB, isKB, [vIt0]⟩
  let envInd := vd0.addIndTypes env; let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hCcSpec := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.2.2.2.1
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hInc := hL12.1.2.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  have hCval := hL12.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAxVal := hL12.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCiAx := hL12.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Unpack `hSt2` cleanly
  obtain ⟨hFull2, hClean2, hData2, hNg2⟩ := hSt2
  rcases hFull2 with ⟨hNd, hIndAbs, hRecAbs, hPiSort, envRaw, stRaw, lparams, nparams, indType,
    indName, origTy, ctors, nctors, h⟩
  rcases h with ⟨ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', h⟩
  rcases h with ⟨isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta, h⟩
  rcases h with ⟨seen0, added0, idx0, min0, H2, ext1, ed2, td1, lctxN', pfxNm, uRes, parFids0,
    Δpar0, rest, F, h⟩
  rcases h with ⟨hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hparL, h⟩
  rcases h with ⟨htaL, hseen0L, hadded0L, hidx0L, hmin0L, hngLe, _, _, _, _, h⟩
  rcases h with ⟨hLps2, hLpsR2, hIndT2, hIndTR2, hIndNm2, hIndNmR2, hOrig2, hOrigR2,
    hCtors2, hCtorsR2, h⟩
  rcases h with ⟨hPfx2, hRnNe, hRn2, hLvNe, hLv2, hRlNe, hRl2, hRlR2, hResTr, hIcNe, hIc2,
    _, hParOk2, hFrL2, hNdL2, h⟩
  rcases h with ⟨hElNe, hElLive2, hRecIff, hImpIff, hKIff, hPrjIff, hEtaIff, hLEIff, hNzIff, h⟩
  rcases h with ⟨hKeq, hLEeq, _, _, _, hIsKArity, hNoRecDom, hImpZero, _, hIndTr, hPre2, hAl2,
    hHook⟩
  obtain ⟨parFids, parDomEs, hFidsL, hDomEsL, hFidsNd, hParEach⟩ := hParOk2
  let Δpar : VLCtx := ⟨((parFids.zip params).reverse).map (fun p => (some p.1, .vlam p.2))⟩
  have hΔparToV : Δpar.toVCtx = params.reverse := f0_parSub_toVCtx (by omega)
  have hPre2_ := hPre2
  obtain ⟨hRt2, hCtx2, hLctxI2, hEnv2, hTc2, hAr2, hNg2B, hLc2, hInv2, hSp2, _, hm2⟩ := hPre2_
  have hLh2 := lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv2.1.2.2.2.2.2.1
  have hCells2 : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh' ⋆
      cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 200#64) ngIdx' ⋆
      cell64 (st + 4912#64) stRaw ⋆ array64 (st + 272#64) par' ⋆
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ td1.mem (H2, ext1) stRaw rt pool envRaw ⋆
       ed2.mem (H2, ext1) envRaw ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
       cell64 (st + 168#64 + 8#64) ln' ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
       cell64 (st + 4912#64 + 8#64) 0#64 ⋆ cell64 (st + 4912#64 + 16#64) 64#64 ⋆
       cell64 (st + 4912#64 + 24#64) 128#64 ⋆ cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆
       cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic' ⋆
       cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta ⋆
       v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
         (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
          cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
          cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
          cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
          cell (t := i32) (st + 160#64) isRec' ⋆
          v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m2 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem sfCtxMem
      at hm2
    rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
      at hm2; fperm hm2
  have ⟨hSlot2, hCdNl2, hTdVer2, hMeta2, _⟩ := hData2 envRaw stRaw lh' H2 ext1 ed2 td1 lctxN' _ _ _
    (by fperm hCells2) hLh2 hEnv2 hLc2
    (by unfold v2IndTcSliceMem at hm2; fperm hm2) (by unfold v2IndTcSliceMem at hm2; fperm hm2)
  have ⟨hPfxKf, hTdNg2⟩ := hNg2 envRaw stRaw lh' ngPfx H2 ext1 td1 lctxN' _ _ (by fperm hCells2)
    hLh2 hTc2 hLc2 (by unfold v2IndTcSliceMem at hm2; fperm hm2)
  have hPfxEq : pfxNm = lkKernelFreshName := hPfxKf pfxNm hPfx2; subst pfxNm
  have hCd2 : v2ObsLctxAllCdecl H2 lctxN' := v2Obs_lctxAllCdeclNoLet_to_allCdecl hCdNl2
  have hChain2 := hParChain envRaw stRaw lh' ngIdx' H2 ext1 td1 lctxN' par' parFids parDomEs _ _
    (by fperm hCells2) hLh2 hTc2 hLc2
    (by unfold v2IndTcSliceMem at hm2; fperm hm2) hparL hFidsL hDomEsL hFidsNd hParEach
  obtain ⟨hLctxOk2, hLctxInPar2, hParRng2, hParS6_2, hTdNgOk2⟩ := hChain2
  let plan := s3PlanFull lkKernelFreshName lkIt.name (parFids.zip parDomEs) ngIdx'.toNat
    lkIt.ctors
  obtain ⟨hPlanWf, hPlanS7, hPlanSent, hMatchP2, hPlanCtors, hParDomTr0⟩ :=
    f0_stage3_build_plan (ngIdx' := ngIdx') hFidsL hDomEsL hFidsNd hncLe (by omega) hB8Ctors
      hLctxOk2 hLctxInPar2 hParRng2 hParS6_2
  have hParDomTr : ∀ (k : Nat) (hk : k < nparams.toNat) (hkf : k < parFids.length) (ptyE : LkExpr),
      plan (parFids[k]'hkf) = some (.cdecl ptyE) →
      lkExprLC ptyE ∧ TrExprS envInd lkenvTmp lps
        ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        ptyE (params[k]'(by omega)) :=
    fun k hk hkf ptyE hP => hParDomTr0 k (by omega) hkf ptyE hP
  -- Permute `hPre2` to `v2CcExtraMem` layout and step temp `axInfo` insertion!
  let Rrest := bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
    (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
      (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Rkeep := bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rrest)
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) lv' ⋆ cell64 (st + 120#64) elimLvl' ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
    cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 256#64) 0#64 ⋆
    cell64 (st + 264#64) 0#64 ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added0 ⋆ v2ObsRecScratchMem st F
  let Fcc := v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
    (v2CcExtraMem st lparams origTy ctors rl' rn' isImp' hasPrj' hasLE' seen0 Ftail)
  have hRownEq : bagAdd (v2BagOfOptPtr ngPfx) Rrest =
      bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest) := by
    funext q; simp only [Rrest, v2CtOwnedBag, bagAdd]; omega
  have hPreCc : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H2 ext1 ed2 td1 lctxN'
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest) Fcc m2 := f0_stage3_perm_preCc hPre2
  have hRkeepEq : Rkeep = bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)) := by
    rw [← hRownEq]
  have hIndNmRk : HeapReach H2 (rcSupp Rkeep) indName := hRkeepEq ▸ hIndNmR2
  have hLpsRk : HeapReach H2 (rcSupp Rkeep) lparams := hRkeepEq ▸ hLpsR2
  have hOrigRk : HeapReach H2 (rcSupp Rkeep) origTy := hRkeepEq ▸ hOrigR2
  have hIndTRk : HeapReach H2 (rcSupp Rkeep) indType := hRkeepEq ▸ hIndTR2
  have hCtorsRk : HeapReach H2 (rcSupp Rkeep) ctors := hRkeepEq ▸ hCtorsR2
  have hRlRk : HeapReach H2 (rcSupp Rkeep) rl' := hRkeepEq ▸ hRlR2
  have hRnRk : HeapReach H2 (rcSupp Rkeep) rn' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRnNe, bagSingle,
      ↓reduceIte]; omega)
  have hLvRk : HeapReach H2 (rcSupp Rkeep) lv' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvNe, bagSingle,
      ↓reduceIte]; omega)
  have hIcRk : HeapReach H2 (rcSupp Rkeep) ic' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hIcNe, bagSingle,
      ↓reduceIte]; omega)
  have hElRk : HeapReach H2 (rcSupp Rkeep) elimLvl' := TwoZoneReach.root (by
    simp only [Rkeep, Rrest, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hElNe, bagSingle,
      ↓reduceIte]; omega)
  have hParRk : ∀ j (_hj : j < nparams.toNat) (hjl : j < par'.length),
      HeapReach H2 (rcSupp Rkeep) (par'[j]'hjl) := fun j hj hjl => by
    have hne : par'[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 (hParEach j (by omega) hjl
      (by omega) (by omega)).1).1
    exact TwoZoneReach.root (by
      have hp := f0_stage3_arrPrefix_pos nparams.toNat j par' hj hjl hne
      simp only [Rkeep, Rrest, rcSupp, bagAdd]; omega)
  -- Walk `v2IndCheckCtorsSpec` directly on real `Γc`!
  have hWalk : v2IndCheckCtorsSpec Γc (st, ()) m2
      (fun r m3 => r.1 = 0#32 →
        (∃ vCtors : List VInductCtor,
          v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            lkIt params indices resLvl vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB
            hasLEB ∧
          V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
            (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3) ∧
        (∀ envRaw' H3' ext3' ed3' R_c R_e,
          (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 → sfSafeEnvInv (H3', ext3') envRaw' ed3' →
          (ed3'.mem (H3', ext3') envRaw' ⋆ R_e) m3 → v2ObsEnvMetaMatch ed3' lkenv))
      (fun _ _ _ _ => False) := by
    dsimp only [v2IndCheckCtorsSpec]
    have hmCc := hPreCc.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hmCc; fperm hmCc,
      ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem Fcc v2IndPosExtraMem at hmCc
                      fperm hmCc, ?_⟩⟩
    dsimp only
    have hIndNmNe := v2_pos_liveName_ne_zero hIndNm2
    have hLpsNe : lparams ≠ 0#64 := by
      cases lps with
      | nil => exact hLps2 ▸ (by decide)
      | cons _ _ => obtain ⟨_, _, hc, _, _⟩ := hLps2; exact hc.1
    have hOrigNe : origTy ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hOrig2).1
    have hIndNmObj : UnivTcWhnfDeepWpBase.LkLiveObjAtH H2 indName := by
      cases hNmE : lkIt.name with
      | anonymous =>
        rw [hNmE] at hIndNm2; exact Or.inr (Or.inl (by rw [hIndNm2]; decide))
      | str _ _ =>
        rw [hNmE] at hIndNm2; obtain ⟨_, _, hc, _, _⟩ := hIndNm2
        rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp
      | num _ _ =>
        rw [hNmE] at hIndNm2; obtain ⟨_, _, hc, _, _⟩ := hIndNm2
        rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp
    refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPreCc hIndNmObj
      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmRk)))
      fun mA hLe2A hPreA => ?_, fun _ _ h => h⟩
    have hmA := hPreA.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨lparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem Fcc v2IndPosExtraMem v2CcExtraMem
                            at hmA; fperm hmA, ?_⟩
    dsimp only
    let HA := H2.incAtN indName 1
    have hLpsA : LiveLpsIn HA lparams lps :=
      liveLpsIn_mono_on (f0_leOn_incAtN (px := indName)) (heapClosed_reach H2 _) hLpsRk hLps2
    have hLpsRA : HeapReach HA (rcSupp (bagAdd td1.bag (bagAdd ed2.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))))) lparams :=
      heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _) f0_leOn_incAtN
          (fun _ hq => TwoZoneReach.root hq) lparams hLpsRk)
    have hLpsObjA : UnivTcWhnfDeepWpBase.LkLiveObjAtH HA lparams := by
      cases lps with
      | nil => exact Or.inr (Or.inl (by rw [hLpsA]; decide))
      | cons _ _ =>
        obtain ⟨_, _, hc, _, _⟩ := hLpsA
        rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp
    refine ⟨_, v2_pos_inc_step hInc hLpsNe hPreA hLpsObjA (Or.inr (Or.inr hLpsRA))
      fun mB hLeAB hPreB => ?_, fun _ _ h => h⟩
    have hmB := hPreB.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨origTy, _, by unfold v2IndTcSliceMem v2IndTcOuterMem Fcc v2IndPosExtraMem v2CcExtraMem
                           at hmB; fperm hmB, ?_⟩
    dsimp only
    let HB := HA.incAtN lparams 1
    have hLe2B : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed2.bag Rkeep))) H2 HB :=
      f0_leOn_s3 f0_leOn_incAtN f0_leOn_incAtN (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
    have hOrigB := liveExprIn_mono_on hLe2B (heapClosed_reach H2 _)
      (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        hOrigRk) hOrig2
    have hOrigRB : HeapReach HB (rcSupp (bagAdd td1.bag (bagAdd ed2.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr indName)
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest))))))) origTy :=
      heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _)
          (hLe2B.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) origTy hOrigRk)
    refine ⟨_, v2_pos_inc_step hInc hOrigNe hPreB (UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH
      hOrigB) (Or.inr (Or.inr hOrigRB)) fun mC hLeBC hPreC => ?_, fun _ _ h => h⟩
    let HC := HB.incAtN origTy 1
    have hLe2C : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed2.bag Rkeep))) H2 HC :=
      f0_leOn_s3 hLe2B f0_leOn_incAtN (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
    have hPreC' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr indName)
      (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr origTy)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) (fun q => by simp only [bagAdd]; omega) hPreC
    have hmC := hPreC'.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem Fcc v2IndPosExtraMem at hmC
                           fperm hmC,
      ⟨lparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem Fcc v2IndPosExtraMem v2CcExtraMem
                        at hmC; fperm hmC,
      ⟨origTy, _, by unfold v2IndTcSliceMem v2IndTcOuterMem Fcc v2IndPosExtraMem v2CcExtraMem
                       at hmC; fperm hmC, ?_⟩⟩⟩
    dsimp only
    refine ⟨_, v2_cc_cval_mk_step hCval hIndNmNe hLpsNe hOrigNe hPreC'
      (liveNameIn_mono_on hLe2C (heapClosed_reach H2 _) (heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmRk) hIndNm2)
      (liveLpsIn_mono_on hLe2C (heapClosed_reach H2 _) (heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLpsRk) hLps2)
      (liveExprIn_mono_on hLe2C (heapClosed_reach H2 _) (heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hOrigRk) hOrig2)
      fun cval H4 m4 hleC4 hcval hPre4 => ?_, fun _ _ h => h⟩
    dsimp only
    by_cases hcval0 : cval = 0#64
    · rw [ite_eq_left hcval0]; intro h0; exact absurd h0 (by decide)
    · rw [ite_eq_right hcval0]
      refine ⟨_, v2_cc_ax_val_mk_step hAxVal hcval0 hPre4 (hcval hcval0)
        fun aval H5 m5 hle45 haval hPre5 => ?_, fun _ _ h => h⟩
      dsimp only
      by_cases haval0 : aval = 0#64
      · rw [ite_eq_left haval0]; intro h0; exact absurd h0 (by decide)
      · rw [ite_eq_right haval0]
        refine ⟨_, v2_cc_cinfo_mk_ax_step hCiAx haval0 hPre5 (haval haval0)
          fun aci H6 m6 hle56 haci hPre6 => ?_, fun _ _ h => h⟩
        dsimp only
        by_cases haci0 : aci = 0#64
        · rw [ite_eq_left haci0]; intro h0; exact absurd h0 (by decide)
        · rw [ite_eq_right haci0]
          have hLe26 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed2.bag Rkeep))) H2 H6 :=
            f0_leOn_s3 (f0_leOn_s3 (f0_leOn_s3 hLe2C hleC4 (fun _ => Nat.le_refl _)
              (fun q => by simp only [Rkeep, bagAdd]; omega)) hle45 (fun _ => Nat.le_refl _)
              (fun q => by simp only [Rkeep, bagAdd]; omega)) hle56 (fun _ => Nat.le_refl _)
              (fun q => by simp only [Rkeep, bagAdd]; omega)
          have hPre6_ := hPre6
          obtain ⟨hRt6, hCtx6, hLcI6, hEnv6, hTc6, hAr6, hNg6, _, hInv6, hSp6, _, hm6⟩ := hPre6_
          have hAl6 := v2Obs_al_of_tcPre hPreCc hPre6 (hLe26.anti fun _ => heapReach_mono_roots
            fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hAl2
          have hSlot6 := v2Obs_envSlotsMatch_mono (R := Rkeep) hEnv2 hInv6.1.1 hLe26 hSlot2
          let RnonE6 := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr aci)
            (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))
          let Fadd6 := td1.mem (H6, ext1) stRaw rt pool envRaw ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr' Fcc
          have hInv6S : v2HeapInv H6 (bagAdd ed2.bag RnonE6) := by
            have hB : bagAdd ed2.bag RnonE6 = bagAdd td1.bag (bagAdd ed2.bag
                (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr aci)
                  (bagAdd (v2BagOfOptPtr ngPfx) Rrest)))) := by
              funext q; simp only [RnonE6, bagAdd]; omega
            exact hB ▸ hInv6
          have hAciR6 : HeapReach H6 (rcSupp RnonE6) aci := TwoZoneReach.root (by
            simp only [RnonE6, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right haci0, bagSingle,
              ↓reduceIte]; omega)
          have hSpAdd6 : v2EnvExtSplit ext1 envRaw ed2 Fadd6 :=
            v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit (H := H6) hSp6)
              fun _ hq mx hmx => hq mx (by dsimp only [Fadd6] at hmx; fperm hmx)
          refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem Fcc v2IndPosExtraMem at hm6
                              fperm hm6,
            ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm6; fperm hm6, ?_⟩⟩
          dsimp only
          refine v2Call1_mono (v2ObsWire_envAddConst_of_canon deps api hL2Sub ro hL1Le hB128
            hRt6 hEnv6 hAr6 (fun _ h => by cases h) (haci haci0) hAciR6
            hInv6S hSpAdd6 (by unfold v2IndTcSliceMem at hm6; dsimp only [Fadd6]; fperm hm6)
            hAl6 hSlot6)
            fun arc m7 ⟨H7, ext7, ed7, hSub67, hKeep7, hExtNew7, hEnv7, hAr7, hInv7, hFr7, hm7,
              hArc0⟩ => ?_
          have hInv7D : v2HeapInv H7 (rcAdd1 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) aci) := by
            have hB : rcAdd1 (bagAdd td1.bag (bagAdd ed7.bag Rkeep)) aci =
                bagAdd ed7.bag RnonE6 := by
              funext q; simp only [rcAdd1, RnonE6, Rkeep, bagAdd, v2BagOfOptPtr, ite_eq_right haci0,
                bagSingle]; split <;> omega
            exact hB ▸ hInv7
          refine ⟨_, hDec (rt, aci, ()) m7 _ _
            (v2HeapInv_dec (F := ed7.mem (H7, ext7) envRaw ⋆ Fadd6) hFr7 hInv7D
              (by fperm hm7) fun _ H8 m8 hLe78 _ hInv8 hm8 => ?_), fun _ _ h => h⟩
          by_cases harc : arc ≠ 0#32
          · rw [ite_eq_left harc]
            intro h0; exact absurd h0 (by by_cases h1 : arc = 1#32 <;> simp [h1])
          · rw [ite_eq_right harc]
            have harc0 : arc = 0#32 := Classical.not_not.mp harc
            obtain ⟨hVer7, hAl7, hSlot7, hQi7, hTl7⟩ := hArc0 harc0
            have hLe26Td : LkHeapLeOn (HeapReach H2 (rcSupp td1.bag)) H2 H6 :=
              f0_leOn_s3 (f0_leOn_s3 (f0_leOn_s3 (f0_leOn_s3 f0_leOn_incAtN f0_leOn_incAtN
                (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
                f0_leOn_incAtN (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
                (hleC4.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ => Nat.le_refl _)
                (fun _ => Nat.le_refl _))
                (f0_leOn_s3 (hle45.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (hle56.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
                (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
            exact f0_stage3_after_addConst deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM
              hSemA hMonoSemAt hFresh hNd hIndAbs hRecAbs hPiSort hClean2.1 hEnv hPlanWf hPlanS7
              hPlanSent hMatchP2 hPlanCtors hParLen hParDomTr hNonLit hProjNoOcc hB8Ctors hCtorLvls
              hCanonHooks hParamAl (hPosWhnfAll parFids hFidsL) hst192 hst2352 hst2480 hnpLe
              hncEq hncLe hniEq hniLe hparL htaL hseen0L hadded0L hidx0L hmin0L hFidsL hDomEsL
              hFidsNd hΔparToV (by omega) hRecIff hImpIff hKIff hPrjIff hEtaIff hLEIff hNzIff
              hKeq hLEeq hResTr hImpZero hIsKArity hNoRecDom hIndTr hHook hRnNe hLvNe hRlNe hIcNe
              hElNe haci0 hLps2 hLpsRk hIndT2 hIndTRk hIndNm2 hIndNmRk hOrig2 hOrigRk hCtors2
              hCtorsRk hPfx2 hRn2 hRnRk hLv2 hLvRk hRl2 hRlRk hIc2 hIcRk hElLive2 hElRk hParEach
              hParRk hEnv2.1 hLc2 hCd2 hFrL2 hNdL2 hTdVer2 hMeta2 hLctxOk2 hTdNgOk2 hRt6 hCtx6
              hLcI6 hTc6 hNg6 hSp6 hLe26 hLe26Td hSub67 hKeep7 hExtNew7 hEnv7 hAr7 hInv7
              (by dsimp only [Fadd6] at hm7; fperm hm7) hVer7 hAl7 hSlot7 hQi7 hTl7 hLe78 hInv8
              (by dsimp only [Fadd6] at hm8; fperm hm8)
  exact hConj hQ2 (hCcSpec (st, ()) m2 _ _ hWalk)

end

#assert_std3 v2IndFull0Tc_stage3_check_ctors_castB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3
