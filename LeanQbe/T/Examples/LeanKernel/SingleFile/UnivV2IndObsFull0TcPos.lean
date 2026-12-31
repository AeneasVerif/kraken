/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPosBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPosHasOcc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeRecArg
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Base
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMetaCr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 2b: `0`-TC-Hyp Compiled Stage-3
  `lk_v2_ind_check_positivity` (`SingleFile/UnivV2IndObsFull0TcPos`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

- **`v2IndFull0Tc_checkPositivity_of_canon` (`0` TC hyps, `0` `v2ObsTcWhnfReady`!):**
  constructively discharges compiled Stage-3 `lk_v2_ind_check_positivity` directly on real
  compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` using:
  - zero-cache fast-path `v2IndFull0Tc_tcWhnf_fast_of_canon` on tags `0, 1 (cdecl), 2, 3, 7, 9`,
  - compiled Wrapper 5 (`v2IndFull0Tc_s3_tcWhnf_of_engine` / `v2Rank_lkWhnf`) +
    `v2ObsWire_tcWhnf_ver_of_canon` on `.const`/`.app` terminal bodies + `v2IndFull0TcPosWhnfOk`,
  - `v2IndFull0Tc_hasOcc_walk_both` + `v2Obs_mkLocalForExact_of_canon` + `v2Obs_validApp_walk` +
    `v2Obs_isPosField_forallE`!
  Preserves `v2IndFull0TcS3CacheReady plan`, `v2ObsLctxMatchesPlan plan`, exact
  `ng'.toNat = (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2`,
  `prc = 0#32 → td'.envVer = lkTcEnvVerTag envRaw ed.ver`, and
  `prc = 0#32 → vd0.IsPosField fi domV`!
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
    throwError "SingleFile.UnivV2IndObsFull0TcPos leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPos

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpBase (SfFVarStore liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (lkExprLC)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivMetaCrNormSound (gSubRel_id_of_ctxWfB)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState v2ni_get_model v2ni_ctxWfCastB_to_ctxWfB
  v2ni_castB_to_topB v2ni_isDefEqB_gTypeEq_inv v2ni_pi_sort_disj)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Pos UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsDischargePos
open UnivV2IndObsDischargePass5Base (v2Obs_p5_inst1_step v2Obs_p5_lctxFvarTy_push)
open UnivV2IndObsCalleesCloseSafe UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeC1 (v2ObsMkLocalForExactSpec v2Obs_mkLocalForExact_of_canon)
open UnivV2IndObsFieldBridgeRecArg (v2Obs_canon_has_exprEqv)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer UnivV2IndObsWirePos
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2FvStSort7 v2Sort6Bound v2Sort6Bound_to_sort7Type
  v2Sort7OrBareSort_of_sort6 v2Sort6Bound_instPure)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open UnivV2IndObsFull0TcPlan
open UnivV2IndObsFull0TcWrappers
open UnivV2IndObsFull0TcPosBase
open UnivV2IndObsFull0TcPosHasOcc
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Positivity Loop Helpers (`f0_lam_not_sort`, `f0_posLoop_mono`, `f0_posTail_walk`) -/

private theorem f0_lam_not_sort {budInd : VBudget} {envInd : Spec.VEnv} {lps : List LkName}
    {v1 : Nat → Nat} {Γ : List VExpr} {dV bV : VExpr} {u : VLevel}
    (hSt : V2NonIndGEnvState boundedHierarchy8 budInd envInd)
    (hvPos : ∀ i < lps.length, 1 ≤ v1 i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v1 Γ)
    (hLam : HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v1 Γ
      (.lam dV bV) (.sort u)) : False := by
  obtain ⟨M, hM⟩ := v2ni_get_model boundedHierarchy8 hSt lps.length v1 hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB boundedHierarchy8 hSt hvPos hM hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB boundedHierarchy8 budInd envInd lps.length v1 hSt.1 hvPos
    hM hwfB
  obtain ⟨_, h1, _⟩ := (v2ni_castB_to_topB boundedHierarchy8 hSt hvPos hM hwf hLam).hasTypeB_l
  obtain ⟨_, _, _, hBuD, hD, hbody, _⟩ :=
    (v2ni_isDefEqB_gTypeEq_inv boundedHierarchy8 hSt hvPos hM h1 hS0.to_envRel).2.2.1 dV bV rfl
  have hLamPi : HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      v1 Γ (.lam dV bV) (.forallE dV _) :=
    .lamDF hBuD (isDefEqB_to_castB hD) (isDefEqB_to_castB hbody)
  exact v2ni_pi_sort_disj boundedHierarchy8 hSt hvPos hwf hLamPi hLam

private theorem f0_posLoop_mono {Γc : Env} {st rt sh sn : BitVec 64} :
    ∀ {k : Nat} {Q1 Q2 : Post [i32]} {cur steps : BitVec 64} {rc : BitVec 32} {m : Mem 64},
      (∀ r mx, Q1 r mx → Q2 r mx) →
      v2IndPosLoop Γc st rt (v2IndPosTail Γc st rt sh sn Q1) k cur steps rc m →
      v2IndPosLoop Γc st rt (v2IndPosTail Γc st rt sh sn Q2) k cur steps rc m := by
  have hTail : ∀ {Q1 Q2 : Post [i32]} {c0 s0 : BitVec 64} {r0 : BitVec 32} {mx : Mem 64},
      (∀ r my, Q1 r my → Q2 r my) →
      v2IndPosTail Γc st rt sh sn Q1 c0 s0 r0 mx →
      v2IndPosTail Γc st rt sh sn Q2 c0 s0 r0 mx := by
    intro Q1 Q2 c0 s0 r0 mx imp h; unfold v2IndPosTail at h ⊢
    by_cases hc : c0 ≠ 0#64
    · rw [ite_eq_left hc] at h ⊢
      obtain ⟨Q, hQ, hk⟩ := h
      refine ⟨Q, hQ, fun r m1 hq => ?_⟩
      obtain ⟨v1, F1, hm1, v2, F2, hm2, hk2⟩ := hk r m1 hq
      refine ⟨v1, F1, hm1, v2, F2, hm2, fun m2 hm2' => ?_⟩
      obtain ⟨v3, F3, hm3, hk3⟩ := hk2 m2 hm2'
      refine ⟨v3, F3, hm3, fun m3 hm3' => ?_⟩
      obtain ⟨Qd, hQd, hkd⟩ := hk3 m3 hm3'
      exact ⟨Qd, hQd, fun rd m4 hqd => imp _ m4 (hkd rd m4 hqd)⟩
    · rw [ite_eq_right hc] at h ⊢
      obtain ⟨v1, F1, hm1, v2, F2, hm2, hk2⟩ := h
      refine ⟨v1, F1, hm1, v2, F2, hm2, fun m2 hm2' => ?_⟩
      obtain ⟨v3, F3, hm3, hk3⟩ := hk2 m2 hm2'
      refine ⟨v3, F3, hm3, fun m3 hm3' => ?_⟩
      obtain ⟨Q, hQ, hk⟩ := hk3 m3 hm3'
      exact ⟨Q, hQ, fun r m4 hq => imp _ m4 (hk r m4 hq)⟩
  intro k; induction k with
  | zero => intro Q1 Q2 cur steps rc m imp ⟨h1, h2⟩; exact ⟨h1, hTail imp h2⟩
  | succ k ih =>
    intro Q1 Q2 cur steps rc m imp h; unfold v2IndPosLoop at h ⊢
    by_cases hu : steps.ult 256#64 = true
    · rw [ite_eq_left hu] at h ⊢
      obtain ⟨Qw, hQw, hkw⟩ := h
      refine ⟨Qw, hQw, fun rw m1 hqw => ?_⟩
      obtain ⟨Qd, hQd, hkd⟩ := hkw rw m1 hqw
      refine ⟨Qd, hQd, fun rd m2 hqd => ?_⟩
      have h2 := hkd rd m2 hqd; dsimp only at h2 ⊢
      by_cases hw0 : rw.1 = 0#64
      · rw [ite_eq_left hw0] at h2 ⊢
        obtain ⟨te, Ft, hmt, ht⟩ := h2; exact ⟨te, Ft, hmt, hTail imp ht⟩
      · rw [ite_eq_right hw0] at h2 ⊢
        obtain ⟨p1, F1, hm1, p2, F2, hm2, Qh, hQh, hkh⟩ := h2
        refine ⟨p1, F1, hm1, p2, F2, hm2, Qh, hQh, fun rh m3 hqh => ?_⟩
        have h3 := hkh rh m3 hqh; dsimp only at h3 ⊢
        by_cases h2' : rh.1 = 2#32
        · rw [ite_eq_left h2'] at h3 ⊢; exact hTail imp h3
        · rw [ite_eq_right h2'] at h3 ⊢
          by_cases h0' : rh.1 = 0#32
          · rw [ite_eq_left h0'] at h3 ⊢; exact hTail imp h3
          · rw [ite_eq_right h0'] at h3 ⊢
            obtain ⟨Qt, hQt, hkt⟩ := h3
            refine ⟨Qt, hQt, fun rt' m4 hqt => ?_⟩
            have h4 := hkt rt' m4 hqt; dsimp only at h4 ⊢
            by_cases h7 : rt'.1 = 7#32
            · rw [ite_eq_left h7] at h4 ⊢
              obtain ⟨pa, Fa, hma, pb, Fb, hmb, Qg, hQg, hkg⟩ := h4
              refine ⟨pa, Fa, hma, pb, Fb, hmb, Qg, hQg, fun rg m5 hqg => ?_⟩
              obtain ⟨Qho, hQho, hkho⟩ := hkg rg m5 hqg
              refine ⟨Qho, hQho, fun rho m6 hqho => ?_⟩
              have h6 := hkho rho m6 hqho; dsimp only at h6 ⊢
              by_cases hd2 : rho.1 = 2#32
              · rw [ite_eq_left hd2] at h6 ⊢; exact hTail imp h6
              · rw [ite_eq_right hd2] at h6 ⊢
                by_cases hd0 : rho.1 ≠ 0#32
                · rw [ite_eq_left hd0] at h6 ⊢; exact hTail imp h6
                · rw [ite_eq_right hd0] at h6 ⊢
                  obtain ⟨Qm, hQm, hkm⟩ := h6
                  refine ⟨Qm, hQm, fun rm m7 hqm => ?_⟩
                  have h7' := hkm rm m7 hqm; dsimp only at h7' ⊢
                  by_cases hm0 : rm.1 = 0#64
                  · rw [ite_eq_left hm0] at h7' ⊢; exact hTail imp h7'
                  · rw [ite_eq_right hm0] at h7' ⊢
                    obtain ⟨Qb, hQb, hkb⟩ := h7'
                    refine ⟨Qb, hQb, fun rb m8 hqb => ?_⟩
                    obtain ⟨Qi, hQi, hki⟩ := hkb rb m8 hqb
                    refine ⟨Qi, hQi, fun ri m9 hqi => ?_⟩
                    obtain ⟨Qd1, hQd1, hkd1⟩ := hki ri m9 hqi
                    refine ⟨Qd1, hQd1, fun rd1 m10 hqd1 => ?_⟩
                    obtain ⟨Qd2, hQd2, hkd2⟩ := hkd1 rd1 m10 hqd1
                    refine ⟨Qd2, hQd2, fun rd2 m11 hqd2 => ?_⟩
                    have h11 := hkd2 rd2 m11 hqd2; dsimp only at h11 ⊢
                    by_cases hn0 : ri.1 = 0#64
                    · rw [ite_eq_left hn0] at h11 ⊢; exact hTail imp h11
                    · rw [ite_eq_right hn0] at h11 ⊢; exact ih imp h11
            · rw [ite_eq_right h7] at h4 ⊢
              obtain ⟨Qv, hQv, hkv⟩ := h4
              exact ⟨Qv, hQv, fun rv m5 hqv => hTail imp (hkv rv m5 hqv)⟩
    · rw [ite_eq_right hu] at h ⊢; exact hTail imp h

public section

/-- End-state invariant returned by `v2IndFull0Tc_checkPositivity_of_canon` (`0` `v2ObsTcWhnfReady`,
carrying `v2IndFull0TcS3CacheReady plan`, `td.envVer = lkTcEnvVerTag envRaw ed.ver`, and exact
`ngIdx` advancement matching `s3PlanPosBinders` on `rc = 0#32`!). -/
@[expose] def f0PosEndOk (plan : SfFVarStore) (budInd : VBudget) (envInd : Spec.VEnv)
    (lkenvTmp : LkEnv) (lps : List LkName) (rt pool st envRaw stRaw sh ngBase : BitVec 64)
    (ed : LkDecodeEnvData) (lctxNSav : List (BitVec 64)) (ngTarget : Nat)
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  ∃ (ngEnd : BitVec 64) (H_e : LkHeapMap) (ext_e : AllocMap) (td_e : LkDecodeTcStateData)
    (R1 R2 R3 : Mem 64 → Prop),
    ngBase.toNat ≤ ngEnd.toNat ∧
    LkLiveHeapInv rt H_e m ∧ sfSafeEnvInv (H_e, ext_e) envRaw ed ∧
    sfSafeTcInv (H_e, ext_e) stRaw envRaw td_e ∧
    LiveLctxChainMemSafe H_e lctxNSav sh ∧
    (cell64 (st + 200#64) ngEnd ⋆ R1) m ∧
    (ed.mem (H_e, ext_e) envRaw ⋆ R2) m ∧
    (td_e.mem (H_e, ext_e) stRaw rt pool envRaw ⋆ R3) m ∧
    v2ObsEnvSlotsMatch H_e ed lkenvTmp ∧
    v2ObsLctxAllCdecl H_e lctxNSav ∧
    v2ObsLctxFreshAt lkKernelFreshName ngEnd H_e lctxNSav ∧
    v2ObsLctxNoDup H_e lctxNSav ∧
    (rc = 0#32 →
      v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H_e envRaw
        ed lctxNSav td_e ∧
      td_e.envVer = lkTcEnvVerTag envRaw ed.ver ∧ ngEnd.toNat = ngTarget)

end

private theorem f0_posTail_walk {Γc : Env} {plan : SfFVarStore} {budInd : VBudget}
    {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    {st rt pool envRaw stRaw sh sn lh ln nparams indName indConst ngPfx ngBase ngIdx nindices
      cur steps : BitVec 64} {te rc : BitVec 32} {par ta lctxN lctxNSav : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rrest : Bag} {ngTarget : Nat} {F : Mem 64 → Prop} {m : Mem 64} {P : Prop}
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hngGe : ngBase.toNat ≤ ngIdx.toNat)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m)
    (hOk : (steps.ult 256#64 = true ∧ rc = 0#32) →
      P ∧ v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
        ed lctxN td ∧
      td.envVer = lkTcEnvVerTag envRaw ed.ver ∧ ngIdx.toNat = ngTarget) :
    v2IndPosTail Γc st rt sh sn
      (fun r m' => (r.1 = 0#32 → P) ∧
        f0PosEndOk plan budInd envInd lkenvTmp lps rt pool st envRaw stRaw sh ngBase ed lctxNSav
          ngTarget r.1 m')
      cur steps rc m := by
  let Fpos := v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F
  let rc1 : BitVec 32 := if ¬ (steps.ult 256#64 = true) ∧ rc = 0#32 then 13#32 else rc
  have hRc1 : rc1 = 0#32 →
      P ∧ v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
        ed lctxN td ∧
      td.envVer = lkTcEnvVerTag envRaw ed.ver ∧ ngIdx.toNat = ngTarget := fun h0 => by
    by_cases hc : ¬ (steps.ult 256#64 = true) ∧ rc = 0#32
    · simp only [rc1, hc] at h0; exact absurd h0 (by decide)
    · simp only [rc1, hc, ↓reduceIte] at h0
      exact hOk ⟨Classical.byContradiction fun hn => hc ⟨hn, h0⟩, h0⟩
  have hRestore : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      LiveLctxChainMemSafe H1 lctxNSav sh →
      v2ObsEnvSlotsMatch H1 ed lkenvTmp →
      v2ObsLctxAllCdecl H1 lctxNSav →
      v2ObsLctxFreshAt lkKernelFreshName ngIdx H1 lctxNSav →
      v2ObsLctxNoDup H1 lctxNSav →
      (rc1 = 0#32 → v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H1
        envRaw ed lctxNSav td) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext ed td lctxN
        (bagAdd (v2BagOfOptPtr sh) Rrest) Fpos m1 →
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
            (fun _ m4 => (rc1 = 0#32 → P) ∧
              f0PosEndOk plan budInd envInd lkenvTmp lps rt pool st envRaw stRaw sh ngBase ed
                lctxNSav ngTarget rc1 m4)))) m1 := by
    intro H1 m1 hSav1 hSlot1 hCd1 hFr1 hNd1 hRdy1 hPre1
    obtain ⟨_, _, _, hEnv1, hTc1, _, _, hLc1, hInv1, hSp1, _, hm1⟩ := hPre1
    have hLhNe : lh ≠ 0#64 := (v2_pos_lctx_live_info hLc1).1
    have hm1Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fpos)) m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
      fperm hm1
    refine ⟨lh, _, by fperm hm1Sp, ⟨lh, _, by fperm hm1Sp, fun m2 hm2 => ?_⟩⟩
    refine ⟨ln, _, by fperm hm2, fun m3 hm3 => ?_⟩
    have hInvD : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest))) lh) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) Rrest))) lh =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr sh) Rrest))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv1
    have hDomLctx : ∀ q mx,
        v2IndTcOuterMem st rt pool envRaw stRaw sh sn te Fpos mx →
        (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te Fpos m0 → q ∈ m0) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_cell64_dom_eq (st + 168#64) lh sh (F := cell64 (st + 176#64) sn ⋆ cell64 st rt ⋆
          cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fpos) mx
          (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx
              fperm hmx) fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 176#64) ln sn (F := cell64 (st + 168#64) lh ⋆ cell64 st rt ⋆
            cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fpos) mA
            (by fperm hmA) fun mB hmB => h0 mB (by
              unfold v2IndTcOuterMem sfLocalCtxMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]
              fperm hmB)
    have hFrD : LkExtFramed ext (td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw sh sn te Fpos) :=
      fun q c hq mx hmx =>
        v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
          (v2Obs_extSplit_dom_eq hSp1 hDomLctx) q c hq mx (by fperm hmx)
    have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        (td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw sh sn te Fpos)) m3 := by
      unfold v2IndTcOuterMem sfLocalCtxMem
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]
      fperm hm3
    refine ⟨_, hDec (rt, lh, ()) m3 _ _
      (v2HeapInv_dec hFrD hInvD hm3' fun _ H4 m4 hLe14 _ hInv4 hm4 => ?_), fun _ _ h => h⟩
    have hLe14_eb : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest)))) H1 H4 :=
      hLe14.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hWf4 : LkHeapWf H4 := hInv4.1.1
    have hShR1 : sh ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest))) sh :=
      pl_lctx_lh_reach hSav1 fun q hq => by simp only [bagAdd]; omega
    have hSav4 : LiveLctxChainMemSafe H4 lctxNSav sh := by
      cases hSav1 with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hLe14_eb (heapClosed_reach H1 _)
          (hShR1 fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide))
          (.cons hnin hc hent hrest)
    have hEnv4 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
      (lkDecodePreservesOn_of_heapLeOn
        (hLe14_eb.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        (fun _ _ _ hp => hp)) hWf4
    have hTc4 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
      (lkDecodePreservesOn_of_heapLeOn
        (hLe14.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        (fun _ _ _ hp => hp))
    have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆
        td.mem (H4, ext) stRaw rt pool envRaw ⋆ ed.mem (H4, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw sh sn te Fpos) m4 := by
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H4))
        (by fperm hm4 : (td.mem (H1, ext) stRaw rt pool envRaw ⋆ _) m4)
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H4))
        (by fperm h1 : (ed.mem (H1, ext) envRaw ⋆ _) m4)
      fperm h2
    have hNgCell4 : (cell64 (st + 200#64) ngIdx ⋆
        (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆
         td.mem (H4, ext) stRaw rt pool envRaw ⋆ ed.mem (H4, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         sfLocalCtxMem (st + 168#64) sh sn pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
         cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
         F)) m4 := by
      have hm4'' := hm4'
      unfold v2IndTcOuterMem Fpos v2IndPosExtraMem sfNameGenMem at hm4''
      rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
        at hm4''
      fperm hm4''
    exact ⟨fun h0 => (hRc1 h0).1, ngIdx, H4, ext, td, _, _, _, hngGe,
      lkTwoZoneExt_to_liveHeapInv (by fperm hm4') hInv4.1.2.2.2.2.2.1, hEnv4, hTc4, hSav4,
      hNgCell4, by fperm hm4', by fperm hm4',
      v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr sh) Rrest) hEnv1 hWf4 hLe14_eb hSlot1,
      v2Obs_lctxAllCdecl_mono hLe14_eb hSav1 hShR1 hCd1,
      v2ObsLctxFreshAt_mono hLe14_eb hWf4 hSav1 hShR1 (Nat.le_refl _) hFr1,
      v2ObsLctxNoDup_mono hLe14_eb hWf4 hSav1 hShR1 hNd1,
      fun h0 => ⟨v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool) hPlanWf hPlanS7 hTc1
        hSav1 hWf4 hLe14 (hRdy1 h0), (hRc1 h0).2.2⟩⟩
  have hRdySav : rc1 = 0#32 → v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps
      lkKernelFreshName H envRaw ed lctxNSav td := fun h0 =>
    let hR := (hRc1 h0).2.1
    ⟨⟨hR.1.1, fun q hq => hR.1.2.1 q (hSub q hq), hR.1.2.2⟩, hR.2.1, hR.2.2⟩
  unfold v2IndPosTail
  by_cases hcurNe : cur ≠ 0#64
  · rw [ite_eq_left hcurNe]
    refine ⟨_, v2_pos_dec_extra_step hDec hcurNe hPre fun _ H1 m1 hLe01 hPre1 => ?_,
      fun _ _ h => h⟩
    have hLe01_eb : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest)))) H H1 :=
      hLe01.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hWf1 : LkHeapWf H1 := hPre1.2.2.2.2.2.2.2.2.1.1.1
    have hShR0 : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest))) sh :=
      pl_lctx_lh_reach hSav fun q hq => by simp only [bagAdd]; omega
    have hSav1 : LiveLctxChainMemSafe H1 lctxNSav sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hLe01_eb (heapClosed_reach H _)
          (hShR0 fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide))
          (.cons hnin hc hent hrest)
    exact hRestore H1 m1 hSav1
      (v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr sh) Rrest) hPre.2.2.2.1 hWf1 hLe01_eb
        hSlot)
      (v2Obs_lctxAllCdecl_mono hLe01_eb hSav hShR0 fun q hq => hAllCd q (hSub q hq))
      (v2ObsLctxFreshAt_mono hLe01_eb hWf1 hSav hShR0 (Nat.le_refl _)
        fun q hq => hFr q (hSub q hq))
      (v2ObsLctxNoDup_mono hLe01_eb hWf1 hSav hShR0
        fun q1 hq1 q2 hq2 => hNd q1 (hSub q1 hq1) q2 (hSub q2 hq2))
      (fun h0 => v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool)
        (R1 := bagAdd (v2BagOfOptPtr lh) Rrest) hPlanWf hPlanS7
        hPre.2.2.2.2.1 hSav hWf1 (hLe01.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (hRdySav h0))
      hPre1
  · rw [ite_eq_right hcurNe]
    have hcur0 : cur = 0#64 := Classical.not_not.mp hcurNe
    have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr sh) Rrest) Fpos m := by
      have hB : bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest) =
          bagAdd (v2BagOfOptPtr sh) Rrest := by
        funext q; simp only [hcur0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
      exact hB ▸ hPre
    exact hRestore H m hSav hSlot (fun q hq => hAllCd q (hSub q hq))
      (fun q hq => hFr q (hSub q hq)) (fun q1 hq1 q2 hq2 => hNd q1 (hSub q1 hq1) q2 (hSub q2 hq2))
      hRdySav hPre0

/-! ## 2. Non-Pi Terminal Branch (`f0_posLoop_nonPi`) & Pi Binder Step (`f0_posLoop_pi`) -/

private theorem f0_posLoop_nonPi {Γc : Env} {plan : SfFVarStore} {budInd : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lh ln nparams indName indConst ngPfx ngBase ngIdx nindices w
      steps : BitVec 64} {te1 : BitVec 32}
    {par ta lctxN lctxNSav : List (BitVec 64)} {H2 : LkHeapMap} {ext1 : AllocMap}
    {ed : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {rest : Bag}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool}
    {Δ : VLCtx} {wE : LkExpr} {curV wV : VExpr} {curFi ngTarget : Nat}
    {F : Mem 64 → Prop} {m3 : Mem 64}
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hNd : lps.Nodup) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi + (nparams.toNat - 1 - j))))
    (hSav2 : LiveLctxChainMemSafe H2 lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hSlot2 : v2ObsEnvSlotsMatch H2 ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hCd2 : v2ObsLctxAllCdecl H2 lctxN)
    (hFr2 : v2ObsLctxFreshAt lkKernelFreshName ngIdx H2 lctxN) (hNd2 : v2ObsLctxNoDup H2 lctxN)
    (hRdy2 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H2 envRaw ed lctxN td1)
    (hVer2 : td1.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hNgTgt : ngIdx.toNat = ngTarget)
    (hBackPos :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
    (hwL2 : LiveExprIn H2 w wE)
    (hwR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) w)
    (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) indName)
    (hIc2 : LiveExprIn H2 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hParLive2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H2 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hwTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ wE wV)
    (hngGe : ngBase.toNat ≤ ngIdx.toNat)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 ed td1 lctxN
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m3) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, w, 0#64, ())
      (fun vid => v2IndPosTail Γc st rt sh sn
        (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi curV) ∧
          f0PosEndOk plan budInd (vd0.addIndTypes env) lkenvTmp lps rt pool st envRaw stRaw sh
            ngBase ed lctxNSav ngTarget r.1 m')
        w steps (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32)) m3 := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, _, hm3⟩ := hPre3
  let Fva := td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ ed.mem (H2, ext1) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F
  have hTaDomEq : ∀ (ta' : List (BitVec 64)), ta'.length = 32 →
      ∀ q mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta' F) mA →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m0 →
          q ∈ m0) → q ∈ mA := by
    intro ta' hta'L q mA hmA h0
    have hArrDom : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)) (R : Mem 64 → Prop)
        (mx : Mem 64), xs.length = ys.length → (array64 a xs ⋆ R) mx →
        (∀ m0, (array64 a ys ⋆ R) m0 → q ∈ m0) → q ∈ mx := by
      intro a xs; induction xs generalizing a with
      | nil =>
        intro ys R mx hl hmx hy; cases ys with | nil => exact hy mx hmx | cons _ _ => simp at hl
      | cons x xs ihx =>
        intro ys R mx hl hmx hy; cases ys with
        | nil => simp at hl
        | cons y ys =>
          rw [array64_cons] at hmx
          exact v2Obs_cell64_dom_eq a y x (F := array64 (a + 8#64) xs ⋆ R) mx (by fperm hmx)
            fun m1 hm1 => ihx (a + 8#64) ys (cell64 a y ⋆ R) m1 (by simpa using hl)
              (by fperm hm1) fun m2 hm2 => hy m2 (by rw [array64_cons]; fperm hm2)
    exact hArrDom (st + 2096#64) ta' ta _ mA (by omega)
      (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmA; fperm hmA)
      fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm0)
  have hFrVa : ∀ ta' : List (BitVec 64), ta'.length = 32 →
      LkExtFramed ext1 (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta' ⋆ Fva) :=
    fun ta' hta'L q c hq mx hmx =>
      v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool)
        (v2Obs_extSplit_dom_eq b10 (hTaDomEq ta' hta'L)) q c hq mx (by
          unfold v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hmx; fperm hmx)
  have hmVa : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
      cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
      array64 (st + 2096#64) ta ⋆ Fva) m3 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; dsimp only [Fva]; fperm hm3
  refine v2Call1_mono (v2Obs_validApp_walk hPosHelp hEqvH hnpLe hniLe hparL htaL hFidsL
    hInv2 hwL2 hwR2a hIc2
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIcR2)
    hIndNm2 hIndNmR2a
    (fun j hj hjl =>
      ⟨(hParLive2 j hj hjl (by omega)).1,
       heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
         (hParLive2 j hj hjl (by omega)).2⟩)
    hFrVa hmVa) fun vid m5 ⟨⟨ta5, hta5L, hm5⟩, hvidR, hvidOk⟩ => ?_
  have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 ed td1 lctxN
      (bagAdd (v2BagOfOptPtr w) Rkeep)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta5 F) m5 :=
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, v2Obs_extSplit_dom_eq b10 (hTaDomEq ta5 hta5L),
     fun q c hq mx hmx => hFrVa ta5 hta5L q c hq mx (by
       unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx; dsimp only [Fva]; fperm hmx),
     by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hm5; fperm hm5⟩
  refine f0_posTail_walk hPlanWf hPlanS7 hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hPre5
    fun ⟨_, hrc0⟩ => ?_
  refine ⟨?_, hRdy2, hVer2, hNgTgt⟩
  have hvid1 : vid = 1#32 := by
    rcases hvidR with rfl | rfl | rfl
    · simp at hrc0
    · rfl
    · simp at hrc0
  obtain ⟨idxEs, hIdxELen, hwEqApp, hIdxNoOcc⟩ := hvidOk hvid1
  have hwTrApp : TrExprS envInd lkenvTmp lps Δ
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        (parFids.map LkExpr.fvar ++ idxEs)) wV := hwEqApp ▸ hwTr
  have ⟨idxVs, hIdxVLen, hwVEq, hIdxVTr⟩ :
      ∃ idxVs : List VExpr, idxVs.length = idxEs.length ∧
        wV = VExpr.apps (.const vIt0.name vd0.indLvls)
          (VExpr.bvars params.length curFi ++ idxVs) ∧
        ∀ j (h1 : j < idxEs.length) (h2 : j < idxVs.length),
          TrExprS envInd lkenvTmp lps Δ (idxEs[j]'h1) (idxVs[j]'h2) := by
    have hInv : ∀ (fn : LkExpr) (as : List LkExpr) (eV : VExpr),
        TrExprS envInd lkenvTmp lps Δ (v2Obs_lkMkAppN fn as) eV →
        ∃ fnV asV, asV.length = as.length ∧ eV = VExpr.apps fnV asV ∧
          TrExprS envInd lkenvTmp lps Δ fn fnV ∧
          ∀ j (h1 : j < as.length) (h2 : j < asV.length),
            TrExprS envInd lkenvTmp lps Δ (as[j]'h1) (asV[j]'h2) := by
      intro fn as; induction as generalizing fn with
      | nil => intro eV h; exact ⟨eV, [], rfl, rfl, h, fun _ h1 => nomatch h1⟩
      | cons a as iha =>
        intro eV h
        obtain ⟨faV, asV, hlen, heq, hfa, hall⟩ := iha (.app fn a) eV h
        cases hfa with
        | app hfn ha =>
          rename_i fnV aV
          refine ⟨fnV, aV :: asV, by simp [hlen], by simpa [VExpr.apps] using heq, hfn,
            fun j h1 h2 => ?_⟩
          cases j with
          | zero => exact ha
          | succ j' => exact hall j' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
    obtain ⟨fnV, allVs, hAllL, heqV, hFnTr, hAllTr⟩ := hInv _ _ _ hwTrApp
    have hFnEq : fnV = .const vIt0.name vd0.indLvls := by
      cases hFnTr with
      | const hl =>
        rw [v2Obs_lkLevelsToVLevels_params hNd] at hl; injection hl with hlEq; rw [← hlEq]; rfl
    have hParLenAll : params.length ≤ allVs.length := by
      rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega
    have hTakeEq : allVs.take params.length = VExpr.bvars params.length curFi := by
      apply List.ext_getElem (by rw [List.length_take, VExpr.bvars_length]; omega)
      intro j hj1 hj2
      have hjP : j < params.length := by rw [VExpr.bvars_length] at hj2; exact hj2
      have hTrJ := hAllTr j (by rw [List.length_append, List.length_map, hFidsL]; omega) (by omega)
      rw [List.getElem_append_left (by simp [hFidsL]; omega), List.getElem_map] at hTrJ
      cases hTrJ with
      | fvar hlu =>
        rw [hParLu j (by omega) (by omega)] at hlu; injection hlu with hbv
        rw [List.getElem_take, ← hbv]
        have hBvGet : ∀ (n off k : Nat) (hk : k < n),
            (VExpr.bvars n off)[k]'(by rw [VExpr.bvars_length]; exact hk) =
              .bvar (off + (n - 1 - k)) := by
          intro n; induction n with
          | zero => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
          | succ n ihn =>
            intro off k hk; cases k with
            | zero => simp [VExpr.bvars]
            | succ k' =>
              simp only [VExpr.bvars, List.getElem_cons_succ,
                ihn off k' (Nat.lt_of_succ_lt_succ hk)]
              congr 1; omega
        rw [hBvGet params.length curFi j hjP, hParLen]
    refine ⟨allVs.drop params.length, by
      rw [List.length_drop, hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega,
      ?_, fun j h1 h2 => ?_⟩
    · rw [heqV, hFnEq, ← hTakeEq, List.take_append_drop]
    · have hTrJ := hAllTr (params.length + j)
        (by rw [List.length_append, List.length_map, hFidsL, hParLen]; omega)
        (by rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega)
      rw [List.getElem_append_right (by rw [List.length_map, hFidsL, hParLen]; omega)] at hTrJ
      have hSub : params.length + j - (parFids.map LkExpr.fvar).length = j := by
        rw [List.length_map, hFidsL, hParLen]; omega
      simp only [hSub] at hTrJ; simpa [List.getElem_drop] using hTrJ
  have hIdxVNoOcc : ∀ idx ∈ idxVs, vd0.hasIndOcc idx = false := by
    intro idx hidx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hidx
    have hjE : j < idxEs.length := by omega
    exact v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
      (fun htr hno hpr => hProjNoOcc htr hno hpr)
      (v2Obs_lctxNoIndOcc_of_allLam hAllLam) (hIdxVTr j hjE hj)
      (hIdxNoOcc (idxEs[j]'hjE) (List.getElem_mem hjE))
  have hPosW : vd0.IsPosField curFi wV := by
    rw [hwVEq]
    simpa [VExpr.foralls, VInductDecl.numParams, vd0] using
      v2Obs_isPosField_of_recTele (vd := vd0) (vIt := vIt0) (fi := curFi)
        (xs := []) (recIdxs := idxVs) rfl (fun _ h => nomatch h)
        (by dsimp only [vIt0]; omega) hIdxVNoOcc
  exact hBackPos hPosW

private theorem f0_leOn_p3 {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans
    (h12.anti fun _ => heapReach_mono_roots fun q hq => by
      have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem f0_posLoop_pi_dom {st rt pool envRaw stRaw lhC lnC lh7 ln7 nparams indName
    indConst ngPfx ngC ng7 nindices : BitVec 64} {te1 : BitVec 32}
    {par taC : List (BitVec 64)} {F : Mem 64 → Prop} :
    ∀ q mx,
      v2IndTcOuterMem st rt pool envRaw stRaw lh7 ln7 te1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7 nindices par taC F) mx →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lhC lnC te1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m0 →
        q ∈ m0) → q ∈ mx := fun q mx hmx h0 =>
  v2Obs_cell64_dom_eq (st + 168#64) lhC lh7
    (F := cell64 (st + 176#64) ln7 ⋆ cell64 (st + 200#64) ng7 ⋆ cell64 st rt ⋆
      cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
      cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
      array64 (st + 2096#64) taC ⋆ F) mx
    (by unfold v2IndTcOuterMem sfLocalCtxMem v2IndPosExtraMem sfNameGenMem at hmx
        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
          BitVec.add_assoc st 192#64 8#64,
          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
          show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmx
        fperm hmx) fun mA hmA =>
  v2Obs_cell64_dom_eq (st + 176#64) lnC ln7
    (F := cell64 (st + 168#64) lhC ⋆ cell64 (st + 200#64) ng7 ⋆ cell64 st rt ⋆
      cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
      cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
      array64 (st + 2096#64) taC ⋆ F) mA (by fperm hmA) fun mB hmB =>
  v2Obs_cell64_dom_eq (st + 200#64) ngC ng7
    (F := cell64 (st + 168#64) lhC ⋆ cell64 (st + 176#64) lnC ⋆ cell64 st rt ⋆
      cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
      cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
      array64 (st + 2096#64) taC ⋆ F) mB (by fperm hmB) fun mD hmD => h0 mD (by
      unfold v2IndTcOuterMem sfLocalCtxMem v2IndPosExtraMem sfNameGenMem
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        BitVec.add_assoc st 192#64 8#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
        show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
      fperm hmD)

private theorem f0_posLoop_pi_lctx7 {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {H2 H7 : LkHeapMap} {lctxNC lctxN7 : List (BitVec 64)}
    {lhC lh7 dp1 np1 ip1 fp1 up1 tp1 : BitVec 64} {idx1 : Nat} {un1 : LkName}
    {bi1 : LkBinderInfo} {ΔC : VLCtx} {fidNew : LkName} {domW : LkExpr} {domWV : VExpr}
    {uD : VLevel} {Rall : Bag}
    (hNoStruct : v2Obs_noStructProj lkenvTmp)
    (hLe27 : LkHeapLeOn (HeapReach H2 (rcSupp Rall)) H2 H7)
    (hLh2R : lhC ≠ 1#64 → HeapReach H2 (rcSupp Rall) lhC)
    (hLctx2 : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H2 lctxNC lhC ΔC)
    (hLc7 : LiveLctxChainMemSafe H7 lctxN7 lh7) (hPush7 : lctxN7 = lh7 :: lctxNC)
    (hFreshΔ : vLCtxFreshFVar ΔC fidNew) (hLocTy7 : v2ObsLctxFvarTy H7 lctxN7 fidNew domW)
    (hcN1 : LkTwoZoneCtor H7 LkPersistMap.empty lh7 0 [dp1, np1] (scalarToBytes i64 fidNew.hash))
    (hcD1 : LkTwoZoneCtor H7 LkPersistMap.empty dp1 0 [ip1, fp1, up1, tp1]
      [bi1.toU8.toNat.toUInt8])
    (hi1 : LiveNatIn H7 ip1 idx1) (hf1 : LiveNameIn H7 fp1 fidNew) (hu1 : LiveNameIn H7 up1 un1)
    (ht1 : LiveExprIn H7 tp1 domW)
    (hDomLc : lkExprLC domW) (hDomNo : tcNoLitProjMData domW = true)
    (hDomNl : v2ObsExprNoLet domW = true)
    (hDomS6 : v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) domW)
    (hDomWTr : TrExprS envInd lkenvTmp lps ΔC domW domWV)
    (huDLe : uD.eval (fun i => (List.replicate lps.length 1).getD i 0) ≤ 8)
    (hDomTy1 : HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
      (fun i => (List.replicate lps.length 1).getD i 0) ΔC.toVCtx domWV (.sort uD))
    (hPfxAll7 : v2ObsLctxAllFvarPfx lkKernelFreshName H7 lctxN7)
    (hBack7 : ∀ id tyE, v2ObsLctxFvarTy H7 lctxN7 id tyE →
      (id = fidNew ∧ tyE = domW) ∨ v2ObsLctxFvarTy H2 lctxNC id tyE) :
    v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H7 lctxN7 lh7
      (ΔC.pushLam (some fidNew) domWV) := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hWire7 : v2ObsWireLctxOk (fun j => j ≤ 8) budInd envInd lkenvTmp lps
      (v2Obs_okInd1 lps) H7 lctxN7 lh7 (ΔC.pushLam (some fidNew) domWV) := by
    refine ⟨hLc7, ⟨hFreshΔ, hLctx2.1.2.1⟩, fun e he => by
        rcases List.mem_cons.mp he with rfl | htl
        · trivial
        · exact hLctx2.1.2.2.1 e htl,
      fun pfx fid A' tl hEq => ?_, fun us _ hOkUs => by
        have hEq : us = us1 := hOkUs; subst hEq
        exact .cons (hLctx2.1.2.2.2.2 us1 List.length_replicate rfl) huDLe hDomTy1⟩
    cases pfx with
    | nil =>
      injection hEq with hhd htl; injection hhd with hfid hld
      injection hfid with hfid'; injection hld with hA'; subst hfid'; subst hA'
      have hΔEq : ({ entries := tl } : VLCtx) = ΔC := by cases ΔC; simpa using htl.symm
      exact ⟨domW, hLocTy7, hΔEq ▸ hDomWTr⟩
    | cons _ pfx' =>
      injection hEq with _ htl
      obtain ⟨tyE, hTyOld, hTrOld⟩ := hLctx2.1.2.2.2.1 pfx' fid A' tl htl
      exact ⟨tyE, v2Obs_p5_lctxFvarTy_push hLe27 hLctx2.1.1 hLh2R hPush7 hTyOld, hTrOld⟩
  have hCh7 : UnivTcCicUnifiedWpBase.LiveVLCtxChainWfCastB (fun j => j ≤ 8)
      budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v1 H7 lh7
      (ΔC.pushLam (some fidNew) domWV).entries := by
    have hLc7' := hLc7; rw [hPush7] at hLc7'
    cases hLc7' with
    | @cons _ dp0 np0 _ _ _ hcNd _ hrest0 =>
      have hNpEq : np0 = lhC := by
        cases hLctx2.1.1 with
        | nil => cases hrest0; rfl
        | cons _ _ _ _ => cases hrest0; rfl
      have hChOld : UnivTcCicUnifiedWpBase.LiveVLCtxChainWfCastB (fun j => j ≤ 8)
          budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v1 H7 np0 ΔC.entries := by
        rw [hNpEq]; have hCh0 := hLctx2.2.2.1; have hLen0 := hLctx2.2.1
        have hLc0 := hLctx2.1.1; generalize ΔC.entries = es at hCh0 hLen0 ⊢
        cases es with
        | nil => exact hCh0
        | cons _ _ =>
          have hne : lhC ≠ 1#64 := by
            cases hLc0 with
            | nil => simp at hLen0
            | cons _ hc _ _ =>
              exact fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
          exact UnivTcCicUnifiedWpBase.liveVLCtxChainWfCastB_mono_on
            hLe27 (heapClosed_reach H2 _) (hLh2R hne) hCh0
      obtain ⟨_, hOs1, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcNd hcN1
      injection hOs1 with hdp1 hnp1; injection hnp1 with hnp1' _; subst dp1; subst np1
      exact ⟨dp0, np0, ip1, fp1, up1, tp1, idx1, fidNew, un1, domW, bi1, uD,
        hcN1, hcD1, hi1, hf1, hu1, ht1, rfl, hDomLc,
        fun _ _ =>
          UnivV2IndObsStage13SemProps.v2Obs_trExprCohSub_of_noStructProj hNoStruct _ _,
        hDomWTr, huDLe, hDomTy1, hChOld⟩
  refine ⟨hWire7, by simp [VLCtx.pushLam, hPush7, hLctx2.2.1], hCh7, hPfxAll7,
    fun id tyE hTy => ?_⟩
  rcases hBack7 id tyE hTy with ⟨_, rfl⟩ | hOld
  · exact ⟨v2Sort6Bound_to_sort7Type hDomS6, hDomNo, hDomNl⟩
  · exact hLctx2.2.2.2.2 id tyE hOld

/-- `tg = 7` (`.forallE`) binder step of `lk_v2_ind_check_positivity`: checks `has_occ(dom) = 0`,
calls `lk_v2_ind_mk_local_for` + `lk_expr_instantiate1` + `lk_dec(loc)` + `lk_dec(w)`, lifts
`v2IndTcEngS3LctxOk`, `v2ObsLctxMatchesPlan`, `v2IndFull0TcS3CacheReady`, and invokes `hCont`. -/
private theorem f0_posLoop_pi {Γc : Env} {plan : SfFVarStore} {budInd : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lhC lnC nparams indName indConst ngPfx ngBase ngC nindices
      w steps : BitVec 64} {te1 : BitVec 32}
    {par taC lctxNC lctxN : List (BitVec 64)} {H2 : LkHeapMap} {ext1 : AllocMap}
    {ed : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool}
    {ΔC : VLCtx} {un : LkName} {domW bdW : LkExpr} {bi : LkBinderInfo}
    {domWV bdWV : VExpr} {k fi ngTgt : Nat} {F : Mem 64 → Prop} {m3 : Mem 64}
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hNoStruct : v2Obs_noStructProj (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hst192 : st + 192#64 ≠ 0#64)
    (hngGe : ngBase.toNat ≤ ngC.toNat) (hngBC : ngC.toNat + (k + 1) ≤ 0xFFFFFFFF)
    (hw0b : w ≠ 0#64) (hwL2 : LiveExprIn H2 w (.forallE un domW bdW bi))
    (hDomLc : lkExprLC domW)
    (hDomNo : tcNoLitProjMData domW = true) (hDomNl : v2ObsExprNoLet domW = true)
    (hDomS6 : v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) domW)
    (hDomWTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps ΔC domW domWV)
    (huD : ∃ uD, uD.eval (fun i => (List.replicate lps.length 1).getD i 0) ≤ 8 ∧
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      HasTypeCastB (fun j => j ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
        lps.length (fun i => (List.replicate lps.length 1).getD i 0) ΔC.toVCtx domWV (.sort uD))
    (hPlanHead : plan (.num lkKernelFreshName ngC.toNat) = some (.cdecl domW))
    (hSav2 : LiveLctxChainMemSafe H2 lctxN sh) (hSub : ∀ p ∈ lctxN, p ∈ lctxNC)
    (hSlot2 : v2ObsEnvSlotsMatch H2 ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hCd2 : v2ObsLctxAllCdecl H2 lctxNC)
    (hFr2 : v2ObsLctxFreshAt lkKernelFreshName ngC H2 lctxNC) (hNd2 : v2ObsLctxNoDup H2 lctxNC)
    (hLctx2 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H2 lctxNC lhC ΔC)
    (hMatchP2 : v2ObsLctxMatchesPlan plan H2 lctxNC)
    (hRdy2 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H2 envRaw ed lctxNC td1)
    (hPfx2 : LiveNameIn H2 ngPfx lkKernelFreshName)
    (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) indName)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2 ext1 ed td1 lctxNC
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m3)
    (hCont :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      let fidNew := LkName.num lkKernelFreshName ngC.toNat
      let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      ∀ (lh7 ln7 ng7 nxt : BitVec 64) (lctxN7 : List (BitVec 64)) (H10 : LkHeapMap) (m10 : Mem 64),
        ng7 = ngC + 1#64 → nxt ≠ 0#64 →
        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag Rkeep))) H2 H10 →
        LiveExprIn H10 nxt (bdW.instantiatePure 0 [.fvar fidNew] false) →
        vLCtxFreshFVar ΔC fidNew →
        vd0.hasIndOcc domWV = false →
        LiveLctxChainMemSafe H10 lctxN sh → (∀ p ∈ lctxN, p ∈ lctxN7) →
        v2ObsEnvSlotsMatch H10 ed lkenvTmp → v2ObsLctxAllCdecl H10 lctxN7 →
        v2ObsLctxFreshAt lkKernelFreshName ng7 H10 lctxN7 → v2ObsLctxNoDup H10 lctxN7 →
        v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H10 lctxN7 lh7
          (ΔC.pushLam (some fidNew) domWV) →
        v2ObsLctxMatchesPlan plan H10 lctxN7 →
        v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H10 envRaw
          ed lctxN7 td1 →
        v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te1 H10 ext1 ed td1 lctxN7
          (bagAdd (v2BagOfOptPtr nxt) Rkeep)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7 nindices par taC F) m10 →
        v2IndPosLoop Γc st rt
          (v2IndPosTail Γc st rt sh sn
            (fun r m' => (r.1 = 0#32 → vd0.IsPosField (fi + steps.toNat) (.forallE domWV bdWV)) ∧
              f0PosEndOk plan budInd envInd lkenvTmp lps rt pool st envRaw stRaw sh ngBase ed
                lctxN ngTgt r.1 m'))
          k nxt (steps + 1#64) 0#32 m10) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let onDone := v2IndPosTail Γc st rt sh sn
      (fun r m' => (r.1 = 0#32 → vd0.IsPosField (fi + steps.toNat) (.forallE domWV bdWV)) ∧
        f0PosEndOk plan budInd envInd lkenvTmp lps rt pool st envRaw stRaw sh ngBase ed
          lctxN ngTgt r.1 m')
    v2Rd64 (st + 8#64) (fun pool2 =>
      v2Rd64 (st + 64#64) (fun indName2 =>
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ()) (fun domr m5 =>
          v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32
            (rt, pool2, indName2, domr, ()) (fun dho m6 =>
              if dho = 2#32 then onDone w steps 15#32 m6
              else if dho ≠ 0#32 then onDone w steps 13#32 m6
              else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, w, ()) (fun locr m7 =>
                if locr = 0#64 then onDone w steps 15#32 m7
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 2#32, ()) (fun bdr m8 =>
                  v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64
                    (rt, bdr, locr, ()) (fun nxtr m9 =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, locr, ()) (fun _ m10 =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m11 =>
                          if nxtr = 0#64 then onDone 0#64 steps 15#32 m11
                          else v2IndPosLoop Γc st rt onDone k nxtr (steps + 1#64) 0#32 m11)
                        m10) m9) m8) m7) m6) m5))) m3 := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let fidNew : LkName := .num lkKernelFreshName ngC.toNat
  obtain ⟨uD, huDLe, hDomTy1⟩ := huD
  have hPre3_ := hPre3
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2', hm3⟩ := hPre3_
  have hwL2' := hwL2
  obtain ⟨_, domP, bdP, hcPi, _, hDomL2, hBdL2⟩ := hwL2'
  have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hInv2.1.2.2.2.2.2.1
  have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
  have ⟨eBd, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
  have hwR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
      (bagAdd (v2BagOfOptPtr w) Rkeep))))) w := TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)
  refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3,
    ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3, ?_⟩⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun d mx => d = domP ∧ mx = m3) hGet
    (hGetDom (by decide) m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun d mx ⟨hdEq, hmx⟩ => ?_
  cases hdEq; cases hmx
  refine v2Call1_mono (v2Obs_hasOcc_walk hPosHelp hInv2 hFr2' hIndNm2 hIndNmR2a
    hDomL2 (TwoZoneReach.step hwR2a eDom) hm3) fun dho m6 ⟨hm6, _, hDomNoW⟩ => ?_
  have hPre6 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2 ext1 ed td1 lctxNC
      (bagAdd (v2BagOfOptPtr w) Rkeep)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m6 :=
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2', hm6⟩
  by_cases hdho2 : dho = 2#32
  · rw [ite_eq_left hdho2]
    exact f0_posTail_walk hPlanWf hPlanS7 hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hPre6
      fun ⟨_, h0⟩ => absurd h0 (by decide)
  · rw [ite_eq_right hdho2]
    by_cases hdhoNe : dho ≠ 0#32
    · rw [ite_eq_left hdhoNe]
      exact f0_posTail_walk hPlanWf hPlanS7 hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hPre6
        fun ⟨_, h0⟩ => absurd h0 (by decide)
    · rw [ite_eq_right hdhoNe]
      have hdho0 : dho = 0#32 := Classical.not_not.mp hdhoNe
      have hDomNoOcc : vd0.hasIndOcc domWV = false :=
        v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
          (fun htr hno hpr => hProjNoOcc htr hno hpr)
          (v2Obs_lctxNoIndOcc_of_allLam hLctx2.1.2.2.1) hDomWTr (hDomNoW hdho0)
      let Rmk := bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr w)
        (bagAdd (v2BagOfOptPtr sh) rest)))
      let Fmk := td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ ed.mem (H2, ext1) envRaw ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) taC ⋆ F
      have hInvMk :
          v2HeapInv H2 (bagAdd (v2BagOfOptPtr lhC) (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) := by
        have hB : bagAdd (v2BagOfOptPtr lhC) (bagAdd (v2BagOfOptPtr ngPfx) Rmk) =
            bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
              (bagAdd (v2BagOfOptPtr w) Rkeep))) := by
          funext q; simp only [Rmk, Rkeep, bagAdd]; omega
        exact hB ▸ hInv2
      have hFrMk : LkExtFramed ext1 (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lhC lnC pool ⋆
          sfNameGenMem (st + 192#64) ngPfx ngC ⋆ Fmk) := fun q c hq mx hmx =>
        hFr2' q c hq mx (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
          dsimp only [Fmk] at hmx; fperm hmx)
      have hmMk : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆
          sfLocalCtxMem (st + 168#64) lhC lnC pool ⋆
          sfNameGenMem (st + 192#64) ngPfx ngC ⋆ Fmk) m6 := by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm6; dsimp only [Fmk]; fperm hm6
      have hwRMk : HeapReach H2 (rcSupp Rmk) w := TwoZoneReach.root (by
        simp only [Rmk, rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun loc m7 => ∃ lh7 ln7 ng7 H7 lctxN7,
          LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lhC)
            (bagAdd (v2BagOfOptPtr ngPfx) Rmk)))) H2 H7 ∧
          (ng7 = ngC ∨ ng7 = ngC + 1#64) ∧ LiveLctxChainMemSafe H7 lctxN7 lh7 ∧
          v2ObsLctxFreshAt lkKernelFreshName ng7 H7 lctxN7 ∧ v2ObsLctxNoDup H7 lctxN7 ∧
          v2HeapInv H7 (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh7)
            (bagAdd (v2BagOfOptPtr ngPfx) Rmk))) ∧
          (loc = 0#64 → lh7 = lhC ∧ lctxN7 = lctxNC) ∧
          (loc ≠ 0#64 → ng7 = ngC + 1#64 ∧
            LiveExprIn H7 loc (.fvar (.num lkKernelFreshName ngC.toNat)) ∧
            lctxN7 = lh7 :: lctxNC ∧
            v2ObsLctxFvarTy H7 lctxN7 (.num lkKernelFreshName ngC.toNat) domW ∧
            ∀ fid' ty', v2ObsLctxFvarTy H2 lctxNC fid' ty' →
              fid' ≠ .num lkKernelFreshName ngC.toNat) ∧
          (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh7 ln7 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng7 ⋆
           Fmk) m7) hMkLoc
        ⟨rt, lhC, lnC, pool, ngPfx, ngC, H2, ext1, Rmk, lctxNC, lkKernelFreshName, un, domW, bdW,
         bi, Fmk, hPre6.2.2.1, hst192, by omega, hLctx2.1.1, hPfx2, hFr2, hNd2, hwL2, hwRMk, hInvMk,
         hFrMk, hmMk, fun loc lh7 ln7 ng7 H7 lctxN7 m7 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
           ⟨lh7, ln7, ng7, H7, lctxN7, a1, a2, a3, a4, a5, a6, a7,
             fun hne => let ⟨z1, z2, z3, _, z5, z6⟩ := a8 hne; ⟨z1, z2, z3, z5, z6⟩, a9⟩⟩)
        fun loc m7 ⟨lh7, ln7, ng7, H7, lctxN7, hLe27, hng7, hLc7, hFr7, hNd7, hInv7, hloc0f,
          hlocNe, hm7⟩ => ?_
      have hLe27_all : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lhC) (bagAdd (v2BagOfOptPtr w) Rkeep)))))) H2 H7 :=
        hLe27.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rmk, Rkeep, rcSupp, bagAdd] at hq ⊢; omega
      have hWf7 : LkHeapWf H7 := hInv7.1.1
      have hInv7' : v2HeapInv H7 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) Rkeep))))) :=
        (by funext q; simp only [Rmk, Rkeep, bagAdd]; omega :
          bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
            (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) Rkeep)))) =
          bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh7)
            (bagAdd (v2BagOfOptPtr ngPfx) Rmk))) ▸ hInv7
      have hSp7 := v2Obs_extSplit_dom_eq b10 (f0_posLoop_pi_dom (lh7 := lh7) (ln7 := ln7)
        (ng7 := ng7))
      have hm7' : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext1 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh7 ln7 te1 H7 ext1 ed td1
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7 nindices par taC F))
          m7 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H2) (HB := H7))
          (by dsimp only [Fmk] at hm7; fperm hm7 :
            (td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ _) m7)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H2) (HB := H7))
          (by fperm h1 : (ed.mem (H2, ext1) envRaw ⋆ _) m7)
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
      have hPre7 : v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te1 H7 ext1 ed td1 lctxN7
          (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) Rkeep))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7 nindices par taC F) m7 :=
        ⟨b1, b2, b3,
         sfSafeEnvInv_preserve (KeepRaw := fun _ => True) b4 (lkDecodePreservesOn_of_heapLeOn
           (hLe27_all.anti fun _ => heapReach_mono_roots fun q hq => by
             simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ hp => hp)) hWf7,
         sfSafeTcInv_preserve (KeepRaw := fun _ => True) b5 (lkDecodePreservesOn_of_heapLeOn
           (hLe27_all.anti fun _ => heapReach_mono_roots fun q hq => by
             simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ hp => hp)),
         v2_pos_envRecArityOk_mono (R := bagEmpty) b4 b6 hWf7 (hLe27_all.anti fun _ =>
           heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega),
         b7, hLc7, hInv7', hSp7,
         fun q c hq mx hmx => v2ExtFramed_of_split (H := H7) (rt := rt) (pool := pool)
           hSp7 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm7'⟩
      have hSlot7 := v2Obs_envSlotsMatch_mono (R := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lhC)
        (bagAdd (v2BagOfOptPtr w) Rkeep))) b4 hWf7
        (hLe27_all.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hSlot2
      have hng7Ge : ngBase.toNat ≤ ng7.toNat := by
        rcases hng7 with rfl | rfl
        · exact hngGe
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hLe27_k : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag Rkeep))) H2 H7 :=
        hLe27_all.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rkeep, rcSupp, bagAdd] at hx ⊢; omega) hq
      have hSav7 : LiveLctxChainMemSafe H7 lctxN sh := by
        cases hSav2 with
        | nil => exact .nil
        | cons hnin hc hent hrest =>
          exact liveLctxChainMemSafe_mono_on hLe27_k (heapClosed_reach H2 _)
            (TwoZoneReach.root (by
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]
              rw [ite_eq_right hc.1]; simp only [bagSingle, ↓reduceIte]; omega))
            (.cons hnin hc hent hrest)
      have hLh2R : lhC ≠ 1#64 → HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lhC) (bagAdd (v2BagOfOptPtr w) Rkeep))))) lhC :=
        pl_lctx_lh_reach hLctx2.1.1 fun q hq => by simp only [bagAdd]; omega
      by_cases hloc0 : loc = 0#64
      · rw [ite_eq_left hloc0]
        obtain ⟨hlhEq, hlctxEq⟩ := hloc0f hloc0; subst hlctxEq
        have hCd7 := v2Obs_lctxAllCdecl_mono hLe27_all hLctx2.1.1 hLh2R hCd2
        have hPre7' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr w) Rkeep)
          (fun q => by
            subst hloc0
            simp only [Rkeep, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre7
        exact f0_posTail_walk hPlanWf hPlanS7 hDec hng7Ge hSav7 hSub hSlot7 hCd7 hFr7 hNd7 hPre7'
          fun ⟨_, h0⟩ => absurd h0 (by decide)
      · rw [ite_eq_right hloc0]
        obtain ⟨hng7Eq, hLocL7, hPush7, hLocTy7, hFresh7⟩ := hlocNe hloc0
        have hSub7 : ∀ p ∈ lctxN, p ∈ lctxN7 := fun p hp =>
          hPush7 ▸ List.mem_cons_of_mem _ (hSub p hp)
        have hLocTy7' := hLocTy7
        obtain ⟨q1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, hq1, hcN1, hcD1, hi1, hf1, hu1,
          ht1⟩ := hLocTy7'
        have hq1Eq : q1 = lh7 := by
          rw [hPush7] at hq1; rcases List.mem_cons.mp hq1 with rfl | htl0
          · rfl
          · exact False.elim (hFresh7 fidNew domW
              (pl_lctxFvarTy_back hLctx2.1.1 hWf7 hLh2R hLe27_all
                ⟨q1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, htl0, hcN1, hcD1, hi1, hf1, hu1,
                 ht1⟩) rfl)
        subst q1
        have hCd7 : v2ObsLctxAllCdecl H7 lctxN7 := fun q hq => by
          rw [hPush7] at hq
          rcases List.mem_cons.mp hq with rfl | htl
          · exact ⟨dp1, np1, _, hcN1, ip1, fp1, up1, tp1, _, hcD1⟩
          · exact v2Obs_lctxAllCdecl_mono hLe27_all hLctx2.1.1 hLh2R hCd2 q htl
        have hPfxAll7 : v2ObsLctxAllFvarPfx lkKernelFreshName H7 lctxN7 := fun q hq => by
          rw [hPush7] at hq
          rcases List.mem_cons.mp hq with rfl | htl
          · exact ⟨dp1, np1, _, hcN1, ip1, fp1, up1, tp1, _, ngC.toNat, hcD1, hf1⟩
          · exact v2ObsWire_lctxAllFvarPfx_mono hLe27_all hLctx2.1.1 hLh2R hLctx2.2.2.2.1 q htl
        have hRdy7 : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H7
            envRaw ed lctxN7 td1 := by
          have hR := v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool)
            hPlanWf hPlanS7 b5 hLctx2.1.1 hWf7 hLe27_all hRdy2
          exact ⟨⟨hR.1.1, hPfxAll7, hR.1.2.2⟩, hR.2.1, hR.2.2⟩
        have hBack7 : ∀ id tyE, v2ObsLctxFvarTy H7 lctxN7 id tyE →
            (id = fidNew ∧ tyE = domW) ∨ v2ObsLctxFvarTy H2 lctxNC id tyE := by
          intro id tyE ⟨q0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, hq0, hcN, hcD,
            hi0, hf0, hu0, ht0⟩
          rw [hPush7] at hq0
          rcases List.mem_cons.mp hq0 with rfl | htl
          · obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcN hcN1
            injection hOs with hdp _; subst dp0
            obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcD hcD1
            injection hOsD with _ h1; injection h1 with hfp h2; injection h2 with _ h3
            injection h3 with htp _; subst fp0; subst tp0
            exact Or.inl ⟨liveNameIn_func hWf7 hf0 hf1, liveExprIn_func hWf7 ht0 ht1⟩
          · exact Or.inr (pl_lctxFvarTy_back hLctx2.1.1 hWf7 hLh2R hLe27_all
              ⟨q0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, htl, hcN, hcD, hi0, hf0, hu0, ht0⟩)
        have hMatchP7 : v2ObsLctxMatchesPlan plan H7 lctxN7 := fun id tyE hTy => by
          rcases hBack7 id tyE hTy with ⟨rfl, rfl⟩ | hOld
          · exact hPlanHead
          · exact hMatchP2 id tyE hOld
        have hFreshΔ : vLCtxFreshFVar ΔC fidNew := fun entry hent heq =>
          let ⟨tyE, hty⟩ := v2ObsWire_fvarInLctx_to_fvarTy hCd2
            (v2ObsWire_lctxOk_fvar hLctx2.1 entry hent fidNew heq)
          hFresh7 fidNew tyE hty rfl
        have hLctx7 := f0_posLoop_pi_lctx7 hNoStruct hLe27_all hLh2R hLctx2 hLc7 hPush7 hFreshΔ
          hLocTy7 hcN1 hcD1 hi1 hf1 hu1 ht1 hDomLc hDomNo hDomNl hDomS6 hDomWTr huDLe hDomTy1
          hPfxAll7 hBack7
        have hLh7 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre7.2.2.2.2.2.2.2.2.2.2.2)
          hPre7.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have hcPi7 := lkTwoZoneCtor_monoOn hLe27_all.to_lkHeapMonoOn hwR2a hcPi
        have ⟨eBd7, _, _, hGetBd7⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcPi7 (k := 2) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m7) hGet
          (hGetBd7 (by decide) m7 hLh7 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
        cases hbEq; cases hmx
        have hBdL7 : LiveExprIn H7 bdP bdW :=
          liveExprIn_mono_on hLe27_all (heapClosed_reach H2 _)
            (TwoZoneReach.step hwR2a eBd) hBdL2
        have hBdR7 : HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
            (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) Rkeep)))))) bdP :=
          TwoZoneReach.step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)) eBd7
        have hLocR7 : HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr loc)
              (bagAdd (v2BagOfOptPtr w) Rkeep)))))) loc :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hloc0, ↓reduceIte, bagSingle]; omega)
        refine ⟨_, v2Obs_p5_inst1_step hInst hPre7 hBdL7 hBdR7 hLocL7 hLocR7
          (fun nxt H8 m8 hLe78 hNxtL8 hPre8 => ?_), fun _ _ h => h⟩
        have hPre8Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr nxt) Rkeep)))
          (fun q => by simp only [bagAdd]; omega) hPre8
        refine ⟨_, v2_pos_dec_extra_step hDec hloc0 hPre8Sw fun _ H9 m9 hLe89 hPre9 => ?_,
          fun _ _ h => h⟩
        refine ⟨_, v2_pos_dec_extra_step hDec hw0b hPre9 fun _ H10 m10 hLe910 hPre10 => ?_,
          fun _ _ h => h⟩
        let R710 := bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7) Rkeep))
        have hLe79' := f0_leOn_p3 hLe78 hLe89 (R3 := R710)
          (fun q => by simp only [R710, bagAdd]; omega)
          (fun q => by simp only [R710, bagAdd]; omega)
        have hLe710' := f0_leOn_p3 hLe79' hLe910 (R3 := R710)
          (fun _ => Nat.le_refl _) (fun q => by simp only [R710, bagAdd]; omega)
        have hLe210_k := f0_leOn_p3 hLe27_k hLe710' (R3 := bagAdd ed.bag Rkeep)
          (fun _ => Nat.le_refl _) (fun q => by simp only [R710, Rkeep, bagAdd]; omega)
        have hWf10 : LkHeapWf H10 := hPre10.2.2.2.2.2.2.2.2.1.1.1
        have hLh7R : lh7 ≠ 1#64 → HeapReach H7 (rcSupp R710) lh7 :=
          pl_lctx_lh_reach hPre7.2.2.2.2.2.2.2.1 fun q hq => by simp only [R710, bagAdd]; omega
        have hSav10 : LiveLctxChainMemSafe H10 lctxN sh := by
          cases hSav7 with
          | nil => exact .nil
          | cons hnin hc hent hrest =>
            exact liveLctxChainMemSafe_mono_on hLe710' (heapClosed_reach H7 _) (TwoZoneReach.root
              (by simp only [R710, Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1,
                    bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
        have hSlot10 := v2Obs_envSlotsMatch_mono (R := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh7)
          Rkeep)) hPre7.2.2.2.1 hWf10 (hLe710'.anti fun _ => heapReach_mono_roots
            fun q hq => by simp only [R710, rcSupp, bagAdd] at hq ⊢; omega) hSlot7
        have hCd10 := v2Obs_lctxAllCdecl_mono hLe710' hLc7 hLh7R hCd7
        have hFr10 := v2ObsLctxFreshAt_mono hLe710' hWf10 hLc7 hLh7R (Nat.le_refl _) hFr7
        have hNd10 := v2ObsLctxNoDup_mono hLe710' hWf10 hLc7 hLh7R hNd7
        have hLctx10 := pl_s3LctxOk_mono (R := bagAdd td1.bag (bagAdd ed.bag Rkeep)) hWf10
          (hLe710'.anti fun _ => heapReach_mono_roots
            fun q hq => by simp only [R710, rcSupp, bagAdd] at hq ⊢; omega) hLctx7
        have hMatchP10 : v2ObsLctxMatchesPlan plan H10 lctxN7 := fun id tyE hTy =>
          hMatchP7 id tyE (pl_lctxFvarTy_back hLc7 hWf10 hLh7R hLe710' hTy)
        have hRdy10 := v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool) (R1 := Rkeep)
          hPlanWf hPlanS7 hPre7.2.2.2.2.1 hLc7 hWf10 hLe710' hRdy7
        by_cases hnxt0 : nxt = 0#64
        · rw [ite_eq_left hnxt0]
          exact f0_posTail_walk hPlanWf hPlanS7 hDec hng7Ge hSav10 hSub7 hSlot10 hCd10 hFr10 hNd10
            (hnxt0 ▸ hPre10) fun ⟨_, h0⟩ => absurd h0 (by decide)
        · rw [ite_eq_right hnxt0]
          have hNxtL9 := liveExprIn_mono_on hLe89 (heapClosed_reach H8 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnxt0, ↓reduceIte, bagSingle]; omega))
            (hNxtL8 hnxt0)
          have hNxtL10 := liveExprIn_mono_on hLe910 (heapClosed_reach H9 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnxt0, ↓reduceIte, bagSingle]; omega)) hNxtL9
          exact hCont lh7 ln7 ng7 nxt lctxN7 H10 m10 hng7Eq hnxt0 hLe210_k hNxtL10 hFreshΔ
            hDomNoOcc hSav10 hSub7 hSlot10 hCd10 hFr10 hNd10 hLctx10 hMatchP10 hRdy10 hPre10

/-! ## 3. Master `0`-TC-Hyp Stage-3 Positivity Closure on Real `sfV2IndCanonPreEnv` -/

private theorem f0_posLoop_whnfStep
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
    {plan : SfFVarStore} {budInd : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool}
    {st envRaw stRaw sh nparams indName indConst ngPfx nindices lhC lnC ngC cur steps : BitVec 64}
    {teC : BitVec 32} {par taC lctxNC : List (BitVec 64)} {HC : LkHeapMap} {extC : AllocMap}
    {ed : LkDecodeEnvData} {tdC : LkDecodeTcStateData} {rest : Bag}
    {ΔC : VLCtx} {domE curE : LkExpr} {curV : VExpr} {fids : List LkName}
    {fi : Nat} {F : Mem 64 → Prop} {mC : Mem 64}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hParLen : nparams.toNat = params.length)
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPosWhnf :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcPosWhnfOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 domE fi)
    (hFidsEq : fids.length = steps.toNat)
    (hCurFold : curE = List.foldl (fun (acc : LkExpr) (fid : LkName) =>
      match acc with
      | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
      | x => x) domE fids)
    (hCurL : LiveExprIn HC cur curE) (hCurLc : curE.structLooseBVarRange = 0)
    (hCurNo : tcNoLitProjMData curE = true) (hCurNl : v2ObsExprNoLet curE = true)
    (hCurS6 : v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) curE)
    (hCurR : HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) cur)
    (hCurTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps ΔC curE curV)
    (hCurTy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∃ u, u.eval (fun i => (List.replicate lps.length 1).getD i 0) ≤ 8 ∧
        HasTypeCastB (fun j => j ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
          lps.length (fun i => (List.replicate lps.length 1).getD i 0) ΔC.toVCtx curV (.sort u))
    (hParLuC : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      ΔC.lookupFVar (parFids[j]'hjf) =
        some (.bvar (fi + steps.toNat + (nparams.toNat - 1 - j))))
    (hAlC : V2IndObsEnvTableAligned mC ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hSlotC : v2ObsEnvSlotsMatch HC ed
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCdC : v2ObsLctxAllCdecl HC lctxNC)
    (hLctxC :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        HC lctxNC lhC ΔC)
    (hMatchPC : v2ObsLctxMatchesPlan plan HC lctxNC)
    (hRdyC :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        HC envRaw ed lctxNC tdC)
    (hPreC : v2IndTcPre st rt pool envRaw stRaw lhC lnC teC HC extC ed tdC lctxNC
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) mC) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) "lk_v2_ind_tc_whnf" [i64, i64] i64
      (st, cur, ())
      (fun w m1 => ∃ te1 H1 ext1 td1,
        v2IndTcPost st rt pool envRaw stRaw lhC lnC w te1 HC H1 extC ext1 ed td1 lctxNC
          (bagAdd (v2BagOfOptPtr cur) Rkeep)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m1 ∧
        (w = 0#64 → te1 ≠ 0#32) ∧
        (w ≠ 0#64 → te1 = 0#32 ∧ td1.envVer = lkTcEnvVerTag envRaw ed.ver ∧
          v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H1 envRaw
            ed lctxNC td1 ∧
          ∃ wE wV, LiveExprIn H1 w wE ∧ tcNoLitProjMData wE = true ∧ lkExprLC wE ∧
            TrExprS envInd lkenvTmp lps ΔC wE wV ∧
            ((wE = curE ∧ wV = curV ∧ v2ObsExprNoLet wE = true) ∨
             ((∀ A B, wV ≠ .forallE A B) ∧
              (vd0.IsPosField (fi + steps.toNat) wV → vd0.IsPosField (fi + steps.toNat) curV) ∧
              (∀ un d b bi, curE ≠ .forallE un d b bi))))) mC := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hConj : v2ObsEnvConj (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  by_cases hFast : v2ObsWhnfFastTag curE = true
  · refine v2Call1_mono (v2IndFull0Tc_tcWhnf_fast_of_canon deps api hL2Sub ro rt pool hL1Le
      hB128 hL1Wf hSemM hSemA hPlanWf hPlanS7 hPreC hCdC hRdyC hCurL hFast hCurR)
      fun w m1 ⟨te1, H1, ext1, td1, hPost1, hw0, hwNe⟩ =>
        ⟨te1, H1, ext1, td1, hPost1, hw0, fun hne =>
          let ⟨hte, _, hwL, hVer, hRdy1⟩ := hwNe hne
          ⟨hte, hVer, hRdy1, curE, curV, hwL, hCurNo, hCurLc, hCurTr,
            Or.inl ⟨rfl, rfl, hCurNl⟩⟩⟩
  · have hConstOrApp : (∃ nm ls, curE = .const nm ls) ∨ (∃ f a, curE = .app f a) := by
      cases hE : curE with
      | const nm ls => exact Or.inl ⟨nm, ls, rfl⟩
      | app f a => exact Or.inr ⟨f, a, rfl⟩
      | bvar _ | fvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ =>
        rw [hE] at hFast; simp [v2ObsWhnfFastTag] at hFast
      | letE _ _ _ _ _ => rw [hE] at hCurNl; simp [v2ObsExprNoLet] at hCurNl
      | mdata _ _ | proj _ _ _ => rw [hE] at hCurNo; simp [tcNoLitProjMData] at hCurNo
      | lam _ _ _ _ =>
        rw [hE] at hCurTr; cases hCurTr with
        | lam _ _ =>
          obtain ⟨u0, _, hTy0⟩ := hCurTy
          exact False.elim (f0_lam_not_sort hEnv.2.2.2.2.1 hvPos
            (hLctxC.1.2.2.2.2 us1 List.length_replicate rfl) hTy0)
    obtain ⟨u0, _, hTy0⟩ := hCurTy
    have hW1 := v2IndFull0Tc_s3_tcWhnf_of_engine deps api hL2Sub ro rt pool hL1Le hB128
      hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hPreC hAlC hSlotC hMeta hLctxC hMatchPC
      hRdyC hCurL hCurNo hCurNl (v2Sort7OrBareSort_of_sort6 hCurS6) hCurR hCurLc hCurTr hTy0
    have hW2 := v2ObsWire_tcWhnf_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
      hSemA hPreC hCurL hCurR
    refine v2Call1_mono (v2Obs_call1_conj hConj hW1 hW2)
      fun w m1 ⟨⟨te1, H1, ext1, td1, hPost1, hw0, hwNe⟩,
        ⟨_, H1b, ext1b, td1b, hPost1b, _, hwNeb⟩⟩ =>
        ⟨te1, H1, ext1, td1, hPost1, hw0, fun hne => by
          obtain ⟨hte, hRdy1, wE, wV, hwL1, hwNo, hwLc, hwTr, hwDef⟩ := hwNe hne
          obtain ⟨_, hVerb, _⟩ := hwNeb hne
          have hTdVerEq : td1.envVer = td1b.envVer :=
            v2ObsWire_mem_tdEnvVer_eq
              (by have hm := hPost1.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
              (by have hm := hPost1b.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
          obtain ⟨hNePi, hBackPos⟩ := hPosWhnf steps.toNat ΔC curE curV wV u0 hConstOrApp
            ⟨fids, hFidsEq, hCurFold⟩ (hLctxC.1.2.2.2.2 us1 List.length_replicate rfl)
            (fun j hj hjf => by
              have h1 := hParLuC j (by dsimp only [vd0] at hj; omega) hjf; rwa [hParLen] at h1)
            hCurTr hwDef
          have hCurNePi : ∀ un d b bi, curE ≠ .forallE un d b bi := fun _ _ _ _ hEq => by
            rcases hConstOrApp with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rw [h1] at hEq <;> cases hEq
          exact ⟨hte, hTdVerEq.trans hVerb, hRdy1, wE, wV, hwL1, hwNo, hwLc, hwTr,
            Or.inr ⟨hNePi, hBackPos, hCurNePi⟩⟩⟩

private theorem f0_posLoop_al_lift {st rt pool envRaw stRaw lhC lnC lh7 ln7 cur nxt nparams
    indName indConst ngPfx ngC ng7 nindices : BitVec 64} {teC te1 : BitVec 32}
    {par taC lctxNC lctxN7 : List (BitVec 64)} {HC H10 : LkHeapMap} {extC ext1 : AllocMap}
    {ed : LkDecodeEnvData} {tdC td1 : LkDecodeTcStateData} {Rkeep : Bag} {lkenvTmp : LkEnv}
    {F : Mem 64 → Prop} {mC m10 : Mem 64}
    (hPreC : v2IndTcPre st rt pool envRaw stRaw lhC lnC teC HC extC ed tdC lctxNC
      (bagAdd (v2BagOfOptPtr cur) Rkeep)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) mC)
    (hPre10 : v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te1 H10 ext1 ed td1 lctxN7
      (bagAdd (v2BagOfOptPtr nxt) Rkeep)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7 nindices par taC F) m10)
    (hLe010 : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd ed.bag Rkeep))) HC H10)
    (hAlC : V2IndObsEnvTableAligned mC ed lkenvTmp) :
    V2IndObsEnvTableAligned m10 ed lkenvTmp :=
  v2Obs_envTableAligned_of_leOn hPreC.2.2.2.1
    (hLe010.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
    (by have hS : bagAdd tdC.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
          (bagAdd (v2BagOfOptPtr cur) Rkeep))) =
          bagAdd ed.bag (bagAdd tdC.bag (bagAdd (v2BagOfOptPtr lhC)
          (bagAdd (v2BagOfOptPtr cur) Rkeep))) := by funext q; simp only [bagAdd]; omega
        exact hS ▸ hPreC.2.2.2.2.2.2.2.2.1)
    (by have hS : bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr nxt) Rkeep))) =
          bagAdd ed.bag (bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr nxt) Rkeep))) := by funext q; simp only [bagAdd]; omega
        exact hS ▸ hPre10.2.2.2.2.2.2.2.2.1)
    (by have hm := hPreC.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
    (by have hm := hPre10.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm) hAlC

private theorem f0_posLoop_nonPi_ngTgt {indNm : LkName} {k ng ngTgt tg : Nat}
    {curE wE : LkExpr} {curV wV : VExpr} {H2 : LkHeapMap} {w : BitVec 64} {vd0 : VInductDecl}
    {n : Nat} {os : List (BitVec 64)} {sc : List UInt8}
    (hTgtC : (s3PlanPosBinders lkKernelFreshName indNm (k + 1) ng curE).2 = ngTgt)
    (htg7 : BitVec.ofNat 32 tg ≠ 7#32)
    (hcW : LkTwoZoneCtor H2 LkPersistMap.empty w tg os sc) (hwL2 : LiveExprIn H2 w wE)
    (hwRel : (wE = curE ∧ wV = curV ∧ v2ObsExprNoLet wE = true) ∨
      ((∀ A B, wV ≠ .forallE A B) ∧ (vd0.IsPosField n wV → vd0.IsPosField n curV) ∧
       (∀ un d b bi, curE ≠ .forallE un d b bi))) :
    (vd0.IsPosField n wV → vd0.IsPosField n curV) ∧ ng = ngTgt := by
  refine ⟨by rcases hwRel with ⟨_, rfl, _⟩ | ⟨_, h, _⟩; exact id; exact h, ?_⟩
  rw [← hTgtC]; dsimp only [s3PlanPosBinders]
  by_cases hF0 : v2Obs_lkExprHasOcc indNm curE = false
  · rw [ite_eq_left hF0]
  · rw [ite_eq_right hF0]
    rcases hwRel with ⟨hWCur, _, _⟩ | ⟨_, _, hCurNePi⟩
    · cases hE : curE with
      | forallE un d b bi =>
        rw [hWCur, hE] at hwL2; obtain ⟨_, _, _, hcF, _, _, _⟩ := hwL2
        have h7 : tg = 7 := (lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcW hcF).1
        exact absurd (by rw [h7]) htg7
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl
    · cases hE : curE with
      | forallE un d b bi => exact False.elim (hCurNePi un d b bi hE)
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl

private theorem f0_posLoop_walk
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
    {plan : SfFVarStore} {budInd : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {isKB hasLEB : Bool}
    {st envRaw stRaw sh sn nparams indName indConst ngPfx ngBase nindices : BitVec 64}
    {par lctxN : List (BitVec 64)} {ed : LkDecodeEnvData} {rest : Bag}
    {domE : LkExpr} {fi ngTgt : Nat} {F : Mem 64 → Prop}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hNd : lps.Nodup) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat)
    (hst192 : st + 192#64 ≠ 0#64)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPosWhnf :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcPosWhnfOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 domE fi) :
    ∀ (k : Nat) {lhC lnC ngC cur steps : BitVec 64} {teC : BitVec 32}
      {taC lctxNC : List (BitVec 64)} {HC : LkHeapMap} {extC : AllocMap}
      {tdC : LkDecodeTcStateData} {ΔC : VLCtx} {curE : LkExpr} {curV : VExpr}
      {fids : List LkName} {mC : Mem 64},
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      steps.toNat + k = 256 → fids.length = steps.toNat →
      curE = List.foldl (fun (acc : LkExpr) (fid : LkName) =>
        match acc with
        | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
        | x => x) domE fids →
      ngBase.toNat ≤ ngC.toNat → ngC.toNat + k ≤ 0xFFFFFFFF →
      (s3PlanPosBinders lkKernelFreshName lkIt.name k ngC.toNat curE).2 = ngTgt →
      (∀ p ∈ (s3PlanPosBinders lkKernelFreshName lkIt.name k ngC.toNat curE).1,
        plan p.1 = some (.cdecl p.2)) →
      taC.length = 32 → cur ≠ 0#64 →
      LiveExprIn HC cur curE → curE.structLooseBVarRange = 0 →
      tcNoLitProjMData curE = true → v2ObsExprNoLet curE = true →
      v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) curE →
      TrExprS envInd lkenvTmp lps ΔC curE curV →
      (∃ u, u.eval (fun i => (List.replicate lps.length 1).getD i 0) ≤ 8 ∧
        HasTypeCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
          (fun i => (List.replicate lps.length 1).getD i 0) ΔC.toVCtx curV (.sort u)) →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        ΔC.lookupFVar (parFids[j]'hjf) =
          some (.bvar (fi + steps.toNat + (nparams.toNat - 1 - j)))) →
      LiveLctxChainMemSafe HC lctxN sh → (∀ p ∈ lctxN, p ∈ lctxNC) →
      V2IndObsEnvTableAligned mC ed lkenvTmp →
      v2ObsEnvSlotsMatch HC ed lkenvTmp → v2ObsLctxAllCdecl HC lctxNC →
      v2ObsLctxFreshAt lkKernelFreshName ngC HC lctxNC → v2ObsLctxNoDup HC lctxNC →
      v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName HC lctxNC lhC ΔC →
      v2ObsLctxMatchesPlan plan HC lctxNC →
      v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName HC envRaw
        ed lctxNC tdC →
      LiveNameIn HC ngPfx lkKernelFreshName → LiveNameIn HC indName lkIt.name →
      HeapReach HC (rcSupp Rkeep) indName →
      LiveExprIn HC indConst (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach HC (rcSupp Rkeep) indConst →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn HC (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        HeapReach HC (rcSupp Rkeep) (par[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lhC lnC teC HC extC ed tdC lctxNC
        (bagAdd (v2BagOfOptPtr cur) Rkeep)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) mC →
      v2IndPosLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndPosTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt sh sn
          (fun r m' => (r.1 = 0#32 → vd0.IsPosField (fi + steps.toNat) curV) ∧
            f0PosEndOk plan budInd envInd lkenvTmp lps rt pool st envRaw stRaw sh ngBase ed lctxN
              ngTgt r.1 m'))
        k cur steps 0#32 mC := by
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
    False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hTag := hL12.1.2.2.2.1; have hGet := hL12.1.2.2.2.2.1
  have hDec := hL12.1.2.2.2.2.2.2.1; have hInst := hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hEqvH := v2Obs_canon_has_exprEqv deps api hL2Sub ro hL1Le hB128
  have hMkLoc := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  intro k; induction k with
  | zero =>
    intro lhC lnC ngC cur steps teC taC lctxNC HC extC tdC ΔC curE curV fids mC
    dsimp only
    intro hSum _ _ hngGe _ _ _ _ _ _ _ _ _ _ _ _ _ hSav hSub _ hSlotC hCdC hFrC hNdC _ _ _
      _ _ _ _ _ _ hPreC
    have hGe : ¬ (steps.ult 256#64 = true) := by simp [BitVec.ult]; omega
    exact ⟨hGe, f0_posTail_walk hPlanWf hPlanS7 hDec hngGe hSav hSub hSlotC hCdC hFrC hNdC
      hPreC fun ⟨hult, _⟩ => absurd hult hGe⟩
  | succ k ih =>
    intro lhC lnC ngC cur steps teC taC lctxNC HC extC tdC ΔC curE curV fids mC
    dsimp only
    intro hSum hFidsEq hCurFold hngGe hngBC hTgtC hSubPC htaLC hCurNe hCurL hCurLc hCurNo hCurNl
      hCurS6 hCurTr hCurTy hParLuC hSav hSub hAlC hSlotC hCdC hFrC hNdC hLctxC hMatchPC hRdyC
      hPfxC hIndNmC hIndNmRC hIcC hIcRC hParLiveC hPreC
    have hUlt : steps.ult 256#64 = true := by simp [BitVec.ult]; omega
    unfold v2IndPosLoop; rw [ite_eq_left hUlt]
    have hCurR : HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
        (bagAdd (v2BagOfOptPtr cur) Rkeep)))) cur := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hCurNe, ↓reduceIte, bagSingle]; omega)
    have hWhnfStep := f0_posLoop_whnfStep deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
      hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hParLen hMeta hPosWhnf hFidsEq hCurFold hCurL
      hCurLc hCurNo hCurNl hCurS6 hCurR hCurTr hCurTy hParLuC hAlC hSlotC hCdC hLctxC hMatchPC
      hRdyC hPreC
    refine v2Call1_mono hWhnfStep fun w m1 ⟨te1, H1, ext1, td1, hPost1, hw0, hwNe⟩ => ?_
    have hPre1 := v2Obs_tcPost_to_tcPre hPreC.1 hPreC.2.1 hPreC.2.2.1 hPost1
    have hBag1 : bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr cur) Rkeep) =
        bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr w) Rkeep) := by
      funext q; simp only [bagAdd]; omega
    refine ⟨_, v2_pos_dec_extra_step hDec hCurNe (hBag1 ▸ hPre1)
      fun _ H2 m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    have hLe02_eb := f0_leOn_p3 hPost1.1.2 hLe12
      (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC) Rkeep))
      (fun q => by simp only [Rkeep, bagAdd]; omega)
      (fun q => by simp only [Rkeep, bagAdd]; omega)
    have hLe02_k : LkHeapLeOn (HeapReach HC (rcSupp Rkeep)) HC H2 :=
      hLe02_eb.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    have hLhR0 : lhC ≠ 1#64 → HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
        Rkeep))) lhC :=
      pl_lctx_lh_reach hPreC.2.2.2.2.2.2.2.1 fun q hq => by simp only [bagAdd]; omega
    have hSav2 : LiveLctxChainMemSafe H2 lctxN sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hLe02_k (heapClosed_reach HC _) (TwoZoneReach.root (by
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
            ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
    have hWf2 : LkHeapWf H2 := hPre2.2.2.2.2.2.2.2.2.1.1.1
    have hSlot2 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lhC) Rkeep)
      hPreC.2.2.2.1 hWf2 hLe02_eb hSlotC
    have hCd2 := v2Obs_lctxAllCdecl_mono hLe02_eb hPreC.2.2.2.2.2.2.2.1 hLhR0 hCdC
    have hFr2 := v2ObsLctxFreshAt_mono hLe02_eb hWf2 hPreC.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _)
      hFrC
    have hNd2 := v2ObsLctxNoDup_mono hLe02_eb hWf2 hPreC.2.2.2.2.2.2.2.1 hLhR0 hNdC
    have hLctx2 := pl_s3LctxOk_mono (R := bagAdd ed.bag Rkeep) hWf2
      (hLe02_eb.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hLctxC
    have hMatchP2 : v2ObsLctxMatchesPlan plan H2 lctxNC := fun id tyE hTy2 =>
      hMatchPC id tyE (pl_lctxFvarTy_back hPreC.2.2.2.2.2.2.2.1 hWf2 hLhR0 hLe02_eb hTy2)
    by_cases hw0b : w = 0#64
    · rw [ite_eq_left hw0b]
      have hteNe : te1 ≠ 0#32 := hw0 hw0b
      have hPre2_ := hPre2; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm2⟩ := hPre2_
      refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2, ?_⟩
      exact f0_posTail_walk hPlanWf hPlanS7 hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2
        (hw0b ▸ hPre2) fun ⟨_, h0⟩ => absurd h0 hteNe
    · rw [ite_eq_right hw0b]
      obtain ⟨_, hVer1, hRdy1, wE, wV, hwL1, hwNo, hwLc, hwTr, hwRel⟩ := hwNe hw0b
      have hRdy2 := v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool) hPlanWf hPlanS7
        hPre1.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.1 hWf2
        (hLe12.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hRdy1
      have hwL2 : LiveExprIn H2 w wE :=
        liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)) hwL1
      have hIndNm2 : LiveNameIn H2 indName lkIt.name :=
        liveNameIn_mono_on hLe02_k (heapClosed_reach HC _) hIndNmRC hIndNmC
      have hIndNmR2 : HeapReach H2 (rcSupp Rkeep) indName :=
        heapReach_mono_leOn_sub (heapClosed_reach HC _) hLe02_k
          (fun _ hq => TwoZoneReach.root hq) indName hIndNmRC
      have hIc2 : LiveExprIn H2 indConst (.const lkIt.name (lps.map LkLevel.param)) :=
        liveExprIn_mono_on hLe02_k (heapClosed_reach HC _) hIcRC hIcC
      have hIcR2 : HeapReach H2 (rcSupp Rkeep) indConst :=
        heapReach_mono_leOn_sub (heapClosed_reach HC _) hLe02_k
          (fun _ hq => TwoZoneReach.root hq) indConst hIcRC
      have hPfx2 : LiveNameIn H2 ngPfx lkKernelFreshName :=
        liveNameIn_mono_on hLe02_k (heapClosed_reach HC _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfxC
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
          omega)) hPfxC
      have hParLive2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length)
          (hjf : j < parFids.length),
          LiveExprIn H2 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
          HeapReach H2 (rcSupp Rkeep) (par[j]'hjl) := fun j hj hjl hjf =>
        ⟨liveExprIn_mono_on hLe02_k (heapClosed_reach HC _) (hParLiveC j hj hjl hjf).2
           (hParLiveC j hj hjl hjf).1,
         heapReach_mono_leOn_sub (heapClosed_reach HC _) hLe02_k
           (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParLiveC j hj hjl hjf).2⟩
      have hPre2_ := hPre2
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2', hm2⟩ := hPre2_
      refine ⟨pool, _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
        ⟨indName, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
         ?_⟩⟩
      dsimp only
      let Rall2 := bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
        (bagAdd (v2BagOfOptPtr w) Rkeep)))
      have hIndNmR2a : HeapReach H2 (rcSupp Rall2) indName :=
        heapReach_mono_roots (fun q hq => by simp only [Rall2, rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR2
      have hwR2a : HeapReach H2 (rcSupp Rall2) w := TwoZoneReach.root (by
        simp only [Rall2, rcSupp, bagAdd, v2BagOfOptPtr, hw0b, ↓reduceIte, bagSingle]; omega)
      have hHasOccCall : v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32
          (rt, pool, indName, w, ())
          (fun ho m3 => (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw lhC lnC te1 H2 ext1 ed td1
                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F))
              m3 ∧
            (ho = 0#32 ∨ ho = 1#32 ∨ ho = 2#32) ∧
            (ho = 0#32 → v2Obs_lkExprHasOcc lkIt.name wE = false) ∧
            (ho = 1#32 → v2Obs_lkExprHasOcc lkIt.name wE = true ∨
              ∀ un d b bi, wE ≠ .forallE un d b bi)) m2 := by
        rcases hwRel with ⟨rfl, rfl, hwNl⟩ | ⟨hNePi, _, _⟩
        · exact v2Call1_mono (v2IndFull0Tc_hasOcc_walk_both hPosHelp hInv2 hFr2' hIndNm2
            hIndNmR2a hwL2 hwR2a hwNo hwNl hm2)
            fun ho m3 ⟨hm3, hr, h0, h1⟩ => ⟨hm3, hr, h0, fun h => Or.inl (h1 h)⟩
        · exact v2Call1_mono (v2Obs_hasOcc_walk hPosHelp hInv2 hFr2' hIndNm2 hIndNmR2a hwL2
            hwR2a hm2)
            fun ho m3 ⟨hm3, hr, h0⟩ => ⟨hm3, hr, h0, fun _ => Or.inr fun un d b bi hEq => by
              rw [hEq] at hwTr; cases hwTr with | forallE _ _ => exact hNePi _ _ rfl⟩
      refine v2Call1_mono hHasOccCall fun ho m3 ⟨hm3, hhoR, hNoW, hYesW⟩ => ?_
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2 ext1 ed td1 lctxNC
          (bagAdd (v2BagOfOptPtr w) Rkeep)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m3 :=
        ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2', hm3⟩
      by_cases hho2 : ho = 2#32
      · rw [ite_eq_left hho2]
        exact f0_posTail_walk hPlanWf hPlanS7 hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hPre3
          fun ⟨_, h0⟩ => absurd h0 (by decide)
      · rw [ite_eq_right hho2]
        by_cases hho0 : ho = 0#32
        · rw [ite_eq_left hho0]
          have hNoOccW : vd0.hasIndOcc wV = false :=
            v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
              (fun htr hno hpr => hProjNoOcc htr hno hpr)
              (v2Obs_lctxNoIndOcc_of_allLam hLctx2.1.2.2.1) hwTr (hNoW hho0)
          have hPosCur : vd0.IsPosField (fi + steps.toNat) curV ∧ ngC.toNat = ngTgt := by
            rcases hwRel with ⟨hWCur, hWCurV, _⟩ | ⟨_, hBackPos, hCurNePi⟩
            · have hF0 : v2Obs_lkExprHasOcc lkIt.name curE = false := hWCur ▸ hNoW hho0
              exact ⟨hWCurV ▸ v2Obs_isPosField_of_noOcc hNoOccW, by
                rw [← hTgtC]; dsimp only [s3PlanPosBinders]; rw [ite_eq_left hF0]⟩
            · refine ⟨hBackPos (v2Obs_isPosField_of_noOcc hNoOccW), ?_⟩
              rw [← hTgtC]; dsimp only [s3PlanPosBinders]
              by_cases hF0 : v2Obs_lkExprHasOcc lkIt.name curE = false
              · rw [ite_eq_left hF0]
              · rw [ite_eq_right hF0]
                cases hE : curE with
                | forallE un d b bi => exact False.elim (hCurNePi un d b bi hE)
                | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
                  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl
          exact f0_posTail_walk hPlanWf hPlanS7 hDec hngGe hSav2 hSub hSlot2 hCd2 hFr2 hNd2 hPre3
            fun _ => ⟨hPosCur.1, hRdy2, hVer1, hPosCur.2⟩
        · rw [ite_eq_right hho0]
          have hho1 : ho = 1#32 := by
            rcases hhoR with rfl | rfl | rfl
            · exact absurd rfl hho0
            · rfl
            · exact absurd rfl hho2
          obtain ⟨_, _, tg, _, _, hcW⟩ := v2Obs_liveExpr_ctor_s1 hwL2
          have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hInv2.1.2.2.2.2.2.1
          obtain ⟨hdrW, _, htgW, _, _, hmHdrW⟩ := liveCtor_sep hLh3 hcW
          refine v2Call1_mono (v2Obs_call1_of_has
            (k := fun tag m4 => tag = BitVec.ofNat 32 tg ∧ m4 = m3) hTag
            (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcW.2.1]; decide)]
                exact ⟨hdrW, _, by fperm hmHdrW,
                  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, htgW]), rfl⟩))
            fun tag m4 ⟨htag, hm4⟩ => ?_
          cases htag; cases hm4
          by_cases htg7 : BitVec.ofNat 32 tg = 7#32
          · rw [ite_eq_left htg7]
            have htg7n : tg = 7 := by
              have hlt : tg < 256 := by rw [← htgW]; exact hdrW.tag.isLt
              have h1 := congrArg BitVec.toNat htg7
              simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1
            have ⟨un, domW, bdW, bi, hwEq⟩ : ∃ un domW bdW bi, wE = .forallE un domW bdW bi :=
              v2Obs_liveExprIn_tag7_s1 hwL2 (htg7n ▸ hcW)
            rcases hwRel with ⟨hWCurEq, rfl, _⟩ | ⟨hNePi, _, _⟩
            · have hCurEq : curE = .forallE un domW bdW bi := hWCurEq.symm.trans hwEq
              subst hwEq
              have hHasOccTrue : v2Obs_lkExprHasOcc lkIt.name (.forallE un domW bdW bi) = true :=
                (hYesW hho1).resolve_right fun h => h un domW bdW bi rfl
              have ⟨domWV, bdWV, hCurVEq, hDomWTr, hBdWTr⟩ :
                  ∃ domWV bdWV, wV = .forallE domWV bdWV ∧
                    TrExprS envInd lkenvTmp lps ΔC domW domWV ∧
                    TrExprS envInd lkenvTmp lps (ΔC.pushLam none domWV) bdW bdWV := by
                cases hwTr; exact ⟨_, _, rfl, ‹_›, ‹_›⟩
              subst hCurVEq
              have hCurNo' : tcNoLitProjMData domW = true ∧ tcNoLitProjMData bdW = true := by
                rw [hCurEq] at hCurNo; simpa [tcNoLitProjMData] using hCurNo
              have hCurNl' : v2ObsExprNoLet domW = true ∧ v2ObsExprNoLet bdW = true := by
                rw [hCurEq] at hCurNl; simpa [v2ObsExprNoLet] using hCurNl
              have hCurS6' : v2Sort6Bound lps v1 domW ∧ v2Sort6Bound lps v1 bdW := by
                rw [hCurEq] at hCurS6; exact hCurS6
              obtain ⟨u0, _, hTyPi⟩ := hCurTy
              obtain ⟨⟨uD, huDLe, hDomTy1⟩, ⟨uB, huBLe, hBdTy1⟩⟩ :=
                v2Obs_teleWFCastB_pi_step hEnv.2.2.1 hTyPi
              have hPlanUnf : s3PlanPosBinders lkKernelFreshName lkIt.name (k + 1) ngC.toNat
                  curE =
                  let fid := LkName.num lkKernelFreshName ngC.toNat
                  let (rs, ng') := s3PlanPosBinders lkKernelFreshName lkIt.name k (ngC.toNat + 1)
                    (bdW.instantiatePure 0 [.fvar fid] false)
                  ((fid, domW) :: rs, ng') := by
                rw [hCurEq]; dsimp only [s3PlanPosBinders]
                rw [ite_eq_right (by rw [hHasOccTrue]; decide)]
              have hPlanHead : plan (.num lkKernelFreshName ngC.toNat) = some (.cdecl domW) := by
                have h := hSubPC (.num lkKernelFreshName ngC.toNat, domW)
                rw [hPlanUnf] at h; exact h List.mem_cons_self
              have hPlanTail : ∀ p ∈ (s3PlanPosBinders lkKernelFreshName lkIt.name k
                  (ngC.toNat + 1) (bdW.instantiatePure 0
                    [.fvar (.num lkKernelFreshName ngC.toNat)] false)).1,
                  plan p.1 = some (.cdecl p.2) := fun p hp => by
                have h := hSubPC p; rw [hPlanUnf] at h; exact h (List.mem_cons_of_mem _ hp)
              have hTgtTail : (s3PlanPosBinders lkKernelFreshName lkIt.name k (ngC.toNat + 1)
                  (bdW.instantiatePure 0 [.fvar (.num lkKernelFreshName ngC.toNat)] false)).2 =
                  ngTgt := by rw [← hTgtC, hPlanUnf]
              have hDomLc' : lkExprLC domW := by
                rw [hCurEq] at hCurLc
                simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc
                exact hCurLc.1
              have hBdBv : bdW.structLooseBVarRange ≤ 1 := by
                rw [hCurEq] at hCurLc
                simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc; omega
              refine f0_posLoop_pi (sn := sn) (steps := steps) (bdWV := bdWV) (fi := fi)
                (ngTgt := ngTgt) hPlanWf hPlanS7 hPosHelp hGet hDec hInst hMkLoc hNoStruct
                hNonLit hProjNoOcc hst192 hngGe hngBC hw0b hwL2 hDomLc' hCurNo'.1 hCurNl'.1
                hCurS6'.1 hDomWTr ⟨uD, huDLe, hDomTy1⟩ hPlanHead hSav2 hSub hSlot2 hCd2 hFr2 hNd2
                hLctx2 hMatchP2 hRdy2 hPfx2 hIndNm2 hIndNmR2a hPre3
                fun lh7 ln7 ng7 nxt lctxN7 H10 m10 hng7Eq hnxt0 hLe210_ek hNxtL10 hFreshΔ
                  hDomNoOcc hSav10 hSub7 hSlot10 hCd10 hFr10 hNd10 hLctx10 hMatchP10 hRdy10
                  hPre10 => ?_
              have hSt1 : (steps + 1#64).toNat = steps.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hng7Nat : ng7.toNat = ngC.toNat + 1 := by
                rw [hng7Eq, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hLe010_ek := f0_leOn_p3 hLe02_eb hLe210_ek (R3 := bagAdd ed.bag Rkeep)
                (fun q => by simp only [Rkeep, bagAdd]; omega) (fun _ => Nat.le_refl _)
              have hLe210_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H10 :=
                hLe210_ek.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
              have hAl10 := f0_posLoop_al_lift hPreC hPre10 hLe010_ek hAlC
              let fidNew := LkName.num lkKernelFreshName ngC.toNat
              have hSubLoop := ih (lhC := lh7) (lnC := ln7) (ngC := ng7) (cur := nxt)
                (steps := steps + 1#64) (teC := te1) (taC := taC) (lctxNC := lctxN7)
                (HC := H10) (extC := ext1) (tdC := td1)
                (ΔC := ΔC.pushLam (some fidNew) domWV)
                (curE := bdW.instantiatePure 0 [.fvar fidNew] false) (curV := bdWV)
                (fids := fids ++ [fidNew]) (mC := m10)
                (by omega) (by simp [hFidsEq, hSt1])
                (by rw [List.foldl_append]; simp [← hCurFold, hCurEq])
                (by omega) (by omega) (hng7Nat ▸ hTgtTail) (hng7Nat ▸ hPlanTail) htaLC hnxt0
                hNxtL10 (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
                (v2IndFull0Tc_noLit_instFvar fidNew bdW 0 hCurNo'.2)
                (v2IndFull0Tc_noLet_instFvar fidNew bdW 0 hCurNl'.2)
                (v2Sort6Bound_instPure [.fvar fidNew] false
                  (fun _ hx => by simp at hx; subst hx; trivial) 0 hCurS6'.2)
                (trExprS_open_fvar hFreshΔ hBdBv hBdWTr)
                ⟨uB, huBLe, by simpa [VLCtx.toVCtx, VLCtx.pushLam, vLCtxToVCtx] using hBdTy1⟩
                (fun j hj hjf => by
                  have hlu := hParLuC j hj hjf
                  have hne := v2Obs_fresh_ne_of_lookup hFreshΔ hlu
                  have h1 := v2Obs_vLCtxLookupFVar_pushLam_ne (ty := domWV) hne hlu
                  rwa [show fi + steps.toNat + (nparams.toNat - 1 - j) + 1 =
                    fi + (steps + 1#64).toNat + (nparams.toNat - 1 - j) by omega] at h1)
                hSav10 hSub7 hAl10 hSlot10 hCd10 hFr10 hNd10 hLctx10 hMatchP10 hRdy10
                (liveNameIn_mono_on hLe210_k (heapClosed_reach H2 _) (TwoZoneReach.root (by
                  have hne := v2_pos_liveName_ne_zero hPfx2
                  simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
                  omega)) hPfx2)
                (liveNameIn_mono_on hLe210_k (heapClosed_reach H2 _) hIndNmR2 hIndNm2)
                (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210_k
                  (fun _ hx => TwoZoneReach.root hx) indName hIndNmR2)
                (liveExprIn_mono_on hLe210_k (heapClosed_reach H2 _) hIcR2 hIc2)
                (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210_k
                  (fun _ hx => TwoZoneReach.root hx) indConst hIcR2)
                (fun j hj hjl hjf =>
                  ⟨liveExprIn_mono_on hLe210_k (heapClosed_reach H2 _)
                     (hParLive2 j hj hjl hjf).2 (hParLive2 j hj hjl hjf).1,
                   heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210_k
                     (fun _ hx => TwoZoneReach.root hx) (par[j]'hjl)
                     (hParLive2 j hj hjl hjf).2⟩) hPre10
              exact f0_posLoop_mono (fun r m' ⟨hP, hEnd⟩ =>
                ⟨fun h0 => v2Obs_isPosField_forallE hDomNoOcc
                    (by rw [show fi + steps.toNat + 1 = fi + (steps + 1#64).toNat by omega]
                        exact hP h0), hEnd⟩) hSubLoop
            · rw [hwEq] at hwTr
              cases hwTr with | forallE _ _ => exact False.elim (hNePi _ _ rfl)
          · rw [ite_eq_right htg7]
            obtain ⟨hBackNonPi, hNgTgtNonPi⟩ := f0_posLoop_nonPi_ngTgt hTgtC htg7 hcW hwL2 hwRel
            exact f0_posLoop_nonPi hPlanWf hPlanS7 hPosHelp hDec hEqvH hNonLit hProjNoOcc hNd
              hnpLe hniLe hParLen hIdxLen hparL htaLC hFidsL hLctx2.1.2.2.1 hParLuC hSav2 hSub
              hSlot2 hCd2 hFr2 hNd2 hRdy2 hVer1 hNgTgtNonPi hBackNonPi hwL2 hwR2a hIndNm2
              hIndNmR2a hIc2 hIcR2 hParLive2 hwTr hngGe hPre3

public section

/-- **Zero-TC-Hyp Compiled Stage-3 `lk_v2_ind_check_positivity` Closure
(`v2IndFull0Tc_checkPositivity_of_canon` — `0` TC hyps, `0` `v2ObsTcWhnfReady`!):**
discharges compiled `lk_v2_ind_check_positivity` directly on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` using zero-cache fast-path WHNF on tags
`0, 1 (cdecl), 2, 3, 7, 9` and compiled Wrapper 5 (`v2IndFull0Tc_s3_tcWhnf_of_engine`) on
`.const`/`.app` terminal bodies! -/
theorem v2IndFull0Tc_checkPositivity_of_canon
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
    {plan : SfFVarStore} {budInd : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    {st dom envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices : BitVec 64}
    {tmpErr : BitVec 32} {par ta lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {parFids : List LkName} {domE : LkExpr} {domV : VExpr}
    {Δ : VLCtx} {fi : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hNd : lps.Nodup) (hParLen : nparams.toNat = params.length)
    (hIdxLen : nindices.toNat = indices.length) (hFidsL : parFids.length = nparams.toNat)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hPosPre : v2IndPosPre st rt pool envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx
      ngIdx nindices par ta H ext ed td lctxN rest lkKernelFreshName lkIt.name
      (.const lkIt.name (lps.map LkLevel.param)) F m)
    (hAl : V2IndObsEnvTableAligned m ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hParFids : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hIndNmRk : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIcRk : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hDomL : LiveExprIn H dom domE)
    (hDomR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) dom)
    (hDomLc : domE.structLooseBVarRange = 0)
    (hDomNo : tcNoLitProjMData domE = true) (hDomNl : v2ObsExprNoLet domE = true)
    (hDomS6 : v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) domE)
    (hDomTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domE domV)
    (hDomTy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∃ u, u.eval (fun i => (List.replicate lps.length 1).getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
          lps.length (fun i => (List.replicate lps.length 1).getD i 0) Δ.toVCtx domV (.sort u))
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fi + (nparams.toNat - 1 - j))))
    (hSlot : v2ObsEnvSlotsMatch H ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H envRaw ed lctxN td)
    (hPlanSub : ∀ p ∈ (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).1,
      plan p.1 = some (.cdecl p.2))
    (hPosWhnf :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcPosWhnfOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 domE fi) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ())
      (fun prc m' => ∃ te' ng' ta' H' ext' td',
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' ed td' lctxN rest F m' ∧
        ngIdx.toNat ≤ ng'.toNat ∧
        v2ObsEnvSlotsMatch H' ed lkenvTmp ∧
        v2ObsLctxAllCdecl H' lctxN ∧
        v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxN ∧
        v2ObsLctxNoDup H' lctxN ∧
        (prc = 0#32 →
          vd0.IsPosField fi domV ∧
          v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
            ed lctxN td' ∧
          td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
          ng'.toNat =
            (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2)) m := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hSafeAll := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hSoundAll := v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hPosSafe : Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool) :=
    hSafeAll.2.2.2.2.2.2.2.2.2.2.1
  have hPosSpec : Γc.Has "lk_v2_ind_check_positivity" (v2IndCheckPositivitySpec Γc) :=
    hSoundAll.2.2.2.2.1
  have hInc : Γc.Has "lk_inc" lkIncSpec := hL12.1.2.2.2.2.2.1
  let ngTgt := (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2
  have hSafe : v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ())
      (fun prc m' => ∃ te' ng' ta' H' ext' td',
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' ed td' lctxN rest F m') m :=
    v2Obs_call1_of_has hPosSafe ⟨envRaw, stRaw, lh, ln, tmpErr, nparams, indName, indConst, ngPfx,
      ngIdx, nindices, par, ta, H, ext, ed, td, lctxN, rest, lkKernelFreshName, lkIt.name,
      .const lkIt.name (lps.map LkLevel.param), domE, F, hPosPre, hDomL, hDomR,
      fun _ te' ng' ta' H' ext' td' m' hp => ⟨te', ng', ta', H', ext', td', hp⟩⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  obtain ⟨hst192, hngB, hnpLe, hniLe, hparL, htaL, hPfx, hIndNm, _, hIc, _, _, hPre0⟩ := hPosPre
  have hSem : v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ())
      (fun prc m' => (prc = 0#32 → vd0.IsPosField fi domV) ∧
        f0PosEndOk plan budInd envInd lkenvTmp lps rt pool st envRaw stRaw lh ngIdx ed lctxN
          ngTgt prc m') m := by
    refine v2Obs_call1_of_has hPosSpec ?_
    have hm0 := hPre0.2.2.2.2.2.2.2.2.2.2.2
    have hLhInfo := v2_pos_lctx_live_info hPre0.2.2.2.2.2.2.2.1
    have hDomNe : dom ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hDomL).1
    have hm0Ln : (cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
         ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 168#64) lh ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F)) m := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm0
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm0
      fperm hm0
    dsimp only [v2IndCheckPositivitySpec]
    refine ⟨rt, _, by fperm hm0Ln, ⟨lh, _, by fperm hm0Ln, ⟨ln, _, hm0Ln, ?_⟩⟩⟩
    dsimp only
    refine ⟨_, v2_pos_inc_step hInc hLhInfo.1 hPre0 hLhInfo.2.1
      (Or.inr (Or.inr (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhInfo.1]
        simp only [bagSingle, ↓reduceIte]; omega))))
      fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
    let H1 := H.incAtN lh 1
    have hDomL1 : LiveExprIn H1 dom domE :=
      liveExprIn_mono_on hLe01 (heapClosed_reach H _) hDomR hDomL
    have hDomR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) dom :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01
          (fun _ hq => TwoZoneReach.root hq) dom hDomR)
    refine ⟨_, v2_pos_inc_step hInc hDomNe hPre1 (liveExprIn_liveObjAtH hDomL1)
      (Or.inr (Or.inr hDomR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN dom 1
    have hIncLe : ∀ (Hx : LkHeapMap) (px : BitVec 64), Hx ⊆_heap Hx.incAtN px 1 := by
      intro Hx px q o _ hq; unfold LkHeapMap.incAtN
      cases hpx : Hx px with
      | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
      | some op =>
        by_cases hqp : q = px
        · subst hqp; rw [hq] at hpx; cases hpx
          have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
              (lkIncRcN o.hdr 1).other = o.hdr.other ∧
              (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
            unfold lkIncRcN; split
            · exact ⟨rfl, rfl, rfl⟩
            · split
              · split <;> exact ⟨rfl, rfl, rfl⟩
              · split
                · exact ⟨rfl, rfl, rfl⟩
                · split <;> exact ⟨rfl, rfl, rfl⟩
          exact ⟨{ hdr := lkIncRcN o.hdr 1, cap := o.cap, pay := o.pay },
            by simp [LkHeapMap.insert], rfl, hf.1, hf.2.1, hf.2.2⟩
        · exact ⟨o, by unfold LkHeapMap.insert; simp [hqp]; exact hq, rfl, rfl, rfl, rfl⟩
    have hSub02 : H ⊆_heap H2 := LkHeapLe.trans (hIncLe H lh) (hIncLe H1 dom)
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep)))) H H2 :=
      hSub02.to_on.anti fun _ _ => trivial
    have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
      hLe02.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep))) lh :=
      pl_lctx_lh_reach hPre0.2.2.2.2.2.2.2.1 fun q hq => by simp only [Rkeep, bagAdd]; omega
    have hSav2 : LiveLctxChainMemSafe H2 lctxN lh := by
      cases hPre0.2.2.2.2.2.2.2.1 with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hLe02_k (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
    have hWf2 : LkHeapWf H2 := hPre2.2.2.2.2.2.2.2.2.1.1.1
    have hAl2 : V2IndObsEnvTableAligned m2 ed lkenvTmp :=
      v2Obs_envTableAligned_of_leOn hPre0.2.2.2.1
        (hSub02.to_on.anti fun _ _ => trivial)
        (by have hS : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
              bagAdd ed.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by funext q; simp only [bagAdd]; omega
            exact hS ▸ hPre0.2.2.2.2.2.2.2.2.1)
        (by have hS : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr dom) Rkeep))) =
              bagAdd ed.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr dom) Rkeep))) := by funext q; simp only [bagAdd]; omega
            exact hS ▸ hPre2.2.2.2.2.2.2.2.2.1)
        (by unfold v2IndTcSliceMem at hm0; fperm hm0)
        (by have hm2' := hPre2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm2'; fperm hm2')
        hAl
    refine ⟨256, ?_⟩
    simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] using
      f0_posLoop_walk deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA hMonoSemAt
        hEnv hPlanWf hPlanS7 hPlanSent hNd hnpLe hniLe hParLen hIdxLen hparL hFidsL hst192
        hNonLit hProjNoOcc hMeta hPosWhnf 256 (lhC := lh) (lnC := ln) (ngC := ngIdx) (cur := dom)
        (steps := 0#64) (teC := tmpErr) (taC := ta) (lctxNC := lctxN) (HC := H2) (extC := ext)
        (tdC := td) (ΔC := Δ) (curE := domE) (curV := domV) (fids := []) (mC := m2)
        (by decide) rfl rfl (Nat.le_refl _) hngB rfl hPlanSub htaL hDomNe
        (liveExprIn_mono_on (hSub02.to_on.anti fun _ _ => trivial) (heapClosed_reach H _) hDomR
          hDomL)
        hDomLc hDomNo hDomNl hDomS6 hDomTr hDomTy
        (fun j hj hjf => by simpa using hParLu j hj hjf)
        hSav2 (fun _ h => h) hAl2
        (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag Rkeep) hPre0.2.2.2.1 hWf2
          (hSub02.to_on.anti fun _ _ => trivial) hSlot)
        (v2Obs_lctxAllCdecl_mono hLe02 hPre0.2.2.2.2.2.2.2.1 hLhR0 hCd)
        (v2ObsLctxFreshAt_mono hLe02 hWf2 hPre0.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _) hFr)
        (v2ObsLctxNoDup_mono hLe02 hWf2 hPre0.2.2.2.2.2.2.2.1 hLhR0 hNdL)
        (pl_s3LctxOk_mono (R := bagAdd td.bag (bagAdd ed.bag Rkeep)) hWf2
          (hSub02.to_on.anti fun _ _ => trivial) hLctxOk)
        (fun id tyE hTy => hMatchP id tyE (pl_lctxFvarTy_back hPre0.2.2.2.2.2.2.2.1 hWf2 hLhR0
          hLe02 hTy))
        (v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool) (R1 := Rkeep) hPlanWf hPlanS7
          hPre0.2.2.2.2.1 hPre0.2.2.2.2.2.2.2.1 hWf2 (hSub02.to_on.anti fun _ _ => trivial) hRdy)
        (liveNameIn_mono_on hLe02_k (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
          omega)) hPfx)
        (liveNameIn_mono_on hLe02_k (heapClosed_reach H _) hIndNmRk hIndNm)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k (fun _ hq => TwoZoneReach.root hq)
          indName hIndNmRk)
        (liveExprIn_mono_on hLe02_k (heapClosed_reach H _) hIcRk hIc)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k (fun _ hq => TwoZoneReach.root hq)
          indConst hIcRk)
        (fun j hj hjl hjf =>
          ⟨liveExprIn_mono_on hLe02_k (heapClosed_reach H _) (hParFids j hj hjl hjf).2
             (hParFids j hj hjl hjf).1,
           heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
             (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParFids j hj hjl hjf).2⟩) hPre2
  refine v2Call1_mono (v2Obs_call1_conj hConj hSafe hSem)
    fun prc m' ⟨⟨te', ng', ta', H', ext', td', hp⟩, hpos,
      ⟨ngEnd, H_end, ext_end, td_end, R1, R2, R3, hngGe, hLhE, hEnvE, hTcE, hLcE, hNgCellE, hEdE,
       hTdE, hSlotE, hCdE, _, _, hEnd0⟩⟩ => ?_
  have hp' := hp
  obtain ⟨_, _, hPresP, _, _, _, hEnv', hTc', _, _, hLc', hInv', _, _, hmPost⟩ := hp'
  have hNgCell : (cell64 (st + 200#64) ng' ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te' ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta' ⋆ F ⋆
        td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw)) m' := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem at hmPost
    rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
      at hmPost
    fperm hmPost
  have hNgEq : ng' = ngEnd :=
    v2Obs_cell_eq_of_sep (t := i64) hNgCell hNgCellE (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i64) hxy
      rwa [scalarFromBytes_toBytes i64 rfl, scalarFromBytes_toBytes i64 rfl] at h
  subst hNgEq
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hmPost) hInv'.1.2.2.2.2.2.1
  have hEd' : (ed.mem (H', ext') envRaw ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       td'.mem (H', ext') stRaw rt pool envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta' F))) m' := by
    unfold v2IndTcSliceMem at hmPost; fperm hmPost
  have hTd' : (td'.mem (H', ext') stRaw rt pool envRaw ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       ed.mem (H', ext') envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta' F))) m' := by
    unfold v2IndTcSliceMem at hmPost; fperm hmPost
  have hSlot' := v2ObsWire_mem_envSlotsMatch_transfer hLhE hLh' hEnvE hEnv' hEdE hEd' hSlotE
  have ⟨_, hCd'⟩ := v2ObsWire_mem_lctxAllCdecl_transfer hLhE hLh' hLcE hLc' hCdE
  have hVerEq : td'.envVer = td_end.envVer := v2ObsWire_mem_tdEnvVer_eq hTd' hTdE
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) lh :=
    pl_lctx_lh_reach hPre0.2.2.2.2.2.2.2.1 fun q hq => by simp only [bagAdd]; omega
  refine ⟨te', ng', ta', H', ext', td', hp, hngGe, hSlot', hCd',
    v2ObsLctxFreshAt_mono hPresP.2 hInv'.1.1 hPre0.2.2.2.2.2.2.2.1 hLhR hngGe hFr,
    v2ObsLctxNoDup_mono hPresP.2 hInv'.1.1 hPre0.2.2.2.2.2.2.2.1 hLhR hNdL,
    fun h0 => ⟨hpos h0,
      v2IndFull0Tc_mem_s3CacheReady_transfer hPlanWf hPlanS7 hLhE hLh' hEnvE hEnv'
        hTcE hTc' hLcE hLc' hEdE hEd' hTdE hTd' (hEnd0 h0).1,
      hVerEq.trans (hEnd0 h0).2.1, (hEnd0 h0).2.2⟩⟩

end

#assert_std3 f0PosEndOk
#assert_std3 v2IndFull0Tc_checkPositivity_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPos
