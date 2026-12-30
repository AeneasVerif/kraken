/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireInv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireHooks
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 Drop-TC4 — Shard 1: 2-Phase Aligned Declaration Loop (`UnivV2All5DropTc4LoopBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Exports the 2-phase aligned Mode-V declaration loop over ANY `v2All5Tc4FuseStream ds = true`
stream (`nonIndPrefix ++ indQuotSuffix`):
1. **`v2All5DropTc4_phase2_loop_run`**: runs Phase 2 over `v2All5Tc4FusePhase2Decl` declarations
   (`.inductDecl`, `.quotDecl` — including `[Eq, .quotDecl]`, `.opaqueDecl`, `.mutualDefnDecl`),
   threading `SfDeclLoopInvCastB` and `LkEnvContainsDecl ∧ VEnvContainsDecl` across all prior and
   new declarations to prove `SfStreamSoundDeclContainsCastB8 ds`.
2. **`v2All5DropTc4_phase1_loop_run`**: runs Phase 1 over `tcBound8NonIndDecl` declarations,
   threading 19-rule `CastB` `v2Part2EnvInv budSub bud lkenv env` (compatible with
   `UnivV2Tc4Part2WireHooks.v2Part2_checkDeclHooks_bound8_fullCic_closed` + unconditionally
   discharged `v2Tc4CastBEntrySoundLe`!), `SfBudAll3ArityOk`, `SfBudAll3DefEqOk`, `SfQuotUvarsOk`,
   `v2TcEnvNoKernelHookShadow`, `v2TcLkEnvNonIndBound8`,
   `lkenv.find? "Eq" = none ∧ lkenv.quotInit = false`, `ed.ver` version tracking, and `td`/`mvTc`
   cache staleness — finishing directly in `SfStreamSoundFullCicCastB8 ds` if `ds` has no
   inductives, or seamlessly transitioning to `v2All5DropTc4_phase2_loop_run` on the first
   `.inductDecl`!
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
    throwError "SingleFile.UnivV2All5DropTc4LoopBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5DropTc4LoopBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency
open Kernel KernelV2 Wp NativeBinMulti NativeBinWp KissatWitness
open FullWpCanon FullWpBadHdr FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open UnivDeclStepTotalSafeDec (lkHeapLeOn_reach_trans)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSafeState (v2HeapInv)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2DriverWpDeclStep UnivV2DriverBodyCloseChain
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvConj)
open UnivV2CapstoneSoundStepBase (sfV2CapstoneDeclOutSpec)
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverLoopStep
open UnivV2LoopAlignDriverRoDisj (v2Drv_foldFnEnv_roDisj_lift)
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2GrandFusionAlignBase
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2Tc4Part2WireInv
open UnivV2All5Tc4FuseWalk
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

private theorem dlb_arr_cell_of_blk
    {rt blk envRaw stRaw declsPtr pCb pExec nbTbl pins np rsl ev csH dP : BitVec 64}
    {blkCap pinCap idx : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {H_i : LkHeapMap} {ext_i ext0 : AllocMap} {hBag_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {dPtrs : List (BitVec 64)} {mOut mSlSt mH_i m_i : Mem 64}
    (hIdxLt : idx < dPtrs.length) (hdPEq : dP = dPtrs[idx]'hIdxLt)
    (hdOSl : mOut.inter mSlSt = ∅)
    (hArr : ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hBlk_i : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
      (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_i, ext_i) hBag_i mH_i)
    (hm_i : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    ∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) dP ⋆ Rd) m_i := by
  obtain ⟨Ra, hmArr⟩ := hArr
  obtain ⟨Rc, hmC⟩ := gfa_array64_get_cell hIdxLt hmArr; rw [← hdPEq] at hmC
  rcases hBlk_i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmH_i⟩
  have hO : ∃ Ro, (Eq mOut ⋆ Ro) m_i := by
    have h1 := sep_mono (P := Eq mH_i) (fun _ he => he ▸ hmH_i) (by fperm hm_i)
    have h2 : Eq (mOut.union mSlSt) = (Eq mOut ⋆ Eq mSlSt) := by
      funext mx; apply propext; constructor
      · intro h; exact sep_iff.mpr ⟨mOut, mSlSt, h, hdOSl, rfl, rfl⟩
      · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; rw [← ha, ← hb] at hu; exact hu
    rw [h2] at h1; exact ⟨_, by fperm h1⟩
  obtain ⟨Ro, hO⟩ := hO
  exact ⟨_, by have hC := sep_mono (P := Eq mOut) (fun _ he => he ▸ hmC) hO; fperm hC⟩

private theorem dlb_ver_and_stale_step
    {rt blk envRaw stRaw pCb pExec nbTbl pins np rsl ev csH ver' : BitVec 64}
    {blkCap pinCap idx : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {H_j H_m : LkHeapMap} {ext_j ext0 ext_m : AllocMap} {ex_j hBag_j rest : Bag}
    {ed_i ed_j : LkDecodeEnvData} {td_j mvTc_m : LkDecodeTcStateData} {mvEnv_m : BitVec 64}
    {Rv Rtd Rmv : Mem 64 → Prop} {mOut mSlSt mH_j m_j : Mem 64}
    (hVerBound_i : ed_i.ver.toNat ≤ 2 * idx) (hFitIdx : 2 * (idx + 1) < 2 ^ 64)
    (hInv_j : v2HeapInv H_j (bagAdd ex_j (bagAdd ed_j.bag (bagAdd td_j.bag (bagAdd hBag_j rest)))))
    (hBlk_j : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
      (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_j, ext_j) hBag_j mH_j)
    (hRv : (cell64 (envRaw + 40#64) ver' ⋆ Rv) m_j)
    (hBump : ver' = ed_i.ver + 1#64 ∨ ver' = ed_i.ver + 2#64)
    (hRtd : (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd) m_j)
    (hInvM : LkLiveHeapInv rt H_m m_j)
    (hTcM : sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m)
    (hmMvM : (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m_j)
    (hSm : mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m ∨
      mvTc_m.envVer = lkTcEnvVerTag envRaw ed_i.ver)
    (hm_j : (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆
      ed_j.mem (H_j, ext_j) envRaw ⋆ td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆ Eq mH_j) m_j) :
    ed_j.ver.toNat ≤ 2 * (idx + 1) ∧
    v2TdClearedOrStale envRaw ed_j td_j ∧
    v2MvBlkCacheClearedOrStale envRaw blk rt ed_j H_j ext_j mH_j := by
  have hVerEq_j : ed_j.ver = ver' := by
    have hEd_j : ∃ Red, (ed_j.mem (H_j, ext_j) envRaw ⋆ Red) m_j := ⟨_, by fperm hm_j⟩
    obtain ⟨Red, hEd_j⟩ := hEd_j; obtain ⟨mE, mR, hu, hd, hE, _⟩ := sep_iff.mp hEd_j
    have hV' : ∃ Rv2, (cell64 (envRaw + 40#64) ed_j.ver ⋆ Rv2) m_j := by
      unfold LkDecodeEnvData.mem at hE; by_cases hes : ed_j.es = 0#64
      · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
        have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
      · rw [ite_eq_right hes] at hE; cases htk : ed_j.tokEs with
        | none => rw [htk] at hE; exact False.elim hE
        | some _ => rw [htk] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
                    have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
    obtain ⟨Rv2, hRv2⟩ := hV'
    exact Option.some.inj ((loadVal_cell64 hRv2).symm.trans (loadVal_cell64 hRv))
  have hVerStep : ed_i.ver.toNat < ed_j.ver.toNat ∧ ed_j.ver.toNat ≤ 2 * (idx + 1) := by
    rcases hVerEq_j ▸ hBump with h1 | h2
    · rw [h1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [h2, BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hTdVer_j : td_j.envVer = lkTcEnvVerTag envRaw ed_i.ver := by
    have hTd1 : ∃ R1, (cell64 (stRaw + 208#64) td_j.envVer ⋆ R1) m_j := by
      have h0 : (td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆
          (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆ ed_j.mem (H_j, ext_j) envRaw ⋆
            Eq mH_j)) m_j := by fperm hm_j
      unfold LkDecodeTcStateData.mem at h0; exact ⟨_, by fperm h0⟩
    obtain ⟨R1, hR1⟩ := hTd1
    exact Option.some.inj ((loadVal_cell64 hR1).symm.trans (loadVal_cell64 hRtd))
  have hTdStale_j : v2TdClearedOrStale envRaw ed_j td_j :=
    Or.inr ⟨ed_i.ver.toNat, hVerStep.1, by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hTdVer_j⟩
  have hMvStale_j : v2MvBlkCacheClearedOrStale envRaw blk rt ed_j H_j ext_j mH_j := by
    have hInvJ := UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv (by fperm hm_j)
      hInv_j.1.2.2.2.2.2.1
    rcases hBlk_j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      mvEnv_j, mvTc_j, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hMvTc_j, hmH_j⟩
    have hmH_mj : (Eq mH_j ⋆ (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆
        ed_j.mem (H_j, ext_j) envRaw ⋆ td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw)) m_j := by
      fperm hm_j
    have hLiftJ := sep_mono (P := Eq mH_j) (fun _ he => he ▸ hmH_j) hmH_mj
    obtain ⟨hMvEnvEq, hMvVerEq, hMvEmpTr, _⟩ :=
      tc_sameMem_tcState_transfer hInvM hInvJ hTcM hMvTc_j.1 hmMvM (by fperm hLiftJ)
    refine ⟨mvEnv_j, mvTc_j, _, hMvTc_j.1, by fperm hmH_j, ?_⟩
    rcases hSm with hNe | (hE0 | ⟨v0, hv0, hEq⟩) | hVeq
    · exact Or.inl (hMvEnvEq ▸ hNe)
    · exact Or.inr (Or.inl (hMvEmpTr hE0))
    · exact Or.inr (Or.inr ⟨v0, Nat.lt_trans hv0 hVerStep.1, hMvVerEq ▸ hEq⟩)
    · exact Or.inr (Or.inr ⟨ed_i.ver.toNat, hVerStep.1, by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hMvVerEq ▸ hVeq⟩)
  exact ⟨hVerStep.2, hTdStale_j, hMvStale_j⟩

public section

/-- **Phase-2 Aligned Declaration Loop (`v2All5DropTc4_phase2_loop_run`):**
runs Phase 2 across all remaining `v2All5Tc4FusePhase2Decl` declarations (`.inductDecl`,
`.quotDecl`, `.opaqueDecl`, `.mutualDefnDecl`), threading `SfDeclLoopInvCastB` and
`LkEnvContainsDecl ∧ VEnvContainsDecl` to finish in `SfStreamSoundDeclContainsCastB8 ds`. -/
theorem v2All5DropTc4_phase2_loop_run
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hSafeAt : (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)))
    (hDeclsPM : v2ObsEnvPostMono (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks))
    (hDeclsConj : v2ObsEnvConj (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks))
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPreDeclsWf : ∀ f ∈ lkSfV2AdPostPreDeclsHooks, f.Wf)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw stRaw declsPtr nDecls pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {stCap blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext ext0 : AllocMap} {mTbl mOut mSlSt : Mem 64} {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {rest : Bag} {PostS : List LkDecl → Prop} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDeclSoundP2 : ∀ (dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (mH_i m_i : Mem 64),
      d ∈ ds → v2All5Tc4FusePhase2Decl d = true → dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
        (fun _ _ _ _ => False))
    (hPostP2 : SfStreamSoundDeclContainsCastB8 ds → PostS ds)
    (hrtNe : rt ≠ 0#64) (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hdOSl : mOut.inter mSlSt = ∅)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hAfterLoop : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m3 : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' → v2AlignTcInv (H', ext') stRaw envRaw td' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag (bagAdd hBag' rest)))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H', ext') hBag' mH' →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mH') →
      ext' stRaw = some stCap → (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Eq mH') m3 →
      lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) :
    ∀ (idx : Nat) (rem : List (BitVec 64)),
      rem = dPtrs.drop idx → idx ≤ dPtrs.length →
      (ds.drop idx).all v2All5Tc4FusePhase2Decl = true →
      ∀ (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag)
        (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData) (mH_i m_i : Mem 64)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H_i →
        v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
        v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
        LkMpzAllocClosedOn H_i (rcSupp rest) →
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
          (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
          (H_i, ext_i) hBag_i mH_i →
        v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
        ext_i stRaw = some stCap → (∀ c, ext envRaw = some c → ext_i envRaw = some c) →
        m_i.inter ro.mem = ∅ →
        SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
        (∀ d ∈ ds.take idx, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d) →
        (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
          ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
          Eq mH_i) m_i →
        lkSfDeclLoopSpec (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0)
          rt 0#64 stRaw declsPtr (blk + 400#64) idx rem m_i (fun (rc, ()) m3 =>
            lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
            lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) := by
  intro idx rem; induction rem generalizing idx with
  | nil =>
    intro hDrop hIdxLe _ H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud oc lkenv env
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i _ hLoopInv_i hCont_i hm_i
    have hGe : dPtrs.length ≤ idx := by
      have h := congrArg List.length hDrop; simp at h; omega
    have hEqAll : ds.take idx = ds := List.take_of_length_le (by omega)
    have hStreamSnd : SfStreamSoundDeclContainsCastB8 ds :=
      ⟨budSub, bud, oc, lkenv, env, hLoopInv_i.1, hLoopInv_i.2.1, hLoopInv_i.2.2.1,
       hLoopInv_i.2.2.2.1, fun hF => wfStd3CastB_consistent_bounded hLoopInv_i.1 hF,
       fun d hd => hCont_i d (hEqAll.symm ▸ hd)⟩
    exact hAfterLoop 0#32 H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i (fun _ => hPostP2 hStreamSnd)
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hm_i
  | cons dP tl ih =>
    intro hDrop hIdxLe hP2All H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud oc lkenv env
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hdisj_i hLoopInv_i hCont_i hm_i
    have hIdxLt : idx < dPtrs.length :=
      Classical.byContradiction fun hGe =>
        by rw [List.drop_eq_nil_of_le (by omega)] at hDrop; cases hDrop
    have hdPEq : dP = dPtrs[idx]'hIdxLt := by
      have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).1
    have hTlEq : tl = dPtrs.drop (idx + 1) := by
      have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).2
    have hNdNe : nDecls ≠ 0#64 := fun h => by
      have : dPtrs.length = 0 := by simpa [h] using hLenP
      omega
    refine ⟨dlb_arr_cell_of_blk hIdxLt hdPEq hdOSl (hArrOut hNdNe).2 hBlk_i hm_i, ?_⟩
    obtain ⟨hDNe, hDLive0⟩ := hDecls idx hIdxLt; rw [← hdPEq] at hDNe hDLive0
    have hRootD : 0 < rest dP := hDeclsInRest dP (hdPEq ▸ gfa_decls_pos hIdxLt (hdPEq ▸ hDNe))
    have hDsLt : idx < ds.length := hLenD ▸ hIdxLt
    have hDLive : LiveDeclIn H_i dP (ds[idx]'hDsLt) :=
      liveDeclIn_mono_on hle_i (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hDLive0
    rw [List.drop_eq_getElem_cons hDsLt, List.all_cons, Bool.and_eq_true] at hP2All
    let Q_safe : Post [i32] := fun (rc, ()) m_j =>
      ∃ (H_j : LkHeapMap) (ext_j : AllocMap) (ex_j hBag_j : Bag)
        (ed_j : LkDecodeEnvData) (td_j : LkDecodeTcStateData) (mH_j : Mem 64),
        LkHeapLeOn (HeapReach H_i (rcSupp rest)) H_i H_j ∧
        v2AlignEnvInv (H_j, ext_j) envRaw ed_j ∧ v2AlignTcInv (H_j, ext_j) stRaw envRaw td_j ∧
        v2HeapInv H_j (bagAdd ex_j (bagAdd ed_j.bag (bagAdd td_j.bag (bagAdd hBag_j rest)))) ∧
        LkMpzAllocClosedOn H_j (rcSupp rest) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
          (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
          (H_j, ext_j) hBag_j mH_j ∧
        v2ExtFramedSplit ext_j 0#64 stRaw envRaw ed_j td_j (Eq mH_j) ∧
        (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → ext_j q = some c) ∧
        (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆
          ed_j.mem (H_j, ext_j) envRaw ⋆ td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆ Eq mH_j) m_j
    have hSafeStep : foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks "lk_sf_v2_check_decl_hooks"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun r m_j => m_j.inter ro.mem = ∅ ∧ Q_safe r m_j) (fun _ _ _ _ => False) :=
      v2Drv_foldFnEnv_roDisj_lift hPresΓ0 hPresΨad lkSfV2AdPostPreDeclsHooks hPreDeclsWf
        _ _ _ _ _ _ _ hdisj_i
        (hSafeAt _ m_i Q_safe (fun _ _ _ _ => False)
          (v2AlignMvDeclStepSafe api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe
            hΨNb hCkM hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hrtNe
            hDNe hEnv_i hTc_i hInv_i hDLive hRootD hCl_i hBlk_i hSp_i hm_i
            fun rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩))
    have hSoundStep := hDeclSoundP2 dP (ds[idx]'hDsLt) budSub bud oc lkenv env H_i H_s ext_i
      ex_i hBag_i ed_i td_i mH_i m_i (List.getElem_mem hDsLt) hP2All.1 hDNe hDLive hRootD hEnv_i
      hTc_i hInv_i hCl_i hBlk_i hSp_i hLoopInv_i hm_i
    refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
      (hDeclsConj hSafeStep hSoundStep)
    rintro ⟨rc, ⟨⟩⟩ m_j
      ⟨⟨hdisj_j, ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, hle_ij, hEnv_j, hTc_j, hInv_j,
        hCl_j, hBlk_j, hSp_j, hKeepSE_ij, hm_j⟩⟩, hSnd_j⟩
    have hle_0j := lkHeapLeOn_reach_trans hle_i hle_ij
    have hStE_j : ext_j stRaw = some stCap := hKeepSE_ij stRaw stCap (Or.inl rfl) hStE_i
    have hEnvK_j : ∀ c, ext envRaw = some c → ext_j envRaw = some c :=
      fun c hc => hKeepSE_ij envRaw c (Or.inr rfl) (hEnvK_i c hc)
    dsimp only; by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]
      exact hAfterLoop rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j (fun h0 => absurd h0 hrc)
        hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j hEnvK_j hm_j
    · rw [ite_eq_right hrc]
      obtain ⟨budSub', bud', oc', lkenv', env', H_s', F_s', hwf', htr', hal', hleE', hCL', hCV',
        hCore'⟩ := hSnd_j (Classical.not_not.mp hrc)
      have hLoopInv_j := gfa_sfEnvLiveCore_to_loopInv hwf' htr' hal'
        (Spec.VEnv.le_trans hLoopInv_i.2.2.2.1 hleE') hCore'
      have hCont_j : ∀ d ∈ ds.take (idx + 1),
          LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d := by
        intro d hd
        rw [List.take_succ_eq_append_getElem hDsLt, List.mem_append, List.mem_singleton] at hd
        rcases hd with hOld | rfl
        · obtain ⟨hCLo, hCVo⟩ := hCont_i d hOld
          exact ⟨lkEnvContainsDecl_mono_of_vEnv_le hLoopInv_i.2.1 hleE' hal' hCLo,
            vEnvContainsDecl_mono_le hleE' hCVo⟩
        · exact ⟨hCL', hCV'⟩
      exact ih (idx + 1) hTlEq (by omega) hP2All.2 H_j H_s' ext_j ex_j hBag_j ed_j td_j mH_j m_j
        budSub' bud' oc' lkenv' env' hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j
        hEnvK_j hdisj_j hLoopInv_j hCont_j hm_j

/-- **Phase-1 + Transition Aligned Declaration Loop (`v2All5DropTc4_phase1_loop_run`):**
runs Phase 1 on `nonIndPrefix` threading 19-rule `CastB` `v2Part2EnvInv budSub bud lkenv env` and
`lkenv.find? "Eq" = none ∧ lkenv.quotInit = false` (matching
`v2Part2_checkDeclHooks_bound8_fullCic_closed` 1-to-1!), finishing in
`SfStreamSoundFullCicCastB8 ds` if no `.inductDecl` appears, or transitioning
seamlessly into `v2All5DropTc4_phase2_loop_run` on the first `.inductDecl`! -/
theorem v2All5DropTc4_phase1_loop_run
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hSafeAt : (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      (lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)))
    (hDeclsPM : v2ObsEnvPostMono (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks))
    (hDeclsConj : v2ObsEnvConj (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks))
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPreDeclsWf : ∀ f ∈ lkSfV2AdPostPreDeclsHooks, f.Wf)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw stRaw declsPtr nDecls pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {stCap blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext ext0 : AllocMap} {mTbl mOut mSlSt : Mem 64} {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    {H : LkHeapMap} {rest : Bag} {PostS : List LkDecl → Prop} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDeclSoundP1 : ∀ (dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap)
        (ext_i : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (mH_i m_i : Mem 64),
      tcBound8NonIndDecl d = true → (∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu) →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      m_i.inter ro.mem = ∅ →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i →
      v2Part2EnvInv budSub bud lkenv env →
      SfBudAll3ArityOk bud env → SfBudAll3DefEqOk bud env → SfQuotUvarsOk env →
      v2TcEnvNoKernelHookShadow lkenv env → v2TcLkEnvNonIndBound8 lkenv →
      (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false) →
      v2TdClearedOrStale envRaw ed_i td_i →
      v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap)
            (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
            v2Part2EnvInv budSub' bud' lkenv' env' ∧
            SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
            v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j ∧
            (lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.quotInit = false) ∧
            (∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m_j ∧
              (ver' = ed_i.ver + 1#64 ∨ ver' = ed_i.ver + 2#64)) ∧
            (∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd) m_j) ∧
            (∃ (H_m : LkHeapMap) (ext_m : AllocMap) (mvEnv_m : BitVec 64)
              (mvTc_m : LkDecodeTcStateData) (Rmv : Mem 64 → Prop),
              LkLiveHeapInv rt H_m m_j ∧ sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m ∧
              (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m_j ∧
              (mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m ∨
                mvTc_m.envVer = lkTcEnvVerTag envRaw ed_i.ver)))
        (fun _ _ _ _ => False))
    (hDeclSoundP2 : ∀ (dP : BitVec 64) (d : LkDecl)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (mH_i m_i : Mem 64),
      d ∈ ds → v2All5Tc4FusePhase2Decl d = true → dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
        (fun _ _ _ _ => False))
    (hPostP1 : SfStreamSoundFullCicCastB8 ds → PostS ds)
    (hSwitch : (∀ d ∈ ds, ∀ lps np tys iu, d ≠ .inductDecl lps np tys iu) ∨
      (SfStreamSoundDeclContainsCastB8 ds → PostS ds))
    (hrtNe : rt ≠ 0#64) (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64) (hdOSl : mOut.inter mSlSt = ∅)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hAfterLoop : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m3 : Mem 64),
      (rc = 0#32 → PostS ds) →
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' → v2AlignTcInv (H', ext') stRaw envRaw td' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag (bagAdd hBag' rest)))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H', ext') hBag' mH' →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mH') →
      ext' stRaw = some stCap → (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Eq mH') m3 →
      lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) :
    ∀ (idx : Nat) (rem : List (BitVec 64)),
      rem = dPtrs.drop idx → idx ≤ dPtrs.length →
      v2All5Tc4FuseStream (ds.drop idx) = true →
      ∀ (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag)
        (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData) (mH_i m_i : Mem 64)
        (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H_i →
        v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
        v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
        LkMpzAllocClosedOn H_i (rcSupp rest) →
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
          (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
          (H_i, ext_i) hBag_i mH_i →
        v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
        ext_i stRaw = some stCap → (∀ c, ext envRaw = some c → ext_i envRaw = some c) →
        m_i.inter ro.mem = ∅ →
        SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i →
        v2Part2EnvInv budSub bud lkenv env →
        SfBudAll3ArityOk bud env → SfBudAll3DefEqOk bud env → SfQuotUvarsOk env →
        v2TcEnvNoKernelHookShadow lkenv env → v2TcLkEnvNonIndBound8 lkenv →
        (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false) →
        ed_i.ver.toNat ≤ 2 * idx →
        v2TdClearedOrStale envRaw ed_i td_i →
        v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i →
        (∀ d ∈ ds.take idx, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d) →
        (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
          ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
          Eq mH_i) m_i →
        lkSfDeclLoopSpec (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0)
          rt 0#64 stRaw declsPtr (blk + 400#64) idx rem m_i (fun (rc, ()) m3 =>
            lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
            lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) := by
  intro idx rem; induction rem generalizing idx with
  | nil =>
    intro hDrop hIdxLe _ H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud lkenv env
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i _ hLoopInv_i _ hBud_i _ hQUv_i
      _ _ _ _ _ _ hCont_i hm_i
    have hGe : dPtrs.length ≤ idx := by
      have h := congrArg List.length hDrop; simp at h; omega
    have hEqAll : ds.take idx = ds := List.take_of_length_le (by omega)
    have hMod := wfStd3CastB_model_exists_cast boundedHierarchy8 hLoopInv_i.1
    have hStreamSnd : SfStreamSoundFullCicCastB8 ds :=
      ⟨budSub, bud, (fun _ _ _ _ _ _ => False), lkenv, env, hLoopInv_i.1,
       sfBudAll3ArityOk_to_budAll3Ok hQUv_i hBud_i, hLoopInv_i.2.1, hLoopInv_i.2.2.1,
       hLoopInv_i.2.2.2.1, (let ⟨_, _, _, M, hM, _, hHk, hDf, h1c⟩ := hMod; ⟨M, hM, hHk, hDf, h1c⟩),
       fun hF => wfStd3CastB_consistent_bounded hLoopInv_i.1 hF,
       fun d hd => hCont_i d (hEqAll.symm ▸ hd)⟩
    exact hAfterLoop 0#32 H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i (fun _ => hPostP1 hStreamSnd)
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hm_i
  | cons dP tl ih =>
    intro hDrop hIdxLe hStr H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud lkenv env
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hdisj_i hLoopInv_i hEnvInv_i
      hBud_i hBudDe_i hQUv_i hNoSh_i hLkNi_i hNoEq_i hVerBound_i hTdStale_i hMvStale_i
      hCont_i hm_i
    have hIdxLt : idx < dPtrs.length :=
      Classical.byContradiction fun hGe =>
        by rw [List.drop_eq_nil_of_le (by omega)] at hDrop; cases hDrop
    have hDsLt : idx < ds.length := hLenD ▸ hIdxLt
    rw [List.drop_eq_getElem_cons hDsLt] at hStr
    cases hDk : ds[idx]'hDsLt with
    | inductDecl lps np_i tys isU =>
      rcases hSwitch with hNoInd | hPostP2
      · exact False.elim (hNoInd (ds[idx]'hDsLt) (List.getElem_mem hDsLt) lps np_i tys isU hDk)
      · rw [hDk] at hStr; dsimp only [v2All5Tc4FuseStream] at hStr
        have hP2All : (ds.drop idx).all v2All5Tc4FusePhase2Decl = true := by
          rw [List.drop_eq_getElem_cons hDsLt, hDk, List.all_cons, Bool.and_eq_true]
          exact ⟨rfl, hStr⟩
        exact v2All5DropTc4_phase2_loop_run api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd
          hSafeAt hDeclsPM hDeclsConj hPresΓ0 hPresΨad hPreDeclsWf hΨM hΨM1 hΨLe hΨNb hCkM hDqM
          hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hDeclSoundP2 hPostP2
          hrtNe hLenP hLenD hdOSl hArrOut hDecls hDeclsInRest hAfterLoop idx (dP :: tl) hDrop
          hIdxLe hP2All H_i H_s ext_i ex_i hBag_i ed_i td_i mH_i m_i budSub bud
          (fun _ _ _ _ _ _ => False) lkenv env hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i
          hStE_i hEnvK_i hdisj_i hLoopInv_i hCont_i hm_i
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      have hNiD : ∀ lps np0 tys iu, ds[idx]'hDsLt ≠ .inductDecl lps np0 tys iu := fun _ _ _ _ h =>
        by rw [hDk] at h; cases h
      have hStrSplit : tcBound8NonIndDecl (ds[idx]'hDsLt) = true ∧
          v2All5Tc4FuseStream (ds.drop (idx + 1)) = true := by
        rw [hDk] at hStr ⊢; simp only [v2All5Tc4FuseStream, Bool.and_eq_true] at hStr; exact hStr
      have hdPEq : dP = dPtrs[idx]'hIdxLt := by
        have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).1
      have hTlEq : tl = dPtrs.drop (idx + 1) := by
        have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).2
      have hNdNe : nDecls ≠ 0#64 := fun h => by
        have : dPtrs.length = 0 := by simpa [h] using hLenP
        omega
      refine ⟨dlb_arr_cell_of_blk hIdxLt hdPEq hdOSl (hArrOut hNdNe).2 hBlk_i hm_i, ?_⟩
      obtain ⟨hDNe, hDLive0⟩ := hDecls idx hIdxLt; rw [← hdPEq] at hDNe hDLive0
      have hRootD : 0 < rest dP := hDeclsInRest dP (hdPEq ▸ gfa_decls_pos hIdxLt (hdPEq ▸ hDNe))
      have hDLive : LiveDeclIn H_i dP (ds[idx]'hDsLt) :=
        liveDeclIn_mono_on hle_i (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hDLive0
      let Q_safe : Post [i32] := fun (rc, ()) m_j =>
        ∃ (H_j : LkHeapMap) (ext_j : AllocMap) (ex_j hBag_j : Bag)
          (ed_j : LkDecodeEnvData) (td_j : LkDecodeTcStateData) (mH_j : Mem 64),
          LkHeapLeOn (HeapReach H_i (rcSupp rest)) H_i H_j ∧
          v2AlignEnvInv (H_j, ext_j) envRaw ed_j ∧ v2AlignTcInv (H_j, ext_j) stRaw envRaw td_j ∧
          v2HeapInv H_j (bagAdd ex_j (bagAdd ed_j.bag (bagAdd td_j.bag (bagAdd hBag_j rest)))) ∧
          LkMpzAllocClosedOn H_j (rcSupp rest) ∧
          v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
            (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
            (H_j, ext_j) hBag_j mH_j ∧
          v2ExtFramedSplit ext_j 0#64 stRaw envRaw ed_j td_j (Eq mH_j) ∧
          (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → ext_j q = some c) ∧
          (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆
            ed_j.mem (H_j, ext_j) envRaw ⋆ td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆ Eq mH_j) m_j
      have hSafeStep : foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks "lk_sf_v2_check_decl_hooks"
          [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
          (fun r m_j => m_j.inter ro.mem = ∅ ∧ Q_safe r m_j) (fun _ _ _ _ => False) :=
        v2Drv_foldFnEnv_roDisj_lift hPresΓ0 hPresΨad lkSfV2AdPostPreDeclsHooks hPreDeclsWf
          _ _ _ _ _ _ _ hdisj_i
          (hSafeAt _ m_i Q_safe (fun _ _ _ _ => False)
            (v2AlignMvDeclStepSafe api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe
              hΨNb hCkM hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hrtNe
              hDNe hEnv_i hTc_i hInv_i hDLive hRootD hCl_i hBlk_i hSp_i hm_i
              fun rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
                ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩))
      have hSoundStep := hDeclSoundP1 dP (ds[idx]'hDsLt) budSub bud lkenv env H_i H_s ext_i
        ex_i hBag_i ed_i td_i mH_i m_i hStrSplit.1 hNiD hDNe hDLive hRootD hEnv_i hTc_i hInv_i
        hCl_i hBlk_i hSp_i hdisj_i hLoopInv_i hEnvInv_i hBud_i hBudDe_i hQUv_i hNoSh_i hLkNi_i
        hNoEq_i hTdStale_i hMvStale_i hm_i
      refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
        (hDeclsConj hSafeStep hSoundStep)
      rintro ⟨rc, ⟨⟩⟩ m_j
        ⟨⟨hdisj_j, ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, hle_ij, hEnv_j, hTc_j, hInv_j,
          hCl_j, hBlk_j, hSp_j, hKeepSE_ij, hm_j⟩⟩, hSnd_j⟩
      have hle_0j := lkHeapLeOn_reach_trans hle_i hle_ij
      have hStE_j : ext_j stRaw = some stCap := hKeepSE_ij stRaw stCap (Or.inl rfl) hStE_i
      have hEnvK_j : ∀ c, ext envRaw = some c → ext_j envRaw = some c :=
        fun c hc => hKeepSE_ij envRaw c (Or.inr rfl) (hEnvK_i c hc)
      dsimp only; by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc]
        exact hAfterLoop rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j (fun h0 => absurd h0 hrc)
          hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j hEnvK_j hm_j
      · rw [ite_eq_right hrc]
        obtain ⟨budSub', bud', lkenv', env', H_s', F_s', hwf', hEnvInv', hBud', hBudDe', hQUv',
          hNoSh', hLkNi', htr', hal', hleE', hCL', hCV', hCore', hNoEq', ⟨ver', Rv, hRv, hBump⟩,
          ⟨Rtd, hRtd⟩, ⟨H_m, ext_m, mvEnv_m, mvTc_m, Rmv, hInvM, hTcM, hmMvM, hSm⟩⟩ :=
          hSnd_j (Classical.not_not.mp hrc)
        have hLoopInv_j := gfa_sfEnvLiveCore_to_loopInv hwf' htr' hal'
          (Spec.VEnv.le_trans hLoopInv_i.2.2.2.1 hleE') hCore'
        have ⟨hVerBound_j, hTdStale_j, hMvStale_j⟩ :=
          dlb_ver_and_stale_step hVerBound_i (by omega) hInv_j hBlk_j hRv hBump hRtd hInvM hTcM
            hmMvM hSm hm_j
        have hCont_j : ∀ d ∈ ds.take (idx + 1),
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d := by
          intro d hd
          rw [List.take_succ_eq_append_getElem hDsLt, List.mem_append, List.mem_singleton] at hd
          rcases hd with hOld | rfl
          · obtain ⟨hCLo, hCVo⟩ := hCont_i d hOld
            exact ⟨lkEnvContainsDecl_mono_of_vEnv_le hLoopInv_i.2.1 hleE' hal' hCLo,
              vEnvContainsDecl_mono_le hleE' hCVo⟩
          · exact ⟨hCL', hCV'⟩
        exact ih (idx + 1) hTlEq (by omega) hStrSplit.2 H_j H_s' ext_j ex_j hBag_j ed_j td_j mH_j
          m_j budSub' bud' lkenv' env' hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j
          hEnvK_j hdisj_j hLoopInv_j hEnvInv' hBud' hBudDe' hQUv' hNoSh' hLkNi' hNoEq' hVerBound_j
          hTdStale_j hMvStale_j hCont_j hm_j

end

#assert_std3 v2All5DropTc4_phase2_loop_run
#assert_std3 v2All5DropTc4_phase1_loop_run

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5DropTc4LoopBase
