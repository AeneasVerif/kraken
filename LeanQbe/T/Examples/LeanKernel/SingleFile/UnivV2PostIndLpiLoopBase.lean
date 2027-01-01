/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotHooks
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitHooks
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitDefThmHook
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotP1Refl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Let/Proj/Iota/Quot/Eta/ProofIrrel Zero-Hyp — Shard 6a:
  2-Phase Interleaved Multi-Inductive + Quotient + Post-Inductive Def/Thm Loop
  (`SingleFile/UnivV2PostIndLpiLoopBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Exports **`v2PiLpi_phase2_loop_run`** and **`v2PiLpi_phase1_loop_run`** over ANY
`v2PiLpiStream ds = true` stream:
- **Phase 1 (`v2PiLpi_phase1_loop_run`)** on `nonIndPrefix` (`tcBound8NonIndDecl`) threads 19-rule
  `CastB` `v2Part2EnvInv`, `lkenv.find? "Eq" = none ∧ lkenv.quotInit = false`, `SfEnvLiveCore`,
  and `v2MiqNoEqReflInv hasEqRefl lkenv` (via `hDeclSoundP1` + `hDeclSoundNoRf`), finishing in
  `SfStreamSoundFullCicCastB8 ds` if no `.inductDecl` appears, and handing off cleanly at the first
  `.inductDecl` to Phase 2;
- **Phase 2 (`v2PiLpi_phase2_loop_run`)** steps cleanly across ARBITRARILY MANY interleaved verified
  inductives (`v2PiLitIndDecl hasNat hasEqRefl tab`, including canonical `Eq.{u}`, `Nat`, `String`,
  `ByteArray`, and 4-index `NativeBinWp`), genuinely accepted (or safely rejected) `.quotDecl`
  (`hDeclSoundQuot`), post-inductive `.defnDecl`/`.thmDecl` (`v2PiLpiCheckDecl` via
  `hDeclSoundDefThm`), and safely rejected `.opaqueDecl`/`.mutualDefnDecl` (`hDeclSoundOpMut`),
  maintaining `WFStd3CastB`, `TrEnvCastB`, `v2PiLpiLkEnvRel`, `EnvFreshAligned`, `v2MiqNatInv`,
  `v2MiqNoEqReflInv`, `v2PiLpiSymTabInv`, `SfEnvLiveCore`, and
  `∀ d ∈ ds.take idx, LkEnvContainsDecl lkenvC d ∧ VEnvContainsDecl env d`, ending in
  `SfStreamSoundDeclContainsCastB8 ds`!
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
    throwError "SingleFile.UnivV2PostIndLpiLoopBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiLoopBase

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
open UnivV2MultiIndQuotDom
open UnivV2PostIndLitTc UnivV2PostIndLitDom
open UnivV2PostIndLpiTcBase UnivV2PostIndLpiTc UnivV2PostIndLpiDom
open UnivV2PostIndLpiCanonBase UnivV2PostIndLpiCanon
open UnivV2MultiIndQuotP1Refl (v2Miq_liveCore_noEqRefl_transfer)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

private theorem mlb_arr_cell_of_blk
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

private theorem mlb_ver_and_stale_step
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

private theorem mlb_take_succ_contains {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenvC lkenvC' : LkEnv}
    {env env' : Spec.VEnv} {ds : List LkDecl} {idx : Nat} (hDsLt : idx < ds.length)
    (htr_i : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hleE' : env.LE env') (hFrC' : EnvFreshAligned lkenvC' env')
    (hCont_i : ∀ d ∈ ds.take idx, LkEnvContainsDecl lkenvC d ∧ VEnvContainsDecl env d)
    (hCL' : LkEnvContainsDecl lkenvC' (ds[idx]'hDsLt))
    (hCV' : VEnvContainsDecl env' (ds[idx]'hDsLt)) :
    ∀ d ∈ ds.take (idx + 1), LkEnvContainsDecl lkenvC' d ∧ VEnvContainsDecl env' d := by
  intro d hd
  rw [List.take_succ_eq_append_getElem hDsLt, List.mem_append, List.mem_singleton] at hd
  rcases hd with hOld | rfl
  · obtain ⟨hCLo, hCVo⟩ := hCont_i d hOld
    exact ⟨lkEnvContainsDecl_mono_of_vEnv_le htr_i hleE' hFrC' hCLo,
      vEnvContainsDecl_mono_le hleE' hCVo⟩
  · exact ⟨hCL', hCV'⟩

private theorem mlb_p1_nil_sound {ds : List LkDecl} {idx : Nat} {dPtrs : List (BitVec 64)}
    {rt envRaw : BitVec 64} {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_s : LkHeapMap} {m_i : Mem 64} (hLenD : ds.length = dPtrs.length)
    (hDrop : ([] : List (BitVec 64)) = dPtrs.drop idx)
    (hLoopInv_i : SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env
      H_s m_i)
    (hBud_i : SfBudAll3ArityOk bud env) (hQUv_i : SfQuotUvarsOk env)
    (hCont_i : ∀ d ∈ ds.take idx, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d) :
    SfStreamSoundFullCicCastB8 ds := by
  have hGe : dPtrs.length ≤ idx := by
    have h := congrArg List.length hDrop; simp at h; omega
  have hEqAll : ds.take idx = ds := List.take_of_length_le (by omega)
  have hMod := wfStd3CastB_model_exists_cast boundedHierarchy8 hLoopInv_i.1
  exact ⟨budSub, bud, (fun _ _ _ _ _ _ => False), lkenv, env, hLoopInv_i.1,
    sfBudAll3ArityOk_to_budAll3Ok hQUv_i hBud_i, hLoopInv_i.2.1, hLoopInv_i.2.2.1,
    hLoopInv_i.2.2.2.1, (let ⟨_, _, _, M, hM, _, hHk, hDf, h1c⟩ := hMod; ⟨M, hM, hHk, hDf, h1c⟩),
    fun hF => wfStd3CastB_consistent_bounded hLoopInv_i.1 hF,
    fun d hd => hCont_i d (hEqAll.symm ▸ hd)⟩

private theorem mlb_p1_noRf_step {rt envRaw stRaw : BitVec 64} {hasEqRefl : Bool} {d : LkDecl}
    {lkenv' : LkEnv} {H_j H_s' : LkHeapMap} {ext_j : AllocMap} {ex_j hBag_j rest : Bag}
    {ed_j : LkDecodeEnvData} {td_j : LkDecodeTcStateData} {F_s' : Mem 64 → Prop}
    {mH_j m_j : Mem 64}
    (hEnv_j : v2AlignEnvInv (H_j, ext_j) envRaw ed_j)
    (hInv_j : v2HeapInv H_j (bagAdd ex_j (bagAdd ed_j.bag (bagAdd td_j.bag (bagAdd hBag_j rest)))))
    (hCore' : (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
    (hNoRf_j : (hasEqRefl || v2MiqDeclDeclaresEqRefl d) = false →
      ∃ lkenv_d H_d F_d, lkenv_d.find? (lkStrName2 "Eq" "refl") = none ∧
        (SfEnvLiveCore rt H_d envRaw lkenv_d ⋆ F_d) m_j)
    (hm_j : (LkTwoZoneExtInv rt H_j LkPersistMap.empty ext_j ⋆ ed_j.mem (H_j, ext_j) envRaw ⋆
      td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆ Eq mH_j) m_j) :
    v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' := fun hF => by
  obtain ⟨lkenv_d, H_d, F_d, hNoRfD, hCoreD⟩ := hNoRf_j hF
  have hLh_j : LkLiveHeapInv rt H_j m_j :=
    UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv (by fperm hm_j) hInv_j.1.2.2.2.2.2.1
  exact v2Miq_liveCore_noEqRefl_transfer hEnv_j hLh_j (by fperm hm_j) hCore' hCoreD hNoRfD

public section

/-- **Phase-2 Interleaved Multi-Inductive + Quotient + Post-Inductive Def/Thm Loop
(`v2PiLpi_phase2_loop_run`)**:
iterates over ANY finite `v2PiLpiPhase2Stream hasNat hasEqRefl tab (ds.drop idx) = true` suffix
containing arbitrarily many interleaved verified inductives (`v2PiLitIndDecl`, including 4-index
`NativeBinWp`), genuinely accepted (or safely rejected) `.quotDecl` (`hDeclSoundQuot`),
post-inductive `.defnDecl`/`.thmDecl` (`v2PiLpiCheckDecl` via `hDeclSoundDefThm`), and safely
rejected `.opaqueDecl`/`.mutualDefnDecl` (`hDeclSoundOpMut`), threading `WFStd3CastB`,
`TrEnvCastB`, `v2PiLpiLkEnvRel`, `EnvFreshAligned`, `v2MiqNatInv`, `v2MiqNoEqReflInv`,
`v2PiLpiSymTabInv`, and `SfEnvLiveCore` across every step, and concluding
`SfStreamSoundDeclContainsCastB8 ds`! -/
theorem v2PiLpi_phase2_loop_run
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
    (hDeclSoundInd : ∀ (dP : BitVec 64) (lps : List LkName) (np_i : Nat)
        (tys : List LkInductiveType) (isU hasNat hasEqRefl : Bool) (stTab : V2PiLpiSymTab)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv lkenvC : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (F_s : Mem 64 → Prop) (mH_i m_i : Mem 64),
      let d := LkDecl.inductDecl lps np_i tys isU
      v2PiLitIndDecl hasNat hasEqRefl stTab.2 d = true →
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC →
      v2PiLpiLkEnvRel lkenv lkenvC → EnvFreshAligned lkenvC env →
      v2MiqNatInv hasNat budSub env lkenv → v2MiqNoEqReflInv hasEqRefl lkenv →
      v2PiLpiSymTabInv stTab budSub env lkenvC → v2PiLpiQuotBudInv lkenv budSub env →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆ ed_i.mem (H_i, ext_i) envRaw ⋆
        td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
            v2PiLpiLkEnvRel lkenv' lkenvC' ∧ EnvFreshAligned lkenvC' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenvC' d ∧ VEnvContainsDecl env' d ∧
            v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' ∧
            v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' ∧
            v2PiLpiSymTabInv (v2PiLpiUpdateFlagsInd stTab.1 d, v2PiLitIndEntries d ++ stTab.2)
              budSub' env' lkenvC' ∧ v2PiLpiQuotBudInv lkenv' budSub' env' ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j) (fun _ _ _ _ => False))
    (hDeclSoundQuot : ∀ (hasNat hasEqRefl : Bool) (stTab : V2PiLpiSymTab) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv lkenvC : LkEnv) (env : Spec.VEnv)
        (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData)
        (td_i : LkDecodeTcStateData) (F_s : Mem 64 → Prop) (mH_i m_i : Mem 64),
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC →
      v2PiLpiLkEnvRel lkenv lkenvC → EnvFreshAligned lkenvC env →
      v2MiqNatInv hasNat budSub env lkenv → v2MiqNoEqReflInv hasEqRefl lkenv →
      v2PiLpiSymTabInv stTab budSub env lkenvC → v2PiLpiQuotBudInv lkenv budSub env →
      0 < rest 9#64 →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆ ed_i.mem (H_i, ext_i) envRaw ⋆
        td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, 9#64, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
            v2PiLpiLkEnvRel lkenv' lkenvC' ∧ EnvFreshAligned lkenvC' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenvC' .quotDecl ∧ VEnvContainsDecl env' .quotDecl ∧
            v2MiqNatInv hasNat budSub' env' lkenv' ∧ v2MiqNoEqReflInv hasEqRefl lkenv' ∧
            v2PiLpiSymTabInv
              ((stTab.1.1, stTab.1.2.1, stTab.1.2.2.1, stTab.1.2.2.2 || stTab.1.2.1), stTab.2)
              budSub' env' lkenvC' ∧ v2PiLpiQuotBudInv lkenv' budSub' env' ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j) (fun _ _ _ _ => False))
    (hDeclSoundDefThm : ∀ (dP : BitVec 64) (d : LkDecl) (hasNat hasEqRefl : Bool)
        (stTab : V2PiLpiSymTab) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv lkenvC : LkEnv) (env : Spec.VEnv)
        (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData)
        (td_i : LkDecodeTcStateData) (F_s : Mem 64 → Prop) (mH_i m_i : Mem 64),
      v2PiLpiCheckDecl stTab d = true →
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC →
      v2PiLpiLkEnvRel lkenv lkenvC → EnvFreshAligned lkenvC env →
      v2MiqNatInv hasNat budSub env lkenv → v2MiqNoEqReflInv hasEqRefl lkenv →
      v2PiLpiSymTabInv stTab budSub env lkenvC → v2PiLpiQuotBudInv lkenv budSub env →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) → m_i.inter ro.mem = ∅ →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆ ed_i.mem (H_i, ext_i) envRaw ⋆
        td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv)
            (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenvC' ∧
            v2PiLpiLkEnvRel lkenv' lkenvC' ∧ EnvFreshAligned lkenvC' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenvC' d ∧ VEnvContainsDecl env' d ∧
            v2MiqNatInv hasNat budSub' env' lkenv' ∧
            v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' ∧
            v2PiLpiSymTabInv (stTab.1, v2PiLpiDeclEntries stTab d ++ stTab.2)
              budSub' env' lkenvC' ∧ v2PiLpiQuotBudInv lkenv' budSub' env' ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j) (fun _ _ _ _ => False))
    (hDeclSoundOpMut : ∀ (dP : BitVec 64) (d : LkDecl)
        (H_i : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag)
        (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData) (mH_i m_i : Mem 64),
      ((∃ ov, d = .opaqueDecl ov) ∨ (∃ vs, d = .mutualDefnDecl vs)) →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) _ => rc = 0#32 → False) (fun _ _ _ _ => False))
    (hPostP2 : SfStreamSoundDeclContainsCastB8 ds → PostS ds)
    (hrtNe : rt ≠ 0#64) (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (_hFitD : nDecls.toNat * 8 < 2 ^ 64) (hdOSl : mOut.inter mSlSt = ∅)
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
    ∀ (idx : Nat) (rem : List (BitVec 64)) (hasNat hasEqRefl : Bool) (stTab : V2PiLpiSymTab),
      rem = dPtrs.drop idx → idx ≤ dPtrs.length →
      v2PiLpiPhase2Stream hasNat hasEqRefl stTab (ds.drop idx) = true →
      ∀ (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag)
        (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData) (F_s : Mem 64 → Prop)
        (mH_i m_i : Mem 64) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv lkenvC : LkEnv) (env : Spec.VEnv),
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
        WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
        TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC →
        v2PiLpiLkEnvRel lkenv lkenvC → EnvFreshAligned lkenvC env → Spec.VEnv.empty.LE env →
        v2MiqNatInv hasNat budSub env lkenv → v2MiqNoEqReflInv hasEqRefl lkenv →
      v2PiLpiSymTabInv stTab budSub env lkenvC → v2PiLpiQuotBudInv lkenv budSub env →
        (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
        (∀ d ∈ ds.take idx, LkEnvContainsDecl lkenvC d ∧ VEnvContainsDecl env d) →
        (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
          ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
          Eq mH_i) m_i →
        lkSfDeclLoopSpec (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0)
          rt 0#64 stRaw declsPtr (blk + 400#64) idx rem m_i (fun (rc, ()) m3 =>
            lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
            lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) := by
  intro idx rem; induction rem generalizing idx with
  | nil =>
    intro hasNat hasEqRefl tab hDrop hIdxLe _ H_i H_s ext_i ex_i hBag_i ed_i td_i F_s mH_i m_i
      budSub bud oc lkenv lkenvC env hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i
      _ hwf_i htr_i _ hFrC_i hLeEmp_i _ _ _ _ _ hCont_i hm_i
    have hGe : dPtrs.length ≤ idx := by
      have h := congrArg List.length hDrop; simp at h; omega
    have hEqAll : ds.take idx = ds := List.take_of_length_le (by omega)
    have hStreamSnd : SfStreamSoundDeclContainsCastB8 ds :=
      ⟨budSub, bud, oc, lkenvC, env, hwf_i, htr_i, hFrC_i, hLeEmp_i,
       fun hF => wfStd3CastB_consistent_bounded hwf_i hF,
       fun d hd => hCont_i d (hEqAll.symm ▸ hd)⟩
    exact hAfterLoop 0#32 H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i (fun _ => hPostP2 hStreamSnd)
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hm_i
  | cons dP tl ih =>
    intro hasNat hasEqRefl stTab hDrop hIdxLe hStr H_i H_s ext_i ex_i hBag_i ed_i td_i F_s mH_i m_i
      budSub bud oc lkenv lkenvC env hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i
      hdisj_i hwf_i htr_i hRel_i hFrC_i hLeEmp_i hNat_i hNoRf_i hTab_i hQBud_i hCore_i hCont_i hm_i
    have hIdxLt : idx < dPtrs.length :=
      Classical.byContradiction fun hGe =>
        by rw [List.drop_eq_nil_of_le (by omega)] at hDrop; cases hDrop
    have hDsLt : idx < ds.length := hLenD ▸ hIdxLt
    have hdPEq : dP = dPtrs[idx]'hIdxLt := by
      have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).1
    have hTlEq : tl = dPtrs.drop (idx + 1) := by
      have h1 := List.drop_eq_getElem_cons hIdxLt; rw [h1] at hDrop; exact (List.cons.inj hDrop).2
    have hNdNe : nDecls ≠ 0#64 := fun h => by
      have : dPtrs.length = 0 := by simpa [h] using hLenP
      omega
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
    rw [List.drop_eq_getElem_cons hDsLt] at hStr
    cases hDk : ds[idx]'hDsLt with
    | inductDecl lps np_i tys isU =>
      rw [hDk] at hStr hDLive
      simp only [v2PiLpiPhase2Stream, Bool.and_eq_true] at hStr
      refine ⟨mlb_arr_cell_of_blk hIdxLt hdPEq hdOSl (hArrOut hNdNe).2 hBlk_i hm_i, ?_⟩
      have hSoundInd := hDeclSoundInd dP lps np_i tys isU hasNat hasEqRefl stTab budSub bud oc
        lkenv lkenvC env H_i H_s ext_i ex_i hBag_i ed_i td_i F_s mH_i m_i
        hStr.1 htr_i hRel_i hFrC_i hNat_i hNoRf_i hTab_i hQBud_i hDNe hDLive hRootD
        hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hCore_i hm_i
      refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
        (hDeclsConj hSafeStep hSoundInd)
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
        obtain ⟨budSub', bud', oc', lkenv', lkenvC', env', H_s', F_s', hwf', htr', hRel', hFrC',
          hleE', hCL', hCV', hNat', hNoRf', hTab', hQBud', hCore'⟩ :=
          hSnd_j (Classical.not_not.mp hrc)
        have hCont_j := mlb_take_succ_contains hDsLt htr_i hleE' hFrC' hCont_i
          (hDk ▸ hCL') (hDk ▸ hCV')
        exact ih (idx + 1) (hasNat || v2MiqIsCanonNatDecl (.inductDecl lps np_i tys isU))
          (hasEqRefl || v2MiqDeclDeclaresEqRefl (.inductDecl lps np_i tys isU))
          (v2PiLpiUpdateFlagsInd stTab.1 (.inductDecl lps np_i tys isU),
            v2PiLitIndEntries (.inductDecl lps np_i tys isU) ++ stTab.2)
          hTlEq (by omega) hStr.2 H_j H_s' ext_j ex_j hBag_j ed_j td_j F_s' mH_j m_j
          budSub' bud' oc' lkenv' lkenvC' env' hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j
          hStE_j hEnvK_j hdisj_j hwf' htr' hRel' hFrC' (Spec.VEnv.le_trans hLeEmp_i hleE')
          hNat' hNoRf' hTab' hQBud' hCore' hCont_j hm_j
    | quotDecl =>
      rw [hDk] at hStr hDLive
      have hdP9 : dP = 9#64 := hDLive
      subst hdP9
      simp only [v2PiLpiPhase2Stream] at hStr
      refine ⟨mlb_arr_cell_of_blk hIdxLt hdPEq hdOSl (hArrOut hNdNe).2 hBlk_i hm_i, ?_⟩
      have hSoundQuot := hDeclSoundQuot hasNat hasEqRefl stTab budSub bud oc lkenv lkenvC env
        H_i H_s ext_i ex_i hBag_i ed_i td_i F_s mH_i m_i htr_i hRel_i hFrC_i hNat_i hNoRf_i
        hTab_i hQBud_i hRootD
        hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hCore_i hm_i
      refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, 9#64, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
        (hDeclsConj hSafeStep hSoundQuot)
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
        obtain ⟨budSub', bud', oc', lkenv', lkenvC', env', H_s', F_s', hwf', htr', hRel', hFrC',
          hleE', hCL', hCV', hNat', hNoRf', hTab', hQBud', hCore'⟩ :=
          hSnd_j (Classical.not_not.mp hrc)
        have hCont_j := mlb_take_succ_contains hDsLt htr_i hleE' hFrC' hCont_i
          (hDk ▸ hCL') (hDk ▸ hCV')
        exact ih (idx + 1) hasNat hasEqRefl
          ((stTab.1.1, stTab.1.2.1, stTab.1.2.2.1, stTab.1.2.2.2 || stTab.1.2.1), stTab.2)
          hTlEq (by omega) hStr H_j H_s' ext_j ex_j hBag_j
          ed_j td_j F_s' mH_j m_j budSub' bud' oc' lkenv' lkenvC' env' hle_0j hEnv_j hTc_j hInv_j
          hCl_j hBlk_j hSp_j hStE_j hEnvK_j hdisj_j hwf' htr' hRel' hFrC'
          (Spec.VEnv.le_trans hLeEmp_i hleE') hNat' hNoRf' hTab' hQBud' hCore' hCont_j hm_j
    | opaqueDecl _ | mutualDefnDecl _ =>
      have hOpM : (∃ ov, ds[idx]'hDsLt = .opaqueDecl ov) ∨
          (∃ vs, ds[idx]'hDsLt = .mutualDefnDecl vs) := by
        rw [hDk]; first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩
      refine ⟨mlb_arr_cell_of_blk hIdxLt hdPEq hdOSl (hArrOut hNdNe).2 hBlk_i hm_i, ?_⟩
      have hRej := hDeclSoundOpMut dP (ds[idx]'hDsLt) H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i
        hOpM hDNe hDLive hRootD hEnv_i hTc_i hInv_i hCl_i hSp_i hm_i
      refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
        (hDeclsConj hSafeStep hRej)
      rintro ⟨rc, ⟨⟩⟩ m_j
        ⟨⟨_, ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, hle_ij, hEnv_j, hTc_j, hInv_j,
          hCl_j, hBlk_j, hSp_j, hKeepSE_ij, hm_j⟩⟩, hNe0⟩
      have hrcNe : rc ≠ 0#32 := hNe0; dsimp only; rw [ite_eq_left hrcNe]
      exact hAfterLoop rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j (fun h0 => absurd h0 hrcNe)
        (lkHeapLeOn_reach_trans hle_i hle_ij) hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j
        (hKeepSE_ij stRaw stCap (Or.inl rfl) hStE_i)
        (fun c hc => hKeepSE_ij envRaw c (Or.inr rfl) (hEnvK_i c hc)) hm_j
    | defnDecl _ | thmDecl _ =>
      have hStrSplit : v2PiLpiCheckDecl stTab (ds[idx]'hDsLt) = true ∧
          v2PiLpiPhase2Stream hasNat (hasEqRefl || v2MiqDeclDeclaresEqRefl (ds[idx]'hDsLt))
            (stTab.1, v2PiLpiDeclEntries stTab (ds[idx]'hDsLt) ++ stTab.2)
            (ds.drop (idx + 1)) = true := by
        rw [hDk] at hStr ⊢; simp only [v2PiLpiPhase2Stream, Bool.and_eq_true] at hStr; exact hStr
      refine ⟨mlb_arr_cell_of_blk hIdxLt hdPEq hdOSl (hArrOut hNdNe).2 hBlk_i hm_i, ?_⟩
      have hSoundDT := hDeclSoundDefThm dP (ds[idx]'hDsLt) hasNat hasEqRefl stTab budSub bud oc
        lkenv lkenvC env H_i H_s ext_i ex_i hBag_i ed_i td_i F_s mH_i m_i
        hStrSplit.1 htr_i hRel_i hFrC_i hNat_i hNoRf_i hTab_i hQBud_i hDNe hDLive hRootD
        hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hdisj_i hCore_i hm_i
      refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
        (hDeclsConj hSafeStep hSoundDT)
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
        obtain ⟨budSub', bud', lkenv', lkenvC', env', H_s', F_s', hwf', htr', hRel', hFrC',
          hleE', hCL', hCV', hNat', hNoRf', hTab', hQBud', hCore'⟩ :=
          hSnd_j (Classical.not_not.mp hrc)
        have hCont_j := mlb_take_succ_contains hDsLt htr_i hleE' hFrC' hCont_i hCL' hCV'
        exact ih (idx + 1) hasNat (hasEqRefl || v2MiqDeclDeclaresEqRefl (ds[idx]'hDsLt))
          (stTab.1, v2PiLpiDeclEntries stTab (ds[idx]'hDsLt) ++ stTab.2)
          hTlEq (by omega) hStrSplit.2
          H_j H_s' ext_j
          ex_j hBag_j ed_j td_j F_s' mH_j m_j budSub' bud' oc lkenv' lkenvC' env' hle_0j hEnv_j
          hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j hEnvK_j hdisj_j hwf' htr' hRel' hFrC'
          (Spec.VEnv.le_trans hLeEmp_i hleE') hNat' hNoRf' hTab' hQBud' hCore' hCont_j hm_j
    | axDecl _ =>
      rw [hDk] at hStr; simp only [v2PiLpiPhase2Stream] at hStr; cases hStr

/-- **Phase-1 → Phase-2 Interleaved Multi-Inductive + Quotient + Post-Inductive Def/Thm Loop
(`v2PiLpi_phase1_loop_run`)**:
runs Phase 1 on `nonIndPrefix` (`tcBound8NonIndDecl`) threading `v2Part2EnvInv`,
`lkenv.find? "Eq" = none ∧ lkenv.quotInit = false`, `v2MiqNoEqReflInv hasEqRefl lkenv`, and
`SfEnvLiveCore`; finishes in `SfStreamSoundFullCicCastB8 ds` if no `.inductDecl` appears; or on
the first `.inductDecl`, initializes `v2PiLpiSymTabInv` and transitions seamlessly to
`v2PiLpi_phase2_loop_run` (supporting interleaved inductives, `.quotDecl`, and `v2PiLpiCheckDecl`
post-inductive `.defnDecl`/`.thmDecl` via `hDeclSoundDefThm`)! -/
theorem v2PiLpi_phase1_loop_run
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
    (hDeclSoundNoRf : ∀ (dP : BitVec 64) (d : LkDecl) (lkenv : LkEnv) (H_i H_s : LkHeapMap)
        (ext_i : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (F_s : Mem 64 → Prop) (mH_i m_i : Mem 64),
      (∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu) →
      v2MiqDeclDeclaresEqRefl d = false →
      (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false) →
      lkenv.find? (lkStrName2 "Eq" "refl") = none →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt)
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      m_i.inter ro.mem = ∅ →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (lkenv_d : LkEnv) (H_d : LkHeapMap) (F_d : Mem 64 → Prop),
            lkenv_d.find? (lkStrName2 "Eq" "refl") = none ∧
            (SfEnvLiveCore rt H_d envRaw lkenv_d ⋆ F_d) m_j)
        (fun _ _ _ _ => False))
    (hDeclSoundInd : ∀ (dP : BitVec 64) (lps : List LkName) (np_i : Nat)
        (tys : List LkInductiveType) (isU hasNat hasEqRefl : Bool) (stTab : V2PiLpiSymTab)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv lkenvC : LkEnv) (env : Spec.VEnv) (H_i H_s : LkHeapMap) (ext_i : AllocMap)
        (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
        (F_s : Mem 64 → Prop) (mH_i m_i : Mem 64),
      let d := LkDecl.inductDecl lps np_i tys isU
      v2PiLitIndDecl hasNat hasEqRefl stTab.2 d = true →
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC →
      v2PiLpiLkEnvRel lkenv lkenvC → EnvFreshAligned lkenvC env →
      v2MiqNatInv hasNat budSub env lkenv → v2MiqNoEqReflInv hasEqRefl lkenv →
      v2PiLpiSymTabInv stTab budSub env lkenvC → v2PiLpiQuotBudInv lkenv budSub env →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆ ed_i.mem (H_i, ext_i) envRaw ⋆
        td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
            v2PiLpiLkEnvRel lkenv' lkenvC' ∧ EnvFreshAligned lkenvC' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenvC' d ∧ VEnvContainsDecl env' d ∧
            v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' ∧
            v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' ∧
            v2PiLpiSymTabInv (v2PiLpiUpdateFlagsInd stTab.1 d, v2PiLitIndEntries d ++ stTab.2)
              budSub' env' lkenvC' ∧ v2PiLpiQuotBudInv lkenv' budSub' env' ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j) (fun _ _ _ _ => False))
    (hDeclSoundQuot : ∀ (hasNat hasEqRefl : Bool) (stTab : V2PiLpiSymTab) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv lkenvC : LkEnv) (env : Spec.VEnv)
        (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData)
        (td_i : LkDecodeTcStateData) (F_s : Mem 64 → Prop) (mH_i m_i : Mem 64),
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC →
      v2PiLpiLkEnvRel lkenv lkenvC → EnvFreshAligned lkenvC env →
      v2MiqNatInv hasNat budSub env lkenv → v2MiqNoEqReflInv hasEqRefl lkenv →
      v2PiLpiSymTabInv stTab budSub env lkenvC → v2PiLpiQuotBudInv lkenv budSub env →
      0 < rest 9#64 →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆ ed_i.mem (H_i, ext_i) envRaw ⋆
        td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, 9#64, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
            v2PiLpiLkEnvRel lkenv' lkenvC' ∧ EnvFreshAligned lkenvC' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenvC' .quotDecl ∧ VEnvContainsDecl env' .quotDecl ∧
            v2MiqNatInv hasNat budSub' env' lkenv' ∧ v2MiqNoEqReflInv hasEqRefl lkenv' ∧
            v2PiLpiSymTabInv
              ((stTab.1.1, stTab.1.2.1, stTab.1.2.2.1, stTab.1.2.2.2 || stTab.1.2.1), stTab.2)
              budSub' env' lkenvC' ∧ v2PiLpiQuotBudInv lkenv' budSub' env' ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j) (fun _ _ _ _ => False))
    (hDeclSoundDefThm : ∀ (dP : BitVec 64) (d : LkDecl) (hasNat hasEqRefl : Bool)
        (stTab : V2PiLpiSymTab) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv lkenvC : LkEnv) (env : Spec.VEnv)
        (H_i H_s : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData)
        (td_i : LkDecodeTcStateData) (F_s : Mem 64 → Prop) (mH_i m_i : Mem 64),
      v2PiLpiCheckDecl stTab d = true →
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC →
      v2PiLpiLkEnvRel lkenv lkenvC → EnvFreshAligned lkenvC env →
      v2MiqNatInv hasNat budSub env lkenv → v2MiqNoEqReflInv hasEqRefl lkenv →
      v2PiLpiSymTabInv stTab budSub env lkenvC → v2PiLpiQuotBudInv lkenv budSub env →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) → m_i.inter ro.mem = ∅ →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆ ed_i.mem (H_i, ext_i) envRaw ⋆
        td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv)
            (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenvC' ∧
            v2PiLpiLkEnvRel lkenv' lkenvC' ∧ EnvFreshAligned lkenvC' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenvC' d ∧ VEnvContainsDecl env' d ∧
            v2MiqNatInv hasNat budSub' env' lkenv' ∧
            v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' ∧
            v2PiLpiSymTabInv (stTab.1, v2PiLpiDeclEntries stTab d ++ stTab.2)
              budSub' env' lkenvC' ∧ v2PiLpiQuotBudInv lkenv' budSub' env' ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j) (fun _ _ _ _ => False))
    (hDeclSoundOpMut : ∀ (dP : BitVec 64) (d : LkDecl)
        (H_i : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag)
        (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData) (mH_i m_i : Mem 64),
      ((∃ ov, d = .opaqueDecl ov) ∨ (∃ vs, d = .mutualDefnDecl vs)) →
      dP ≠ 0#64 → LiveDeclIn H_i dP d → 0 < rest dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
      LkMpzAllocClosedOn H_i (rcSupp rest) →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) _ => rc = 0#32 → False) (fun _ _ _ _ => False))
    (hPostP1 : SfStreamSoundFullCicCastB8 ds → PostS ds)
    (hPostP2 : SfStreamSoundDeclContainsCastB8 ds → PostS ds)
    (hrtNe : rt ≠ 0#64) (hLenP : dPtrs.length = nDecls.toNat) (hLenD : ds.length = dPtrs.length)
    (hFitD : nDecls.toNat * 8 < 2 ^ 64) (hdOSl : mOut.inter mSlSt = ∅)
    (hArrOut : nDecls ≠ 0#64 → declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOut)
    (hDecls : ∀ (i : Nat) (hi : i < dPtrs.length),
      dPtrs[i]'hi ≠ 0#64 ∧ LiveDeclIn H (dPtrs[i]'hi) (ds[i]'(hLenD ▸ hi)))
    (hDeclsInRest : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest q)
    (hAfterLoop : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
      (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m3 : Mem 64),
      (rc = 0#32 → PostS ds) → LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' → v2AlignTcInv (H', ext') stRaw envRaw td' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag (bagAdd hBag' rest)))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
        (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H', ext') hBag' mH' →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mH') →
      ext' stRaw = some stCap → (∀ c, ext envRaw = some c → ext' envRaw = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw ⋆
        td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Eq mH') m3 →
      lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) :
    ∀ (idx : Nat) (rem : List (BitVec 64)) (hasEqRefl : Bool),
      rem = dPtrs.drop idx → idx ≤ dPtrs.length → v2PiLpiStreamAux hasEqRefl (ds.drop idx) = true →
      ∀ (H_i H_s H_c : LkHeapMap) (ext_i : AllocMap) (ex_i hBag_i : Bag) (ed_i : LkDecodeEnvData)
        (td_i : LkDecodeTcStateData) (F_c : Mem 64 → Prop) (mH_i m_i : Mem 64)
        (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H_i →
        v2AlignEnvInv (H_i, ext_i) envRaw ed_i → v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
        v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest)))) →
        LkMpzAllocClosedOn H_i (rcSupp rest) →
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM
          (fun q => if q ∈ mOut then ext0 q else none) (mOut.union mSlSt) (H_i, ext_i) hBag_i mH_i →
        v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
        ext_i stRaw = some stCap → (∀ c, ext envRaw = some c → ext_i envRaw = some c) →
        m_i.inter ro.mem = ∅ →
        SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i →
        (SfEnvLiveCore rt H_c envRaw lkenv ⋆ F_c) m_i → v2Part2EnvInv budSub bud lkenv env →
        SfBudAll3ArityOk bud env → SfBudAll3DefEqOk bud env → SfQuotUvarsOk env →
        v2TcEnvNoKernelHookShadow lkenv env → v2TcLkEnvNonIndBound8 lkenv →
        (lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false) →
        v2MiqNoEqReflInv hasEqRefl lkenv → ed_i.ver.toNat ≤ 2 * idx →
        v2TdClearedOrStale envRaw ed_i td_i →
        v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i →
        (∀ d ∈ ds.take idx, LkEnvContainsDecl lkenv d ∧ VEnvContainsDecl env d) →
        (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆ ed_i.mem (H_i, ext_i) envRaw ⋆
          td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
        lkSfDeclLoopSpec (sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0) rt 0#64 stRaw declsPtr
          (blk + 400#64) idx rem m_i (fun (rc, ()) m3 =>
            lkCps lkTcStateDestroyExtSpec (stRaw, ()) (fun () m4 =>
            lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3) := by
  intro idx rem; induction rem generalizing idx with
  | nil =>
    intro hasEqRefl hDrop hIdxLe _ H_i H_s _ ext_i ex_i hBag_i ed_i td_i _ mH_i m_i budSub bud
      lkenv env hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i _ hLoopInv_i _ _
      hBud_i _ hQUv_i _ _ _ _ _ _ _ hCont_i hm_i
    exact hAfterLoop 0#32 H_i ext_i ex_i hBag_i ed_i td_i mH_i m_i
      (fun _ => hPostP1 (mlb_p1_nil_sound hLenD hDrop hLoopInv_i hBud_i hQUv_i hCont_i))
      hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hm_i
  | cons dP tl ih =>
    intro hasEqRefl hDrop hIdxLe hStr H_i H_s H_c ext_i ex_i hBag_i ed_i td_i F_c mH_i m_i
      budSub bud lkenv env hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i hStE_i hEnvK_i hdisj_i
      hLoopInv_i hCore_i hEnvInv_i hBud_i hBudDe_i hQUv_i hNoSh_i hLkNi_i hNoEq_i hNoRf_i
      hVerBound_i hTdStale_i hMvStale_i hCont_i hm_i
    have hIdxLt : idx < dPtrs.length := Classical.byContradiction fun hGe =>
      by rw [List.drop_eq_nil_of_le (by omega)] at hDrop; cases hDrop
    have hDsLt : idx < ds.length := hLenD ▸ hIdxLt
    have hdPEq : dP = dPtrs[idx]'hIdxLt :=
      (List.cons.inj (by rw [List.drop_eq_getElem_cons hIdxLt] at hDrop; exact hDrop)).1
    have hTlEq : tl = dPtrs.drop (idx + 1) :=
      (List.cons.inj (by rw [List.drop_eq_getElem_cons hIdxLt] at hDrop; exact hDrop)).2
    have hNdNe : nDecls ≠ 0#64 := fun h => by
      have : dPtrs.length = 0 := by simpa [h] using hLenP
      omega
    obtain ⟨hDNe, hDLive0⟩ := hDecls idx hIdxLt; rw [← hdPEq] at hDNe hDLive0
    have hRootD : 0 < rest dP := hDeclsInRest dP (hdPEq ▸ gfa_decls_pos hIdxLt (hdPEq ▸ hDNe))
    have hDLive : LiveDeclIn H_i dP (ds[idx]'hDsLt) :=
      liveDeclIn_mono_on hle_i (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hDLive0
    have hStr' := hStr; rw [List.drop_eq_getElem_cons hDsLt] at hStr'
    cases hDk : ds[idx]'hDsLt with
    | inductDecl lps np_i tys isU =>
      rw [hDk] at hStr'; simp only [v2PiLpiStreamAux] at hStr'
      have hStrP2 :
          v2PiLpiPhase2Stream false hasEqRefl ((false, false, false, false), []) (ds.drop idx) =
            true := by
        rw [List.drop_eq_getElem_cons hDsLt, hDk]; exact hStr'
      exact v2PiLpi_phase2_loop_run api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hSafeAt
        hDeclsPM hDeclsConj hPresΓ0 hPresΨad hPreDeclsWf hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl hB
        hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hDeclSoundInd hDeclSoundQuot
        hDeclSoundDefThm hDeclSoundOpMut hPostP2 hrtNe hLenP hLenD hFitD hdOSl hArrOut hDecls
        hDeclsInRest hAfterLoop idx (dP :: tl) false hasEqRefl ((false, false, false, false), [])
        hDrop hIdxLe hStrP2 H_i H_c ext_i ex_i hBag_i ed_i td_i F_c mH_i m_i budSub bud
        (fun _ _ _ _ _ _ => False) lkenv lkenv env hle_i hEnv_i hTc_i hInv_i hCl_i hBlk_i hSp_i
        hStE_i hEnvK_i hdisj_i hLoopInv_i.1 hLoopInv_i.2.1 (v2PiLpiLkEnvRel_refl_noEq hNoEq_i.1)
        hLoopInv_i.2.2.1 hLoopInv_i.2.2.2.1 (fun h => by cases h) hNoRf_i
        ⟨(fun _ h => nomatch h), (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
        (fun h => by rw [hNoEq_i.2] at h; cases h) hCore_i hCont_i hm_i
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      have hNiD : ∀ lps np0 tys iu, ds[idx]'hDsLt ≠ .inductDecl lps np0 tys iu := fun _ _ _ _ h =>
        by rw [hDk] at h; cases h
      have hStrSplit : tcBound8NonIndDecl (ds[idx]'hDsLt) = true ∧
          v2PiLpiStreamAux (hasEqRefl || v2MiqDeclDeclaresEqRefl (ds[idx]'hDsLt))
            (ds.drop (idx + 1)) = true := by
        rw [hDk] at hStr' ⊢; simp only [v2PiLpiStreamAux, Bool.and_eq_true] at hStr'; exact hStr'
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
            ed_j.mem (H_j, ext_j) envRaw ⋆ td_j.mem (H_j, ext_j) stRaw rt 0#64 envRaw ⋆
            Eq mH_j) m_j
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
      refine ⟨mlb_arr_cell_of_blk hIdxLt hdPEq hdOSl (hArrOut hNdNe).2 hBlk_i hm_i, ?_⟩
      have hSoundStep := hDeclSoundP1 dP (ds[idx]'hDsLt) budSub bud lkenv env H_i H_s ext_i
        ex_i hBag_i ed_i td_i mH_i m_i hStrSplit.1 hNiD hDNe hDLive hRootD hEnv_i hTc_i hInv_i
        hCl_i hBlk_i hSp_i hdisj_i hLoopInv_i hEnvInv_i hBud_i hBudDe_i hQUv_i hNoSh_i hLkNi_i
        hNoEq_i hTdStale_i hMvStale_i hm_i
      have hNoRfStep : foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclsHooks "lk_sf_v2_check_decl_hooks"
          [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
          (fun (rc, ()) m_j => rc = 0#32 →
            (hasEqRefl || v2MiqDeclDeclaresEqRefl (ds[idx]'hDsLt)) = false →
            ∃ lkenv_d H_d F_d, lkenv_d.find? (lkStrName2 "Eq" "refl") = none ∧
              (SfEnvLiveCore rt H_d envRaw lkenv_d ⋆ F_d) m_j)
          (fun _ _ _ _ => False) := by
        by_cases hRfB : (hasEqRefl || v2MiqDeclDeclaresEqRefl (ds[idx]'hDsLt)) = false
        · simp only [Bool.or_eq_false_iff] at hRfB
          exact hDeclsPM _ _ _ _ _ _ _ _ (fun _ _ h h0 _ => h h0)
            (hDeclSoundNoRf dP (ds[idx]'hDsLt) lkenv H_i H_c ext_i ex_i hBag_i ed_i td_i F_c
              mH_i m_i hNiD hRfB.2 hNoEq_i (hNoRf_i hRfB.1) hDNe hDLive hRootD hEnv_i hTc_i
              hInv_i hCl_i hBlk_i hSp_i hdisj_i hCore_i hm_i)
        · exact hDeclsPM _ _ _ _ _ _ _ _ (fun _ _ _ _ hF => absurd hF hRfB) hSafeStep
      refine hDeclsPM "lk_sf_v2_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i _ _ (fun _ _ _ _ => False) ?_
        (hDeclsConj (hDeclsConj hSafeStep hSoundStep) hNoRfStep)
      rintro ⟨rc, ⟨⟩⟩ m_j
        ⟨⟨⟨hdisj_j, ⟨H_j, ext_j, ex_j, hBag_j, ed_j, td_j, mH_j, hle_ij, hEnv_j, hTc_j, hInv_j,
          hCl_j, hBlk_j, hSp_j, hKeepSE_ij, hm_j⟩⟩, hSnd_j⟩, hNoRf_j⟩
      have hle_0j := lkHeapLeOn_reach_trans hle_i hle_ij
      have hStE_j : ext_j stRaw = some stCap := hKeepSE_ij stRaw stCap (Or.inl rfl) hStE_i
      have hEnvK_j : ∀ c, ext envRaw = some c → ext_j envRaw = some c :=
        fun c hc => hKeepSE_ij envRaw c (Or.inr rfl) (hEnvK_i c hc)
      dsimp only; by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc]
        exact hAfterLoop rc H_j ext_j ex_j hBag_j ed_j td_j mH_j m_j (fun h0 => absurd h0 hrc)
          hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j hEnvK_j hm_j
      · rw [ite_eq_right hrc]
        have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
        obtain ⟨budSub', bud', lkenv', env', H_s', F_s', hwf', hEnvInv', hBud', hBudDe', hQUv',
          hNoSh', hLkNi', htr', hal', hleE', hCL', hCV', hCore', hNoEq', ⟨ver', Rv, hRv, hBump⟩,
          ⟨Rtd, hRtd⟩, ⟨H_m, ext_m, mvEnv_m, mvTc_m, Rmv, hInvM, hTcM, hmMvM, hSm⟩⟩ :=
          hSnd_j hrc0
        have hLoopInv_j := gfa_sfEnvLiveCore_to_loopInv hwf' htr' hal'
          (Spec.VEnv.le_trans hLoopInv_i.2.2.2.1 hleE') hCore'
        have ⟨hVerBound_j, hTdStale_j, hMvStale_j⟩ :=
          mlb_ver_and_stale_step hVerBound_i (by omega) hInv_j hBlk_j hRv hBump hRtd hInvM hTcM
            hmMvM hSm hm_j
        have hNoRf'_j := mlb_p1_noRf_step hEnv_j hInv_j hCore' (hNoRf_j hrc0) hm_j
        have hCont_j := mlb_take_succ_contains hDsLt hLoopInv_i.2.1 hleE' hal' hCont_i hCL' hCV'
        exact ih (idx + 1) (hasEqRefl || v2MiqDeclDeclaresEqRefl (ds[idx]'hDsLt))
          hTlEq (by omega) hStrSplit.2 H_j H_s' H_s' ext_j ex_j hBag_j ed_j td_j F_s' mH_j m_j
          budSub' bud' lkenv' env' hle_0j hEnv_j hTc_j hInv_j hCl_j hBlk_j hSp_j hStE_j
          hEnvK_j hdisj_j hLoopInv_j hCore' hEnvInv' hBud' hBudDe' hQUv' hNoSh' hLkNi' hNoEq'
          hNoRf'_j hVerBound_j hTdStale_j hMvStale_j hCont_j hm_j

end

#assert_std3 v2PiLpi_phase2_loop_run
#assert_std3 v2PiLpi_phase1_loop_run

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiLoopBase
