/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcExtract
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 13: Leaf, Live-Hook `check_decl_hooks`, & 10-Inductive
  `0`-Hyp Arch-Free Master Witness (`SingleFile/UnivV2IndObsFull0TcTop`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2IndFull0Tc_adAddIndLeaf` & `v2IndFull0Tc_checkDeclHooks_ind`:**
   **ZERO `hS1`, ZERO `hS3`, ZERO `hPreInd`, ZERO `hRep`!**
   Directly discharges `v2IndObsAdAddIndLeaf` and LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`)
   `lk_sf_v2_check_decl_hooks` (`.inductDecl`) from `v2IndFull0Tc_ad_add_inductive_extract`,
   requiring ONLY `v2IndTcEngEnvOk`, `v2IndTcEngS1CacheReady` (discharged by `v2TdClearedOrStale`!),
   `v2IndTcEngNgenOk`, `hDeclMeta`, and `hLeFlag` (plus standard `GEnvIndState` / `hIndGuard` /
   `LkHeapMpzBoundWf`)!
2. **Reusable 10-Inductive Metadata & `f0PosWhnfAllFields` Dischargers
   (`v2IndFull0Tc_declMeta_10`):**
   unconditionally discharges `hDeclMeta` (including `tcBound8Expr`, `LkExprLevelsBound`,
   non-hook-shadowing, `V2IndObsCanonHooksOk`, `v2IndSemLeadForallDomsEqv`, AND
   `f0PosWhnfAllFields` via `v2IndFull0Tc_indApp_ne_forallE` on `MyNat`/`MyList.{u}` and
   vacuously on the other 8!) for ALL 10 non-hook-shadowing inductives:
   `MyNat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `MyList.{u}`, `Option.{u}`,
   `MyProd.{u, v}`, and `MyEq.{u}`!
3. **Compile-Time `MetaM`-Verified `0`-Hyp Arch-Free Master Witness
   (`v2IndObsFull0Tc_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf
   conjunct non-trivial):**
   unconditionally certifies **100% `0`-TC-hyp, `0`-`hPreInd`, `0`-`hRep` full 6-stage compiled
   inductive extraction + live `SfEnvLiveCore`** (`v2IndFull0Tc_ad_add_inductive_extract`) on
   real compiled `sfV2IndCanonΓ` across ALL 10 non-hook-shadowing inductives!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFull0TcTop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinWp
open FullWpCanon FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeWitnessBase
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivAddDeclIndWpBase (LkInductNoHookShadow)
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (WFStd3CastB LkExprLevelsBound lkExprLC)
open UnivTcFullCicCastEnv (TrEnvCastB trEnvCastB_empty)
open UnivGEnvIndBase (GEnvIndState gEnvIndState_empty)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSoundBase hiding sfV2SimpleIndEnv
open UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2CapstoneSoundStepBase (sfV2CapstoneDeclOutSpec)
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage12Witness UnivV2SimpleIndSoundWitness
open UnivV2IndObsStage13SemProps
open UnivV2IndObsStage13SemZone (sfV2KissatMv_align_to_indEntryInv)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsWireBase (V2IndObsWireEntryInv v2ObsEnvNoLet v2ObsExprNoLit v2ObsEnvMetaMatch
  v2ObsWire_envSlotsMatch_of_reflects v2ObsWire_mem_envSlotsMatch_transfer
  v2ObsWire_mem_tdNgPfx_eq v2ObsWire_liveHeapInv_name_det
  v2ObsWire_mem_envData_eq v2ObsWire_mem_tdEnvVer_eq)
open UnivV2IndObsDriverStep (v2IndObsAdAddIndLeaf v2IndObs_checkDeclHooks_ind_of_leaf)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2IndObsSemCloseTdOk (v2IndSemNotLitName v2IndSemLeadForallDomsEqv)
open UnivV2IndObsPolyPropTop (v2PolyPropFalseLkIt v2PolyPropTrueLkIt v2PolyPropAndLkIt
  v2PolyPropOptionLkIt v2PolyPropPUnitLkIt v2PolyPropMyEqLkIt)
open UnivV2IndObsLiveCoreTop (v2LiveCore_canLargeElim_iff_of_stage23)
open UnivV2TcTriadCloseInv (tcBound8Expr v2TcKernelHookRoots vNameRootStr)
open UnivV2Tc4DischargeMetaCr (v2ni_empty)
open UnivV2IndObsTcEngCore (v2IndTcEngEnvOk v2IndTcEngNgenOk)
open UnivV2IndObsTcEngEnv (v2IndTcEng_empty_envOk)
open UnivV2IndObsTcEngStage1 (v2IndTcEngS1CacheReady)
open UnivV2IndObsTcEngTop (v2IndTcEngMyNatLkIt v2IndTcEngMyListLkIt v2IndTcEngOrLkIt
  v2IndTcEngMyProdLkIt)
open UnivV2IndObsFull0TcPlan (s3PlanPeelParams)
open UnivV2IndObsFull0TcPosBase (v2IndFull0Tc_indApp_ne_forallE v2IndFull0TcPosWhnfOk)
open UnivV2IndObsFull0TcStage3a (f0PosWhnfAllFields)
open UnivV2IndObsFull0TcS1Bridge (s1b_liveHeap_ro s1b_sameMem_td_eq)
open UnivV2IndObsFull0TcExtract (v2IndFull0Tc_ad_add_inductive_extract)
open UnivV2SoundStepLeafCloseDet (sameMem_name_det sameMem_expr_det)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  lkSfAccHookMod

/-! ## 1. Private Helpers: Live Env Meta & Same-Memory `v2IndTcEngS1CacheReady` Transfer -/

private theorem f0t_envMetaMatch_of_liveMem {H0 H1 : LkHeapMap} {ext0 : AllocMap}
    {envRaw : BitVec 64} {ed0 : LkDecodeEnvData} {lkenv : LkEnv}
    {R_ed F_l : Mem 64 → Prop} {m : Mem 64}
    (hCore : (lkEnvLiveMem H1 envRaw lkenv ⋆ F_l) m)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hEd0 : (ed0.mem (H0, ext0) envRaw ⋆ R_ed) m) :
    v2ObsEnvMetaMatch ed0 lkenv := by
  obtain ⟨mL, mF, huL, hdL, hLm, hFm⟩ := sep_iff.mp hCore
  obtain ⟨_, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hQi, hTl, _, _, _, _, hMemL⟩ := hLm
  have hLCells : (cell (t := i32) (envRaw + 32#64) qi ⋆
      cell (t := i32) (envRaw + 36#64) tl ⋆
      (cell64 envRaw entries ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) len ⋆
       cell64 (envRaw + 24#64) tomb ⋆ cell64 (envRaw + 40#64) ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
       cell64 (envRaw + 56#64) upGen ⋆
       (if cap = 0#64 then emp else lkEnvEntriesMem entries slots) ⋆ F_l)) m := by
    have t := sep_iff.mpr ⟨mL, mF, huL, hdL, hMemL, hFm⟩
    unfold lkEnvStructMem at t; fperm t
  have hEdCells : ∃ RF, (cell (t := i32) (envRaw + 32#64) ed0.qi ⋆
      cell (t := i32) (envRaw + 36#64) ed0.tl ⋆ RF) m := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp hEd0
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed0.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv0.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hM0⟩ := hEdCells
  have hEq32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {G1 G2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ G1) m → (cell (t := i32) a v2 ⋆ G2) m → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  exact ⟨(hEq32 (a := envRaw + 32#64) (v1 := ed0.qi) (v2 := qi)
      (by fperm hM0 : (cell (t := i32) (envRaw + 32#64) ed0.qi ⋆
        (cell (t := i32) (envRaw + 36#64) ed0.tl ⋆ RF)) m)
      (by fperm hLCells : (cell (t := i32) (envRaw + 32#64) qi ⋆
        (cell (t := i32) (envRaw + 36#64) tl ⋆
         cell64 envRaw entries ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) len ⋆
         cell64 (envRaw + 24#64) tomb ⋆ cell64 (envRaw + 40#64) ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
         cell64 (envRaw + 56#64) upGen ⋆
         (if cap = 0#64 then emp else lkEnvEntriesMem entries slots) ⋆ F_l)) m)) ▸ hQi,
    (hEq32 (a := envRaw + 36#64) (v1 := ed0.tl) (v2 := tl)
      (by fperm hM0 : (cell (t := i32) (envRaw + 36#64) ed0.tl ⋆
        (cell (t := i32) (envRaw + 32#64) ed0.qi ⋆ RF)) m)
      (by fperm hLCells : (cell (t := i32) (envRaw + 36#64) tl ⋆
        (cell (t := i32) (envRaw + 32#64) qi ⋆
         cell64 envRaw entries ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) len ⋆
         cell64 (envRaw + 24#64) tomb ⋆ cell64 (envRaw + 40#64) ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
         cell64 (envRaw + 56#64) upGen ⋆
         (if cap = 0#64 then emp else lkEnvEntriesMem entries slots) ⋆ F_l)) m)) ▸ hTl⟩

private theorem f0t_s1CacheReady_transfer {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {rt pool envRaw stRaw : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {ed1 ed2 : LkDecodeEnvData} {td1 td2 : LkDecodeTcStateData}
    {Re1 Re2 Rt1 Rt2 : Mem 64 → Prop} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hEd1 : (ed1.mem (H1, ext1) envRaw ⋆ Re1) m) (hEd2 : (ed2.mem (H2, ext2) envRaw ⋆ Re2) m)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ Rt1) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ Rt2) m)
    (h1 : v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed1 H1 td1) :
    v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed2 H2 td2 := by
  obtain ⟨_, _, hVerE, _⟩ := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hEd1 hEd2
  have hVerT := v2ObsWire_mem_tdEnvVer_eq hTd1 hTd2
  rcases h1 with hStale | ⟨pfx1, hPfx1, hVal1⟩
  · exact Or.inl (by rw [← hVerT, ← hVerE]; exact hStale)
  · right
    obtain ⟨hNgPfx, hNgIdx, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ :=
      s1b_sameMem_td_eq hTc1 hTc2 hTd1 hTd2
    obtain ⟨mObj1, _, hRo1, hmO1⟩ := s1b_liveHeap_ro hLh1
    obtain ⟨mObj2, _, hRo2, hmO2⟩ := s1b_liveHeap_ro hLh2
    obtain ⟨pfx2, _, hPfx2⟩ := hTc2.2.2.1
    have hPfxEq : pfx1 = pfx2 := sameMem_name_det hRo1 hRo2 hmO1 hmO2 hPfx1 (hNgPfx ▸ hPfx2)
    subst hPfxEq
    refine ⟨pfx1, hPfx2, fun us hlen hok => ?_⟩
    have hC1 := hVal1 us hlen hok
    have hMapTr : ∀ {mp1 mp2 : LkDecodeExprMapData},
        sfSafeExprMapInv (H1, ext1) mp1 → sfSafeExprMapInv (H2, ext2) mp2 →
        mp1.slots = mp2.slots →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap mp2).es, e.state ≠ 0#32 →
          (∀ kE, LiveExprIn H2 e.key kE → LiveExprIn H1 e.key kE) ∧
          (∀ vE, LiveExprIn H2 e.val vE → LiveExprIn H1 e.val vE) ∧
          (∀ vE, LiveExprIn H1 e.val vE → LiveExprIn H2 e.val vE) := by
      intro mp1 mp2 hM1 hM2 hEq e he hst
      obtain ⟨s, hs2, rfl⟩ := List.mem_map.mp he
      have hs1' : s ∈ mp1.slots := hEq.symm ▸ hs2
      have hes1 : mp1.es ≠ 0#64 := fun h0 => by rw [(hM1.1 h0).2.2.1] at hs1'; cases hs1'
      have hes2 : mp2.es ≠ 0#64 := fun h0 => by rw [(hM2.1 h0).2.2.1] at hs2; cases hs2
      have hsSt : s.st = 1#32 := ((hM1.2 hes1).2.2.2.2.2.2.2.2.2.1 s hs1').resolve_left hst
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1' hsSt
      obtain ⟨_, ⟨v2, hv2⟩⟩ := (hM2.2 hes2).2.2.2.2.2.2.2.2.2.2 s hs2 hsSt
      exact ⟨fun kE hk2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hk0 hk2) ▸ hk0,
        fun vE hv2' => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hv0 hv2') ▸ hv0,
        fun vE hv1' => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hv1' hv2) ▸ hv2⟩
    have hPsetTr : ∀ {sp1 sp2 : LkDecodeExprPsetData},
        sfSafeExprPsetInv (H1, ext1) sp1 → sp1.slots = sp2.slots →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset sp2).es, e.state ≠ 0#64 →
          (∀ aE, LiveExprIn H2 e.a aE → LiveExprIn H1 e.a aE) ∧
          (∀ bE, LiveExprIn H2 e.b bE → LiveExprIn H1 e.b bE) := by
      intro sp1 sp2 hP1 hEq e he hst
      obtain ⟨s, hs2, rfl⟩ := List.mem_map.mp he
      have hs1' : s ∈ sp1.slots := hEq.symm ▸ hs2
      have hes1 : sp1.es ≠ 0#64 := fun h0 => by rw [(hP1.1 h0).2.2.1] at hs1'; cases hs1'
      have hsSt : s.st = 1#64 := ((hP1.2 hes1).2.2.2.2.2.2.2.2.2.1 s hs1').resolve_left hst
      obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (hP1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1' hsSt
      exact ⟨fun aE ha2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 ha0 ha2) ▸ ha0,
        fun bE hb2 => (sameMem_expr_det hRo1 hRo2 hmO1 hmO2 hb0 hb2) ▸ hb0⟩
    have hC1' : UnivV2Tc4Part2Meta.v2TcSemCachesValidB budSub env lkenv lps
        (fun i => us.getD i 0) pfx1 pfx1 td2.ngIdx.toNat td2.ngIdx.toNat
        UnivTcCicEnvWpBase.SfFVarStore.empty H1
        (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td2) := by
      unfold UnivV2Tc4Part2BridgeB.v2ModeVTcCachesValidB at hC1
      unfold UnivV2Tc4Part2Meta.v2TcSemCachesValidB UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches
        UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset
        at hC1 ⊢
      rw [← hNgIdx, ← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hs0, ← hs1]; exact hC1
    refine UnivV2Tc4Part2Meta.v2TcSemCachesValidB_transfer ?_ ?_ hC1'
    · intro e he hst; simp only [List.mem_append] at he
      rcases he with (((h0 | h1') | h2') | h3') | h4'
      · exact hMapTr hTc1.2.2.2.1 hTc2.2.2.2.1 hc0 e h0 hst
      · exact hMapTr hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 hc1 e h1' hst
      · exact hMapTr hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 hc2 e h2' hst
      · exact hMapTr hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 hc3 e h3' hst
      · exact hMapTr hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1 hc4 e h4' hst
    · intro e he hst; simp only [List.mem_append] at he
      rcases he with h0 | h1'
      · exact hPsetTr hTc1.2.2.2.2.2.2.2.2.1 hs0 e h0 hst
      · exact hPsetTr hTc1.2.2.2.2.2.2.2.2.2 hs1 e h1' hst

/-! ## 2. Public Zero-TC-Hyp, Zero-`hPreInd` Leaf & Live-Hook `check_decl_hooks` Closures -/

public section

/-- **Full `0`-TC-Hyp, `0`-`hPreInd`, `0`-`hRep` Leaf Closure (`v2IndFull0Tc_adAddIndLeaf`):**
directly discharges `v2IndObsAdAddIndLeaf` (delivering `WFStd3CastB ∧ TrEnvCastB ∧
EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl ∧ VEnvContainsDecl ∧ SfEnvLiveCore`) with
**ZERO `hS1`, ZERO `hS3`, ZERO `hPreInd`, ZERO `hRep`**, ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`,
ZERO `TcLower*InvH`, and ZERO `sfTcCompiledExtEnv`! -/
theorem v2IndFull0Tc_adAddIndLeaf
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ad : CodeSpecEnv) (hΨm : CodeSpecMono Ψ_ad)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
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
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m3 : Mem 64}
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (hEnvOk : v2IndTcEngEnvOk budSub env lkenv) (hMpzB : LkHeapMpzBoundWf H1)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hDeclMeta :
      (∀ lps' np' lkIt', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt'] false →
        tcBound8Expr lkIt'.type = true ∧ lkExprLC lkIt'.type ∧
        (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps' (fun i => us.getD i 0) lkIt'.type) ∧
        (∀ c ∈ lkIt'.ctors, tcBound8Expr c.type = true ∧ v2ObsExprNoLet c.type = true) ∧
        ((match vNameRootStr (lkNameToVName lkIt'.name) with
          | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
         lkNameToVName lkIt'.name ≠ vNameQuot ∧ lkNameToVName lkIt'.name ≠ vNameQuotMk ∧
         lkNameToVName lkIt'.name ≠ vNameQuotLift ∧ lkNameToVName lkIt'.name ≠ vNameQuotInd)) ∧
      (∀ (lps' : List LkName) (lkIt' : LkInductiveType) (params indices : List VExpr)
          (resLvl : VLevel),
        LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt'] false →
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices resLvl
          (v2Obs_okInd1 lps') →
        TrExprS env lkenv lps' .empty lkIt'.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) →
        V2IndObsHookGuard env lkenv lps' params.length lkIt' →
        v2ObsExprNoLet lkIt'.type = true ∧
        v2IndSemNotLitName lkIt'.name = true ∧
        (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
          vCtors.map VInductCtor.name = lkIt'.ctors.map (fun c => lkNameToVName c.name) →
          let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
          let vd : VInductDecl :=
            { uvars := lps'.length, params := params, types := [vIt], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          V2IndObsCanonHooksOk env vd) ∧
        (∀ c ∈ lkIt'.ctors, v2IndSemLeadForallDomsEqv params.length lkIt'.type c.type = true) ∧
        (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
        (∀ (isKB hasLEB : Bool),
          let vIt0 : VInductType := ⟨lkNameToVName lkIt'.name, indices, []⟩
          let vd0 : VInductDecl :=
            { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          (∀ c ∈ lkIt'.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
            LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
              (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type) ∧
          (∀ parFids : List LkName, parFids.length = params.length →
            f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
              (vd0.addIndTypes env)
              (lkenv.setConst (.axInfo ⟨⟨lkIt'.name, lps', lkIt'.type⟩, false⟩))
              lps' parFids vd0 lkIt'))))
    (hLeFlag : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (okInd : List Nat → Prop)
        (isRecB isImpredB hasProjsB isNotZeroB : Bool),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt], level := resLvl
        , largeElim := lkIt.hasLargeElim, isK := lkIt.isK }
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB lkIt.isK hasProjsB lkIt.hasEta
        lkIt.hasLargeElim isNotZeroB →
      v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl vCtors
        okInd isRecB isImpredB lkIt.isK hasProjsB lkIt.hasLargeElim →
      (lkIt.hasLargeElim = true → lkIt.hasEta = false ∨ resLvl.IsZero ∨ resLvl.IsNotZero) ∧
      (lkIt.hasLargeElim = false → ¬ vd.CanLargeElim))
    (hTdCache : ∀ lps' np' lkIt',
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt'] false →
      v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed_i H1 td_i)
    (hTdNgOk : ∃ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td_i.ngIdx.toNat) :
    v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
      cCap oCap lps np tys isU budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 extCO
      ex_i hBag_i rest_i ed_i td_i mH_i m3 := by
  intro hrt hCtxNe _ hOps48 _ _ _ _ hDecl hRootD hEnv1 hTc1 hInv1 hRef1 hLoop1 hSpCO hm3
  obtain ⟨F_l, hCore3⟩ := hLoop1.2.2.2.2.2
  have hCore3' : (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envRaw lkenv ⋆ F_l) m3 := by
    fperm [UnivAddDeclIndWpBase.SfLiveEnvCore, lkConcreteHeapDen] hCore3
  have hV2 : v2HeapInv H1
      (bagAdd td_i.bag (bagAdd ed_i.bag (bagAdd ex_i (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1
  have hDeclR : HeapReach H1 (rcSupp (bagAdd ex_i (bagAdd hBag_i rest_i))) dP :=
    TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)
  have hSpCO' : v2ExtFramedSplit extCO 0#64 stRaw envRaw ed_i td_i
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       (Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) :=
    fun q c hq => (hSpCO q c hq).imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id
      (fun h => h.imp id (fun hF mF hmF => hF mF (by fperm hmF))))))
  have hBase := sfV2KissatMv_align_to_indEntryInv hrt hCtxNe hOps48 hEnv1 hTc1 hRef1 hDecl hDeclR
    hV2 hSpCO' (by fperm hm3) hCore3' hMpzB
    (fun lps' np' lkIt h => let ⟨a, b, _⟩ := hIndGuard lps' np' lkIt h; ⟨a, b⟩)
  have hLh1 : LkLiveHeapInv rt H1 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hV2.1.2.2.2.2.2.1
  have hSlot1 := v2ObsWire_envSlotsMatch_of_reflects hEnv1.1 hV2.1.1 hRef1
  obtain ⟨tdPfx1, hTdPfx1, hNg1⟩ := hTdNgOk
  have hEntry : V2IndObsWireEntryInv env lkenv ctxRaw rt 0#64 envRaw dP (opsRaw + 48#64)
      (.inductDecl lps np tys isU) m3 :=
    ⟨hBase, fun lps' np' lkIt h => (hIndGuard lps' np' lkIt h).2.2,
     fun H0 ext0 ed0 R_ed hLh0 hEnv0 hEd0 =>
       ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh1 hLh0 hEnv1.1 hEnv0
          (R1 := LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
            td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
            lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
            lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
            Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
          (by fperm hm3) hEd0 hSlot1,
        f0t_envMetaMatch_of_liveMem (H1 := H1) (F_l := LkLiveHeapInvCore rt H1 ⋆ F_l)
          (by fperm hCore3') hEnv0 hEd0⟩,
     fun stRaw0 H0 ext0 td0 R_td R_c hCell0 hLh0 _ hTd0 tdPfxNm hNm0 => by
       have hEqSt : stRaw0 = stRaw := Option.some.inj ((loadVal_cell64 hCell0).symm.trans
         (loadVal_cell64 (by unfold lkSfCtxMem at hm3; fperm hm3)))
       subst hEqSt
       have hNgEq := v2ObsWire_mem_tdNgPfx_eq
         (R1 := LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
           ed_i.mem (H1, extCO) envRaw ⋆
           lkSfCtxMem ctxRaw stRaw0 (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
         (by fperm hm3) hTd0
       exact (v2ObsWire_liveHeapInv_name_det hLh0 hLh1 hNm0 (hNgEq ▸ hTdPfx1)) ▸ hNg1.1⟩
  have hS1Ready0 : ∀ stRaw0 H0 ext0 ed0 td0 R_c R_e R_t,
      (cell64 ctxRaw stRaw0 ⋆ R_c) m3 →
      LkLiveHeapInv rt H0 m3 → sfSafeEnvInv (H0, ext0) envRaw ed0 →
      sfSafeTcInv (H0, ext0) stRaw0 envRaw td0 →
      (ed0.mem (H0, ext0) envRaw ⋆ R_e) m3 →
      (td0.mem (H0, ext0) stRaw0 rt 0#64 envRaw ⋆ R_t) m3 →
      (∀ lps' np' lkIt', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt'] false →
        v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed0 H0 td0) ∧
      ∃ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm ∧
        v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat := by
    intro stRaw0 H0 ext0 ed0 td0 R_c R_e R_t hCell0 hLh0 hEnv0 hTc0 hEd0 hTd0
    have hEqSt : stRaw0 = stRaw := Option.some.inj ((loadVal_cell64 hCell0).symm.trans
      (loadVal_cell64 (by unfold lkSfCtxMem at hm3; fperm hm3)))
    subst hEqSt
    have hEd1Mem : (ed_i.mem (H1, extCO) envRaw ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
         td_i.mem (H1, extCO) stRaw0 rt 0#64 envRaw ⋆
         lkSfCtxMem ctxRaw stRaw0 (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)))
        m3 := by fperm hm3
    have hTd1Mem : (td_i.mem (H1, extCO) stRaw0 rt 0#64 envRaw ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, extCO) envRaw ⋆
         lkSfCtxMem ctxRaw stRaw0 (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)))
        m3 := by fperm hm3
    obtain ⟨hNgPfxEq, hNgIdxEq, _, _, _, _, _, _, _⟩ := s1b_sameMem_td_eq hTc1.1 hTc0 hTd1Mem hTd0
    obtain ⟨pfx0, _, hPfx0⟩ := hTc0.2.2.1
    have hPfxEq : tdPfx1 = pfx0 :=
      v2ObsWire_liveHeapInv_name_det hLh1 hLh0 hTdPfx1 (hNgPfxEq ▸ hPfx0)
    exact ⟨fun lps' np' lkIt' hEq =>
        f0t_s1CacheReady_transfer hLh1 hLh0 hEnv1.1 hEnv0 hTc1.1 hTc0 hEd1Mem hEd0 hTd1Mem hTd0
          (hTdCache lps' np' lkIt' hEq),
      pfx0, hPfx0, hPfxEq ▸ hNgIdxEq ▸ hNg1⟩
  have hExt := v2IndFull0Tc_ad_add_inductive_extract (X := fun _ _ _ _ => False) deps apiPlain
    hL2Sub ro hL1Ro hB128 hL1Wf hSemM hSemA hMonoSemAt S hLoop1.2.1 hLoop1.2.2.1 hEnvOk hDeclMeta
    hS1Ready0 hEntry
  refine hΨm _ _ _ _ _ _ _ (hΨAI _ m3 _ (fun _ _ _ _ => False) hExt) ?_
  rintro ⟨rc, ⟨⟩⟩ m4 hEx4 hrc0
  obtain ⟨vd, okInd, lkenv', hOut, hMatch,
    ⟨lps', lkIt', params, indices, resLvl, vCtors, isRecB, isImpredB, hasProjsB, isNotZeroB,
      hDeclEq, hVdEq, h1Chk, hTr, h2Chk, h3Chk⟩,
    H4, F4, hCore4⟩ := hEx4 hrc0
  subst hVdEq
  have hRep := v2LiveCore_canLargeElim_iff_of_stage23
    (vIt := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩)
    (vd := { uvars := lps'.length, params := params
           , types := [⟨lkNameToVName lkIt'.name, indices, vCtors⟩], level := resLvl
           , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK })
    rfl rfl rfl h2Chk h3Chk
    (hLeFlag lps' lkIt' params indices resLvl vCtors okInd isRecB isImpredB hasProjsB isNotZeroB
      hDeclEq h1Chk hTr h2Chk h3Chk)
  obtain ⟨budSub', bud', oc', env', hwf', htr', hal', hle', hLkC, hVC⟩ :=
    sfV2Capstone_indExtract_to_wfStd3_declContains hOut hRep (hMatch lps np tys isU rfl).2
  exact ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf', htr', hal', hle', hLkC, hVC, hCore4⟩

/-- **Full `0`-TC-Hyp, `0`-`hPreInd`, `0`-`hRep` Live-Hook `lk_sf_v2_check_decl_hooks` Closure
(`v2IndFull0Tc_checkDeclHooks_ind`):**
connects `v2IndFull0Tc_adAddIndLeaf` directly into compiled LIVE Kissat Mode-V
(`hooks = blk + 400#64 ≠ 0#64`) `lk_sf_v2_check_decl_hooks` (`.inductDecl`) with **ZERO `hS1`,
ZERO `hS3`, ZERO `hPreInd`, ZERO `hRep`!** -/
theorem v2IndFull0Tc_checkDeclHooks_ind
    {L1Mod L2PlainMod : Module} {semL2 semL2Plain : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hL1RoMod : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP128 : minFloorP + sfTcSoundBudgetC 0 * (128 + 1) * stepCostP ≤ maxBP)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAtP : ∀ {k'}, k' ≤ maxBP → ∀ g a b xs m P Q E,
      semAtP (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAtP (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0) ∧
      (∀ xs mx Px Xx,
        sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
          [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (hEnvOk : v2IndTcEngEnvOk budSub env lkenv)
    (hGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hDeclMeta :
      (∀ lps' np' lkIt', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt'] false →
        tcBound8Expr lkIt'.type = true ∧ lkExprLC lkIt'.type ∧
        (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps' (fun i => us.getD i 0) lkIt'.type) ∧
        (∀ c ∈ lkIt'.ctors, tcBound8Expr c.type = true ∧ v2ObsExprNoLet c.type = true) ∧
        ((match vNameRootStr (lkNameToVName lkIt'.name) with
          | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
         lkNameToVName lkIt'.name ≠ vNameQuot ∧ lkNameToVName lkIt'.name ≠ vNameQuotMk ∧
         lkNameToVName lkIt'.name ≠ vNameQuotLift ∧ lkNameToVName lkIt'.name ≠ vNameQuotInd)) ∧
      (∀ (lps' : List LkName) (lkIt' : LkInductiveType) (params indices : List VExpr)
          (resLvl : VLevel),
        LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt'] false →
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices resLvl
          (v2Obs_okInd1 lps') →
        TrExprS env lkenv lps' .empty lkIt'.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) →
        V2IndObsHookGuard env lkenv lps' params.length lkIt' →
        v2ObsExprNoLet lkIt'.type = true ∧
        v2IndSemNotLitName lkIt'.name = true ∧
        (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
          vCtors.map VInductCtor.name = lkIt'.ctors.map (fun c => lkNameToVName c.name) →
          let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
          let vd : VInductDecl :=
            { uvars := lps'.length, params := params, types := [vIt], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          V2IndObsCanonHooksOk env vd) ∧
        (∀ c ∈ lkIt'.ctors, v2IndSemLeadForallDomsEqv params.length lkIt'.type c.type = true) ∧
        (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
        (∀ (isKB hasLEB : Bool),
          let vIt0 : VInductType := ⟨lkNameToVName lkIt'.name, indices, []⟩
          let vd0 : VInductDecl :=
            { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          (∀ c ∈ lkIt'.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
            LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
              (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type) ∧
          (∀ parFids : List LkName, parFids.length = params.length →
            f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
              (vd0.addIndTypes env)
              (lkenv.setConst (.axInfo ⟨⟨lkIt'.name, lps', lkIt'.type⟩, false⟩))
              lps' parFids vd0 lkIt'))))
    (hLeFlag : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (okInd : List Nat → Prop)
        (isRecB isImpredB hasProjsB isNotZeroB : Bool),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt], level := resLvl
        , largeElim := lkIt.hasLargeElim, isK := lkIt.isK }
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB lkIt.isK hasProjsB lkIt.hasEta
        lkIt.hasLargeElim isNotZeroB →
      v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl vCtors
        okInd isRecB isImpredB lkIt.isK hasProjsB lkIt.hasLargeElim →
      (lkIt.hasLargeElim = true → lkIt.hasEta = false ∨ resLvl.IsZero ∨ resLvl.IsNotZero) ∧
      (lkIt.hasLargeElim = false → ¬ vd.CanLargeElim))
    (hAt : ∀ {ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {cCap oCap : Nat}
        {H1 : LkHeapMap} {m3 : Mem 64},
      rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
      pAI ≠ 0#64 → dP ≠ 0#64 → lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclStd3GateOk H1 ed_i (.inductDecl lps np tys isU) →
      LiveDeclIn H1 dP (.inductDecl lps np tys isU) → 0 < rest_i dP →
      v2AlignEnvInv (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) envRaw ed_i →
      v2AlignTcInv (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) stRaw envRaw td_i →
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      LkEnvDataReflectsLkEnv H1 ed_i lkenv →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 m3 →
      v2ExtFramedSplit ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) 0#64 stRaw envRaw ed_i td_i
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) ⋆
        ed_i.mem (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) envRaw ⋆
        td_i.mem (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 →
      LkHeapMpzBoundWf H1 ∧
      (∀ lps' np' lkIt', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt'] false →
        v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed_i H1 td_i) ∧
      ∃ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm ∧
        v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td_i.ngIdx.toNat)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP (.inductDecl lps np tys isU)) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hL : SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
        Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m' => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
          VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
          (SfEnvLiveCore rt H' envRaw lkenv' ⋆ F') m')
      (fun _ _ _ _ => False) := by
  have hΨm : CodeSpecMono Ψ_ad := fun p a b xs mx P Q h hImp =>
    hΨAdM p a b xs mx P Q _ _ h hImp (fun _ _ _ _ hx => hx)
  refine v2IndObs_checkDeclHooks_ind_of_leaf api ro Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd
    hΨAdM hΨAdA hM0 hB (fun hRo => let ⟨a, b, _⟩ := hAdRo hRo; ⟨a, b⟩) hAdOps
    (fun {ctxRaw opsRaw pChk pES pIP pDE pAI cCap oCap H1 m3} h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        h11 h12 h13 h14 h15 h16 h17 => by
      obtain ⟨hMpz, hCache, hNg⟩ := hAt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      exact v2IndFull0Tc_adAddIndLeaf deps apiPlain hL2Sub ro Ψ_ad hΨm hL1RoMod hBP128 hL1Wf
        hSemM hSemA hMonoSemAtP (hAdRo h7).2.2 S hEnvOk hMpz hGuard hDeclMeta hLeFlag hCache hNg
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17)
    hrt hne hld hrtD hE hT hI hCl hBlk hSp hL hm

end

/-! ## 3. Reusable 10-Inductive `hDeclMeta` & `f0PosWhnfAllFields` Dischargers -/

private theorem f0t_foldl_fix {α β : Type} {f : α → β → α} {a : α}
    (hfix : ∀ b, f a b = a) : ∀ (bs : List β), List.foldl f a bs = a
  | [] => rfl
  | b :: bs => by simp only [List.foldl, hfix b]; exact f0t_foldl_fix hfix bs

private theorem f0t_posWhnf_fvar {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps parFids : List LkName} {vd0 : VInductDecl} {fid : LkName} {fi0 : Nat} :
    v2IndFull0TcPosWhnfOk budInd envInd lkenvTmp lps parFids vd0 (.fvar fid) fi0 := by
  intro k Δ curE curV wV u hHd ⟨fids, _, hEq⟩
  rw [f0t_foldl_fix (fun _ => rfl)] at hEq
  subst hEq; rcases hHd with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

private theorem f0t_posWhnf_myNat {isKB hasLEB : Bool} {parFids : List LkName}
    (hPfL : parFids.length = 0) :
    let vIt0 : VInductType := ⟨lkNameToVName v2IndTcEngMyNatLkIt.name, [], []⟩
    let vd0 : VInductDecl :=
      { uvars := 0, params := [], types := [vIt0], level := .succ .zero
      , largeElim := hasLEB, isK := isKB }
    f0PosWhnfAllFields (addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 []))
      (vd0.addIndTypes Spec.VEnv.empty)
      (({} : LkEnv).setConst (.axInfo ⟨⟨v2IndTcEngMyNatLkIt.name, [], v2IndTcEngMyNatLkIt.type⟩,
        false⟩)) [] parFids vd0 v2IndTcEngMyNatLkIt := by
  intro vIt0 vd0 c hc fi fids un domE bdE bi hfi hFold
  have hNil : parFids = [] := List.eq_nil_of_length_eq_zero hPfL; subst hNil
  simp only [v2IndTcEngMyNatLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · dsimp only [s3PlanPeelParams] at hFold
    rw [f0t_foldl_fix (fun _ => rfl)] at hFold; cases hFold
  · dsimp only [s3PlanPeelParams] at hFold
    cases fids with
    | nil =>
      dsimp only [List.foldl] at hFold; injection hFold with _ hDomEq _ _; subst hDomEq
      intro k Δ curE curV wV u hHd ⟨fs, _, hCurEq⟩ hCtx _ hTr hEq
      rw [f0t_foldl_fix (fun _ => rfl)] at hCurEq
      subst hCurEq
      cases hTr with
      | const hLs =>
        simp [lkLevelsToVLevels] at hLs; subst hLs
        refine ⟨fun A B hW => ?_, fun _ => Or.inr (by
          simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
            VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
            VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
            VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vd0, vIt0, v2IndTcEngMyNatLkIt])⟩
        subst hW
        exact v2IndFull0Tc_indApp_ne_forallE boundedHierarchy8
          (v2ni_empty boundedHierarchy8 VBudget.empty)
          (budInd := addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 []))
          (name := lkNameToVName (lkStrName1 "MyNat")) (uvars := 0) (tele := [])
          (resLvl := .succ .zero) rfl ⟨trivial, trivial⟩ rfl
          (fun _ _ _ hc => by simp [Spec.VEnv.empty] at hc) (fun _ _ hd => False.elim hd)
          (fun us hl _ => ⟨.succ (.succ .zero), trivial, by simp [VLevel.eval],
            IsDefEqB.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])⟩)
          (fun _ hi => absurd hi (Nat.not_lt_zero _)) (args := []) (ls := []) rfl rfl
          (fun _ h => False.elim (List.not_mem_nil h))
          (by simp [addIndTypesBudget, VInductDecl.indNames, vd0, vIt0, v2Obs_okInd1,
                v2IndTcEngMyNatLkIt])
          (by simp [VLevel.inst, VLevel.eval]) hCtx hEq
    | cons _ tl =>
      dsimp only [List.foldl, LkExpr.instantiatePure] at hFold
      rw [f0t_foldl_fix (fun _ => rfl)] at hFold; cases hFold

private theorem f0t_posWhnf_myList {isKB hasLEB : Bool} {parFids : List LkName}
    (hPfL : parFids.length = 1) :
    let uNm := lkStrName1 "u"
    let vIt0 : VInductType := ⟨lkNameToVName v2IndTcEngMyListLkIt.name, [], []⟩
    let vd0 : VInductDecl :=
      { uvars := 1, params := [.sort (.succ (.param 0))], types := [vIt0]
      , level := .succ (.param 0), largeElim := hasLEB, isK := isKB }
    f0PosWhnfAllFields (addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 [uNm]))
      (vd0.addIndTypes Spec.VEnv.empty)
      (({} : LkEnv).setConst (.axInfo ⟨⟨v2IndTcEngMyListLkIt.name, [uNm],
        v2IndTcEngMyListLkIt.type⟩, false⟩)) [uNm] parFids vd0 v2IndTcEngMyListLkIt := by
  intro uNm vIt0 vd0 c hc fi fids un domE bdE bi hfi hFold
  cases parFids with
  | nil => simp at hPfL
  | cons p0 rest =>
    cases rest with
    | cons _ _ => simp at hPfL
    | nil =>
      simp only [v2IndTcEngMyListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · -- `nil`: after peeling 1 param, body is `.app (.const MyList [lu]) (.fvar p0)` (no Pi!)
        have hP : s3PlanPeelParams [p0] (LkExpr.forallE (lkStrName1 "α")
            (.sort (.succ (.param uNm)))
            (.app (.const (lkStrName1 "MyList") [.param uNm]) (.bvar 0)) .implicit) =
            .app (.const (lkStrName1 "MyList") [.param uNm]) (.fvar p0) := by
          simp [s3PlanPeelParams, LkExpr.instantiatePure]
        rw [hP, f0t_foldl_fix (fun _ => rfl)] at hFold; cases hFold
      · -- `cons`: after peeling 1 param, 2 fields: fi=0 has `.fvar p0`, fi=1 has `MyList p0`!
        have hP : s3PlanPeelParams [p0] (LkExpr.forallE (lkStrName1 "α")
            (.sort (.succ (.param uNm)))
            (LkExpr.forallE (lkStrName1 "hd") (.bvar 0)
              (LkExpr.forallE (lkStrName1 "tl")
                (.app (.const (lkStrName1 "MyList") [.param uNm]) (.bvar 1))
                (.app (.const (lkStrName1 "MyList") [.param uNm]) (.bvar 2)) .default) .default)
            .implicit) =
            LkExpr.forallE (lkStrName1 "hd") (.fvar p0)
              (LkExpr.forallE (lkStrName1 "tl")
                (.app (.const (lkStrName1 "MyList") [.param uNm]) (.fvar p0))
                (.app (.const (lkStrName1 "MyList") [.param uNm]) (.fvar p0)) .default)
              .default := by
          simp [s3PlanPeelParams, LkExpr.instantiatePure, LkExpr.liftLooseBVarsPure]
        rw [hP] at hFold
        cases fids with
        | nil =>
          dsimp only [List.foldl] at hFold; injection hFold with _ hDomEq _ _; subst hDomEq
          exact f0t_posWhnf_fvar
        | cons f0 fids1 =>
          dsimp only [List.foldl] at hFold
          have hInst1 : (LkExpr.forallE (lkStrName1 "tl")
              (.app (.const (lkStrName1 "MyList") [.param uNm]) (.fvar p0))
              (.app (.const (lkStrName1 "MyList") [.param uNm]) (.fvar p0))
              .default).instantiatePure 0 [.fvar f0] false =
              LkExpr.forallE (lkStrName1 "tl")
                (.app (.const (lkStrName1 "MyList") [.param uNm]) (.fvar p0))
                (.app (.const (lkStrName1 "MyList") [.param uNm]) (.fvar p0)) .default := by
            simp [LkExpr.instantiatePure]
          rw [hInst1] at hFold
          cases fids1 with
          | nil =>
            dsimp only [List.foldl] at hFold; injection hFold with _ hDomEq _ _; subst hDomEq
            have hFi1 : fi = 1 := by simp at hfi; omega
            subst hFi1
            intro k Δ curE curV wV u hHd ⟨fs, _, hCurEq⟩ hCtx hParLu hTr hEq
            rw [f0t_foldl_fix (fun _ => rfl)] at hCurEq
            subst hCurEq
            cases hTr with
            | app hTrFn hTrArg =>
              cases hTrFn with
              | const hLs =>
                cases hTrArg with
                | fvar hLu =>
                  have hLsEq : lkLevelsToVLevels [uNm] [.param uNm] = some [.param 0] := by
                    simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
                  rw [hLsEq] at hLs; injection hLs with hEqL; subst hEqL
                  have hP0 := hParLu 0 (by simp [vd0]) (by simp)
                  simp only [vd0, List.getElem_cons_zero, List.length_cons, List.length_nil,
                    Nat.sub_self, Nat.add_zero] at hP0
                  rw [hP0] at hLu; injection hLu with hArgEq; subst hArgEq
                  refine ⟨fun A B hW => ?_, fun _ => Or.inr (by
                    simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
                      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
                      VInductDecl.findIndIdx.go, VInductDecl.indLvls, VInductDecl.numParams,
                      VLevel.params, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
                      VExpr.bvars, vd0, vIt0, v2IndTcEngMyListLkIt])⟩
                  subst hW
                  have hTyWF : (VExpr.foralls [.sort (.succ (.param 0))]
                      (.sort (.succ (.param 0)))).WF 1 0 :=
                    ⟨⟨by simp [VExpr.LevelWF, VLevel.WF], by simp [VExpr.LevelWF, VLevel.WF]⟩,
                     ⟨trivial, trivial⟩⟩
                  exact v2IndFull0Tc_indApp_ne_forallE boundedHierarchy8
                    (v2ni_empty boundedHierarchy8 VBudget.empty)
                    (budInd := addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 [uNm]))
                    (name := lkNameToVName (lkStrName1 "MyList")) (uvars := 1)
                    (tele := [.sort (.succ (.param 0))]) (resLvl := .succ (.param 0))
                    (U := 1) (v := fun i => (List.replicate [uNm].length 1).getD i 0)
                    rfl hTyWF rfl
                    (fun _ _ _ hc => by simp [Spec.VEnv.empty] at hc) (fun _ _ hd => False.elim hd)
                    (fun us hl hok => by
                      simp only [addIndTypesBudget, VInductDecl.indNames, vd0, vIt0,
                        v2IndTcEngMyListLkIt, List.map_cons, List.map_nil, List.contains_cons,
                        List.contains_nil, Bool.or_false, beq_self_eq_true, ↓reduceIte] at hok
                      have hUs : us = [1] := hok; subst hUs
                      refine ⟨.imax (.succ (.succ (.param 0))) (.succ (.succ (.param 0))),
                        ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, by simp [VLevel.eval], ?_⟩
                      have h1 : HasTypeB (fun j => j ≤ 8) VBudget.empty Spec.VEnv.empty 1
                          (fun i => ([1] : List Nat).getD i 0) [] (.sort (.succ (.param 0)))
                          (.sort (.succ (.succ (.param 0)))) :=
                        IsDefEqB.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
                          (by simp [VLevel.eval])
                      have h2 : HasTypeB (fun j => j ≤ 8) VBudget.empty Spec.VEnv.empty 1
                          (fun i => ([1] : List Nat).getD i 0) [.sort (.succ (.param 0))]
                          (.sort (.succ (.param 0))) (.sort (.succ (.succ (.param 0)))) :=
                        IsDefEqB.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
                          (by simp [VLevel.eval])
                      exact IsDefEqB.forallEDF (by simp [VLevel.eval])
                        (by simp [VLevel.eval]) h1 h2)
                    (fun i hi => by have hi0 : i = 0 := (by omega); subst hi0; simp)
                    (args := [.bvar (1 + k)]) (ls := [.param 0]) rfl rfl
                    (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact Nat.zero_lt_one)
                    (by simp [addIndTypesBudget, VInductDecl.indNames, vd0, vIt0,
                          v2IndTcEngMyListLkIt, v2Obs_okInd1, VLevel.eval])
                    (by simp [VLevel.inst, VLevel.eval])
                    (by simpa [VInductDecl.addIndTypes, VInductDecl.indTypeExpr, vd0, vIt0,
                          v2IndTcEngMyListLkIt] using hCtx)
                    (by simpa [VInductDecl.addIndTypes, VInductDecl.indTypeExpr, vd0, vIt0,
                          v2IndTcEngMyListLkIt, VExpr.apps] using hEq)
          | cons f1 fids2 =>
            dsimp only [List.foldl] at hFold
            have hInst2 : (LkExpr.app (.const (lkStrName1 "MyList") [.param uNm])
                (.fvar p0)).instantiatePure 0 [.fvar f1] false =
                .app (.const (lkStrName1 "MyList") [.param uNm]) (.fvar p0) := by
              simp [LkExpr.instantiatePure]
            rw [hInst2, f0t_foldl_fix (fun _ => rfl)] at hFold
            cases hFold

private theorem f0t_noSh (lkIt : LkInductiveType)
    (h : decide (∀ nm ∈ UnivAddDeclIndWpBase.lkStdHookNames,
      nm ∉ UnivAddDeclIndWpBase.lkInductDeclaredNames [lkIt]) = true) :
    LkInductNoHookShadow [lkIt] := by
  unfold LkInductNoHookShadow; exact of_decide_eq_true h

private theorem f0t_tcQuot_str1 (s : String) (ls : List LkLevel)
    (hne : s.toUTF8.toList ≠ "Quot".toUTF8.toList) :
    UnivV2TcTriadCloseInv.tcQuotConstArityOk (lkStrName1 s) ls = true := by
  have h1 : (lkStrName1 s == lkStrName1 "Quot") = false :=
    beq_false_of_ne fun h => hne (by unfold lkStrName1 at h; injection h)
  have h2 : (lkStrName1 s == lkStrName2 "Quot" "mk") = false :=
    beq_false_of_ne fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h0; cases h0
  have h3 : (lkStrName1 s == lkStrName2 "Quot" "ind") = false :=
    beq_false_of_ne fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h0; cases h0
  have h4 : (lkStrName1 s == lkStrName2 "Quot" "lift") = false :=
    beq_false_of_ne fun h => by unfold lkStrName1 lkStrName2 at h; injection h with h0; cases h0
  simp [UnivV2TcTriadCloseInv.tcQuotConstArityOk, h1, h2, h3, h4]

private theorem f0t_noShRoot (s : String)
    (h1 : decide (s.toUTF8.toList ∉ v2TcKernelHookRoots) = true)
    (h2 : decide (s.toUTF8.toList ≠ "Quot".toUTF8.toList) = true) :
    (match vNameRootStr (lkNameToVName (lkStrName1 s)) with
     | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
    lkNameToVName (lkStrName1 s) ≠ vNameQuot ∧ lkNameToVName (lkStrName1 s) ≠ vNameQuotMk ∧
    lkNameToVName (lkStrName1 s) ≠ vNameQuotLift ∧ lkNameToVName (lkStrName1 s) ≠ vNameQuotInd :=
  ⟨(by dsimp only [lkStrName1, lkNameToVName, vNameRootStr]; exact of_decide_eq_true h1),
   (fun h => of_decide_eq_true h2 (by unfold lkStrName1 lkNameToVName vNameQuot at h; injection h)),
   (fun h => by unfold lkStrName1 lkNameToVName vNameQuotMk at h; cases h),
   (fun h => by unfold lkStrName1 lkNameToVName vNameQuotLift at h; cases h),
   (fun h => by unfold lkStrName1 lkNameToVName vNameQuotInd at h; cases h)⟩

private theorem f0t_tr_sort_inv {lps : List LkName} {uE : LkLevel} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty (.sort uE)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params = [] ∧ indices = [] ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | cons _ _ => rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr; cases hTr
  | nil =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_nil] at hTr
    cases hTr with
    | sort h1 =>
      rw [hu] at h1; injection h1 with hEq
      exact ⟨(List.append_eq_nil_iff.mp hpi).1, (List.append_eq_nil_iff.mp hpi).2, hEq.symm⟩

private theorem f0t_tr_pi1_inv {lps : List LkName} {un : LkName} {dE : LkExpr} {uE : LkLevel}
    {bi : LkBinderInfo} {uV : VLevel} {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty (.forallE un dE (.sort uE) bi)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params.length ≤ 1 ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons _ xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB =>
      cases xs with
      | cons _ _ => simp only [List.foldr_cons] at hB; cases hB
      | nil =>
        simp only [List.foldr_nil] at hB
        cases hB with
        | sort h1 =>
          rw [hu] at h1; injection h1 with hEq
          have hLen : (params ++ indices).length = 1 := by rw [hpi]; rfl
          rw [List.length_append] at hLen; exact ⟨by omega, hEq.symm⟩

private theorem f0t_tr_pi2_inv {lps : List LkName} {un1 un2 : LkName} {d1 d2 : LkExpr}
    {uE : LkLevel} {bi1 bi2 : LkBinderInfo} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty
      (.forallE un1 d1 (.forallE un2 d2 (.sort uE) bi2) bi1)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params.length ≤ 2 ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons _ xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB1 =>
      cases xs with
      | nil => simp only [List.foldr_nil] at hB1; cases hB1
      | cons _ ys =>
        simp only [List.foldr_cons] at hB1
        cases hB1 with
        | forallE _ hB2 =>
          cases ys with
          | cons _ _ => simp only [List.foldr_cons] at hB2; cases hB2
          | nil =>
            simp only [List.foldr_nil] at hB2
            cases hB2 with
            | sort h1 =>
              rw [hu] at h1; injection h1 with hEq
              have hLen : (params ++ indices).length = 2 := by rw [hpi]; rfl
              rw [List.length_append] at hLen; exact ⟨by omega, hEq.symm⟩

private theorem f0t_tr_pi3_inv {lps : List LkName} {un1 un2 un3 : LkName} {d1 d2 d3 : LkExpr}
    {uE : LkLevel} {bi1 bi2 bi3 : LkBinderInfo} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty
      (.forallE un1 d1 (.forallE un2 d2 (.forallE un3 d3 (.sort uE) bi3) bi2) bi1)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons _ xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB1 =>
      cases xs with
      | nil => simp only [List.foldr_nil] at hB1; cases hB1
      | cons _ ys =>
        simp only [List.foldr_cons] at hB1
        cases hB1 with
        | forallE _ hB2 =>
          cases ys with
          | nil => simp only [List.foldr_nil] at hB2; cases hB2
          | cons _ zs =>
            simp only [List.foldr_cons] at hB2
            cases hB2 with
            | forallE _ hB3 =>
              cases zs with
              | cons _ _ => simp only [List.foldr_cons] at hB3; cases hB3
              | nil =>
                simp only [List.foldr_nil] at hB3
                cases hB3 with
                | sort h1 => rw [hu] at h1; injection h1 with hEq; exact hEq.symm

private theorem f0t_selfConst {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {isKB hasLEB : Bool} {us : List Nat} (hus : us.length = lps.length) (hok : okInd us)
    (hNd : lps.Nodup) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget VBudget.empty vd0 okInd)
      (vd0.addIndTypes Spec.VEnv.empty) lps (fun i => us.getD i 0)
      (.const lkIt.name (lps.map LkLevel.param)) := by
  intro vIt0 vd0 us' hus' _
  have hPar := v2Obs_lkLevelsToVLevels_params hNd
  rw [hPar] at hus'; injection hus' with hEq; subst hEq
  have hMap : (VLevel.params lps.length).map (VLevel.eval fun i => us.getD i 0) = us := by
    apply List.ext_getElem (by simp [VLevel.params, hus])
    intro i hi1 hi2
    simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [hMap]
  simp only [addIndTypesBudget, VInductDecl.indNames, vd0, vIt0, List.map_cons, List.map_nil,
    List.contains_cons, List.contains_nil, Bool.or_false, beq_self_eq_true, ↓reduceIte]
  exact hok

public section

/-- Reusable `hDeclMeta` package on empty `(VBudget.empty, Spec.VEnv.empty, {})` for any `declV`,
shared by both the arch-free witness and the X64 witness! -/
@[expose] def v2IndFull0TcEmptyDeclMeta (declV : LkDecl) : Prop :=
  (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
    tcBound8Expr lkIt'.type = true ∧ lkExprLC lkIt'.type ∧
    (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty lps'
        (fun i => us.getD i 0) lkIt'.type) ∧
    (∀ c ∈ lkIt'.ctors, tcBound8Expr c.type = true ∧ v2ObsExprNoLet c.type = true) ∧
    ((match vNameRootStr (lkNameToVName lkIt'.name) with
      | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
     lkNameToVName lkIt'.name ≠ vNameQuot ∧ lkNameToVName lkIt'.name ≠ vNameQuotMk ∧
     lkNameToVName lkIt'.name ≠ vNameQuotLift ∧ lkNameToVName lkIt'.name ≠ vNameQuotInd)) ∧
  (∀ (lps' : List LkName) (lkIt' : LkInductiveType) (params indices : List VExpr)
      (resLvl : VLevel),
    declV = .inductDecl lps' params.length [lkIt'] false →
    v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps' lkIt'
      params indices resLvl (v2Obs_okInd1 lps') →
    TrExprS Spec.VEnv.empty ({} : LkEnv) lps' .empty lkIt'.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)) →
    V2IndObsHookGuard Spec.VEnv.empty ({} : LkEnv) lps' params.length lkIt' →
    v2ObsExprNoLet lkIt'.type = true ∧
    v2IndSemNotLitName lkIt'.name = true ∧
    (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
      vCtors.map VInductCtor.name = lkIt'.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk Spec.VEnv.empty vd) ∧
    (∀ c ∈ lkIt'.ctors, v2IndSemLeadForallDomsEqv params.length lkIt'.type c.type = true) ∧
    (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
    (∀ (isKB hasLEB : Bool),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt'.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      (∀ c ∈ lkIt'.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
        LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 lps'))
          (vd0.addIndTypes Spec.VEnv.empty) lps' (fun i => us.getD i 0) c.type) ∧
      (∀ parFids : List LkName, parFids.length = params.length →
        f0PosWhnfAllFields (addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 lps'))
          (vd0.addIndTypes Spec.VEnv.empty)
          (({} : LkEnv).setConst (.axInfo ⟨⟨lkIt'.name, lps', lkIt'.type⟩, false⟩))
          lps' parFids vd0 lkIt')))

private theorem f0t_declMeta_1_6 :
    let uNm := lkStrName1 "u"
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 0 [v2IndTcEngMyNatLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 0 [v2PolyPropFalseLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 0 [v2PolyPropTrueLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 2 [v2PolyPropAndLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 2 [v2IndTcEngOrLkIt] false) := by
  let uNm := lkStrName1 "u"
  have hNd1 : [uNm].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  have hFalseNotH :
      let ds := ({ uvars := 0, params := []
                 , types := [{ name := lkNameToVName v2PolyPropFalseLkIt.name, indices := []
                             , ctors := [] }]
                 , level := .zero, largeElim := true, isK := false } : VInductDecl).allDeclaredNames
      vNameEq ∉ ds ∧ vNameIff ∉ ds ∧ vNameNonempty ∉ ds :=
    ⟨of_decide_eq_true (by t_kernel_rfl), of_decide_eq_true (by t_kernel_rfl),
     of_decide_eq_true (by t_kernel_rfl)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. MyNat
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨rfl, rfl,
        fun us _ hok u' hu' => by subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide,
        fun c hc => by
          simp only [v2IndTcEngMyNatLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact ⟨by simp [tcBound8Expr,
              f0t_tcQuot_str1 "MyNat" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "MyNat" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      obtain ⟨rfl, rfl, rfl⟩ := f0t_tr_sort_inv (uV := .succ .zero) rfl hTr
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun _ _ => rfl, fun _ _ _ => by simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_, fun parFids hPfL => f0t_posWhnf_myNat hPfL⟩⟩
      have h0 := f0t_selfConst (lps := []) (lkIt := v2IndTcEngMyNatLkIt) (params := [])
        (indices := []) (resLvl := .succ .zero) (okInd := v2Obs_okInd1 []) (isKB := isKB)
        (hasLEB := hasLEB) hus hok .nil
      simp only [v2IndTcEngMyNatLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h0
      · exact ⟨h0, h0⟩
  -- 2. False
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨rfl, rfl,
        fun us _ hok u' hu' => by subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide,
        (fun _ hc => nomatch hc), f0t_noShRoot "False" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      obtain ⟨rfl, rfl, rfl⟩ := f0t_tr_sort_inv (uV := .zero) rfl hTr
      refine ⟨rfl, by t_kernel_rfl, fun vCtors isKB hasLEB hMap => ?_, (fun _ h => nomatch h),
        fun _ _ _ => by simp [VLevel.eval],
        fun _ _ => ⟨(fun _ hc => nomatch hc), fun _ _ _ hc => nomatch hc⟩⟩
      have hNil : vCtors = [] := by
        cases vCtors with | nil => rfl | cons _ _ => simp [v2PolyPropFalseLkIt] at hMap
      subst hNil
      exact ⟨fun hm => False.elim (hFalseNotH.1 hm), fun hm => False.elim (hFalseNotH.2.1 hm),
        fun hm => False.elim (hFalseNotH.2.2 hm), fun _ => Or.inr rfl⟩
  -- 3. True
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨rfl, rfl,
        fun us _ hok u' hu' => by subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide,
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl
          exact ⟨by simp [tcBound8Expr,
            f0t_tcQuot_str1 "True" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "True" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      obtain ⟨rfl, rfl, rfl⟩ := f0t_tr_sort_inv (uV := .zero) rfl hTr
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun _ _ => rfl, fun _ _ _ => by simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_,
          fun parFids hPfL c hc fi fids _ _ _ _ _ hF => ?_⟩⟩
      · rcases List.mem_singleton.mp hc with rfl
        exact f0t_selfConst (lps := []) (lkIt := v2PolyPropTrueLkIt) (params := []) (indices := [])
          (resLvl := .zero) (okInd := v2Obs_okInd1 []) (isKB := isKB) (hasLEB := hasLEB)
          hus hok .nil
      · rcases List.mem_singleton.mp hc with rfl
        have hNil : parFids = [] := List.eq_nil_of_length_eq_zero hPfL; subst hNil
        dsimp only [s3PlanPeelParams] at hF
        rw [f0t_foldl_fix (fun _ => rfl)] at hF; cases hF
  -- 4. PUnit.{u}
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨by decide, rfl, fun us _ hok u' hu' => by
          have hEqU : us = [1] := hok; subst hEqU
          simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval],
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl
          exact ⟨by simp [tcBound8Expr, UnivV2TcTriadCloseInv.tcEvalLevel3,
              f0t_tcQuot_str1 "PUnit" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "PUnit" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      obtain ⟨rfl, rfl, rfl⟩ := f0t_tr_sort_inv (uV := .param 0)
        (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
        fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_,
          fun parFids hPfL c hc fi fids _ _ _ _ _ hF => ?_⟩⟩
      · rcases List.mem_singleton.mp hc with rfl
        exact f0t_selfConst (lps := [uNm]) (lkIt := v2PolyPropPUnitLkIt) (params := [])
          (indices := []) (resLvl := .param 0) (okInd := v2Obs_okInd1 [uNm]) (isKB := isKB)
          (hasLEB := hasLEB) hus hok hNd1
      · rcases List.mem_singleton.mp hc with rfl
        have hNil : parFids = [] := List.eq_nil_of_length_eq_zero hPfL; subst hNil
        dsimp only [s3PlanPeelParams] at hF
        rw [f0t_foldl_fix (fun _ => rfl)] at hF; cases hF
  -- 5. And
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨rfl, rfl, fun us _ hok => by
          subst hok; refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
            (simp [lkLevelToVLevel] at hu'; subst hu'; decide),
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl
          exact ⟨by simp [tcBound8Expr, UnivV2TcTriadCloseInv.tcEvalLevel3,
              f0t_tcQuot_str1 "And" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "And" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 hnp h3; subst h1; cases List.cons.inj h3 |>.1
      obtain ⟨_, rfl⟩ := f0t_tr_pi2_inv (uV := .zero) rfl hTr
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; rw [← hnp]
          simp [v2IndSemLeadForallDomsEqv, v2PolyPropAndLkIt, LkExpr.eqv, LkExpr.eqWith],
        fun _ _ _ => by simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_,
          fun parFids hPfL c hc fi fids _ _ _ _ _ hF => ?_⟩⟩
      · rcases List.mem_singleton.mp hc with rfl
        have h0 := f0t_selfConst (lps := []) (lkIt := v2PolyPropAndLkIt) (params := params)
          (indices := indices) (resLvl := .zero) (okInd := v2Obs_okInd1 []) (isKB := isKB)
          (hasLEB := hasLEB) hus hok .nil
        exact ⟨fun _ hu => by cases hu; simp [VLevel.eval],
          fun _ hu => by cases hu; simp [VLevel.eval], trivial, trivial, ⟨⟨h0, trivial⟩, trivial⟩⟩
      · rcases List.mem_singleton.mp hc with rfl
        have hLen2 : parFids.length = 2 := by omega
        match parFids, hLen2 with
        | [p0, p1], _ =>
          have hP : s3PlanPeelParams [p0, p1] (v2PolyPropAndLkIt.ctors[0]'(by decide)).type =
              LkExpr.forallE (lkStrName1 "left") (.fvar p0)
                (LkExpr.forallE (lkStrName1 "right") (.fvar p1)
                  (LkExpr.app (LkExpr.app (.const (lkStrName1 "And") []) (.fvar p0)) (.fvar p1))
                  .default) .default := by
            simp [v2PolyPropAndLkIt, s3PlanPeelParams, LkExpr.instantiatePure,
              LkExpr.liftLooseBVarsPure]
          change List.foldl _ (s3PlanPeelParams [p0, p1]
            (v2PolyPropAndLkIt.ctors[0]'(by decide)).type) fids = _ at hF
          rw [hP] at hF
          cases fids with
          | nil =>
            dsimp only [List.foldl] at hF; injection hF with _ hD _ _; subst hD
            exact f0t_posWhnf_fvar
          | cons f0 f1s =>
            dsimp only [List.foldl] at hF
            have hI : (LkExpr.forallE (lkStrName1 "right") (.fvar p1)
                (LkExpr.app (LkExpr.app (.const (lkStrName1 "And") []) (.fvar p0)) (.fvar p1))
                .default).instantiatePure 0 [.fvar f0] false =
                LkExpr.forallE (lkStrName1 "right") (.fvar p1)
                  (LkExpr.app (LkExpr.app (.const (lkStrName1 "And") []) (.fvar p0)) (.fvar p1))
                  .default := by
              simp [LkExpr.instantiatePure]
            rw [hI] at hF
            cases f1s with
            | nil =>
              dsimp only [List.foldl] at hF; injection hF with _ hD _ _; subst hD
              exact f0t_posWhnf_fvar
            | cons f1 f2s =>
              dsimp only [List.foldl] at hF
              have hI2 : (LkExpr.app (LkExpr.app (.const (lkStrName1 "And") []) (.fvar p0))
                  (.fvar p1)).instantiatePure 0 [.fvar f1] false =
                  LkExpr.app (LkExpr.app (.const (lkStrName1 "And") []) (.fvar p0)) (.fvar p1) := by
                simp [LkExpr.instantiatePure]
              rw [hI2, f0t_foldl_fix (fun _ => rfl)] at hF; cases hF
  -- 6. Or
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨rfl, rfl, fun us _ hok => by
          subst hok; refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
            (simp [lkLevelToVLevel] at hu'; subst hu'; decide),
        fun c hc => by
          simp only [v2IndTcEngOrLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact ⟨by simp [tcBound8Expr, UnivV2TcTriadCloseInv.tcEvalLevel3,
              f0t_tcQuot_str1 "Or" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "Or" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 hnp h3; subst h1; cases List.cons.inj h3 |>.1
      obtain ⟨_, rfl⟩ := f0t_tr_pi2_inv (uV := .zero) rfl hTr
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun c hc => by
          simp only [v2IndTcEngOrLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rw [← hnp]; rcases hc with rfl | rfl <;>
            simp [v2IndSemLeadForallDomsEqv, v2IndTcEngOrLkIt, LkExpr.eqv, LkExpr.eqWith],
        fun _ _ _ => by simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_,
          fun parFids hPfL c hc fi fids _ _ _ _ _ hF => ?_⟩⟩
      · have h0 := f0t_selfConst (lps := []) (lkIt := v2IndTcEngOrLkIt) (params := params)
          (indices := indices) (resLvl := .zero) (okInd := v2Obs_okInd1 []) (isKB := isKB)
          (hasLEB := hasLEB) hus hok .nil
        simp only [v2IndTcEngOrLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          exact ⟨fun _ hu => by cases hu; simp [VLevel.eval],
            fun _ hu => by cases hu; simp [VLevel.eval], trivial, ⟨⟨h0, trivial⟩, trivial⟩⟩
      · have hLen2 : parFids.length = 2 := by omega
        match parFids, hLen2 with
        | [p0, p1], _ =>
          simp only [v2IndTcEngOrLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · have hP : s3PlanPeelParams [p0, p1] (v2IndTcEngOrLkIt.ctors[0]'(by decide)).type =
                LkExpr.forallE (lkStrName1 "h") (.fvar p0)
                  (LkExpr.app (LkExpr.app (.const (lkStrName1 "Or") []) (.fvar p0)) (.fvar p1))
                  .default := by
              simp [v2IndTcEngOrLkIt, s3PlanPeelParams, LkExpr.instantiatePure,
                LkExpr.liftLooseBVarsPure]
            change List.foldl _ (s3PlanPeelParams [p0, p1]
              (v2IndTcEngOrLkIt.ctors[0]'(by decide)).type) fids = _ at hF
            rw [hP] at hF
            cases fids with
            | nil =>
              dsimp only [List.foldl] at hF; injection hF with _ hD _ _; subst hD
              exact f0t_posWhnf_fvar
            | cons f0 f1s =>
              dsimp only [List.foldl] at hF
              have hI : (LkExpr.app (LkExpr.app (.const (lkStrName1 "Or") []) (.fvar p0))
                  (.fvar p1)).instantiatePure 0 [.fvar f0] false =
                  LkExpr.app (LkExpr.app (.const (lkStrName1 "Or") []) (.fvar p0)) (.fvar p1) := by
                simp [LkExpr.instantiatePure]
              rw [hI, f0t_foldl_fix (fun _ => rfl)] at hF; cases hF
          · have hP : s3PlanPeelParams [p0, p1] (v2IndTcEngOrLkIt.ctors[1]'(by decide)).type =
                LkExpr.forallE (lkStrName1 "h") (.fvar p1)
                  (LkExpr.app (LkExpr.app (.const (lkStrName1 "Or") []) (.fvar p0)) (.fvar p1))
                  .default := by
              simp [v2IndTcEngOrLkIt, s3PlanPeelParams, LkExpr.instantiatePure,
                LkExpr.liftLooseBVarsPure]
            change List.foldl _ (s3PlanPeelParams [p0, p1]
              (v2IndTcEngOrLkIt.ctors[1]'(by decide)).type) fids = _ at hF
            rw [hP] at hF
            cases fids with
            | nil =>
              dsimp only [List.foldl] at hF; injection hF with _ hD _ _; subst hD
              exact f0t_posWhnf_fvar
            | cons f0 f1s =>
              dsimp only [List.foldl] at hF
              have hI : (LkExpr.app (LkExpr.app (.const (lkStrName1 "Or") []) (.fvar p0))
                  (.fvar p1)).instantiatePure 0 [.fvar f0] false =
                  LkExpr.app (LkExpr.app (.const (lkStrName1 "Or") []) (.fvar p0)) (.fvar p1) := by
                simp [LkExpr.instantiatePure]
              rw [hI, f0t_foldl_fix (fun _ => rfl)] at hF; cases hF

private theorem f0t_declMeta_7_10 :
    let uNm := lkStrName1 "u"; let vNm := lkStrName1 "v"
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm] 1 [v2IndTcEngMyListLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm] 1 [v2PolyPropOptionLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm, vNm] 2 [v2IndTcEngMyProdLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm] 2 [v2PolyPropMyEqLkIt] false) := by
  let uNm := lkStrName1 "u"; let vNm := lkStrName1 "v"
  have hUVNe : uNm ≠ vNm := fun h => by
    injection h with _ hs
    exact (of_decide_eq_true (by t_kernel_rfl) : "u".toUTF8.toList ≠ "v".toUTF8.toList) hs
  have hUV : (uNm == vNm) = false := beq_false_of_ne hUVNe
  have hLkU : lkLookupParamIdx [uNm] uNm = some 0 := by simp [lkLookupParamIdx]
  have hNd1 : [uNm].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  have hNd2 : [uNm, vNm].Nodup :=
    List.nodup_cons.mpr ⟨fun h => hUVNe (List.mem_singleton.mp h),
      List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 7. MyList.{u}
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨by decide, rfl, fun us _ hok => by
          have hEqU : us = [1] := hok; subst hEqU
          refine ⟨fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
            (simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval]),
        fun c hc => by
          simp only [v2IndTcEngMyListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact ⟨by simp [tcBound8Expr, UnivV2TcTriadCloseInv.tcEvalLevel3,
              f0t_tcQuot_str1 "MyList" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "MyList" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 hnp h3; subst h1; cases List.cons.inj h3 |>.1
      have hPar1 : params = [.sort (.succ (.param 0))] ∧ indices = [] ∧
          resLvl = .succ (.param 0) := by
        cases hpi : params ++ indices with
        | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
        | cons A xs =>
          rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
          cases hTr with
          | forallE hDom hB =>
            cases hDom with
            | sort hu1 =>
              cases xs with
              | cons _ _ => simp only [List.foldr_cons] at hB; cases hB
              | nil =>
                simp only [List.foldr_nil] at hB
                cases hB with
                | sort hu2 =>
                  have hE : lkLevelToVLevel [uNm] (.succ (.param uNm)) =
                      some (.succ (.param 0)) := by simp [lkLevelToVLevel, hLkU]
                  rw [hE] at hu1 hu2
                  injection hu1 with hA; injection hu2 with hR; subst hA; subst hR
                  have hLen : params.length + indices.length = 1 := by
                    have h1 := congrArg List.length hpi; simpa using h1
                  have hIdx0 : indices = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst hIdx0; rw [List.append_nil] at hpi; exact ⟨hpi, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hPar1
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun c hc => by
          simp only [v2IndTcEngMyListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            simp [v2IndSemLeadForallDomsEqv, v2IndTcEngMyListLkIt, LkExpr.eqv, LkExpr.eqWith],
        fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_, fun parFids hPfL => f0t_posWhnf_myList hPfL⟩⟩
      have h0 := f0t_selfConst (lps := [uNm]) (lkIt := v2IndTcEngMyListLkIt)
        (params := [.sort (.succ (.param 0))]) (indices := []) (resLvl := .succ (.param 0))
        (okInd := v2Obs_okInd1 [uNm]) (isKB := isKB) (hasLEB := hasLEB) hus hok hNd1
      have hSortB : ∀ u', lkLevelToVLevel [uNm] (.succ (.param uNm)) = some u' →
          u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
        have hus : us = [1] := hok; subst hus
        simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval]
      simp only [v2IndTcEngMyListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨hSortB, h0, trivial⟩
      · exact ⟨hSortB, trivial, ⟨h0, trivial⟩, h0, trivial⟩
  -- 8. Option.{u}
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨by decide, rfl, fun us _ hok => by
          have hEqU : us = [1] := hok; subst hEqU
          refine ⟨fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
            (simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval]),
        fun c hc => by
          simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact ⟨by simp [tcBound8Expr, UnivV2TcTriadCloseInv.tcEvalLevel3,
              f0t_tcQuot_str1 "Option" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "Option" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 hnp h3; subst h1; cases List.cons.inj h3 |>.1
      obtain ⟨_, rfl⟩ := f0t_tr_pi1_inv (uV := .succ (.param 0))
        (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun c hc => by
          simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rw [← hnp]; rcases hc with rfl | rfl <;>
            simp [v2IndSemLeadForallDomsEqv, v2PolyPropOptionLkIt, LkExpr.eqv, LkExpr.eqWith],
        fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_,
          fun parFids hPfL c hc fi fids _ _ _ _ _ hF => ?_⟩⟩
      · have h0 := f0t_selfConst (lps := [uNm]) (lkIt := v2PolyPropOptionLkIt) (params := params)
          (indices := indices) (resLvl := .succ (.param 0)) (okInd := v2Obs_okInd1 [uNm])
          (isKB := isKB) (hasLEB := hasLEB) hus hok hNd1
        have hSortB : ∀ u', lkLevelToVLevel [uNm] (.succ (.param uNm)) = some u' →
            u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
          have hus : us = [1] := hok; subst hus
          simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval]
        simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨hSortB, h0, trivial⟩
        · exact ⟨hSortB, trivial, h0, trivial⟩
      · have hLen1 : parFids.length = 1 := by omega
        match parFids, hLen1 with
        | [p0], _ =>
          simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · have hP : s3PlanPeelParams [p0] (v2PolyPropOptionLkIt.ctors[0]'(by decide)).type =
                LkExpr.app (.const (lkStrName1 "Option") [.param uNm]) (.fvar p0) := by
              simp [uNm, v2PolyPropOptionLkIt, s3PlanPeelParams, LkExpr.instantiatePure]
            change List.foldl _ (s3PlanPeelParams [p0]
              (v2PolyPropOptionLkIt.ctors[0]'(by decide)).type) fids = _ at hF
            rw [hP, f0t_foldl_fix (fun _ => rfl)] at hF; cases hF
          · have hP : s3PlanPeelParams [p0] (v2PolyPropOptionLkIt.ctors[1]'(by decide)).type =
                LkExpr.forallE (lkStrName1 "val") (.fvar p0)
                  (LkExpr.app (.const (lkStrName1 "Option") [.param uNm]) (.fvar p0)) .default := by
              simp [uNm, v2PolyPropOptionLkIt, s3PlanPeelParams, LkExpr.instantiatePure,
                LkExpr.liftLooseBVarsPure]
            change List.foldl _ (s3PlanPeelParams [p0]
              (v2PolyPropOptionLkIt.ctors[1]'(by decide)).type) fids = _ at hF
            rw [hP] at hF
            cases fids with
            | nil =>
              dsimp only [List.foldl] at hF; injection hF with _ hD _ _; subst hD
              exact f0t_posWhnf_fvar
            | cons f0 f1s =>
              dsimp only [List.foldl] at hF
              have hI : (LkExpr.app (.const (lkStrName1 "Option") [.param uNm])
                  (.fvar p0)).instantiatePure 0 [.fvar f0] false =
                  LkExpr.app (.const (lkStrName1 "Option") [.param uNm]) (.fvar p0) := by
                simp [LkExpr.instantiatePure]
              rw [hI, f0t_foldl_fix (fun _ => rfl)] at hF; cases hF
  -- 9. MyProd.{u, v}
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨by decide, rfl, fun us _ hok => by
          have hEqU : us = [1, 1] := hok; subst hEqU
          dsimp only [uNm, vNm] at hUV
          refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩
          · simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval]
          · simp [lkLevelToVLevel, lkLookupParamIdx, hUV] at hu'; subst hu'; simp [VLevel.eval]
          · simp [lkLevelToVLevel, lkLookupParamIdx, hUV] at hu'; subst hu'; simp [VLevel.eval],
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl
          exact ⟨by simp [tcBound8Expr, UnivV2TcTriadCloseInv.tcEvalLevel3,
              f0t_tcQuot_str1 "MyProd" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "MyProd" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 hnp h3; subst h1; cases List.cons.inj h3 |>.1
      obtain ⟨_, rfl⟩ := f0t_tr_pi2_inv (uV := .succ (.max (.param 0) (.param 1)))
        (by dsimp only [uNm, vNm] at hUV; simp [lkLevelToVLevel, lkLookupParamIdx, hUV]) hTr
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; rw [← hnp]
          simp [v2IndSemLeadForallDomsEqv, v2IndTcEngMyProdLkIt, LkExpr.eqv, LkExpr.eqWith],
        fun us _ hok => by have hus : us = [1, 1] := hok; subst hus; simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_,
          fun parFids hPfL c hc fi fids _ _ _ _ _ hF => ?_⟩⟩
      · rcases List.mem_singleton.mp hc with rfl
        have h0 := f0t_selfConst (lps := [uNm, vNm]) (lkIt := v2IndTcEngMyProdLkIt)
          (params := params) (indices := indices) (resLvl := .succ (.max (.param 0) (.param 1)))
          (okInd := v2Obs_okInd1 [uNm, vNm]) (isKB := isKB) (hasLEB := hasLEB) hus hok hNd2
        have hU : ∀ u', lkLevelToVLevel [uNm, vNm] (.succ (.param uNm)) = some u' →
            u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
          have hus : us = [1, 1] := hok; subst hus
          simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval]
        have hV : ∀ u', lkLevelToVLevel [uNm, vNm] (.succ (.param vNm)) = some u' →
            u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
          have hus : us = [1, 1] := hok; subst hus
          simp [lkLevelToVLevel, lkLookupParamIdx, hUV] at hu'; subst hu'; simp [VLevel.eval]
        exact ⟨hU, hV, trivial, trivial, ⟨⟨h0, trivial⟩, trivial⟩⟩
      · rcases List.mem_singleton.mp hc with rfl
        have hLen2 : parFids.length = 2 := by omega
        match parFids, hLen2 with
        | [p0, p1], _ =>
          have hP : s3PlanPeelParams [p0, p1] (v2IndTcEngMyProdLkIt.ctors[0]'(by decide)).type =
              LkExpr.forallE (lkStrName1 "fst") (.fvar p0)
                (LkExpr.forallE (lkStrName1 "snd") (.fvar p1)
                  (LkExpr.app (LkExpr.app (.const (lkStrName1 "MyProd") [.param uNm, .param vNm])
                    (.fvar p0)) (.fvar p1)) .default) .default := by
            simp [uNm, vNm, v2IndTcEngMyProdLkIt, s3PlanPeelParams, LkExpr.instantiatePure,
              LkExpr.liftLooseBVarsPure]
          change List.foldl _ (s3PlanPeelParams [p0, p1]
            (v2IndTcEngMyProdLkIt.ctors[0]'(by decide)).type) fids = _ at hF
          rw [hP] at hF
          cases fids with
          | nil =>
            dsimp only [List.foldl] at hF; injection hF with _ hD _ _; subst hD
            exact f0t_posWhnf_fvar
          | cons f0 f1s =>
            dsimp only [List.foldl] at hF
            have hI : (LkExpr.forallE (lkStrName1 "snd") (.fvar p1)
                (LkExpr.app (LkExpr.app (.const (lkStrName1 "MyProd") [.param uNm, .param vNm])
                  (.fvar p0)) (.fvar p1)) .default).instantiatePure 0 [.fvar f0] false =
                LkExpr.forallE (lkStrName1 "snd") (.fvar p1)
                  (LkExpr.app (LkExpr.app (.const (lkStrName1 "MyProd") [.param uNm, .param vNm])
                    (.fvar p0)) (.fvar p1)) .default := by
              simp [LkExpr.instantiatePure]
            rw [hI] at hF
            cases f1s with
            | nil =>
              dsimp only [List.foldl] at hF; injection hF with _ hD _ _; subst hD
              exact f0t_posWhnf_fvar
            | cons f1 f2s =>
              dsimp only [List.foldl] at hF
              have hI2 : (LkExpr.app (LkExpr.app (.const (lkStrName1 "MyProd")
                  [.param uNm, .param vNm]) (.fvar p0)) (.fvar p1)).instantiatePure 0 [.fvar f1]
                  false =
                  LkExpr.app (LkExpr.app (.const (lkStrName1 "MyProd") [.param uNm, .param vNm])
                    (.fvar p0)) (.fvar p1) := by
                simp [LkExpr.instantiatePure]
              rw [hI2, f0t_foldl_fix (fun _ => rfl)] at hF; cases hF
  -- 10. MyEq.{u}
  · refine ⟨fun lps' np' lkIt' hEq => ?_, fun lps' lkIt' params indices resLvl hEq _ hTr _ => ?_⟩
    · injection hEq with h1 _ h3; subst h1; cases List.cons.inj h3 |>.1
      refine ⟨by decide, rfl, fun us _ hok => by
          have hEqU : us = [1] := hok; subst hEqU
          refine ⟨fun u' hu' => ?_, trivial, trivial, fun u' hu' => ?_⟩ <;>
            (simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval]),
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl
          exact ⟨by simp [tcBound8Expr, UnivV2TcTriadCloseInv.tcEvalLevel3,
              f0t_tcQuot_str1 "MyEq" _ (of_decide_eq_true (by t_kernel_rfl))], rfl⟩,
        f0t_noShRoot "MyEq" (by t_kernel_rfl) (by t_kernel_rfl)⟩
    · injection hEq with h1 hnp h3; subst h1; cases List.cons.inj h3 |>.1
      obtain rfl := f0t_tr_pi3_inv (uV := .zero) rfl hTr
      refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap
        (f0t_noSh _ (by t_kernel_rfl)), fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; rw [← hnp]
          simp [v2IndSemLeadForallDomsEqv, v2PolyPropMyEqLkIt, LkExpr.eqv, LkExpr.eqWith],
        fun _ _ _ => by simp [VLevel.eval],
        fun isKB hasLEB => ⟨fun c hc us hus hok => ?_,
          fun parFids hPfL c hc fi fids _ _ _ _ _ hF => ?_⟩⟩
      · rcases List.mem_singleton.mp hc with rfl
        have h0 := f0t_selfConst (lps := [uNm]) (lkIt := v2PolyPropMyEqLkIt) (params := params)
          (indices := indices) (resLvl := .zero) (okInd := v2Obs_okInd1 [uNm]) (isKB := isKB)
          (hasLEB := hasLEB) hus hok hNd1
        have hSortB : ∀ u', lkLevelToVLevel [uNm] (.param uNm) = some u' →
            u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
          have hus : us = [1] := hok; subst hus
          simp [lkLevelToVLevel, lkLookupParamIdx] at hu'; subst hu'; simp [VLevel.eval]
        exact ⟨hSortB, trivial, ⟨⟨⟨h0, trivial⟩, trivial⟩, trivial⟩⟩
      · rcases List.mem_singleton.mp hc with rfl
        have hLen2 : parFids.length = 2 := by omega
        match parFids, hLen2 with
        | [p0, p1], _ =>
          have hP : s3PlanPeelParams [p0, p1] (v2PolyPropMyEqLkIt.ctors[0]'(by decide)).type =
              LkExpr.app (LkExpr.app (LkExpr.app (.const (lkStrName1 "MyEq") [.param uNm])
                (.fvar p0)) (.fvar p1)) (.fvar p1) := by
            simp [uNm, v2PolyPropMyEqLkIt, s3PlanPeelParams, LkExpr.instantiatePure,
              LkExpr.liftLooseBVarsPure]
          change List.foldl _ (s3PlanPeelParams [p0, p1]
            (v2PolyPropMyEqLkIt.ctors[0]'(by decide)).type) fids = _ at hF
          rw [hP, f0t_foldl_fix (fun _ => rfl)] at hF; cases hF

/-- Unconditional discharge of `v2IndFull0TcEmptyDeclMeta` (including `tcBound8Expr`,
`LkExprLevelsBound`, non-hook-shadowing, `V2IndObsCanonHooksOk`, `v2IndSemLeadForallDomsEqv`,
AND `f0PosWhnfAllFields`!) across ALL 10 non-hook-shadowing inductives (`MyNat`, `False`, `True`,
`PUnit.{u}`, `And`, `Or`, `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`)! -/
theorem v2IndFull0Tc_declMeta_10 :
    let uNm := lkStrName1 "u"; let vNm := lkStrName1 "v"
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 0 [v2IndTcEngMyNatLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 0 [v2PolyPropFalseLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 0 [v2PolyPropTrueLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 2 [v2PolyPropAndLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [] 2 [v2IndTcEngOrLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm] 1 [v2IndTcEngMyListLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm] 1 [v2PolyPropOptionLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm, vNm] 2 [v2IndTcEngMyProdLkIt] false) ∧
    v2IndFull0TcEmptyDeclMeta (.inductDecl [uNm] 2 [v2PolyPropMyEqLkIt] false) :=
  let ⟨m1, m2, m3, m4, m5, m6⟩ := f0t_declMeta_1_6
  let ⟨m7, m8, m9, m10⟩ := f0t_declMeta_7_10
  ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩

end

/-! ## 4. Compile-Time `MetaM`-Verified `0`-Hyp Arch-Free Master Witness (ALL 10 Inductives!) -/

private theorem f0t_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.name = b.name) : a = b := by
  induction fs with
  | nil => cases ha
  | cons f fs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hnd.2 ha' hb'

private theorem f0t_semAt_bmono (Γ₀ : Env) :
    ∀ k₁ k₂, k₁ ≤ k₂ → Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  intro k₁; induction k₁ with
  | zero =>
    intro k₂ _ nm as bs xs m Q X h
    induction k₂ with
    | zero => exact h
    | succ k ih => exact Or.inl (ih (Nat.zero_le _))
  | succ k₁ ih =>
    intro k₂ hle nm as bs xs m Q X h
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (ih k₂ (Nat.le_of_succ_le_succ hle) nm as bs xs m Q X h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
          (ih k₂ (Nat.le_of_succ_le_succ hle)) (fun _ _ _ _ _ _ _ h => h)
          (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwp⟩

private theorem f0t_semAt_mono (Γ₁ Γ₂ : Env) (hle : Env.le Γ₁ Γ₂) :
    ∀ k, Env.le (witObsSemAt Γ₁ k) (witObsSemAt Γ₂ k)
  | 0 => fun nm as bs xs m Q X ⟨hs, hn, h⟩ => ⟨hs, hn, hle nm as bs xs m Q X h⟩
  | k + 1 => fun nm as bs xs m Q X h => by
      rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (f0t_semAt_mono Γ₁ Γ₂ hle k nm as bs xs m Q X h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
          (f0t_semAt_mono Γ₁ Γ₂ hle k) (fun _ _ _ _ _ _ _ h => h)
          (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwp⟩

private theorem f0t_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun nm as bs xs m Q X₁ X₂ hle ⟨hs, hn, h⟩ => ⟨hs, hn, hX nm as bs xs m Q X₁ X₂ hle h⟩
  | k + 1 => fun nm as bs xs m Q X₁ X₂ hle h => by
      rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (f0t_semAt_xMono Γ₀ hX k nm as bs xs m Q X₁ X₂ hle h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) hle _ m hwp⟩

private theorem f0t_wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem f0t_wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [f0t_wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact f0t_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem f0t_wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem f0t_wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono Γ₁ Γ₂ k hle := f0t_semAt_mono Γ₁ Γ₂ hle k
  hbmono Γ₀ k₁ k₂ hle := f0t_semAt_bmono Γ₀ k₁ k₂ hle
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem f0t_wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) f0t_wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) f0t_wit_l2Mod_fns_eq
  hAllNodup := by
    rw [f0t_wit_l2Mod_fns_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
      fun hf hm => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
        have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
          (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2); rw [hf] at h1; cases h1
    have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
        s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs => let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
      hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    have h3ab := List.nodup_append.mpr
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, f0t_wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => f0t_wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      f0t_wit_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List Sym}
        (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    simpa only [List.append_assoc, lkSfIndLayerMod] using List.nodup_append.mpr
      ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb
        rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by
            have h1 := List.all_eq_true.mp hD.2 a h3b
            simp only [Bool.not_eq_true'] at h1; exact h1) ha⟩
  hSemPlainMono Γ₁ Γ₂ hle := f0t_semAt_mono Γ₁ Γ₂ hle _
  hSemPlainXMono Γ₀ hX := f0t_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := f0t_semAt_mono Γ₁ Γ₂ hle _
  hSemXMono Γ₀ hX := f0t_semAt_xMono Γ₀ hX _

private theorem f0t_wit_semAt_postMono (Γ₁ : Env) (h : v2ObsEnvPostMono Γ₁) :
    ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₁ k)
  | 0 => fun _ _ _ _ _ _ _ _ hImp ⟨hs, hn, h0⟩ => ⟨hs, hn, h _ _ _ _ _ _ _ _ hImp h0⟩
  | k + 1 => fun _ _ _ _ _ _ _ _ hImp h0 => by
      rcases h0 with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (f0t_wit_semAt_postMono Γ₁ h k _ _ _ _ _ _ _ _ hImp h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono hImp (fun _ _ _ _ hx => hx) _ _ hwp⟩

private theorem f0t_wit_semM (Γ₁ : Env) (h : v2ObsEnvPostMono Γ₁) :
    v2ObsEnvPostMono (witObsSemL2 Γ₁) :=
  f0t_wit_semAt_postMono Γ₁ h _

private theorem f0t_wit_semAt_fn_body (Γ₀ : Env) :
    ∀ (k : Nat) {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
      {Q : Post bs} {X : XPost},
      nm ∈ lkSfTcEngineSccMod.fns.map Fn.name →
      witObsSemAt Γ₀ k nm as bs xs m Q X →
      ∃ j < k, ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = nm ∧
        ∃ (ha : f.as = as) (hb : f.rs = bs),
          Func.wpRoInd RoState.empty (witObsSemAt Γ₀ j) sfBotCodeSpec f.body (ha ▸ xs) m
            (fun r m' => Q (hb ▸ r) m') X
  | 0, _, _, _, _, _, _, _, hmem, ⟨_, hnot, _⟩ => False.elim (hnot hmem)
  | k + 1, _, _, _, _, _, _, _, hmem, Or.inl h => by
    obtain ⟨j, hj, f, hf, hnm, ha, hb, hwp⟩ := f0t_wit_semAt_fn_body Γ₀ k hmem h
    exact ⟨j, Nat.lt_succ_of_lt hj, f, hf, hnm, ha, hb, hwp⟩
  | k + 1, _, _, _, _, _, _, _, _, Or.inr ⟨f, hf, hnm, ha, hb, hwp⟩ =>
    ⟨k, Nat.lt_succ_self k, f, hf, hnm, ha, hb, hwp⟩

private theorem f0t_wit_semA (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) (hX : EnvXMono Γ₀)
    (hA : v2ObsEnvAll Γ₀) : v2ObsEnvAll (witObsSemL2 Γ₀) := by
  have hnd : (lkSfTcEngineSccMod.fns.map Fn.name).Nodup := by
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact listNodup_nodup hS.2
  have hPm : ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₀ k) := f0t_wit_semAt_postMono Γ₀ hM
  have go : ∀ k, v2ObsEnvAll (witObsSemAt Γ₀ k) := fun k => by
    induction k with
    | zero =>
      intro ι hne nm as bs xs m Qs X hAll
      haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
      exact ⟨(hAll i0).1, (hAll i0).2.1, hA (fun i => (hAll i).2.2)⟩
    | succ k ih =>
      intro ι hne nm as bs xs m Qs X hAll
      haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
      by_cases hmem : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name
      · obtain ⟨_, _, f0, hf0, hnm0, ha0, hb0, _⟩ :=
          f0t_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i0)
        subst hnm0; subst ha0; subst hb0
        refine Or.inr ⟨f0, hf0, rfl, rfl, rfl, ?_⟩
        refine v2Obs_func_wpRoInd_all (ι := ι) (lkSfTcEngine_fns_wf f0 hf0)
          (hPm k) (f0t_semAt_xMono Γ₀ hX k) ih sfBotCodeSpec_mono sfBotCodeSpec_all fun i => ?_
        obtain ⟨ji, hji, fi, hfi, hnmi, _, _, hwpi⟩ :=
          f0t_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i)
        have hfeq : fi = f0 := f0t_fn_unique hnd hfi hf0 hnmi; subst hfeq
        exact wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
          (f0t_semAt_bmono Γ₀ ji k (Nat.lt_succ_iff.mp hji))
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwpi
      · refine Or.inl (ih fun i => ?_)
        rcases hAll i with h1 | ⟨f, hf, hnm, _, _, _⟩
        · exact h1
        · exact False.elim (hmem (hnm ▸ List.mem_map_of_mem hf))
  intro ι hne nm as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  exact go (sfTcSoundBudgetC 0 * (128 + 1)) hAll

private theorem f0t_monoSemAt : ∀ {k'}, k' ≤ sfTcSoundBudgetC 0 * (128 + 1) →
    ∀ g a b xs m P Q E,
      witObsSemAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      witObsSemAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E := fun {k'} _ g a b xs m P Q E h hImp => by
  have h1 := sfCanonΓ1bPlain_postMono lkSfRtLiveMod RoState.empty
  unfold sfCanonΓ1bPlain at h1
  exact f0t_wit_semAt_postMono _ h1 k' g a b xs m P Q E hImp h

public section

/-- **Compile-Time `MetaM`-Verified `0`-Hypothesis Full `0`-TC-Hyp Arch-Free Master Witness
(`v2IndObsFull0Tc_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf conjunct
non-trivial!):**
unconditionally certifies **100% `0`-TC-hyp (`0` `hS1`, `0` `hS3`), `0`-`hPreInd`, `0`-`hRep`
full 6-stage compiled inductive extraction + live `SfEnvLiveCore`** on real compiled
`Γind := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` across ALL 10
non-hook-shadowing inductives (`MyNat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `MyList.{u}`,
`Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`)! -/
theorem v2IndObsFull0Tc_archFree_zero_hyp_witness :
    let Γind := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let uNm := lkStrName1 "u"; let vNm := lkStrName1 "v"
    let full0Tc := fun (declV : LkDecl) =>
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {X : XPost},
        (∀ stRaw H0 ext0 ed0 td0 R_c R_e R_t,
          (cell64 tcCtx stRaw ⋆ R_c) m →
          LkLiveHeapInv witRt H0 m → sfSafeEnvInv (H0, ext0) envRaw ed0 →
          sfSafeTcInv (H0, ext0) stRaw envRaw td0 →
          (ed0.mem (H0, ext0) envRaw ⋆ R_e) m →
          (td0.mem (H0, ext0) stRaw witRt 0#64 envRaw ⋆ R_t) m →
          (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
            v2IndTcEngS1CacheReady VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps' envRaw ed0
              H0 td0) ∧
          ∃ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm ∧
            v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat) →
        V2IndObsWireEntryInv Spec.VEnv.empty ({} : LkEnv) tcCtx witRt 0#64 envRaw decl outErr
          declV m →
        Γind "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
          (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m
          (fun r m4 => r.1 = 0#32 →
            ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
              v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
              (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
                vd.uvars = lps.length ∧
                ∀ it ∈ tys, ∃ vit ∈ vd.types,
                  vit.name = lkNameToVName it.name ∧
                  ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
              (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
                let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
                declV = .inductDecl lps' params.length [lkIt'] false ∧
                vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
                     , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
                v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                  lkIt' params indices resLvl okInd ∧
                TrExprS Spec.VEnv.empty ({} : LkEnv) lps' .empty lkIt'.type
                  (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
                v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
                  lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
                v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                  lkIt' params indices resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB
                  lkIt'.hasLargeElim) ∧
              ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                (SfEnvLiveCore witRt H4 envRaw lkenv' ⋆ F4) m4) X
    full0Tc (.inductDecl [] 0 [v2IndTcEngMyNatLkIt] false) ∧
    full0Tc (.inductDecl [] 0 [v2PolyPropFalseLkIt] false) ∧
    full0Tc (.inductDecl [] 0 [v2PolyPropTrueLkIt] false) ∧
    full0Tc (.inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false) ∧
    full0Tc (.inductDecl [] 2 [v2PolyPropAndLkIt] false) ∧
    full0Tc (.inductDecl [] 2 [v2IndTcEngOrLkIt] false) ∧
    full0Tc (.inductDecl [uNm] 1 [v2IndTcEngMyListLkIt] false) ∧
    full0Tc (.inductDecl [uNm] 1 [v2PolyPropOptionLkIt] false) ∧
    full0Tc (.inductDecl [uNm, vNm] 2 [v2IndTcEngMyProdLkIt] false) ∧
    full0Tc (.inductDecl [uNm] 2 [v2PolyPropMyEqLkIt] false) := by
  have hRun : ∀ {declV}, v2IndFull0TcEmptyDeclMeta declV →
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {X : XPost},
        (∀ stRaw H0 ext0 ed0 td0 R_c R_e R_t,
          (cell64 tcCtx stRaw ⋆ R_c) m →
          LkLiveHeapInv witRt H0 m → sfSafeEnvInv (H0, ext0) envRaw ed0 →
          sfSafeTcInv (H0, ext0) stRaw envRaw td0 →
          (ed0.mem (H0, ext0) envRaw ⋆ R_e) m →
          (td0.mem (H0, ext0) stRaw witRt 0#64 envRaw ⋆ R_t) m →
          (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
            v2IndTcEngS1CacheReady VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps' envRaw ed0
              H0 td0) ∧
          ∃ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm ∧
            v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat) →
        V2IndObsWireEntryInv Spec.VEnv.empty ({} : LkEnv) tcCtx witRt 0#64 envRaw decl outErr
          declV m →
        sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
          (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m
          (fun r m4 => r.1 = 0#32 →
            ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
              v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
              (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
                vd.uvars = lps.length ∧
                ∀ it ∈ tys, ∃ vit ∈ vd.types,
                  vit.name = lkNameToVName it.name ∧
                  ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
              (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
                let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
                declV = .inductDecl lps' params.length [lkIt'] false ∧
                vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
                     , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
                v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                  lkIt' params indices resLvl okInd ∧
                TrExprS Spec.VEnv.empty ({} : LkEnv) lps' .empty lkIt'.type
                  (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
                v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
                  lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
                v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                  lkIt' params indices resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB
                  lkIt'.hasLargeElim) ∧
              ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                (SfEnvLiveCore witRt H4 envRaw lkenv' ⋆ F4) m4) X :=
    fun {_} hM {_ _ _ _ _ _} hR hE =>
    v2IndFull0Tc_ad_add_inductive_extract f0t_wit_deps f0t_wit_api f0t_wit_l2Sub witV2Ro
      (fun _ _ _ _ _ _ _ h => h) (by omega) lkSfRtLive_fns_wf (f0t_wit_semM _)
      (f0t_wit_semA _ (sfCanonΓ1bPlain_postMono lkSfRtLiveMod witV2Ro)
        (v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _)))
      f0t_monoSemAt (gEnvIndState_empty boundedHierarchy8 VBudget.empty)
      (trEnvCastB_empty rfl (fun _ _ h => h)) (fun _ _ => rfl) v2IndTcEng_empty_envOk hM hR hE
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := v2IndFull0Tc_declMeta_10
  exact ⟨hRun m1, hRun m2, hRun m3, hRun m4, hRun m5, hRun m6, hRun m7, hRun m8, hRun m9, hRun m10⟩

end

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2IndObsFull0Tc_archFree_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2IndObsFull0Tc_archFree_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in v2IndObsFull0Tc_archFree_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "UnivV2IndObsFull0TcTop OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 v2IndFull0Tc_adAddIndLeaf
#assert_std3 v2IndFull0Tc_checkDeclHooks_ind
#assert_std3 v2IndFull0TcEmptyDeclMeta
#assert_std3 v2IndFull0Tc_declMeta_10
#assert_std3 v2IndObsFull0Tc_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcTop
