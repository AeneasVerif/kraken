/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverWit
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Driver Bridge — Shard 1: Aligned `lk_sf_v2_check_decl_hooks` Inductive Closure
  (`SingleFile/UnivV2IndObsDriverStep`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Clean Inductive Extraction Leaf (`v2IndObsAdAddIndLeaf`) & MR 204 Wired Discharge
   (`v2IndObs_adAddIndLeaf_of_wire`):**
   minimal, genuinely inhabitable inductive soundness contract at `Ψ_ad pAI`, discharged directly
   from MR 204's `v2ObsWire_ad_add_inductive_extract_declContains` (`0` `hFieldBr`, `0` `hNonEasy`,
   `0` `hSync`) whenever `td.ngPfx ≠ lkKernelFreshName`.
2. **Aligned `lk_sf_v2_check_decl_hooks` Inductive Closure (`v2IndObs_checkDeclHooks_ind_of_leaf`,
   `v2IndObs_checkDeclHooks_unsupported_zeroHyp`, `v2IndObs_checkDeclHooks_indOnly_closed`,
   `v2IndObs_checkDeclHooks_ind_wired`):**
   walks the entire compiled `lk_sf_v2_check_decl_hooks` (`v2DeclDepthNoMDataSpec` →
   `v2CheckStd3DeclSoundSpec` → `malloc(40)`/`malloc(56)` → `lk_env_add_decl` →
   `free(56)`/`free(40)`), fusing MR 201's 0-hook inductive memory safety
   (`v2IndDispatch_of_wired86_Γ1b`) with MR 204's wired 6-stage inductive extraction!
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
    throwError "SingleFile.UnivV2IndObsDriverStep leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverStep

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.AddDecl Env.AddDeclProofs
  Env.DeclCicBridge
open Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
  Spec.TcEnvMetaCastInv
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness ConcreteWitnesses
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpBadHdr FullWpL1Check FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivAddDeclOwned (SfEnvLiveCore LkEnvProbeWf LkDelStackIdleMem)
open UnivAddDeclIndWpBase (region_mem_iff)
open UnivAddIndTotalSafeBase (lkDecodeEnvData_preserve_on lkDecodeTcStateData_preserve_on)
open UnivDeclStepTotalSafeBase (sfSafeEnvInv)
open UnivDeclStepTotalSafeAddDeclBase (lkLeanAddDeclExtSpec)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivGEnvIndBase (GEnvIndState)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2SimpleIndSoundTop (sfV2IndCanonΓ v2AdAddInductiveSpec)
open UnivV2SimpleIndExtractTop (v2IndExtractOutcome)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk sfV2Std3GateEnv sfV2Std3GateFns)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch lkSfV2CheckDeclHooksSpec
  lk_sf_v2_check_decl_hooks_wp)
open UnivV2DriverBodyCloseChain
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsCodeSpecMono
  v2ObsCodeSpecAll sfV2IndCanonPreEnv V2IndObsHookGuard v2ObsIsPiSort)
open UnivV2IndObsHeader (v2Obs_cell_eq_of_sep)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsStage13SemProps (sfV2Capstone_indExtract_to_wfStd3_declContains)
open UnivV2IndObsStage13SemTop (v2ObsIndStage1Sem)
open UnivV2IndObsStage13SemZone (sfV2KissatMv_align_to_indEntryInv)
open UnivV2IndObsWireBase (V2IndObsWireEntryInv v2ObsExprNoLit v2ObsEnvNoLet
  v2ObsWire_envSlotsMatch_of_reflects v2ObsWire_mem_envSlotsMatch_transfer
  v2ObsWire_mem_tdNgPfx_eq v2ObsWire_liveHeapInv_name_det)
open UnivV2IndObsWireTop (v2ObsWireIndStage3Sem
  v2ObsWire_ad_add_inductive_extract_declContains)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks sfV2CapstoneDeclOutSpec
  sfV2CapstoneDeclOutSpec_of_preDeclHooks)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj core_isScalar_of_liveCtor sameMem_ctor_eq sameMem_nat_det
  sameMem_name_det sameMem_list_det sameMem_expr_det sameMem_cval_det)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec v2DeclDepthNoMDataSpec_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem v2EnvAddDeclNonIndSpec
  v2AdPost_has_env_add_decl_v2)
open UnivV2LoopAlignDriverTopBase (dt_func_wpRoInd_le_of_callsOk)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2CapstoneMemSafe (v2IndDispatch_of_wired86_Γ1b)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2GrandFusionStd3Gate (v2CheckStd3DeclSoundSpec v2CheckStd3DeclSoundSpec_mono
  sfV2Std3GateEnv_has_v2_check_std3_decl_sound)
open UnivV2GrandFusionAlignBase (gfa_sfEnvLiveCore_to_loopInv)
open UnivV2IndObsDriverWit (v2IndObsIndOnlyDecl)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 2. Private Same-Memory Helpers & `lk_sf_v2_check_decl_hooks` Setup -/

private theorem io_bool_of_u8 {a b : Bool}
    (h : ([if a then (1 : UInt8) else 0] : List UInt8) = [if b then 1 else 0]) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

private theorem io_sameMem_hints_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m)
    {p : BitVec 64} {h1 h2 : LkReducibilityHints}
    (r1 : h1.Realizes H1 LkPersistMap.empty p) (r2 : h2.Realizes H2 LkPersistMap.empty p) :
    h1 = h2 := by
  cases h1 <;> cases h2 <;> simp only [LkReducibilityHints.Realizes] at r1 r2
  · rfl
  · rw [r1] at r2; exact absurd r2 (by decide)
  · subst r1; exact absurd (core_isScalar_of_liveCtor r2).2 (by decide)
  · rw [r1] at r2; exact absurd r2 (by decide)
  · rfl
  · subst r1; exact absurd (core_isScalar_of_liveCtor r2).2 (by decide)
  · subst r2; exact absurd (core_isScalar_of_liveCtor r1).2 (by decide)
  · subst r2; exact absurd (core_isScalar_of_liveCtor r1).2 (by decide)
  · rename_i a b
    obtain ⟨_, _, hSc⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 r1 r2
    have hSc' := hSc (by simp [scalarToBytes, Ty.bytes, Int.toBytes_length])
    have hB := congrArg (fun bs => BitVec.ofInt 32 (Int.ofBytes bs)) hSc'
    change BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 a.toInt)) =
      BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 b.toInt)) at hB
    rw [BitVec.ofInt_ofBytes_toBytes 32 4 rfl a, BitVec.ofInt_ofBytes_toBytes 32 4 rfl b] at hB
    exact congrArg LkReducibilityHints.regularHint hB

private theorem io_sameMem_cinfo_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {p : BitVec 64} {c1 c2 : LkConstInfo}
    (h1 : LiveCInfoIn H1 p c1) (h2 : LiveCInfoIn H2 p c2) : c1 = c2 := by
  cases c1 with
  | axInfo a1 =>
    cases c2 with
    | axInfo a2 =>
      rcases a1 with ⟨_, _⟩; rcases a2 with ⟨_, _⟩
      rcases h1 with ⟨v1, hc1, cv1, hcv1, hr1⟩; rcases h2 with ⟨v2, hc2, cv2, hcv2, hr2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with hcv _; subst hcv
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, io_bool_of_u8 (hScV rfl)]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | defnInfo d1 =>
    cases c2 with
    | defnInfo d2 =>
      rcases d1 with ⟨_, _, _, s1, _⟩; rcases d2 with ⟨_, _, _, s2, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, hp1, ap1, hcv1, hr1, hv1, hh1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, hp2, ap2, hcv2, hr2, hv2, hh2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2
      injection htl2 with h3' htl3; injection htl3 with h4' _
      subst h1' h2' h3' h4'
      have hScV' := hScV rfl
      have hsEq : s1 = s2 := by cases s1 <;> cases s2 <;> simp [LkDefSafety.toU8] at hScV' ⊢
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        io_sameMem_hints_det hRo1 hRo2 hm1 hm2 hh1 hh2, hsEq,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | thmInfo t1 =>
    cases c2 with
    | thmInfo t2 =>
      rcases t1 with ⟨_, _, _⟩; rcases t2 with ⟨_, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, ap1, hcv1, hr1, hv1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, ap2, hcv2, hr2, hv2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' _
      subst h1' h2' h3'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | opaqueInfo o1 =>
    cases c2 with
    | opaqueInfo o2 =>
      rcases o1 with ⟨_, _, _, _⟩; rcases o2 with ⟨_, _, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, ap1, hcv1, hr1, hv1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, ap2, hcv2, hr2, hv2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' _
      subst h1' h2' h3'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        io_bool_of_u8 (hScV rfl),
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | quotInfo q1 =>
    cases c2 with
    | quotInfo q2 =>
      rcases q1 with ⟨_, k1⟩; rcases q2 with ⟨_, k2⟩
      rcases h1 with ⟨v1, hc1, cv1, hcv1, hr1⟩; rcases h2 with ⟨v2, hc2, cv2, hcv2, hr2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with hcv _; subst hcv
      have hScV' := hScV rfl
      have hkEq : k1 = k2 := by cases k1 <;> cases k2 <;> simp [LkQuotKind.toU8] at hScV' ⊢
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, hkEq]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | inductInfo iv1 =>
    cases c2 with
    | inductInfo iv2 =>
      rcases iv1 with ⟨_, _, _, _, _, _, r1, u1, n1, p1, k1, e1, l1, rf1⟩
      rcases iv2 with ⟨_, _, _, _, _, _, r2, u2, n2, p2, k2, e2, l2, rf2⟩
      rcases h1 with ⟨v1, hc1, hrf1, cv1, np1, ni1, al1, ct1, nn1, hcv1, hr1, hnp1, hni1,
        hal1, hct1, hnn1⟩
      rcases h2 with ⟨v2, hc2, hrf2, cv2, np2, ni2, al2, ct2, nn2, hcv2, hr2, hnp2, hni2,
        hal2, hct2, hnn2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' htl3
      injection htl3 with h4' htl4; injection htl4 with h5' htl5; injection htl5 with h6' _
      subst h1' h2' h3' h4' h5' h6'
      have hScV' := hScV rfl; subst hrf1 hrf2; simp only [List.cons.injEq] at hScV'
      have h1r : r1 = r2 := io_bool_of_u8 (by simp [hScV'.1])
      have h2r : u1 = u2 := io_bool_of_u8 (by simp [hScV'.2.1])
      have h3r : n1 = n2 := io_bool_of_u8 (by simp [hScV'.2.2.1])
      have h4r : p1 = p2 := io_bool_of_u8 (by simp [hScV'.2.2.2.1])
      have h5r : k1 = k2 := io_bool_of_u8 (by simp [hScV'.2.2.2.2.1])
      have h6r : e1 = e2 := io_bool_of_u8 (by simp [hScV'.2.2.2.2.2.1])
      have h7r : l1 = l2 := io_bool_of_u8 (by simp [hScV'.2.2.2.2.2.2.1])
      subst h1r h2r h3r h4r h5r h6r h7r
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hni1 hni2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) hal1 hal2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) hct1 hct2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnn1 hnn2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | ctorInfo cv1' =>
    cases c2 with
    | ctorInfo cv2' =>
      rcases cv1' with ⟨_, _, _, _, _, _⟩; rcases cv2' with ⟨_, _, _, _, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, in1, ci1, np1, nf1, hcv1, hr1, hin1, hci1, hnp1, hnf1⟩
      rcases h2 with ⟨v2, hc2, cv2, in2, ci2, np2, nf2, hcv2, hr2, hin2, hci2, hnp2, hnf2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' htl3
      injection htl3 with h4' htl4; injection htl4 with h5' _
      subst h1' h2' h3' h4' h5'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2,
        sameMem_name_det hRo1 hRo2 hm1 hm2 hin1 hin2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hci1 hci2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnf1 hnf2,
        io_bool_of_u8 (hScV rfl)]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | recInfo rv1 =>
    cases c2 with
    | recInfo rv2 =>
      rcases rv1 with ⟨_, _, _, _, _, _, _, k1, u1⟩
      rcases rv2 with ⟨_, _, _, _, _, _, _, k2, u2⟩
      rcases h1 with ⟨v1, hc1, cv1, al1, np1, ni1, nm1, nmi1, ru1, hcv1, hr1, hal1, hnp1, hni1,
        hnm1, hnmi1, hru1⟩
      rcases h2 with ⟨v2, hc2, cv2, al2, np2, ni2, nm2, nmi2, ru2, hcv2, hr2, hal2, hnp2, hni2,
        hnm2, hnmi2, hru2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' htl3
      injection htl3 with h4' htl4; injection htl4 with h5' htl5; injection htl5 with h6' htl6
      injection htl6 with h7' _
      subst h1' h2' h3' h4' h5' h6' h7'
      have hScV' := hScV rfl; simp only [List.cons.injEq] at hScV'
      have hkEq : k1 = k2 := io_bool_of_u8 (by simp [hScV'.1])
      have huEq : u1 = u2 := io_bool_of_u8 (by simp [hScV'.2.1])
      subst hkEq huEq
      have hRuEq := sameMem_list_det hRo1 hRo2 hm1 hm2 (fun q a b ha hb => by
        rcases a with ⟨an1, af1, ar1⟩; rcases b with ⟨an2, af2, ar2⟩
        rcases ha with ⟨p1, p2, p3, hca, ha1, ha2, ha3⟩
        rcases hb with ⟨q1, q2, q3, hcb, hb1, hb2, hb3⟩
        obtain ⟨_, hOsR, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca hcb
        injection hOsR with x1 xtl1; injection xtl1 with x2 xtl2; injection xtl2 with x3 _
        subst x1 x2 x3
        rw [sameMem_name_det hRo1 hRo2 hm1 hm2 ha1 hb1, sameMem_nat_det hRo1 hRo2 hm1 hm2 ha2 hb2,
          sameMem_expr_det hRo1 hRo2 hm1 hm2 ha3 hb3]) hru1 hru2
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) hal1 hal2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hni1 hni2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnm1 hnm2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnmi1 hnmi2, hRuEq]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)

private theorem io_liveHeapInv_cinfo_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {c1 c2 : LkConstInfo}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hc1 : LiveCInfoIn H1 p c1) (hc2 : LiveCInfoIn H2 p c2) : c1 = c2 := by
  obtain ⟨F1, hm1⟩ := h1; obtain ⟨F2, hm2⟩ := h2
  obtain ⟨mA1, mB1, hu1, hd1, hA1, hB1⟩ := sep_iff.mp hm1
  obtain ⟨_, hA1'⟩ := lkLiveHeapInvCore_iff_at.mp hA1
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ :=
    lkLiveHeapInvCoreAt_split_mObj (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1', hB1⟩)
  obtain ⟨mA2, mB2, hu2, hd2, hA2, hB2⟩ := sep_iff.mp hm2
  obtain ⟨_, hA2'⟩ := lkLiveHeapInvCore_iff_at.mp hA2
  obtain ⟨_, _, mObj2, hRo2, hmSp2, _⟩ :=
    lkLiveHeapInvCoreAt_split_mObj (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2', hB2⟩)
  exact io_sameMem_cinfo_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2) hc1 hc2

private theorem io_reflects_of_sfLoop {rt envRaw : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H_i, ext) envRaw ed)
    (hInvI : LkLiveHeapInv rt H_i m)
    (hLoop : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m)
    (hm : (ed.mem (H_i, ext) envRaw ⋆ F) m) :
    LkEnvDataReflectsLkEnv H_i ed lkenv := by
  obtain ⟨Fs, hmFs⟩ := hLoop.2.2.2.2.2
  have hInvS : LkLiveHeapInv rt H_s m := hLoop.2.2.2.2.1
  obtain ⟨mEL, mREL, huEL, hdEL, hEL, _⟩ := sep_iff.mp (by
    fperm [UnivAddDeclIndWpBase.SfLiveEnvCore, lkConcreteHeapDen] hmFs :
    (lkEnvLiveMem H_s envRaw lkenv ⋆ (LkLiveHeapInvCore rt H_s ⋆ Fs)) m)
  rcases hEL with ⟨_, es', cap', len', tm', ver', ug', qi', tl', slots', _, _, hsl', _, hsnd', _,
    hmEL0⟩
  have hmEL : (lkEnvStructMem envRaw es' cap' len' tm' qi' tl' ⋆
      cell64 (envRaw + 40#64) ver' ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) ug' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mREL) m :=
    by have t := sep_iff.mpr ⟨mEL, mREL, huEL, hdEL, hmEL0, rfl⟩; fperm t
  have hFullD : ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hm
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED; have hcap0 := (hEnv.1.2.1 hes).1
      rw [hcap0] at hED; rw [hcap0, ite_eq_left rfl, sep_emp, hes]
      exact ⟨F, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
        rw [ite_eq_right hcne]
        have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hmEL
  have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
  have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    have hSlLen : ed.slots.length = ed.cap.toNat := by
      by_cases hes : ed.es = 0#64
      · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
      · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
    by_cases hc0 : ed.cap = 0#64
    · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', ← hCap, hc0]; rfl),
        List.eq_nil_of_length_eq_zero (l := ed.slots) (by rw [hSlLen, hc0]; rfl)]; rfl
    · rw [ite_eq_right hc0] at hRF; rw [← hCap, ite_eq_right hc0, ← hEs] at hmEL
      have hDetS : ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
          {R1 R2 : Mem 64 → Prop}, s1.length = s2.length →
          (lkEnvSlots base s1 ⋆ R1) m → (lkEnvEntriesMem base s2 ⋆ R2) m →
          s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2; dsimp only at h1 h2
            have e0 := eq64 (a := base) (by fperm h2) (by fperm h1)
            have e1 := eq64 (a := base + 8#64) (by fperm h2) (by fperm h1)
            have e2 := eq64 (a := base + 16#64) (by fperm h2) (by fperm h1)
            have e3 := eq64 (a := base + 24#64) (by fperm h2) (by fperm h1)
            subst e0 e1 e2 e3
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  intro nm ci ⟨s, hs, hu, hnmI, hciI, _⟩
  obtain ⟨nmS, ciS, hnmS, _, hciS, _, hfind⟩ :=
    hsnd' _ (hSlEq ▸ List.mem_map_of_mem hs) hu
  have hnmEq := v2ObsWire_liveHeapInv_name_det hInvI hInvS hnmI hnmS; subst hnmEq
  have hciEq := io_liveHeapInv_cinfo_det hInvI hInvS hciI hciS; subst hciEq
  exact hfind

private theorem io_edBag_slot_pos {slots : List LkEnvSlot} {ent : LkEnvSlot}
    (hent : ent ∈ slots) (hu : (ent.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots slots ent.name ∧ 0 < bagOfEnvSlots slots ent.cinfo := by
  induction slots with
  | nil => cases hent
  | cons a as ih =>
    unfold bagOfEnvSlots
    rcases List.mem_cons.mp hent with rfl | htl
    · rw [ite_eq_left hu]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases ha : (a.state &&& 3#64) = 1#64
      · rw [ite_eq_left ha]; dsimp only [bagAdd]; omega
      · rw [ite_eq_right ha]; exact ⟨h1, h2⟩

private theorem io_reflects_mono {H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hwf2 : LkHeapWf H2) (hle : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 H2)
    (hAll : ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H1 s.name nm ∧ LiveCInfoIn H1 s.cinfo ci ∧ ci.name = nm)
    (hRef1 : LkEnvDataReflectsLkEnv H1 ed lkenv) :
    LkEnvDataReflectsLkEnv H2 ed lkenv := by
  intro nm ci ⟨s, hs, hu, hnm2, hci2, hcn⟩
  have hpos := io_edBag_slot_pos hs hu
  obtain ⟨nm1, ci1, hnm1, hci1, hcn1⟩ := hAll s hs hu
  have hnm1_2 := liveNameIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hnm1
  have hci1_2 := liveCInfoIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hci1
  have hnmEq := liveNameIn_func hwf2 hnm2 hnm1_2; subst hnmEq
  have hciEq := liveCInfoIn_func hwf2 hci2 hci1_2; subst hciEq
  exact hRef1 nm ci ⟨s, hs, hu, hnm1, hci1, hcn1⟩

private theorem io_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hSub : ∀ q, S1 q → S2 q) (hcl : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  obtain ⟨S_ok, _, hCl, hRt⟩ := hcl
  refine ⟨fun p => S_ok p ∧ HeapReach H S1 p, fun _ h => h.2, fun p ⟨hp, hr⟩ => ?_, fun q hq => ?_⟩
  · obtain ⟨o, hH, hM, hE⟩ := hCl p hp
    exact ⟨o, hH, hM, fun q hq =>
      (hE q hq).imp id (fun h => h.imp id (fun hok => ⟨hok, TwoZoneReach.step hr hq⟩))⟩
  · exact (hRt q (hSub q hq)).imp id (fun h => h.imp id (fun hok => ⟨hok, TwoZoneReach.root hq⟩))

private def ioStd3L1Callees : List SigEntry :=
  [ ("lk_sf_env_find_local", [i64, i64, i64], [i64]), ("lk_is_scalar", [i64], [i32])
  , ("lk_obj_tag", [i64], [i32]), ("lk_ctor_get", [i64, i32], [i64])
  , ("lk_ctor_get_uint8", [i64, i32], [i32]), ("lk_dec", [i64, i64], [i32])
  , ("lk_decl_kind", [i64], [i32]), ("lk_decl_is_unsafe_induct", [i64], [i32])
  , ("lk_decl_induct_types", [i64], [i64]), ("lk_indtype_name", [i64], [i64])
  , ("lk_indtype_ctors", [i64], [i64]), ("lk_ctor_decl_name", [i64], [i64])
  , ("lk_sc_name_is_str1", [i64, i64, i64, i64], [i32])
  , ("lk_sc_name_is_str2", [i64, i64, i64, i64, i64, i64], [i32])
  , ("lk_sc_lvl_is_param", [i64, i64, i64], [i32]), ("lk_sc_expr_is_bvar", [i64, i64], [i32])
  , ("lk_sc_expr_is_sort_zero", [i64], [i32])
  , ("lk_sc_expr_is_const1_lvl", [i64, i64, i64, i64, i32, i64], [i32])
  , ("lk_sc_std_quot_tag", [i64], [i32]), ("lk_sc_check_canon_std3_axiom", [i64, i64], [i32]) ]

private theorem io_preDeclHooks_has_std3_sound (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64])) :
    (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hFoldPrev : ∀ {Γ : Env} {fs : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree Γ → Γ.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ_ad Γ fs).Has g S := by
    intro Γ fs g as bs S hxf hG hnin
    induction fs generalizing Γ with
    | nil => exact fun xs m Q X hs => hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
    | cons f fs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      exact ih (extendFnEnv_xFree ro Ψ_ad Γ f)
        (fun xs m Q X hs => by
          dsimp only [extendFnEnv]; rw [ite_eq_right hnin.1]
          exact hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)) hnin.2
  have hL1xFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  let preStd3 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns
  let ΓpreStd3 := foldFnEnv ro Ψ_ad Γ0 preStd3
  have hShortPre : ΓpreStd3.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]) :=
    hFoldPrev hxb hShortNm (by decide)
  have hS3 : (foldFnEnv ro Ψ_ad ΓpreStd3 lkSfV2Std3Src_fns).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
    let ΓL := sfCanonΓL1 lkSfRtLiveMod ro
    let ΓG := foldFnEnv ro sfBotCodeSpec ΓL lkSfV2GuardSrc_fns
    let ΓSG := foldFnEnv ro sfBotCodeSpec ΓG [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
    have hStrWf : lk_v2_ind_mk_short_str.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_str (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hNmWf : lk_v2_ind_mk_short_name.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_name (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hStrLe : ∀ xs m Q X, extendFnEnv ro sfBotCodeSpec ΓG lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X →
        extendFnEnv ro sfBotCodeSpec ΓL lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      dsimp only [ΓG] at hg
      rw [foldFnEnv_eq_of_not_mem (by decide : "lk_alloc_string" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
        at hg
      exact hL1xFree _ _ _ _ _ _ _ _ hg
    have hNmLe : ∀ xs m Q X, ΓSG "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X →
        ΓpreStd3 "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; apply hShortPre xs m Q X
      dsimp only [ΓSG, foldFnEnv, extendFnEnv] at h ⊢
      have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
      rw [ite_eq_left hEqNm] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
        (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
          ("lk_name_mk_str", [i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hStrLe x m' P E hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_anon" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_mk_str" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
    have hPreAgree : ∀ g a b,
        (g, a, b) ∈ ioStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · have hninG : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hD : ioStd3L1Callees.all (fun s =>
              !((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
                lk_v2_ind_mk_short_name]).map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hninP : g ∉ preStd3.map Fn.name := by
          intro hbad
          have hD : ioStd3L1Callees.all (fun s =>
              !(preStd3.map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hEqG : ΓSG = foldFnEnv ro sfBotCodeSpec ΓL
            (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]) := by
          dsimp only [ΓSG, ΓG]; rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree]
        rw [hEqG, foldFnEnv_eq_of_not_mem hninG] at hg
        exact hFoldPrev hxb (fun x m' Q' X' h => hL1Ro _ _ _ x m' Q' X' h) hninP
          xs m P E (hL1xFree g a b xs m P _ E hg)
      · simp only [List.mem_singleton] at hmN; rcases hmN with ⟨rfl, rfl, rfl⟩
        exact hNmLe xs m P E hg
    have hStep1 : ∀ (allowed : List SigEntry) (f : Fn) (Γ1 Γ2 : Env),
        f.Wf → f.callsOk allowed [] →
        (∀ g a b, (g, a, b) ∈ allowed → ∀ xs m P E, Γ1 g a b xs m P E → Γ2 g a b xs m P E) →
        ∀ g a b, (g, a, b) ∈ f.sig :: allowed →
          ∀ xs m P E, extendFnEnv ro sfBotCodeSpec Γ1 f g a b xs m P E →
            extendFnEnv ro Ψ_ad Γ2 f g a b xs m P E := by
      intro allowed f Γ1 Γ2 hwf hc hA g a b hm xs m P E hg
      by_cases hgf : g = f.name
      · subst hgf; dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_left rfl] at hg ⊢
        obtain ⟨rfl, rfl, hw⟩ := hg
        exact ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hwf hc hA xs m P _ hw⟩
      · dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_right hgf] at hg ⊢
        rcases List.mem_cons.mp hm with hEq | hIn
        · exact absurd (congrArg Prod.fst hEq) hgf
        · exact hA g a b hIn xs m P _ hg
    let A0 := ioStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig]
    have h1 := hStep1 A0 lk_sf_v2_env_has_canon_eq ΓSG ΓpreStd3
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) hPreAgree
    have h2 := hStep1 _ lk_sf_v2_env_has_canon_iff _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h1
    have h3 := hStep1 _ lk_sf_v2_env_has_canon_nonempty _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h2
    have h4 := hStep1 _ lk_sf_v2_env_has_canon_quot_types _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h3
    have h5 := hStep1 _ lk_sf_v2_check_std3_decl _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h4
    intro xs m Q X hs
    have hGate := sfV2Std3GateEnv_has_v2_check_std3_decl_sound ro sfBotCodeSpec hndRt xs m Q X hs
    have hGateEq : sfV2Std3GateEnv ro sfBotCodeSpec =
        foldFnEnv ro sfBotCodeSpec ΓSG lkSfV2Std3Src_fns := by
      unfold sfV2Std3GateEnv sfV2Std3GateFns; dsimp only [ΓSG, ΓG, ΓL]
      rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree, foldFnEnv_append ro sfBotCodeSpec hL1xFree]
    rw [hGateEq] at hGate
    exact h5 "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32] List.mem_cons_self
      xs m Q X hGate
  have hSp : lkSfV2AdPostPreDeclHooks = preStd3 ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb] := rfl
  rw [hSp, foldFnEnv_append ro Ψ_ad hxb, foldFnEnv_append ro Ψ_ad hxb]
  exact hFoldPrev (fs := [lk_sf_v2_accel_cb]) (foldFnEnv_xFree _ _ _ _) hS3 (by decide)

private theorem io_preDeclHooks_has_addDecl_v2 (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0) :
    (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (v2EnvAddDeclNonIndSpec Ψ_ad) := by
  have hSp : lkSfV2AdPostPreDeclHooks =
      lkAddDecl_fns ++ (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
        lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  rw [hSp, foldFnEnv_append ro Ψ_ad hxb]
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem (by decide : "lk_env_add_decl" ∉
    (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
     lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name)]
  exact foldFnEnv_xFree ro Ψ_ad Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _
    (v2AdPost_has_env_add_decl_v2 ro Ψ_ad hxb hL1 xs m Q X hs)

private theorem io_hmCells0_of_tz {rt envRaw stRaw : BitVec 64} {H_i : LkHeapMap}
    {ext_i : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m_i : Mem 64}
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R0) m_i := by
  obtain ⟨mT, mR, huT, hdT, hT0, hR0⟩ := sep_iff.mp (by fperm hm :
    (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ _) m_i)
  obtain ⟨Ru, hmu⟩ := ed_i.upEnv_zero (by fperm hR0 : (ed_i.mem (H_i, ext_i) envRaw ⋆ _) mR)
  unfold LkDecodeTcStateData.mem at hT0
  have h2 := sep_iff.mpr ⟨mT, mR, huT, hdT, hT0, hmu⟩
  exact ⟨_, by fperm h2⟩

private theorem io_split_ctx_ops_m2 {rt envRaw stRaw ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    {H1 : LkHeapMap} {extCO : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {ext_i : AllocMap} {mH_i m2 : Mem 64} (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap ≤ 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap ≤ 2 ^ 64)
    (hm2 : (region opsRaw oCap ⋆ region ctxRaw cCap ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
      td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m2) :
    ∃ c0 c1 c2 c3 c4 c5 o0 o1 o2 o3 o4 o5 o6 o7 mRest2,
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRest2) m2 ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
       td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
       region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mRest2 := by
  have hm2a := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
    (by omega) (by omega) (by fperm hm2 : (region ctxRaw cCap ⋆ _) m2)
  have hm2b := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
    (by omega) (by omega) (by fperm hm2a : (region opsRaw oCap ⋆ _) m2)
  obtain ⟨mC40, mRC40, huC40, hdC40, hC40, hRC40⟩ :=
    sep_iff.mp (by fperm hm2b : (region ctxRaw 40 ⋆ _) m2)
  obtain ⟨c0, c1, c2, c3, c4, c5, hmC40⟩ := dl_region40_to_ctx hC40
  obtain ⟨mO56, mRO56, huO56, hdO56, hO56, hRO56⟩ := sep_iff.mp
    (by fperm (sep_iff.mpr ⟨mC40, mRC40, huC40, hdC40, hmC40, hRC40⟩) : (region opsRaw 56 ⋆ _) m2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmO56⟩ := dl_region56_to_ops hO56
  obtain ⟨mCO2, mRest2, huCO2, hdCO2, hCO2, hRest2⟩ := sep_iff.mp
    (by fperm (sep_iff.mpr ⟨mO56, mRO56, huO56, hdO56, hmO56, hRO56⟩) :
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆
       (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
        td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m2)
  exact ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2,
    sep_iff.mpr ⟨mCO2, mRest2, huCO2, hdCO2, hCO2, rfl⟩, hRest2⟩

private theorem io_init_slots_of_loopInv {rt envRaw : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H_i, ext) envRaw ed)
    (hInvH : LkLiveHeapInv rt H_i m)
    (hRef : LkEnvDataReflectsLkEnv H_i ed lkenv)
    (hLoop : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m)
    (hm : (ed.mem (H_i, ext) envRaw ⋆ F) m) :
    ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel ∧
    (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H_i ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H_i ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H_i ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_i ent.cinfo ci) := by
  obtain ⟨Fs, hmFs⟩ := hLoop.2.2.2.2.2
  have hInvS : LkLiveHeapInv rt H_s m := hLoop.2.2.2.2.1
  obtain ⟨mEL, mREL, huEL, hdEL, hEL, _⟩ := sep_iff.mp (by
    fperm [UnivAddDeclIndWpBase.SfLiveEnvCore, lkConcreteHeapDen] hmFs :
    (lkEnvLiveMem H_s envRaw lkenv ⋆ (LkLiveHeapInvCore rt H_s ⋆ Fs)) m)
  rcases hEL with ⟨_, es', cap', len', tm', ver', ug', qi', tl', slots',
    hqi', htl', hsl', _, _, hcmp', hmEL0⟩
  have hmEL : (lkEnvStructMem envRaw es' cap' len' tm' qi' tl' ⋆
      cell64 (envRaw + 40#64) ver' ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) ug' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mREL) m :=
    by have t := sep_iff.mpr ⟨mEL, mREL, huEL, hdEL, hmEL0, rfl⟩; fperm t
  have hFullD : ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hm
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED; have hcap0 := (hEnv.1.2.1 hes).1
      rw [hcap0] at hED; rw [hcap0, ite_eq_left rfl, sep_emp, hes]
      exact ⟨F, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
        rw [ite_eq_right hcne]
        have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hmEL
  have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
  have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
  have hQi : ed.qi = qi' := eq32 (by fperm hRF) (by fperm hmEL)
  have hTl : ed.tl = tl' := eq32 (by fperm hRF) (by fperm hmEL)
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    have hSlLen : ed.slots.length = ed.cap.toNat := by
      by_cases hes : ed.es = 0#64
      · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
      · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
    by_cases hc0 : ed.cap = 0#64
    · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', ← hCap, hc0]; rfl),
        List.eq_nil_of_length_eq_zero (l := ed.slots) (by rw [hSlLen, hc0]; rfl)]; rfl
    · rw [ite_eq_right hc0] at hRF; rw [← hCap, ite_eq_right hc0, ← hEs] at hmEL
      have hDetS : ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
          {R1 R2 : Mem 64 → Prop}, s1.length = s2.length →
          (lkEnvSlots base s1 ⋆ R1) m → (lkEnvEntriesMem base s2 ⋆ R2) m →
          s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2; dsimp only at h1 h2
            have e0 := eq64 (a := base) (by fperm h2) (by fperm h1)
            have e1 := eq64 (a := base + 8#64) (by fperm h2) (by fperm h1)
            have e2 := eq64 (a := base + 16#64) (by fperm h2) (by fperm h1)
            have e3 := eq64 (a := base + 24#64) (by fperm h2) (by fperm h1)
            subst e0 e1 e2 e3
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  have hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H_i ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H_i ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hRef nm ci ⟨ent, hent, hu, hnm, hci, hcn⟩⟩
  refine ⟨hQi ▸ hqi', hTl ▸ htl', hSnd0, fun nm ci hf => ?_⟩
  obtain ⟨ent, hent, hu, hnmS, _, _⟩ := hcmp' nm ci hf
  rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
  obtain ⟨nm0, ci0, hnm0, hh0, hci0, _, hf0⟩ := hSnd0 s hs hu
  have hnmEq := v2ObsWire_liveHeapInv_name_det hInvH hInvS hnm0 hnmS; subst hnmEq
  have hciEq := Option.some.inj (hf0.symm.trans hf); subst hciEq
  exact ⟨s, hs, hu, hnm0, hh0, hci0⟩

private theorem io_twoZone_to_sfEnvLiveCore {rt envRaw : BitVec 64} {lkenv : LkEnv}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {R_bag : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ed.bag R_bag))
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F) m) :
    ∃ F_s : Mem 64 → Prop, (SfEnvLiveCore rt H envRaw lkenv ⋆ F_s) m := by
  obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (ed.mem (H, ext) envRaw ⋆ F)) m)
  have hPersEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext mx; apply propext
    exact ⟨fun ⟨a, _, hdA, _, hE⟩ => by
        have ha : a = [] := by
          cases a with
          | nil => rfl
          | cons p _ =>
            obtain ⟨o, ho⟩ := (hdA p).mpr List.mem_cons_self
            simp [LkPersistMap.empty] at ho
        subst ha; exact hE,
      fun hm0 => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h => by simp [LkPersistMap.empty] at h, hm0⟩⟩
  rw [hPersEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, hdelLen,
    _, _, _, hcap0, hcapPos, hrawInLive, hobjWf, _, hmZ⟩
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hCapEq0 : ed.cap = 0#64 → ed.es = 0#64 ∧ ed.len = 0#64 := fun hc0 => by
    by_cases hes : ed.es = 0#64
    · exact ⟨hes, (hEnv.1.2.1 hes).2.1⟩
    · have hpos := (hEnv.1.2.2 hes).1; rw [hc0] at hpos; exact absurd hpos (by decide)
  have hCapNe0 : ed.cap ≠ 0#64 → ed.es ≠ 0#64 ∧ (ed.cap &&& (ed.cap - 1#64)) = 0#64 ∧
      ed.cap.toNat < 2 ^ 59 ∧ ed.cap.toNat * 32 ≤ allocCap (ed.cap.toNat * 32) ∧
      allocCap (ed.cap.toNat * 32) ≤ 2 ^ 64 ∧
      live ed.es = some (allocCap (ed.cap.toNat * 32)) := by
    intro hne; have hes : ed.es ≠ 0#64 := fun h0 => hne (hEnv.1.2.1 h0).1
    have hE := hEnv.1.2.2 hes; have hTok := hE.2.2.2.2.2.1
    have hExtEs : ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
      obtain ⟨mE, _, _, _, hED, _⟩ := sep_iff.mp hRest
      unfold LkDecodeEnvData.mem at hED; rw [ite_eq_right hes, hTok] at hED; exact hED.2.1.1
    exact ⟨hes, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hrawInLive ed.es _ hExtEs⟩
  have hCntU : lkEnvCountUsed ed.slots = ed.len.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).2.1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.1
  have hPwf : LkEnvProbeWf ed.slots := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).2.2.2.1]; exact fun _ h => by simp at h
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.1
  have hUnu : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.2.1 ent hent hu
  have hEnvPart : ∀ mE, ed.mem (H, ext) envRaw mE →
      (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
       (if ed.cap = 0#64 then emp
        else lkEnvSlots ed.es ed.slots ⋆
             region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
               (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32))) mE := by
    intro mE hmE; unfold LkDecodeEnvData.mem at hmE
    by_cases hc0 : ed.cap = 0#64
    · have hes : ed.es = 0#64 := (hCapEq0 hc0).1
      rw [ite_eq_left hes] at hmE; rw [ite_eq_left hc0, sep_emp, hes]; exact hmE.2.2
    · have hes : ed.es ≠ 0#64 := (hCapNe0 hc0).1
      have hTok := (hEnv.1.2.2 hes).2.2.2.2.2.1
      rw [ite_eq_right hes, hTok] at hmE; rw [ite_eq_right hc0]
      dsimp only [lkDecodeModel] at hmE
      unfold UnivDecodeBridgeWpBase.lkDecodeRawSlack at hmE; fperm hmE.2.2
  have hDelIdle :
      ∀ mx, lkDelStackMem rm [] dsRest dsCapBytes mx → LkDelStackIdleMem rm live mx := by
    intro mx hmx
    refine ⟨hdelLen, fun hc0 => ⟨(hcap0 hc0).1, by
      unfold lkDelStackMem at hmx; rwa [ite_eq_left hc0] at hmx⟩, fun hcp => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcapPos hcp
    refine ⟨dsRest, dsCapBytes, h1, h2, h3, h4, by simpa using h5, ?_⟩
    unfold lkDelStackMem at hmx; rw [ite_eq_right (by omega)] at hmx
    simpa only [List.nil_append] using hmx
  have hFull0 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      ed.mem (H, ext) envRaw ⋆ F) m := by
    have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩; fperm t
  have hFull2 := sep_mono (P := ed.mem (H, ext) envRaw) hEnvPart (by fperm hFull0)
  refine ⟨lkHeapObjsMem LkHeapMap.empty [] ⋆ F, ?_⟩
  exact sep_mono
    (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆
      lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp
       else lkEnvSlots ed.es ed.slots ⋆
            region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
              (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)))
    (P' := SfEnvLiveCore rt H envRaw lkenv)
    (fun _ hx => ⟨ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, ed.slots,
      regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
        have hw := hobjWf p o (Or.inl hp)
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          hInv.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩,
      hEnv.1.1, hQi, hTl, hSlLen, hCapEq0, hCapNe0, hCntU, hPwf, hSnd, hCmp, hUnu, by
        have h1 := sep_mono (P := lkDelStackMem rm [] dsRest dsCapBytes) hDelIdle (by fperm hx)
        fperm h1⟩)
    (by fperm hFull2)

private theorem io_build_run3_and_loop3
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev
     csH : BitVec 64} {cCap oCap blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H_i H1 H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i m3 : Mem 64}
    (hrt : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hOps48 : opsRaw + 48#64 ≠ 0#64) (hCtxNone : ext_i ctxRaw = none)
    (hOpsNone : (ext_i.insert ctxRaw cCap) opsRaw = none)
    (hleEd1 : LkHeapLeOn (HeapReach H_i (rcSupp ed_i.bag)) H_i H1)
    (hEnv1 : v2AlignEnvInv (H1, ext_i) envRaw ed_i)
    (hTc1 : v2AlignTcInv (H1, ext_i) stRaw envRaw td_i)
    (hInv1 : v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hBlk1 : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H1, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hQi_i : ((ed_i.qi &&& 1#32) != 0#32) = lkenv.quotInit)
    (hTl_i : ed_i.tl.toNat = lkenv.trustLevel)
    (hSnd_i : ∀ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H_i ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H_i ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp_i : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H_i ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_i ent.cinfo ci)
    (hL : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i)
    (hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3) :
    let extCO := (ext_i.insert ctxRaw cCap).insert opsRaw oCap
    let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mHx =>
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
        st hB mHx ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
      (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → st.2 q = some c)
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3 ∧
    SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H1 m3 ∧
    (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed_i.mem (H1, extCO) envRaw ⋆ td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 := by
  intro extCO HookInv F_out
  let extC := ext_i.insert ctxRaw cCap
  have hKeepCO : ∀ q c, ext_i q = some c → extCO q = some c := fun q c hq => by
    have hne1 : q ≠ ctxRaw := fun he => by rw [he, hCtxNone] at hq; cases hq
    have h1 : extC q = some c := by dsimp only [extC]; rw [AllocMap.insert_ne _ hne1]; exact hq
    have hne2 : q ≠ opsRaw := fun he => by
      dsimp only [extC] at h1; rw [he, hOpsNone] at h1; cases h1
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hne2]; exact h1
  have hCtxNeOps : ctxRaw ≠ opsRaw := fun he => by
    rw [← he] at hOpsNone; simp [AllocMap.insert_self] at hOpsNone
  have hCtxE_CO : extCO ctxRaw = some cCap := by
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hCtxNeOps]; exact AllocMap.insert_self _ _ _
  have hOpsE_CO : extCO opsRaw = some oCap := AllocMap.insert_self _ _ _
  have hSpCO : ∀ q c, extCO q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) ∨
      v2TcCacheBufs td_i q = some c ∨ q ∈ mH_i ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := by
    intro q c hq
    by_cases hqo : q = opsRaw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqo))))))
    by_cases hqc : q = ctxRaw; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqc)))))
    dsimp only [extCO] at hq; rw [AllocMap.insert_ne _ hqo, AllocMap.insert_ne _ hqc] at hq
    rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne', rfl⟩ | hT' | hF'
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hne', rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hT')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF' mH_i rfl)))))
  have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed_i.mem (H1, extCO) envRaw ⋆ td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out) m3 := by
    have hE' := sep_mono (P := ed_i.mem (H1, ext_i) envRaw)
      (fun _ h => lkDecodeEnvData_preserve_on (stA := (H1, ext_i)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) (by fperm hm3)
    have hT' := sep_mono (P := td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw)
      (fun _ h => lkDecodeTcStateData_preserve_on (stA := (H1, ext_i)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) (by fperm hE')
    dsimp only [F_out]; fperm hT'
  have hSnd1 : ∀ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu; obtain ⟨nm, ci, hn, hh, hc, hcn, hf⟩ := hSnd_i ent hent hu
    have hpos := io_edBag_slot_pos hent hu
    exact ⟨nm, ci, liveNameIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hn,
      hh, liveCInfoIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hc, hcn, hf⟩
  have hCmp1 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci := by
    intro nm ci hf; obtain ⟨ent, hent, hu, hn, hh, hc⟩ := hCmp_i nm ci hf
    have hpos := io_edBag_slot_pos hent hu
    exact ⟨ent, hent, hu,
      liveNameIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hn, hh,
      liveCInfoIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hc⟩
  obtain ⟨_, hCore3⟩ := io_twoZone_to_sfEnvLiveCore (ext := extCO)
    (R_bag := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))) hEnv1
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1) hQi_i hTl_i hSnd1 hCmp1
    (by fperm hm3')
  exact ⟨⟨hrt, hCtxNe, hOpsNe, hOps48, hEnv1, hTc1, hInv1, mH_i,
     ⟨dl_mvBlkMem_mono (LkHeapLeOn.refl _ H1) (fun q c _ h => hKeepCO q c h) hBlk1,
      hCtxE_CO, hOpsE_CO, fun q c _ h => hKeepCO q c h⟩, hSpCO, hm3'⟩,
    gfa_sfEnvLiveCore_to_loopInv hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hCore3,
    by dsimp only [F_out] at hm3'; fperm hm3'⟩

private theorem io_mv_ind_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv)
    {rt blk envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {ext0 extSE : AllocMap} {mOut : Mem 64}
    {d : LkDecl} {H : LkHeapMap} {ext : AllocMap} {rest ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hAINe : pAI ≠ 0#64) (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hΨAI : ∀ xs m0 Q0 X0,
      sfV2SimpleIndEnv ro Ψ_ind
        (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
        "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hDeclNe : declPtr ≠ 0#64) (hDecl : LiveDeclIn H declPtr d) (hrootD : 0 < rest declPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (fun st hB mH =>
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
          st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
        (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c))
      rest (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
      H ext ex hBag ed td le errSlot m) :
    let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mH =>
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
      (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c)
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    UnivDeclStepTotalSafeAddDeclBase.lkTcAddInductiveExtSpec Ψ_ad
      (rt, opsRaw, 0#64, envRaw, declPtr, ()) m
      (fun (_ok, _err, ()) m' =>
        ∃ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
          (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' es' : BitVec 32),
          LkHeapLeOn (HeapReach H (rcSupp rest)) H H' ∧
          v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
            rest F_out H' ext' ex' hBag' ed' td' le' es' m')
      (fun _ _ _ _ => False) := by
  intro HookInv F_out
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH,
    ⟨hBlk, hCtxE, hOpsE, hSE⟩, hSp, hm⟩
  let F_co : Mem 64 → Prop :=
    Eq mH ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  let R0 : Bag := bagAdd ex (bagAdd hBag rest)
  have hSplit0 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_co) := by
    intro q c hq
    rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hT | hH | rfl | rfl | hF
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hT))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mH ⋆ R) mF := ⟨_, by dsimp only [F_co] at hF; fperm hF⟩
        exact sep_mem_of_left h1 fun _ he => he ▸ hH))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, h1⟩ : ∃ R, (cell64 q stRaw ⋆ R) mF := ⟨_, by unfold lkSfCtxMem at hF; fperm hF⟩
        exact sep_mem_of_left h1 fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, h1⟩ : ∃ R, (cell64 q pChk ⋆ R) mF :=
          ⟨_, by unfold lkAddDeclTcOpsMem at hF; fperm hF⟩
        exact sep_mem_of_left h1 fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, h1⟩ : ∃ R, (F_out ⋆ R) mF :=
          ⟨_, by dsimp only [F_co, F_out] at hmF ⊢; fperm hmF⟩
        exact sep_mem_of_left h1 hF))))
  have hFr0 : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_co) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := 0#64) hSplit0 q c hq mx
      (by fperm hmx)
  have hInv0 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag R0)) :=
    v2HeapInv_weaken (fun q => by dsimp only [R0, bagAdd]; omega) hInv
  refine v2IndDispatch_of_wired86_Γ1b (Ψ := Ψ_ind) (Ψ1b := Ψ1b) (Ψ_ad := Ψ_ad)
    (F_rest := F_co) (R0 := R0) api ro hnd hB hΨAI
    hopsNe hops48 hAINe hrtNe hctxNe hEnv.1.1 hTc.1.1 hDeclNe hEnv.1 hTc.1 hEnv.2 hTc.2 hDecl
    (TwoZoneReach.root (by dsimp only [rcSupp, R0, bagAdd]; omega)) hInv0 hSplit0 hFr0
    (by dsimp only [F_co, F_out] at hm ⊢; fperm hm)
    fun _ _ H' ext' ed' td' errSlot' m1 hle0 hKeep hEnv1 hTc1 hAr1 hNg1 hInv1
      ⟨mF', hmF', hSp1, _, hm1⟩ => by
      have hleH : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H' :=
        hle0.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
      have hleR : LkHeapLeOn (HeapReach H (rcSupp rest)) H H' :=
        hle0.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
      have hKeepH : ∀ q c, q ∈ mH → ext q = some c → ext' q = some c := fun q c hq hqc => by
        obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hqc
        exact hKeep q c (Or.inr (Or.inr fun mF hF => by
          obtain ⟨_, hM⟩ : ∃ R, (Eq mH ⋆ R) mF := ⟨_, by dsimp only [F_co] at hF; fperm hF⟩
          exact sep_mem_of_left hM fun _ he => he ▸ hq)) ⟨h1, h2, h3⟩ hqc
      have hCtxE' : ext' ctxRaw = some cCap := by
        obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hCtxE
        exact hKeep ctxRaw cCap (Or.inr (Or.inr fun mF hF => by
          obtain ⟨_, hC⟩ : ∃ R, (cell64 ctxRaw stRaw ⋆ R) mF :=
            ⟨_, by unfold lkSfCtxMem at hF; fperm hF⟩
          exact sep_mem_of_left hC fun _ hc => dl_cell64_base hc)) ⟨h1, h2, h3⟩ hCtxE
      have hOpsE' : ext' opsRaw = some oCap := by
        obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hOpsE
        exact hKeep opsRaw oCap (Or.inr (Or.inr fun mF hF => by
          obtain ⟨_, hO⟩ : ∃ R, (cell64 opsRaw pChk ⋆ R) mF :=
            ⟨_, by unfold lkAddDeclTcOpsMem at hF; fperm hF⟩
          exact sep_mem_of_left hO fun _ hc => dl_cell64_base hc)) ⟨h1, h2, h3⟩ hOpsE
      have hSE' : ∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → ext' q = some c := by
        intro q c hq h0
        have hqc := hSE q c hq h0
        obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hqc
        exact hKeep q c (hq.imp id Or.inl) ⟨h1, h2, h3⟩ hqc
      have hm1' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
          ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32 ⋆
          F_out) m1 := by
        have h0 := sep_mono (P := Eq mF') (fun _ he => he ▸ hmF') (by fperm hm1)
        dsimp only [F_co, F_out] at h0 ⊢; fperm h0
      have hmFReg : (region ctxRaw cCap ⋆ (region opsRaw oCap ⋆ Eq mH)) mF' := by
        have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32)
          (fun _ h => dl_ctx_to_region40 h) (by dsimp only [F_co] at hmF'; fperm hmF')
        have h2 := sep_mono
          (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32)
          (fun _ h => dl_ops_to_region56 h) (by fperm h1)
        have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
        rw [show 40 + (cCap - 40) = cCap by omega] at h3
        have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
        rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
      have hSp' : ∀ q c, ext' q = some c →
          q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
          v2TcCacheBufs td' q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
          (∀ mF, F_out mF → q ∈ mF) := by
        intro q c hq
        rcases hSp1 q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, rfl⟩ | hT | hF
        · exact absurd rfl h0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hT)))
        · have hqF : q ∈ mF' := hF mF' rfl
          obtain ⟨mC, mRest1, hu1, _, hC, hR1⟩ := sep_iff.mp hmFReg
          rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF
          rcases hqF with hqC | hqR1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (dl_live_in_region_eq (by fperm hm1 : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
                _) m1)
                hCtxE' hq ⟨mC, hC, hqC⟩).1)))))
          · obtain ⟨mO, mH1, hu2, _, hO, hH1⟩ := sep_iff.mp hR1; subst hH1
            rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqR1
            rcases hqR1 with hqO | hqH
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (dl_live_in_region_eq (by fperm hm1 :
                  (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ _) m1)
                  hOpsE' hq ⟨mO, hO, hqO⟩).1))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqH))))
      exact ⟨H', ext', ex, hBag, ed', td', le, errSlot', hleR, hrtNe, hctxNe, hopsNe, hops48,
        ⟨hEnv1, hAr1⟩, ⟨hTc1, hNg1⟩,
        v2HeapInv_weaken (fun q => by dsimp only [R0, bagAdd]; omega) hInv1,
        mH, ⟨dl_mvBlkMem_mono hleH hKeepH hBlk, hCtxE', hOpsE', hSE'⟩, hSp', hm1'⟩

private theorem io_free_co_preserve_core
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {d : LkDecl} {env : Spec.VEnv}
    {H2 : LkHeapMap} {ext2 : AllocMap} {ex2 hBag2 rest_i : Bag}
    {ed2 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {le2 es2 rc : BitVec 32}
    {mH2 m4 : Mem 64}
    (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCtxE2 : ext2 ctxRaw = some cCap) (hOpsE2 : ext2 opsRaw = some oCap)
    (hEnv2 : v2AlignEnvInv (H2, ext2) envRaw ed2)
    (hTc2 : v2AlignTcInv (H2, ext2) stRaw envRaw td2)
    (hInv2 : v2HeapInv H2 (bagAdd ex2 (bagAdd ed2.bag (bagAdd td2.bag (bagAdd hBag2 rest_i)))))
    (hSp2 : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q ∈ mH2 ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF))
    (hm4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆
      td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2 ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m4)
    (hSnd4 : rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
        EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
        LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
        (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
    (hEnvLe0 : Spec.VEnv.empty.LE env) :
    lkCps c0MheapFreeSpec (rt, opsRaw, ())
      (fun _ m5 => lkCps c0MheapFreeSpec (rt, ctxRaw, ())
        (fun _ m6 => rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
            (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m6) m5) m4 := by
  have hSp2' : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q = ctxRaw ∨ q = opsRaw ∨ q ∈ mH2 := by
    intro q c hq
    rcases hSp2 q c hq with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
    · have hmReg4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
          (region ctxRaw cCap ⋆ region opsRaw oCap ⋆
            (ed2.mem (H2, ext2) envRaw ⋆ td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆
              Eq mH2))) m4 := by
        have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32)
          (fun _ h => dl_ctx_to_region40 h) (by fperm hm4)
        have h2 := sep_mono
          (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32)
          (fun _ h => dl_ops_to_region56 h) (by fperm h1)
        have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
        rw [show 40 + (cCap - 40) = cCap by omega] at h3
        have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
        rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
      obtain ⟨mF4, _, _, _, hmF4, _⟩ := sep_iff.mp (by fperm hm4 :
        ((region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆ _) m4)
      have hqF4 : q ∈ mF4 := h8 mF4 hmF4
      obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmF4
      rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF4
      rcases hqF4 with hqC | hqO
      · obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp (by fperm hmReg4 : (region ctxRaw cCap ⋆ _) m4)
        have hqInC : q ∈ mC := by
          have h0 := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hC)
          rw [sep_emp] at h0; obtain ⟨_, mCs', hu', _, _, hCs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hCs' q).mpr ((region_mem_iff hCs q).mp hqC)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hCtxE2 hq ⟨mC, hC, hqInC⟩).1))))
      · obtain ⟨mO, _, _, _, hO, _⟩ := sep_iff.mp (by fperm hmReg4 : (region opsRaw oCap ⋆ _) m4)
        have hqInO : q ∈ mO := by
          have h0 := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hO)
          rw [sep_emp] at h0; obtain ⟨_, mOs', hu', _, _, hOs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hOs' q).mpr ((region_mem_iff hOs q).mp hqO)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hOpsE2 hq ⟨mO, hO, hqInO⟩).1)))))
  refine dl_free_co_generic (F_extra := emp) hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hSp2' hEnv2 hTc2 (by rw [sep_emp]; fperm hm4)
    fun m6 _ hEnv3 _ _ hm6 hrc0 => ?_
  obtain ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf', htr', hal', hle', hCL', hCV', hCore4⟩ :=
    hSnd4 hrc0
  have hInv2m4 : LkLiveHeapInv rt H2 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv2.1.2.2.2.2.2.1
  have hLoop4 : SfDeclLoopInvCastB rt envRaw budSub' bud' oc' lkenv' env' H4 m4 :=
    gfa_sfEnvLiveCore_to_loopInv hwf' htr' hal' (Spec.VEnv.le_trans hEnvLe0 hle') hCore4
  have hRef2 : LkEnvDataReflectsLkEnv H2 ed2 lkenv' :=
    io_reflects_of_sfLoop hEnv2 hInv2m4 hLoop4 (by fperm hm4)
  have ⟨hQi2, hTl2, hSnd2, hCmp2⟩ :=
    io_init_slots_of_loopInv hEnv2 hInv2m4 hRef2 hLoop4 (by fperm hm4)
  obtain ⟨F_s', hCore6⟩ := io_twoZone_to_sfEnvLiveCore (rt := rt) (m := m6)
    (F := td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)
    (R_bag := bagAdd ex2 (bagAdd td2.bag (bagAdd hBag2 rest_i))) hEnv3
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv2) hQi2 hTl2 hSnd2 hCmp2
    (by rw [sep_emp] at hm6; fperm hm6)
  exact ⟨budSub', bud', oc', lkenv', env', H2, F_s', hwf', htr', hal', hle', hCL', hCV', hCore6⟩

/-! ## 3. Clean Inductive Extraction Leaf, MR 204 Wired Discharge, & `lk_sf_v2_check_decl_hooks` -/

public section

/-- **Single-Step `lk_sf_v2_ad_add_inductive` Extraction Leaf (`v2IndObsAdAddIndLeaf`):**
minimal, genuinely inhabitable inductive soundness contract at `Ψ_ad pAI` on aligned Mode-V
two-zone state (`hooks = blk + 400#64 ≠ 0#64`) after `lk_sf_v2_check_std3_decl` has already
verified `LkDeclStd3GateOk`. On `rc = 0#32`, yields `WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧
env.LE env' ∧ LkEnvContainsDecl ∧ VEnvContainsDecl ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4`!
Notice: this leaf requires NO `hTdNg` restriction on `lk_tc_state_init`, while
`v2IndObs_adAddIndLeaf_of_wire` discharges it directly from MR 204's
`v2ObsWire_ad_add_inductive_extract_declContains` (`0` `hFieldBr`, `0` `hNonEasy`, `0` `hSync`)
on any state with `td.ngPfx ≠ lkKernelFreshName`! -/
@[expose] def v2IndObsAdAddIndLeaf (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64)
    (cCap oCap : Nat) (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (isU : Bool)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H1 : LkHeapMap) (extCO : AllocMap)
    (ex_i hBag_i rest_i : Bag) (ed_i : LkDecodeEnvData) (td_i : LkDecodeTcStateData)
    (mH_i m3 : Mem 64) : Prop :=
  rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
  pAI ≠ 0#64 → dP ≠ 0#64 →
  lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
  LkDeclStd3GateOk H1 ed_i (.inductDecl lps np tys isU) →
  LiveDeclIn H1 dP (.inductDecl lps np tys isU) → 0 < rest_i dP →
  v2AlignEnvInv (H1, extCO) envRaw ed_i → v2AlignTcInv (H1, extCO) stRaw envRaw td_i →
  v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
  LkEnvDataReflectsLkEnv H1 ed_i lkenv →
  SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H1 m3 →
  v2ExtFramedSplit extCO 0#64 stRaw envRaw ed_i td_i
    (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) →
  (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
    ed_i.mem (H1, extCO) envRaw ⋆ td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
    Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 →
  Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32]
    (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
    (fun (rc, ()) m4 => rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
        EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
        LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
        VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
        (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
    (fun _ _ _ _ => False)

end

private theorem io_envMetaMatch_of_liveMem {H0 H1 : LkHeapMap} {ext0 : AllocMap}
    {envRaw : BitVec 64} {ed0 : LkDecodeEnvData} {lkenv : LkEnv}
    {R_ed F_l : Mem 64 → Prop} {m : Mem 64}
    (hCore : (lkEnvLiveMem H1 envRaw lkenv ⋆ F_l) m)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hEd0 : (ed0.mem (H0, ext0) envRaw ⋆ R_ed) m) :
    UnivV2IndObsWireBase.v2ObsEnvMetaMatch ed0 lkenv := by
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
      (by fperm hM0 : (cell (t := i32) (envRaw + 32#64) ed0.qi ⋆ _) m)
      (by fperm hLCells : (cell (t := i32) (envRaw + 32#64) qi ⋆ _) m)) ▸ hQi,
    (hEq32 (a := envRaw + 36#64) (v1 := ed0.tl) (v2 := tl)
      (by fperm hM0 : (cell (t := i32) (envRaw + 36#64) ed0.tl ⋆ _) m)
      (by fperm hLCells : (cell (t := i32) (envRaw + 36#64) tl ⋆ _) m)) ▸ hTl⟩

public section

/-- **Direct MR 204 Wired Discharge of `v2IndObsAdAddIndLeaf` (`v2IndObs_adAddIndLeaf_of_wire`):**
on ANY aligned state satisfying `td_i.ngPfx ≠ lkKernelFreshName` + `hIndGuard` + `hS1Sem` +
`hS3Sem` + `hPreInd` (genuinely inhabitable at `lk_sf_v2_check_decl_hooks` and `lk_env_add_decl`!),
MR 204's **`v2ObsWire_ad_add_inductive_extract_declContains`** directly discharges
`v2IndObsAdAddIndLeaf` with **ZERO `hFieldBr`, ZERO `hNonEasy`, ZERO `hSync`**! -/
theorem v2IndObs_adAddIndLeaf_of_wire
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m3 : Mem 64}
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hMpzB : LkHeapMpzBoundWf H1)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hTdNg : ∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hS1Sem : v2ObsIndStage1Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU)
    (hS3Sem : v2ObsWireIndStage3Sem L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hPreInd : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
          ((vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) ∧
          ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop), (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False)) :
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
        io_envMetaMatch_of_liveMem (H1 := H1) (F_l := LkLiveHeapInvCore rt H1 ⋆ F_l)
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
       obtain ⟨nm1, _, hNm1⟩ := hTc1.1.2.2.1
       exact (v2ObsWire_liveHeapInv_name_det hLh0 hLh1 hNm0 (hNgEq ▸ hNm1)) ▸ hTdNg nm1 hNm1⟩
  have hExt := v2ObsWire_ad_add_inductive_extract_declContains (X := fun _ _ _ _ => False) deps
    apiPlain hL2Sub ro hL1Ro hB128 hL1Wf hSemM hSemA S hConst hLoop1.2.1 hLoop1.2.2.1 hS1Sem
    hS3Sem hEntry hPreInd
  refine hΨm _ _ _ _ _ _ _ (hΨAI _ m3 _ (fun _ _ _ _ => False) hExt) ?_
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨hQ4, hEx4⟩ hrc0
  obtain ⟨vd, okInd, lkenv', hOut, hMatch⟩ := hEx4 hrc0
  obtain ⟨hRep, H4, F4, hCore4⟩ := hQ4 hrc0 vd okInd lkenv' hOut
  obtain ⟨budSub', bud', oc', env', hwf', htr', hal', hle', hLkC, hVC⟩ :=
    sfV2Capstone_indExtract_to_wfStd3_declContains hOut hRep (hMatch lps np tys isU rfl).2
  exact ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf', htr', hal', hle', hLkC, hVC, hCore4⟩

/-- **Aligned `lk_sf_v2_check_decl_hooks` Inductive Closure
(`v2IndObs_checkDeclHooks_ind_of_leaf`):**
walks ALL steps of compiled `lk_sf_v2_check_decl_hooks` (`v2DeclDepthNoMDataSpec` →
`v2CheckStd3DeclSoundSpec` → `malloc(40)`/`malloc(56)` → `lk_env_add_decl` → `free(56)`/`free(40)`)
on `d = .inductDecl lps np tys isU`, fusing MR 201's 0-hook inductive memory safety
(`v2IndDispatch_of_wired86_Γ1b`) with `v2IndObsAdAddIndLeaf`! -/
theorem v2IndObs_checkDeclHooks_ind_of_leaf
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      ∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (hIndLeaf : ∀ {ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {cCap oCap : Nat}
        {H1 : LkHeapMap} {m3 : Mem 64},
      v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
        cCap oCap lps np tys isU budSub bud oc lkenv env H1
        ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) ex_i hBag_i rest_i ed_i td_i mH_i m3)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP (.inductDecl lps np tys isU)) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hL : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m_j => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
          VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
          (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
      (fun _ _ _ _ => False) := by
  let d : LkDecl := .inductDecl lps np tys isU
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hFoldL1 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name →
      ΓpreDH.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [ΓpreDH]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Ro _ _ _ xs m Q X (h xs m Q X hs))
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    fun xs m Q X hs => by
      dsimp only [ΓpreDH]
      rw [foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name)]
      exact hxb _ _ _ _ _ _ _ _ (hGd xs m Q X hs)
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSoundSpec :=
    io_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  have hAdSafePre : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ_ad) :=
    io_preDeclHooks_has_addDecl_v2 ro Ψ_ad hxb hL1
  let S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun xs m Q _ =>
    ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)
  have hAdM : SpecMono S_ad := fun xs m Q1 Q2 _ _ h hi =>
    UnivV2CapstoneSoundStepBase.v2PreDeclHooks_postMono ro Ψ_ad hM0 _ _ _ xs m Q1 Q2 _ hi h
  have hAdHas : ΓpreDH.Has "lk_env_add_decl" S_ad := fun xs m Q X hs =>
    foldFnEnv_xFree ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X hs
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ_ad hxb
    (lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad v2DeclDepthNoMDataSpec_mono
      v2CheckStd3DeclSoundSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      hGdPre hS3Pre hMalPre hFreePre hAdHas _ m_i _ _ ?_)
  have hInv_i : LkLiveHeapInv rt H_i m_i :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1
  have hRef_i : LkEnvDataReflectsLkEnv H_i ed_i lkenv :=
    io_reflects_of_sfLoop hE hInv_i hL (by fperm hm)
  have ⟨hQi_i, hTl_i, hSnd_i, hCmp_i⟩ :=
    io_init_slots_of_loopInv hE hInv_i hRef_i hL (by fperm hm)
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := io_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    io_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))), d,
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, hld, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2CheckStd3DeclSoundSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hE.1.1, hne⟩⟩)]
  let restS3 := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))
  have hInvS3 : v2HeapInv H_i (bagAdd ed_i.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hI
  have hFrS3 : LkExtFramed ext_i (ed_i.mem (H_i, ext_i) envRaw ⋆
      (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) :=
    fun q c hqc mx hmx => v2ExtFramed_of_split (H := H_i) (rt := rt) (pool := 0#64) hSp q c hqc mx
      (by fperm hmx)
  refine ⟨H_i, ext_i, restS3, ed_i, d, td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hE, hld, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 H1 m0b hS3Rc _ _ hGate1 hleS3 hEnv1 hInvS3' hm0b => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := hS3Rc.elim (fun h => absurd h hs3_0)
    (fun h => h.elim id (fun h => absurd h hs3_2))
  have hGate : LkDeclStd3GateOk H1 ed_i d := hGate1 hs3_1
  have hleEd1 : LkHeapLeOn (HeapReach H_i (rcSupp ed_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleRest1 : LkHeapLeOn (HeapReach H_i (rcSupp rest_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleH1 : LkHeapLeOn (HeapReach H_i (rcSupp hBag_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleTd1 : LkHeapLeOn (HeapReach H_i (rcSupp td_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hTc1 : v2AlignTcInv (H1, ext_i) stRaw envRaw td_i := dl_alignTc_heap_mono hleTd1 hT
  have hBlk1 := dl_mvBlkMem_mono hleH1 (fun _ _ _ h => h) hBlk
  have hInv1 :
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInvS3'
  have hDecl1 : LiveDeclIn H1 dP d :=
    liveDeclIn_mono_on hleRest1 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hld
  have hRef1 : LkEnvDataReflectsLkEnv H1 ed_i lkenv :=
    io_reflects_mono hInv1.1.1 hleEd1
      (fun s hs hu => let ⟨nm, ci, hn, _, hc, hcn, _⟩ := hSnd_i s hs hu; ⟨nm, ci, hn, hc, hcn⟩)
      hRef_i
  have hm0b' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext_i ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m0b := by
    have h1 := sep_mono (P := td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H_i, ext_i)) (stB := (H1, ext_i)) hx
        fun _ _ _ _ h => h) (by fperm hm0b)
    fperm h1
  refine lkTwoZoneExt_malloc_buf (by fperm hm0b') fun ctxRaw m1 hresC => ?_
  rcases hresC with ⟨rfl, _⟩ | ⟨cCap, hCtxNe, _, hc40, _, _, _, hcFit, hCtxNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]; intro h; exact absurd h (by decide)
  dsimp only; rw [ite_eq_right hCtxNe]; rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc40
  let extC := ext_i.insert ctxRaw cCap
  refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun opsRaw m2 hresO => ?_
  rcases hresO with ⟨rfl, hm2⟩ | ⟨oCap, hOpsNe, hOpsAl16, ho56, _, _, _, hoFit, hOpsNone, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hEraseC : extC.erase ctxRaw = ext_i := by
      funext q; by_cases hq : q = ctxRaw <;> simp [extC, AllocMap.erase, hq, hCtxNone]
    have hFrFreeC : LkExtFramed ext_i (ed_i.mem (H1, ext_i) envRaw ⋆
        (td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := 0#64) hSp q c hq mx (by fperm hmx)
    refine lkTwoZoneExt_free_buf (ext := extC) (cap := cCap) hCtxNe (by omega)
      (AllocMap.insert_self ext_i ctxRaw cCap) (by rw [hEraseC]; exact hFrFreeC)
      (by dsimp only [extC]; fperm hm2) fun _ _ h => absurd h (by decide)
  dsimp only; rw [ite_eq_right hOpsNe]; rw [show (56#64 : BitVec 64).toNat = 56 from rfl] at ho56
  let extCO := extC.insert opsRaw oCap
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  obtain ⟨pChk, pES, pIP, pDE, pAI, hRoMatch⟩ := hAdOps
  obtain ⟨hAINe, hΨAI_safe⟩ := hAdRo hRoMatch
  obtain ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2, hm2CO, hRest2⟩ :=
    io_split_ctx_ops_m2 (ctxRaw := ctxRaw) (opsRaw := opsRaw) (by omega) (by omega) (by omega)
      (by omega) (by fperm hm2)
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRest2, hRoMatch, hm2CO, fun m3 hm3CO => ?_⟩
  have hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have t := sep_mono_r (fun _ h => h ▸ hRest2) hm3CO; fperm t
  obtain ⟨hRun3, hLoop3, hm3Ext⟩ := io_build_run3_and_loop3 hrt hCtxNe hOpsNe hOps48 hCtxNone
    hOpsNone hleEd1 hEnv1 hTc1 hInv1 hBlk1 hSp hQi_i hTl_i hSnd_i hCmp_i hL hm3
  let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mHx =>
    v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
      st hB mHx ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
    (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → st.2 q = some c)
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have hSp3 : v2ExtFramedSplit extCO 0#64 stRaw envRaw ed_i td_i
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) := by
    intro q c hq
    by_cases hqo : q = opsRaw
    · subst hqo; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, h1⟩ : ∃ R, (cell64 q pChk ⋆ R) mF :=
          ⟨_, by unfold lkAddDeclTcOpsMem at hmF; fperm hmF⟩
        exact sep_mem_of_left h1 fun _ hc => dl_cell64_base hc))))
    by_cases hqc : q = ctxRaw
    · subst hqc; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, h1⟩ : ∃ R, (cell64 q stRaw ⋆ R) mF :=
          ⟨_, by unfold lkSfCtxMem at hmF; fperm hmF⟩
        exact sep_mem_of_left h1 fun _ hc => dl_cell64_base hc))))
    dsimp only [extCO, extC] at hq
    rw [AllocMap.insert_ne _ hqo, AllocMap.insert_ne _ hqc] at hq
    rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne', rfl⟩ | hT' | hF'
    · exact absurd rfl h0
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne', rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hT'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mH_i ⋆ R) mF := ⟨_, by fperm hmF⟩
        exact sep_mem_of_left h1 fun _ he => he ▸ hF' mH_i rfl))))
  have hSafeInd : UnivDeclStepTotalSafeAddDeclBase.lkTcAddInductiveExtSpec Ψ_ad
      (rt, opsRaw, 0#64, envRaw, dP, ()) m3
      (fun (_ok, _err, ()) m4 =>
        ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (ex2 hBag2 : Bag)
          (ed2 : LkDecodeEnvData) (td2 : LkDecodeTcStateData) (le2 es2 : BitVec 32),
          LkHeapLeOn (HeapReach H1 (rcSupp rest_i)) H1 H2 ∧
          v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
            rest_i F_out H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m4)
      (fun _ _ _ _ => False) :=
    io_mv_ind_safe (extSE := ext_i) api ro Ψ_ind Ψ1b Ψ_ad hnd hB hAINe hc40 hcFit ho56 hoFit
      hΨAI_safe hne hDecl1 hrtD hRun3
  have hSndInd := hIndLeaf hrt hCtxNe hOpsNe hOps48 hAINe hne hRoMatch hGate hDecl1 hrtD
    hEnv1 hTc1 hInv1 hRef1 hLoop3 hSp3 hm3Ext
  have hAddBoth : S_ad (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        lkCps c0MheapFreeSpec (rt, opsRaw, ())
          (fun _ m5 => lkCps c0MheapFreeSpec (rt, ctxRaw, ())
            (fun _ m6 => rc = 0#32 →
              ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
                (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
                WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
                TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
                EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
                LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
                (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m6) m5) m4)
      (fun _ _ _ _ => False) := by
    refine hAdSafePre _ m3 _ (fun _ _ _ _ => False) ?_
    dsimp only [v2EnvAddDeclNonIndSpec, lkCWrapVoidSpec, lkLeanAddDeclExtSpec, lkCps]
    rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1, hne⟩⟩)]
    rcases hDecl1 with ⟨_, _, _, hcD, _, _, _⟩
    have hinv3 : LkLiveHeapInv rt H1 m3 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm3Ext) hInv1.1.2.2.2.2.2.1
    obtain ⟨_, _, oD, hoD, htD, _, _⟩ := UnivAddDeclLeafTotalSafeBase.liveCtor_extract_lt hcD
    obtain ⟨Fobj, hFobj⟩ := UnivHeapDen.lkLiveHeapInv_obj_sep hinv3 hoD
    obtain ⟨FhD, hFhD⟩ := UnivAddDeclLeafTotalSafeBase.lkHeapObj_hdr_sep hFobj
    dsimp only [lkObjTagSpec]; rw [hcD.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨oD.hdr, FhD, hFhD, ?_⟩
    have htag6 : oD.hdr.tag.setWidth 32 = 6#32 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, htD]; rfl
    rw [htag6]
    simp only [show (6#32 : BitVec 32) ≠ 4#32 by decide, show (6#32 : BitVec 32) ≠ 0#32 by decide,
      show (6#32 : BitVec 32) ≠ 1#32 by decide, show (6#32 : BitVec 32) ≠ 2#32 by decide,
      show (6#32 : BitVec 32) ≠ 3#32 by decide, show (6#32 : BitVec 32) ≠ 5#32 by decide,
      ↓reduceIte]
    dsimp only [UnivDeclStepTotalSafeAddDeclBase.lkTcAddInductiveExtSpec] at hSafeInd ⊢
    rw [ite_eq_right hOpsNe] at hSafeInd ⊢
    obtain ⟨indFn, Ri, hmi, hbr⟩ := hSafeInd
    have hIndEq : indFn = pAI := Option.some.inj ((loadVal_cell64 hmi).symm.trans
      (loadVal_cell64 (by unfold lkAddDeclTcOpsMem at hm3; fperm hm3)))
    rw [hIndEq] at hmi hbr; rw [ite_eq_right hAINe] at hbr
    obtain ⟨tcCtx, oldE, R1, hmR1, hCont⟩ := hbr
    have hCtxEq : tcCtx = ctxRaw := Option.some.inj
      ((loadVal_cell64 (by fperm hmR1 :
          (cell64 (opsRaw + 40#64) tcCtx ⋆
            (cell (t := i32) (opsRaw + 48#64) oldE ⋆ R1)) m3)).symm.trans
        (loadVal_cell64 (by unfold lkAddDeclTcOpsMem at hm3; fperm hm3)))
    rw [hCtxEq] at hmR1 hCont
    let P3 : Mem 64 → Prop :=
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32
    obtain ⟨mP, mR3, huP, hdP, hmP, _⟩ := sep_iff.mp (by
      dsimp only [P3]; unfold lkAddDeclTcOpsMem at hm3; fperm hm3 : (P3 ⋆ _) m3)
    have hm3Eq : (cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        Eq mR3) m3 := by
      have t : (P3 ⋆ Eq mR3) m3 := sep_iff.mpr ⟨mP, mR3, huP, hdP, hmP, rfl⟩
      dsimp only [P3] at t; fperm t
    refine ⟨pAI, Ri, hmi, ?_⟩; rw [ite_eq_right hAINe]
    refine ⟨ctxRaw, 0#32, Eq mR3, hm3Eq, fun mw hmw => ?_⟩
    have hmwEq : mw = m3 := by
      have hmw' : (P3 ⋆ Eq mR3) mw := by dsimp only [P3]; fperm hmw
      obtain ⟨mP', mR', hu', _, hmP', hmR'⟩ := sep_iff.mp hmw'
      subst hmR'
      have hPe : mP' = mP := by
        obtain ⟨a1, b1, u1, _, ha1, hb1⟩ := sep_iff.mp hmP'
        obtain ⟨a2, b2, u2, _, ha2, hb2⟩ := sep_iff.mp hmP
        have hea : a1 = a2 := ha1.symm.trans ha2
        have heb : b1 = b2 := hb1.symm.trans hb2
        rw [← u1, ← u2, hea, heb]
      rw [← hu', hPe, huP]
    rw [hmwEq]
    have hmR1_0 : (cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        R1) m3 := by
      have hOld0 : oldE = 0#32 := v2Obs_cell_eq_of_sep (t := i32)
        (by fperm hmR1) (by unfold lkAddDeclTcOpsMem at hm3; fperm hm3) (by decide)
        fun x y hxy => by
          have h := congrArg (scalarFromBytes i32) hxy
          rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
      rw [hOld0] at hmR1; exact hmR1
    obtain ⟨Q0, hQ0, hK0⟩ := hCont m3 hmR1_0
    let Q1 : Post [i32] := fun (rc, ()) m4 => rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
        EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
        LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
        (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4
    have hBothΨ : Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32]
        (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
        (fun r m4 => Q0 r m4 ∧ Q1 r m4) (fun _ _ _ _ => False) :=
      hΨAdM _ _ _ _ _ _ _ _ _
        (hΨAdA (Qs := fun b : Bool => if b then Q0 else Q1)
          (fun b => match b with | true => hQ0 | false => hSndInd))
        (fun _ _ h => ⟨h true, h false⟩) (fun _ _ _ _ hx => hx)
    refine ⟨fun r m4 => Q0 r m4 ∧ Q1 r m4, hBothΨ, fun rc m4 ⟨hq0, hSnd4⟩ => ?_⟩
    have hk0 := hK0 rc m4 hq0
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hk0 ⊢
      obtain ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩ := hk0
      rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact io_free_co_preserve_core hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
        hEnv2 hTc2 hInv2 hSp2 (by dsimp only [F_out] at hm4; fperm hm4)
        (fun h0 => absurd h0 hrc) hL.2.2.2.1
    · rw [ite_eq_right hrc] at hk0 ⊢
      obtain ⟨eb, R2, hmeb, hbr2⟩ := hk0
      refine ⟨eb, R2, hmeb, ?_⟩
      by_cases heb : eb ≠ 0#32
      · rw [ite_eq_left heb] at hbr2 ⊢
        obtain ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩ := hbr2
        rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact io_free_co_preserve_core hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
          hEnv2 hTc2 hInv2 hSp2 (by dsimp only [F_out] at hm4; fperm hm4)
          (fun h0 => absurd h0 heb) hL.2.2.2.1
      · rw [ite_eq_right heb] at hbr2 ⊢
        obtain ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩ := hbr2
        rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
        rw [ite_eq_left (rfl : true = true)]
        exact io_free_co_preserve_core (rc := 0#32) hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2
          hOpsE2 hEnv2 hTc2 hInv2 hSp2 (by dsimp only [F_out] at hm4; fperm hm4)
          (fun _ => hSnd4 (Classical.not_not.mp hrc)) hL.2.2.2.1
  exact hAddBoth

/-- **Zero-Hook Rejection of Unsupported Declarations (`.opaqueDecl` / `.mutualDefnDecl`)
in `lk_sf_v2_check_decl_hooks` (`v2IndObs_checkDeclHooks_unsupported_zeroHyp`):**
`lk_sf_v2_check_std3_decl` rejects `.opaqueDecl` and `.mutualDefnDecl` with `s3 ∈ {0#32, 2#32}`,
giving `rc ≠ 0#32` unconditionally with ZERO TC hypotheses! -/
theorem v2IndObs_checkDeclHooks_unsupported_zeroHyp
    (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hM0 : v2ObsEnvPostMono Γ0)
    {rt blk envRaw stRaw dP : BitVec 64} {d : LkDecl}
    {env : Spec.VEnv} {H_i : LkHeapMap} {ext_i : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mH_i m_i : Mem 64}
    (hUnsup : (∃ ov, d = .opaqueDecl ov) ∨ (∃ vs, d = .mutualDefnDecl vs))
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64) (hld : LiveDeclIn H_i dP d) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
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
      (fun _ _ _ _ => False) := by
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hFoldL1 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name →
      ΓpreDH.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [ΓpreDH]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Ro _ _ _ xs m Q X (h xs m Q X hs))
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    fun xs m Q X hs => by
      dsimp only [ΓpreDH]
      rw [foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name)]
      exact hxb _ _ _ _ _ _ _ _ (hGd xs m Q X hs)
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSoundSpec :=
    io_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  let S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun xs m Q _ =>
    ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)
  have hAdM : SpecMono S_ad := fun xs m Q1 Q2 _ _ h hi =>
    UnivV2CapstoneSoundStepBase.v2PreDeclHooks_postMono ro Ψ_ad hM0 _ _ _ xs m Q1 Q2 _ hi h
  have hAdHas : ΓpreDH.Has "lk_env_add_decl" S_ad := fun xs m Q X hs =>
    foldFnEnv_xFree ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X hs
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ_ad hxb
    (lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad v2DeclDepthNoMDataSpec_mono
      v2CheckStd3DeclSoundSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      hGdPre hS3Pre hMalPre hFreePre hAdHas _ m_i _ _ ?_)
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := io_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    io_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))), d,
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, hld, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2CheckStd3DeclSoundSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hE.1.1, hne⟩⟩)]
  let restS3 := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))
  have hInvS3 : v2HeapInv H_i (bagAdd ed_i.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hI
  have hFrS3 : LkExtFramed ext_i (ed_i.mem (H_i, ext_i) envRaw ⋆
      (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) :=
    fun q c hqc mx hmx => v2ExtFramed_of_split (H := H_i) (rt := rt) (pool := 0#64) hSp q c hqc mx
      (by fperm hmx)
  refine ⟨H_i, ext_i, restS3, ed_i, d, td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hE, hld, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 _ _ _ _ hSup1 _ _ _ _ _ => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  have ⟨hNoOp, hNoMut⟩ := hSup1 hs3_0 hs3_2
  rcases hUnsup with ⟨ov, hEq⟩ | ⟨vs, hEq⟩
  · exact absurd hEq (hNoOp ov)
  · exact absurd hEq (hNoMut vs)

/-- **Inductive-Only `lk_sf_v2_check_decl_hooks` Closure
(`v2IndObs_checkDeclHooks_indOnly_closed`):**
discharges `sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0` for EVERY `v2IndObsIndOnlyDecl d = true`
(ALL `.inductDecl` + rejected `.opaqueDecl` / `.mutualDefnDecl`), with ZERO non-inductive hooks! -/
theorem v2IndObs_checkDeclHooks_indOnly_closed
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      ∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {d : LkDecl}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (hDomD : v2IndObsIndOnlyDecl d = true)
    (hIndLeaf : ∀ {lps np tys isU}, d = .inductDecl lps np tys isU →
      ∀ {ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {cCap oCap : Nat}
        {H1 : LkHeapMap} {m3 : Mem 64},
      v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
        cCap oCap lps np tys isU budSub bud oc lkenv env H1
        ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) ex_i hBag_i rest_i ed_i td_i mH_i m3)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64) (hld : LiveDeclIn H_i dP d) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hL : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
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
      (fun _ _ _ _ => False) := by
  cases hD : d with
  | inductDecl lps np tys isU =>
    subst hD
    exact v2IndObs_checkDeclHooks_ind_of_leaf api ro Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd
      hΨAdM hΨAdA hM0 hB hAdRo hAdOps (hIndLeaf rfl) hrt hne hld hrtD hE hT hI hCl hBlk hSp
      hL hm
  | opaqueDecl ov =>
    subst hD
    exact v2IndObs_checkDeclHooks_unsupported_zeroHyp ro Ψ_ad
      hnd hxb hL1Ro hShortNm hGd hM0 (Or.inl ⟨ov, rfl⟩) hrt hne hld hrtD hE hT hI hCl hSp hm
  | mutualDefnDecl vs =>
    subst hD
    exact v2IndObs_checkDeclHooks_unsupported_zeroHyp ro Ψ_ad
      hnd hxb hL1Ro hShortNm hGd hM0 (Or.inr ⟨vs, rfl⟩) hrt hne hld hrtD hE hT hI hCl hSp hm
  | axDecl _ | defnDecl _ | thmDecl _ | quotDecl => rw [hD] at hDomD; cases hDomD

/-- **Direct MR 204 Wired Inductive `lk_sf_v2_check_decl_hooks` Theorem
(`v2IndObs_checkDeclHooks_ind_wired`):**
connects MR 204's `v2ObsWire_ad_add_inductive_extract_declContains` (`0` `hFieldBr`, `0`
`hNonEasy`, `0` `hSync`) directly into compiled `lk_sf_v2_check_decl_hooks` (where `stRaw` is a
parameter, so `td_i.ngPfx ≠ lkKernelFreshName` is genuinely inhabitable!). -/
theorem v2IndObs_checkDeclHooks_ind_wired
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
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hL1RoMod : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP128 : minFloorP + sfTcSoundBudgetC 0 * (128 + 1) * stepCostP ≤ maxBP)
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
      (∀ xs m0 Q0 X0,
        sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
          [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hS1 : v2ObsIndStage1Sem L1Mod L2PlainMod semL2Plain ro rt budSub env lkenv lps np tys isU)
    (hS3 : v2ObsWireIndStage3Sem L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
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
      (∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName) ∧
      v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
        (fun (rc, ()) m4 => rc = 0#32 →
          ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
              (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
            ((vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) ∧
            ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop), (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
        (fun _ _ _ _ => False))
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
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m_j => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
          VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
          (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
      (fun _ _ _ _ => False) := by
  have hΨm : CodeSpecMono Ψ_ad := fun p as bs xs mx Q1 Q2 h hi =>
    hΨAdM p as bs xs mx Q1 Q2 _ _ h hi (fun _ _ _ _ hx => hx)
  refine v2IndObs_checkDeclHooks_ind_of_leaf api ro Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd
    hΨAdM hΨAdA hM0 hB (fun hRo => ⟨(hAdRo hRo).1, (hAdRo hRo).2.1⟩) hAdOps
    (fun hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1 hrtD' hEnv1 hTc1 hInv1 hRef1
      hLoop1 hSp3 hm3 => ?_)
    hrt hne hld hrtD hE hT hI hCl hBlk hSp hL hm
  obtain ⟨hMpzB, hTdNg, hPreInd⟩ := hAt hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1
    hrtD' hEnv1 hTc1 hInv1 hRef1 hLoop1 hSp3 hm3
  exact v2IndObs_adAddIndLeaf_of_wire deps apiPlain hL2Sub ro Ψ_ad hΨm hL1RoMod hBP128 hL1Wf
    hSemM hSemA (hAdRo hRoMatch).2.2 S hConst hMpzB hGuard hTdNg hS1 hS3 hPreInd
    hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1 hrtD' hEnv1 hTc1 hInv1 hRef1
    hLoop1 hSp3 hm3

end

#assert_std3 v2IndObsAdAddIndLeaf
#assert_std3 v2IndObs_adAddIndLeaf_of_wire
#assert_std3 v2IndObs_checkDeclHooks_ind_of_leaf
#assert_std3 v2IndObs_checkDeclHooks_unsupported_zeroHyp
#assert_std3 v2IndObs_checkDeclHooks_indOnly_closed
#assert_std3 v2IndObs_checkDeclHooks_ind_wired

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverStep
