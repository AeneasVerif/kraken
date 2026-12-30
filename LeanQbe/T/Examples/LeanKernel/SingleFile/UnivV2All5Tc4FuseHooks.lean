/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePack
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 + 0-Obstruction TC4 Fusion — Shard 2b: `lk_sf_v2_check_decl_hooks` Phase-1 & Phase-2
  (`SingleFile/UnivV2All5Tc4FuseHooks`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2All5Tc4Fuse_checkDeclHooks_nonInd_tc4Le_closed`**: upgrades MR 205's
   `v2TcTriad_checkDeclHooks_bound8_fullCic_closed` to MR 206's obstruction-free
   **`v2ModeVTc4EntrySoundLe ro Γ2`**, maintaining `oc = False`, `v2All5Tc4FuseMetaInv`,
   `lkenv.find? "Eq" = none ∧ lkenv.find? "Nonempty" = none ∧ lkenv.quotInit = false`,
   `SfBudAll3ArityOk`, `SfBudAll3DefEqOk`, `SfQuotUvarsOk`, `v2TcEnvNoKernelHookShadow`,
   `v2TcLkEnvNonIndBound8`, and `ed.ver`/`td`/`mvTc` cache staleness!
2. **`v2All5Tc4Fuse_checkDeclHooks_quot_zeroHyp`**: 0-hypothesis `.quotDecl` closure at
   `lk_sf_v2_check_decl_hooks` for ANY `SfDeclLoopInvCastB` (including Phase 2 AFTER inductive
   `Eq` has been declared!).
3. **`v2All5Tc4Fuse_checkDeclHooks_phase2_closed`**: discharges `sfV2CapstoneDeclOutSpec` for
   EVERY `v2All5Tc4FusePhase2Decl d = true` (`.inductDecl` via `v2IndObsAdAddIndLeaf`,
   `.quotDecl` via `v2All5Tc4Fuse_checkDeclHooks_quot_zeroHyp`, `.opaqueDecl`/`.mutualDefnDecl`
   via `v2IndObs_checkDeclHooks_unsupported_zeroHyp`)!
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
    throwError "SingleFile.UnivV2All5Tc4FuseHooks leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseHooks

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpBadHdr FullWpL1Check FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivAddDeclIndWpBase (region_mem_iff)
open UnivAddDeclIndWp (SfSupportedDecl)
open UnivAddIndTotalSafeBase (lkDecodeEnvData_preserve_on lkDecodeTcStateData_preserve_on)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk sfV2Std3GateEnv sfV2Std3GateFns)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch lkSfV2CheckDeclHooksSpec
  lk_sf_v2_check_decl_hooks_wp)
open UnivV2DriverWpTopBase (lkSfV2RoDisjSpec lkSfV2RoDisjSpec_mono)
open UnivV2LoopAlignDriverRoDisj (v2Drv_foldFnEnv_roDisj_lift v2Drv_has_roDisj_of_pres
  v2Drv_foldFnEnv_post_mono)
open UnivV2DriverBodyCloseChain
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsEnvConj v2ObsCodeSpecMono
  v2ObsCodeSpecAll v2Obs_envXFree_to_xMono)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks sfV2CapstoneDeclOutSpec
  sfV2CapstoneDeclOutSpec_of_preDeclHooks v2PreDeclHooks_conj)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj core_isScalar_of_liveCtor sameMem_ctor_eq sameMem_nat_det
  sameMem_name_det sameMem_list_det sameMem_expr_det sameMem_cval_det)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec v2DeclDepthNoMDataSpec_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem v2EnvAddDeclNonIndSpec
  v2AddDeclNonInd_preserves_align v2AdPost_has_env_add_decl_v2)
open UnivV2LoopAlignDriverTopBase (dt_func_wpRoInd_le_of_callsOk)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2GrandFusionStd3Gate (v2CheckStd3DeclSoundSpec v2CheckStd3DeclSoundSpec_mono
  sfV2Std3GateEnv_has_v2_check_std3_decl_sound)
open UnivV2GrandFusionAlignBase (gfa_sfEnvLiveCore_to_loopInv)
open UnivV2GfNonIndClosePack
open UnivV2GfNonIndCloseWalk
open UnivV2GfNonIndCloseStep (gfNi_twoZone_to_sfEnvLiveCore)
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2Tc4DischargeInv
open UnivV2IndObsDriverStep
open UnivV2All5Tc4FuseWalk
open UnivV2All5Tc4FuseStep
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv

/-! ## 0. Private Same-Memory & PreDeclHooks Helpers -/

private theorem hk_bool_of_u8 {a b : Bool}
    (h : ([if a then (1 : UInt8) else 0] : List UInt8) = [if b then 1 else 0]) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

private theorem hk_sameMem_hints_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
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

private theorem hk_sameMem_cinfo_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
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
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, hk_bool_of_u8 (hScV rfl)]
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
        hk_sameMem_hints_det hRo1 hRo2 hm1 hm2 hh1 hh2, hsEq,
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
        hk_bool_of_u8 (hScV rfl),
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
      have h1r : r1 = r2 := hk_bool_of_u8 (by simp [hScV'.1])
      have h2r : u1 = u2 := hk_bool_of_u8 (by simp [hScV'.2.1])
      have h3r : n1 = n2 := hk_bool_of_u8 (by simp [hScV'.2.2.1])
      have h4r : p1 = p2 := hk_bool_of_u8 (by simp [hScV'.2.2.2.1])
      have h5r : k1 = k2 := hk_bool_of_u8 (by simp [hScV'.2.2.2.2.1])
      have h6r : e1 = e2 := hk_bool_of_u8 (by simp [hScV'.2.2.2.2.2.1])
      have h7r : l1 = l2 := hk_bool_of_u8 (by simp [hScV'.2.2.2.2.2.2.1])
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
        hk_bool_of_u8 (hScV rfl)]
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
      have hkEq : k1 = k2 := hk_bool_of_u8 (by simp [hScV'.1])
      have huEq : u1 = u2 := hk_bool_of_u8 (by simp [hScV'.2.1])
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

private theorem hk_liveHeapInv_cinfo_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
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
  exact hk_sameMem_cinfo_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2) hc1 hc2

private theorem hk_liveHeapInv_name_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : LkName}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hn1 : LiveNameIn H1 p n1) (hn2 : LiveNameIn H2 p n2) : n1 = n2 := by
  obtain ⟨F1, hm1⟩ := h1; obtain ⟨F2, hm2⟩ := h2
  obtain ⟨mA1, mB1, hu1, hd1, hA1, hB1⟩ := sep_iff.mp hm1
  obtain ⟨_, hA1'⟩ := lkLiveHeapInvCore_iff_at.mp hA1
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ :=
    lkLiveHeapInvCoreAt_split_mObj (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1', hB1⟩)
  obtain ⟨mA2, mB2, hu2, hd2, hA2, hB2⟩ := sep_iff.mp hm2
  obtain ⟨_, hA2'⟩ := lkLiveHeapInvCore_iff_at.mp hA2
  obtain ⟨_, _, mObj2, hRo2, hmSp2, _⟩ :=
    lkLiveHeapInvCoreAt_split_mObj (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2', hB2⟩)
  exact sameMem_name_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2) hn1 hn2

private theorem hk_reflects_of_sfLoop {rt envRaw : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H_i, ext) envRaw ed) (hInvI : LkLiveHeapInv rt H_i m)
    (hLoop : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m)
    (hm : (ed.mem (H_i, ext) envRaw ⋆ F) m) : LkEnvDataReflectsLkEnv H_i ed lkenv := by
  obtain ⟨Fs, hmFs⟩ := hLoop.2.2.2.2.2; have hInvS : LkLiveHeapInv rt H_s m := hLoop.2.2.2.2.1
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
  have hnmEq := hk_liveHeapInv_name_det hInvI hInvS hnmI hnmS; subst hnmEq
  have hciEq := hk_liveHeapInv_cinfo_det hInvI hInvS hciI hciS; subst hciEq
  exact hfind

private theorem hk_edBag_slot_pos {slots : List LkEnvSlot} {ent : LkEnvSlot}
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

private theorem hk_reflects_mono {H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hwf2 : LkHeapWf H2) (hle : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 H2)
    (hAll : ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H1 s.name nm ∧ LiveCInfoIn H1 s.cinfo ci ∧ ci.name = nm)
    (hRef1 : LkEnvDataReflectsLkEnv H1 ed lkenv) : LkEnvDataReflectsLkEnv H2 ed lkenv := by
  intro nm ci ⟨s, hs, hu, hnm2, hci2, hcn⟩
  have hpos := hk_edBag_slot_pos hs hu
  obtain ⟨nm1, ci1, hnm1, hci1, hcn1⟩ := hAll s hs hu
  have hnm1_2 := liveNameIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hnm1
  have hci1_2 := liveCInfoIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hci1
  have hnmEq := liveNameIn_func hwf2 hnm2 hnm1_2; subst hnmEq
  have hciEq := liveCInfoIn_func hwf2 hci2 hci1_2; subst hciEq
  exact hRef1 nm ci ⟨s, hs, hu, hnm1, hci1, hcn1⟩

private def hkStd3L1Callees : List SigEntry :=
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

private theorem hk_preDeclHooks_has_std3_sound (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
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
  have hShortPre := hFoldPrev hxb hShortNm (by decide : "lk_v2_ind_mk_short_name" ∉
    preStd3.map Fn.name)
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
        (g, a, b) ∈ hkStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · have hninG : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hD : hkStd3L1Callees.all (fun s =>
              !((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
                lk_v2_ind_mk_short_name]).map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hninP : g ∉ preStd3.map Fn.name := by
          intro hbad
          have hD : hkStd3L1Callees.all (fun s => !(preStd3.map Fn.name).contains s.1) = true := by
            decide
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
    let A0 := hkStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig]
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

private theorem hk_preDeclHooks_has_addDecl_v2 (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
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

private theorem hk_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hSub : ∀ q, S1 q → S2 q) (hcl : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  obtain ⟨S_ok, _, hCl, hRt⟩ := hcl
  refine ⟨fun p => S_ok p ∧ HeapReach H S1 p, fun _ h => h.2, fun p ⟨hp, hr⟩ => ?_, fun q hq => ?_⟩
  · obtain ⟨o, hH, hM, hE⟩ := hCl p hp
    exact ⟨o, hH, hM, fun q hq =>
      (hE q hq).imp id (fun h => h.imp id (fun hok => ⟨hok, TwoZoneReach.step hr hq⟩))⟩
  · exact (hRt q (hSub q hq)).imp id (fun h => h.imp id (fun hok => ⟨hok, TwoZoneReach.root hq⟩))

private theorem hk_preDeclHooks_wf : ∀ f ∈ lkSfV2AdPostPreDeclHooks, f.Wf := by
  have hSub : lkSfV2AdLayer_fns =
      (lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) ++
      lkSfV2AdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPostPreDeclHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  intro f hf
  exact lkSfV2AdLayer_fns_wf f (hSub ▸ List.mem_append_left _ (List.mem_append_right _ hf))

private theorem hk_write_ctx_ops_disj {roMem m2 m3 mRest : Mem 64} {ctxRaw opsRaw : BitVec 64}
    {c0 c1 c2 c3 o0 o1 o2 o3 o4 o5 st hooks pChk pES pIP pDE pAI : BitVec 64}
    {c4 c5 o6 o7 : BitVec 32} (hd2 : m2.inter roMem = ∅)
    (hm2 : ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRest) m2)
    (hm3 : ((lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRest) m3) :
    m3.inter roMem = ∅ := by
  obtain ⟨mA2, mR2, hu2, _, hA2, hR2⟩ := sep_iff.mp hm2; subst hR2
  obtain ⟨mA3, mR3, hu3, _, hA3, hR3⟩ := sep_iff.mp hm3; subst hR3
  obtain ⟨mC2, mO2, huA2, _, hC2, hO2⟩ := sep_iff.mp hA2
  obtain ⟨mC3, mO3, huA3, _, hC3, hO3⟩ := sep_iff.mp hA3
  have hR2c := dl_ctx_to_region40 hC2; have hR3c := dl_ctx_to_region40 hC3
  have hR2o := dl_ops_to_region56 hO2; have hR3o := dl_ops_to_region56 hO3
  apply ExtHashMap.ext_getElem?; intro k
  have hk0 := congrArg (·[k]?) hd2
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hk0 ⊢
  by_cases hkr : k ∈ roMem
  · rw [ite_eq_left hkr] at hk0 ⊢
    refine ExtHashMap.getElem?_eq_none fun hkm3 => ?_
    have hkm2 : k ∈ m2 := by
      rw [← hu3, ← huA3, ExtHashMap.union_eq, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
        ExtHashMap.mem_union_iff] at hkm3
      rw [← hu2, ← huA2, ExtHashMap.union_eq, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
        ExtHashMap.mem_union_iff]
      rcases hkm3 with (hc | ho) | hr
      · exact Or.inl (Or.inl ((region_mem_iff hR2c k).mpr ((region_mem_iff hR3c k).mp hc)))
      · exact Or.inl (Or.inr ((region_mem_iff hR2o k).mpr ((region_mem_iff hR3o k).mp ho)))
      · exact Or.inr hr
    rw [ExtHashMap.getElem?_eq_some_getElem hkm2] at hk0; cases hk0
  · rw [ite_eq_right hkr]

private theorem hk_tc4Pin_to_tc4Safe {Ψ_ad : CodeSpecEnv}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    (h1 : ∀ {rest : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (fun q => 0 < rest q) e →
      LiveLpsIn H lp lpsV → HeapReach H (fun q => 0 < rest q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m →
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' → Q (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))
    (h2 : ∀ {rest : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (fun q => 0 < rest q) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧ HeapReach H (fun q => 0 < rest q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m →
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' → Q (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))
    (h3 : ∀ {rest : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (fun q => 0 < rest q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m →
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' → Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))
    (h4 : ∀ {rest : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (fun q => 0 < rest q) t →
      LiveExprIn H s sV → HeapReach H (fun q => 0 < rest q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m →
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' → Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) :
    UnivV2LoopAlignPostLeavesNonInd.v2AdAlignTc4Safe Ψ_ad rt (blk + 400#64) envRaw stRaw ctxRaw
      opsRaw pChk pES pIP pDE pAI HookInv bagEmpty F_out := by
  have hA : ∀ {HA HB : LkHeapMap} {edB rB : Bag},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edB rB))) HA HB →
      LkHeapLeOn (HeapReach HA (rcSupp rB)) HA HB := fun h =>
    h.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hRe hlp hRlp hR hC =>
      h1 he hRe hlp hRlp hR fun r H' ext' ex' hB' ed' td' eo m' _ hle hL hR' =>
        hC r H' ext' ex' hB' ed' td' _ eo m' (hA hle) hL hR',
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hse hRse hoe hR hC =>
      h2 hse hRse hoe hR fun r H' ext' ex' hB' ed' td' eo m' _ hle hL hR' =>
        hC r H' ext' ex' hB' ed' td' _ eo m' (hA hle) hL hR',
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hty hRty hR hC =>
      h3 hty hRty hR fun res H' ext' ex' hB' ed' td' eo m' _ hle hR' =>
        hC res H' ext' ex' hB' ed' td' _ eo m' (hA hle) hR',
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hRt hs hRs hR hC =>
      h4 ht hRt hs hRs hR fun res H' ext' ex' hB' ed' td' eo m' _ hle hR' =>
        hC res H' ext' ex' hB' ed' td' _ eo m' (hA hle) hR'⟩

private theorem hk_build_run3_and_loop3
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
    SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H1 m3 := by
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
    have hpos := hk_edBag_slot_pos hent hu
    exact ⟨nm, ci, liveNameIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hn,
      hh, liveCInfoIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hc, hcn, hf⟩
  have hCmp1 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci := by
    intro nm ci hf; obtain ⟨ent, hent, hu, hn, hh, hc⟩ := hCmp_i nm ci hf
    have hpos := hk_edBag_slot_pos hent hu
    exact ⟨ent, hent, hu,
      liveNameIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hn, hh,
      liveCInfoIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hc⟩
  obtain ⟨_, hCore3⟩ := gfNi_twoZone_to_sfEnvLiveCore (ext := extCO)
    (R_bag := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))) hEnv1
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1) hQi_i hTl_i hSnd1 hCmp1
    (by fperm hm3')
  exact ⟨⟨hrt, hCtxNe, hOpsNe, hOps48, hEnv1, hTc1, hInv1, mH_i,
     ⟨dl_mvBlkMem_mono (LkHeapLeOn.refl _ H1) (fun q c _ h => hKeepCO q c h) hBlk1,
      hCtxE_CO, hOpsE_CO, fun q c _ h => hKeepCO q c h⟩, hSpCO, hm3'⟩,
    gfa_sfEnvLiveCore_to_loopInv hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hCore3⟩

private theorem hk_split_ctx_ops_m2 {rt envRaw stRaw ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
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

private theorem hk_hmCells0_of_tz {rt envRaw stRaw : BitVec 64} {H_i : LkHeapMap}
    {ext_i : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m_i : Mem 64}
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R0) m_i := by
  obtain ⟨mT, mR, huT, hdT, hT0, hR0⟩ := sep_iff.mp (by fperm hm :
    (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ _) m_i)
  obtain ⟨Ru, hmu⟩ := ed_i.upEnv_zero (by fperm hR0 : (ed_i.mem (H_i, ext_i) envRaw ⋆ _) mR)
  unfold LkDecodeTcStateData.mem at hT0
  have h2 := sep_iff.mpr ⟨mT, mR, huT, hdT, hT0, hmu⟩; exact ⟨_, by fperm h2⟩

private theorem hk_mvStale_lift_to_m3
    {rt blk envRaw pCb pExec nbTbl pins np rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {H_i H1 : LkHeapMap}
    {ext_i extCO ext_out : AllocMap} {hBag_i : Bag} {ed_i : LkDecodeEnvData}
    {mOut_i mH_i m_i m3 : Mem 64} {Rm_i Rm3 : Mem 64 → Prop}
    (hInv_i : LkLiveHeapInv rt H_i m_i)
    (hm_i : (Eq mH_i ⋆ Rm_i) m_i) (hm3 : (Eq mH_i ⋆ Rm3) m3)
    (hleH1 : LkHeapLeOn (HeapReach H_i (rcSupp hBag_i)) H_i H1)
    (hKeepCO : ∀ q c, ext_i q = some c → extCO q = some c)
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hMvStale : v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i) :
    v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H1 extCO m3 := by
  rcases hBlk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    mvEnv, mvTc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hBagEq, hMvTc, hmH⟩
  obtain ⟨mvEnv1, mvTc1, Rmv1, hTc1, hmH1, hS1⟩ := hMvStale
  have hLift0 := sep_mono (P := Eq mH_i) (fun _ he => he ▸ hmH) hm_i
  have hLift1 := sep_mono (P := Eq mH_i) (fun _ he => he ▸ hmH1) hm_i
  obtain ⟨hEnvEq, hTdVerEq, hEmpTr, _⟩ :=
    tc_sameMem_tcState_transfer hInv_i hInv_i hTc1 hMvTc.1 (by fperm hLift1) (by fperm hLift0)
  have hleMv : LkHeapLeOn (HeapReach H_i (rcSupp mvTc.bag)) H_i H1 :=
    hleH1.anti fun _ => heapReach_mono_roots fun q hq => by
      rw [hBagEq]; dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hMvTc1 : sfSafeTcInv (H1, extCO) blk mvEnv mvTc := (dl_alignTc_heap_mono hleMv hMvTc).1
  have hmH_CO : ∃ Rm, (mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ Rm) mH_i := by
    have h0 : ∃ Rm, (mvTc.mem (H_i, ext_i) blk rt 0#64 mvEnv ⋆ Rm) mH_i := ⟨_, by fperm hmH⟩
    obtain ⟨Rm, h0⟩ := h0
    exact ⟨Rm, sep_mono (P := mvTc.mem (H_i, ext_i) blk rt 0#64 mvEnv)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H_i, ext_i)) (stB := (H1, extCO)) hx
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) h0⟩
  obtain ⟨Rm, hmH_CO⟩ := hmH_CO
  have hLift3 := sep_mono (P := Eq mH_i) (fun _ he => he ▸ hmH_CO) hm3
  refine ⟨mvEnv, mvTc, _, hMvTc1, by fperm hLift3, ?_⟩
  rcases hS1 with hNe | hE0 | ⟨v0, hv0, hEq⟩
  · exact Or.inl (hEnvEq ▸ hNe)
  · exact Or.inr (Or.inl (hEmpTr hE0))
  · exact Or.inr (Or.inr ⟨v0, hv0, hTdVerEq ▸ hEq⟩)

private theorem hk_sp2_simplify {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {H2 : LkHeapMap} {ext2 : AllocMap}
    {ed2 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {le2 es2 : BitVec 32} {mH2 m4 : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCtxE2 : ext2 ctxRaw = some cCap) (hOpsE2 : ext2 opsRaw = some oCap)
    (hSp2 : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q ∈ mH2 ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF))
    (hm4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆
      td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2 ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m4) :
    ∀ q c, ext2 q = some c →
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
          (ed2.mem (H2, ext2) envRaw ⋆ td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2))) m4 := by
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

/-! ## 1. Phase-1 0-Obstruction `v2Tc4Le` `lk_sf_v2_check_decl_hooks` Closure -/

private theorem hk_nonInd_post_package
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH :
      BitVec 64} {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext_out : AllocMap} {mOut_i : Mem 64} {d : LkDecl} {budSub' bud' : VBudget}
    {lkenv' : LkEnv} {env env' : Spec.VEnv} {H2 H4 H_m : LkHeapMap}
    {ext2 ext_m : AllocMap} {ex2 hBag2 rest_i : Bag} {ed_i ed2 : LkDecodeEnvData}
    {td2 mvTc_m : LkDecodeTcStateData} {le2 es2 : BitVec 32} {mvEnv_m ver' : BitVec 64}
    {F_out F4 Rv Rtd Rmv : Mem 64 → Prop} {mH2 m4 m6 : Mem 64}
    (hLle : Spec.VEnv.empty.LE env) (hle' : env.LE env')
    (hwf' : WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False))
    (hMeta' : v2All5Tc4FuseMetaInv bud' env')
    (hBud' : SfBudAll3ArityOk bud' env') (hBudDe' : SfBudAll3DefEqOk bud' env')
    (hQUv' : SfQuotUvarsOk env') (hNoSh' : v2TcEnvNoKernelHookShadow lkenv' env')
    (hLkNi' : v2TcLkEnvNonIndBound8 lkenv')
    (hNoEqNe' : lkenv'.find? (lkStrName1 "Eq") = none ∧
      lkenv'.find? (lkStrName1 "Nonempty") = none ∧ lkenv'.quotInit = false)
    (htr' : TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv')
    (hal' : EnvFreshAligned lkenv' env')
    (hCL' : LkEnvContainsDecl lkenv' d) (hCV' : VEnvContainsDecl env' d)
    (hCore4 : (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
    (hRv : (cell64 (envRaw + 40#64) ver' ⋆ Rv) m4)
    (hBump : ver' = ed_i.ver + 1#64 ∨ ver' = ed_i.ver + 2#64)
    (hRtd : (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd) m4)
    (hInvM : LkLiveHeapInv rt H_m m4) (hTcM : sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m)
    (hmMvM : (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m4)
    (hSm : mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m ∨
      mvTc_m.envVer = lkTcEnvVerTag envRaw ed_i.ver)
    (hEnv2 : v2AlignEnvInv (H2, ext2) envRaw ed2)
    (hInv2 : v2HeapInv H2 (bagAdd ex2 (bagAdd ed2.bag (bagAdd td2.bag (bagAdd hBag2 rest_i)))))
    (hBlk2 : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H2, ext2) hBag2 mH2)
    (hm4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆
      td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2 ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆ F_out) m4)
    (hEnv3 : v2AlignEnvInv (H2, (ext2.erase opsRaw).erase ctxRaw) envRaw ed2)
    (hm6 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ((ext2.erase opsRaw).erase ctxRaw) ⋆
      ed2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) envRaw ⋆
      td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2 ⋆ emp) m6) :
    ∃ (budSub'' bud'' : VBudget) (lkenv'' : LkEnv) (env'' : Spec.VEnv) (H_s' : LkHeapMap)
      (F_s' : Mem 64 → Prop),
      WFStd3CastB (fun k => k ≤ 8) budSub'' bud'' env'' (fun _ _ _ _ _ _ => False) ∧
      v2All5Tc4FuseMetaInv bud'' env'' ∧
      SfBudAll3ArityOk bud'' env'' ∧ SfBudAll3DefEqOk bud'' env'' ∧ SfQuotUvarsOk env'' ∧
      v2TcEnvNoKernelHookShadow lkenv'' env'' ∧ v2TcLkEnvNonIndBound8 lkenv'' ∧
      (lkenv''.find? (lkStrName1 "Eq") = none ∧ lkenv''.find? (lkStrName1 "Nonempty") = none ∧
        lkenv''.quotInit = false) ∧
      TrEnvCastB (fun k => k ≤ 8) budSub'' bud'' env'' (fun _ _ _ _ _ _ => False) lkenv'' ∧
      EnvFreshAligned lkenv'' env'' ∧ env.LE env'' ∧
      LkEnvContainsDecl lkenv'' d ∧ VEnvContainsDecl env'' d ∧
      (SfEnvLiveCore rt H_s' envRaw lkenv'' ⋆ F_s') m6 ∧
      (∃ ver'' Rv', (cell64 (envRaw + 40#64) ver'' ⋆ Rv') m6 ∧
        (ver'' = ed_i.ver + 1#64 ∨ ver'' = ed_i.ver + 2#64)) ∧
      (∃ Rtd', (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd') m6) ∧
      (∃ (H_m' : LkHeapMap) (ext_m' : AllocMap) (mvEnv_m' : BitVec 64)
        (mvTc_m' : LkDecodeTcStateData) (Rmv' : Mem 64 → Prop),
        LkLiveHeapInv rt H_m' m6 ∧ sfSafeTcInv (H_m', ext_m') blk mvEnv_m' mvTc_m' ∧
        (mvTc_m'.mem (H_m', ext_m') blk rt 0#64 mvEnv_m' ⋆ Rmv') m6 ∧
        (mvEnv_m' ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m' ∨
          mvTc_m'.envVer = lkTcEnvVerTag envRaw ed_i.ver)) := by
  have hInv2m4 : LkLiveHeapInv rt H2 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv2.1.2.2.2.2.2.1
  have hLoop4 : SfDeclLoopInvCastB rt envRaw budSub' bud' (fun _ _ _ _ _ _ => False) lkenv' env'
      H4 m4 :=
    gfa_sfEnvLiveCore_to_loopInv hwf' htr' hal' (Spec.VEnv.le_trans hLle hle') hCore4
  have hRef2 : LkEnvDataReflectsLkEnv H2 ed2 lkenv' :=
    hk_reflects_of_sfLoop hEnv2 hInv2m4 hLoop4 (by fperm hm4)
  have ⟨hQi2, hTl2, hSnd2, hCmp2⟩ :=
    gfNi_init_slots_of_loopInv hEnv2 hInv2m4 hRef2 hLoop4 (by fperm hm4)
  have hVer2Eq : ed2.ver = ver' := by
    have hEd4 : ∃ Red, (ed2.mem (H2, ext2) envRaw ⋆ Red) m4 := ⟨_, by fperm hm4⟩
    obtain ⟨Red, hEd4⟩ := hEd4; obtain ⟨mE, mR, hu, hd, hE, _⟩ := sep_iff.mp hEd4
    have hV2 : ∃ Rv2, (cell64 (envRaw + 40#64) ed2.ver ⋆ Rv2) m4 := by
      unfold LkDecodeEnvData.mem at hE; by_cases hes : ed2.es = 0#64
      · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
        have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
      · rw [ite_eq_right hes] at hE; cases htk : ed2.tokEs with
        | none => rw [htk] at hE; exact False.elim hE
        | some _ => rw [htk] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
                    have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
    obtain ⟨Rv2, hRv2⟩ := hV2
    exact Option.some.inj ((loadVal_cell64 hRv2).symm.trans (loadVal_cell64 hRv))
  have hTdVer2Eq : td2.envVer = lkTcEnvVerTag envRaw ed_i.ver := by
    have hTd4 : ∃ R1, (cell64 (stRaw + 208#64) td2.envVer ⋆ R1) m4 := by
      have h0 : (td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆ Eq mH2 ⋆
           lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆ F_out)) m4 := by
        fperm hm4
      unfold LkDecodeTcStateData.mem at h0; exact ⟨_, by fperm h0⟩
    obtain ⟨R1, hR1⟩ := hTd4
    exact Option.some.inj ((loadVal_cell64 hR1).symm.trans (loadVal_cell64 hRtd))
  rcases hBlk2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    mvEnv2, mvTc2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hMvTc2, hmH2⟩
  have hmH2_4 : (Eq mH2 ⋆ (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      ed2.mem (H2, ext2) envRaw ⋆ td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆ F_out)) m4 := by fperm hm4
  have hLiftMv4 := sep_mono (P := Eq mH2) (fun _ he => he ▸ hmH2) hmH2_4
  obtain ⟨hMvEnvEq, hMvVerEq, hMvEmpTr, _⟩ :=
    tc_sameMem_tcState_transfer hInvM hInv2m4 hTcM hMvTc2.1 hmMvM (by fperm hLiftMv4)
  have hMvS2 : mvEnv2 ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc2 ∨
      mvTc2.envVer = lkTcEnvVerTag envRaw ed_i.ver := by
    rcases hSm with hNe | (hE0 | ⟨v0, hv0, hEq⟩) | hVeq
    · exact Or.inl (hMvEnvEq ▸ hNe)
    · exact Or.inr (Or.inl (Or.inl (hMvEmpTr hE0)))
    · exact Or.inr (Or.inl (Or.inr ⟨v0, hv0, hMvVerEq ▸ hEq⟩))
    · exact Or.inr (Or.inr (hMvVerEq ▸ hVeq))
  have hOpsNotH2 : opsRaw ∉ mH2 := fun hIn => by
    have h0 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32)
      (fun _ h => dl_ops_to_region56 h) (by fperm hm4)
    obtain ⟨mO, mR, _, hd, hO, hR⟩ := sep_iff.mp (by fperm h0 :
      (region opsRaw 56 ⋆ (Eq mH2 ⋆ _)) m4)
    have hx : opsRaw ∈ mO.inter mR := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base (by decide) hO, sep_mem_of_left hR fun _ he => by subst he; exact hIn⟩
    rw [hd] at hx; exact ExtHashMap.not_mem_empty hx
  have hCtxNotH2 : ctxRaw ∉ mH2 := fun hIn => by
    have h0 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32)
      (fun _ h => dl_ctx_to_region40 h) (by fperm hm4)
    obtain ⟨mC, mR, _, hd, hC, hR⟩ := sep_iff.mp (by fperm h0 :
      (region ctxRaw 40 ⋆ (Eq mH2 ⋆ _)) m4)
    have hx : ctxRaw ∈ mC.inter mR := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base (by decide) hC, sep_mem_of_left hR fun _ he => by subst he; exact hIn⟩
    rw [hd] at hx; exact ExtHashMap.not_mem_empty hx
  let ext3 := (ext2.erase opsRaw).erase ctxRaw
  have hKeep3 : ∀ q c, q ∈ mH2 → ext2 q = some c → ext3 q = some c := fun q c hq hqc => by
    have h1 : q ≠ ctxRaw := fun he => hCtxNotH2 (he ▸ hq)
    have h2 : q ≠ opsRaw := fun he => hOpsNotH2 (he ▸ hq)
    dsimp only [ext3]; rw [AllocMap.erase_ne _ h1, AllocMap.erase_ne _ h2]; exact hqc
  have hmH2_3 : ∃ Rm, (mvTc2.mem (H2, ext3) blk rt 0#64 mvEnv2 ⋆ Rm) mH2 := by
    have h0 : ∃ Rm, (mvTc2.mem (H2, ext2) blk rt 0#64 mvEnv2 ⋆ Rm) mH2 := ⟨_, by fperm hmH2⟩
    obtain ⟨Rm, h0⟩ := h0; obtain ⟨mM, mRM, huM, hdM, hM, hRM⟩ := sep_iff.mp h0
    exact ⟨Rm, sep_iff.mpr ⟨mM, mRM, huM, hdM,
      lkDecodeTcStateData_preserve_on hM fun q _ tk hq hl =>
        ⟨hKeep3 q tk (by rw [← huM, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hq)
          hl.1, hl.2⟩, hRM⟩⟩
  obtain ⟨Rm3, hmH2_3⟩ := hmH2_3; rw [sep_emp] at hm6
  have hInv2m6 : LkLiveHeapInv rt H2 m6 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm6) hInv2.1.2.2.2.2.2.1
  have hVer6 : ∃ Rv6, (cell64 (envRaw + 40#64) ed2.ver ⋆ Rv6) m6 := by
    have hEd6 : ∃ Red, (ed2.mem (H2, ext3) envRaw ⋆ Red) m6 := ⟨_, by fperm hm6⟩
    obtain ⟨Red, hEd6⟩ := hEd6; obtain ⟨mE, mR, hu, hd, hE, _⟩ := sep_iff.mp hEd6
    unfold LkDecodeEnvData.mem at hE; by_cases hes : ed2.es = 0#64
    · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes] at hE; cases htk : ed2.tokEs with
      | none => rw [htk] at hE; exact False.elim hE
      | some _ => rw [htk] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
                  have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
  have hTd6 : ∃ Rtd6, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd6) m6 := by
    rw [← hTdVer2Eq]
    have h0 : (td2.mem (H2, ext3) stRaw rt 0#64 envRaw ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext3 ⋆ ed2.mem (H2, ext3) envRaw ⋆ Eq mH2)) m6 :=
      by fperm hm6
    unfold LkDecodeTcStateData.mem at h0; exact ⟨_, by fperm h0⟩
  have hMv6 : ∃ Rmv6, (mvTc2.mem (H2, ext3) blk rt 0#64 mvEnv2 ⋆ Rmv6) m6 := by
    have hmH2_6 : (Eq mH2 ⋆ (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext3 ⋆
        ed2.mem (H2, ext3) envRaw ⋆ td2.mem (H2, ext3) stRaw rt 0#64 envRaw)) m6 := by fperm hm6
    have t := sep_mono (P := Eq mH2) (fun _ he => he ▸ hmH2_3) hmH2_6; exact ⟨_, by fperm t⟩
  obtain ⟨F_s', hCore6⟩ := gfNi_twoZone_to_sfEnvLiveCore (rt := rt) (m := m6)
    (F := td2.mem (H2, ext3) stRaw rt 0#64 envRaw ⋆ Eq mH2)
    (R_bag := bagAdd ex2 (bagAdd td2.bag (bagAdd hBag2 rest_i))) hEnv3
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv2) hQi2 hTl2 hSnd2 hCmp2
    (by fperm hm6)
  exact ⟨budSub', bud', lkenv', env', H2, F_s', hwf', hMeta', hBud', hBudDe', hQUv', hNoSh',
    hLkNi', hNoEqNe', htr', hal', hle', hCL', hCV', hCore6,
    ⟨ed2.ver, hVer6.choose, hVer6.choose_spec, hVer2Eq ▸ hBump⟩, hTd6,
    ⟨H2, ext3, mvEnv2, mvTc2, hMv6.choose, hInv2m6, hMvTc2.1, hMv6.choose_spec, hMvS2⟩⟩

public section

/-- **0-Obstruction `v2Tc4Le` Phase-1 `lk_sf_v2_check_decl_hooks` Closure
(`v2All5Tc4Fuse_checkDeclHooks_nonInd_tc4Le_closed`):**
upgrades `v2TcTriad_checkDeclHooks_bound8_fullCic_closed` from MR 205's obstructed
`v2ModeVTc4EntrySound ro Ψ_tc` to MR 206's obstruction-free **`v2ModeVTc4EntrySoundLe ro Γ2`**,
preserving `oc = False`, `v2All5Tc4FuseMetaInv`, `lkenv.find? "Eq" = none ∧
lkenv.find? "Nonempty" = none ∧ lkenv.quotInit = false`, `SfBudAll3ArityOk`, `SfBudAll3DefEqOk`,
`SfQuotUvarsOk`, `v2TcEnvNoKernelHookShadow`, `v2TcLkEnvNonIndBound8`, and `ed.ver`/`td`/`mvTc`
staleness! -/
theorem v2All5Tc4Fuse_checkDeclHooks_nonInd_tc4Le_closed
    {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64} {mTbl : Mem 64}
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
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hExAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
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
      ∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X)
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {d : LkDecl}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {H_i H_s : LkHeapMap}
    {ext_i ext_out : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mOut_i mH_i m_i : Mem 64}
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hMvKissat : univDecodeModeVBlobPure mv_kissat = some mvM)
    (hB8 : tcBound8NonIndDecl d = true)
    (hMeta : v2All5Tc4FuseMetaInv bud env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hQUv : SfQuotUvarsOk env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hNoEqNe : lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.find? (lkStrName1 "Nonempty") = none ∧
      lkenv.quotInit = false)
    (hTdStale : v2TdClearedOrStale envRaw ed_i td_i)
    (hMvStale : v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H_i ext_i mH_i)
    (hni : ∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64) (hld : LiveDeclIn H_i dP d) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hDisj_i : m_i.inter ro.mem = ∅)
    (hL : SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m_j => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap)
          (F_s' : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
          v2All5Tc4FuseMetaInv bud' env' ∧
          SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
          v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
          (lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.find? (lkStrName1 "Nonempty") = none ∧
            lkenv'.quotInit = false) ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
          (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j ∧
          (∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m_j ∧
            (ver' = ed_i.ver + 1#64 ∨ ver' = ed_i.ver + 2#64)) ∧
          (∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Rtd) m_j) ∧
          (∃ (H_m : LkHeapMap) (ext_m : AllocMap) (mvEnv_m : BitVec 64)
            (mvTc_m : LkDecodeTcStateData) (Rmv : Mem 64 → Prop),
            LkLiveHeapInv rt H_m m_j ∧ sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m ∧
            (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m_j ∧
            (mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed_i mvTc_m ∨
              mvTc_m.envVer = lkTcEnvVerTag envRaw ed_i.ver)))
      (fun _ _ _ _ => False) := by
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hΨm : CodeSpecMono Ψ_ad := fun p as bs xs mx Q1 Q2 h hi =>
    hΨAdM p as bs xs mx Q1 Q2 _ _ h hi (fun _ _ _ _ hx => hx)
  have hConjDH : v2ObsEnvConj ΓpreDH :=
    v2PreDeclHooks_conj ro hΨAdM hΨAdA hM0 (v2Obs_envXFree_to_xMono hxb) hA0
  have hPresPreDH : ∀ g a b xs m P E, m.inter ro.mem = ∅ → ΓpreDH g a b xs m P E →
      ΓpreDH g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift hPresΓ0 hPresΨad lkSfV2AdPostPreDeclHooks hk_preDeclHooks_wf
  have hMonoPreDH : ∀ g a b xs m P Q E, ΓpreDH g a b xs m P E → (∀ r m', P r m' → Q r m') →
      ΓpreDH g a b xs m Q E :=
    v2Drv_foldFnEnv_post_mono ro Ψ_ad lkSfV2AdPostPreDeclHooks Γ0
      (fun g a b x mx P Q E hp hi => hM0 g a b x mx P Q E hi hp)
  have hFoldL1 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name →
      ΓpreDH.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [ΓpreDH]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Ro _ _ _ xs m Q X (h xs m Q X hs))
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata"
      (lkSfV2RoDisjSpec ro.mem v2DeclDepthNoMDataSpec) :=
    v2Drv_has_roDisj_of_pres hPresPreDH hMonoPreDH fun xs m Q X hs => by
      dsimp only [ΓpreDH]
      rw [foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name)]
      exact hxb _ _ _ _ _ _ _ _ (hGd xs m Q X hs)
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl"
      (lkSfV2RoDisjSpec ro.mem v2CheckStd3DeclSoundSpec) :=
    v2Drv_has_roDisj_of_pres hPresPreDH hMonoPreDH
      (hk_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm)
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) :=
    v2Drv_has_roDisj_of_pres hPresPreDH hMonoPreDH
      (hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide))
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  have hAdSafePre : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ_ad) :=
    hk_preDeclHooks_has_addDecl_v2 ro Ψ_ad hxb hL1
  let S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun xs m Q _ =>
    ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)
  have hAdM : SpecMono S_ad := fun xs m Q1 Q2 _ _ h hi =>
    UnivV2CapstoneSoundStepBase.v2PreDeclHooks_postMono ro Ψ_ad hM0 _ _ _ xs m Q1 Q2 _ hi h
  have hAdHas : ΓpreDH.Has "lk_env_add_decl" S_ad := fun xs m Q X hs =>
    foldFnEnv_xFree ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X hs
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ_ad hxb
    (lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad
      (lkSfV2RoDisjSpec_mono ro.mem v2DeclDepthNoMDataSpec_mono)
      (lkSfV2RoDisjSpec_mono ro.mem v2CheckStd3DeclSoundSpec_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hAdM
      hGdPre hS3Pre hMalPre hFreePre hAdHas _ m_i _ _ ?_)
  have hInv_i : LkLiveHeapInv rt H_i m_i :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1
  have hRef_i : LkEnvDataReflectsLkEnv H_i ed_i lkenv :=
    hk_reflects_of_sfLoop hE hInv_i hL (by fperm hm)
  have ⟨hQi_i, hTl_i, hSnd_i, hCmp_i⟩ :=
    gfNi_init_slots_of_loopInv hE hInv_i hRef_i hL (by fperm hm)
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := hk_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  refine ⟨hDisj_i, ?_⟩
  dsimp only [v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    hk_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))), d,
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, hld, hClD, by fperm hm, fun gd m0a _ _ hm0a hDisj0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  refine ⟨hDisj0a, ?_⟩
  dsimp only [v2CheckStd3DeclSoundSpec]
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
    fun s3 H1 m0b hS3Rc _ hSup1 hGate1 hleS3 hEnv1 hInvS3' hm0b hDisj0b => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := hS3Rc.elim (fun h => absurd h hs3_0)
    (fun h => h.elim id (fun h => absurd h hs3_2))
  have hGate : LkDeclStd3GateOk H1 ed_i d := hGate1 hs3_1
  have hSupD : SfSupportedDecl d := by
    obtain ⟨h1, h2⟩ := hSup1 hs3_0 hs3_2; cases d <;> simp [SfSupportedDecl] at *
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
    hk_reflects_mono hInv1.1.1 hleEd1
      (fun s hs hu => let ⟨nm, ci, hn, _, hc, hcn, _⟩ := hSnd_i s hs hu; ⟨nm, ci, hn, hc, hcn⟩)
      hRef_i
  have hm0b' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext_i ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m0b := by
    have h1 := sep_mono (P := td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H_i, ext_i)) (stB := (H1, ext_i)) hx
        fun _ _ _ _ h => h) (by fperm hm0b)
    fperm h1
  refine ⟨hDisj0b, lkTwoZoneExt_malloc_buf (by fperm hm0b') fun ctxRaw m1 hresC hDisj1 => ?_⟩
  rcases hresC with ⟨rfl, _⟩ | ⟨cCap, hCtxNe, _, hc40, _, _, _, hcFit, hCtxNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]; intro h; exact absurd h (by decide)
  dsimp only; rw [ite_eq_right hCtxNe]; rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc40
  let extC := ext_i.insert ctxRaw cCap
  refine ⟨hDisj1, lkTwoZoneExt_malloc_buf (by fperm hm1) fun opsRaw m2 hresO hDisj2 => ?_⟩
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
  have hOpsAl8 : opsRaw.toNat % 8 = 0 := by omega
  let extCO := extC.insert opsRaw oCap
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  obtain ⟨pChk, pES, pIP, pDE, pAI, hRoMatch⟩ := hAdOps
  have hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0 := fun hCase hg => hAdRo hRoMatch hCase hg
  obtain ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2, hm2Eq, hRest2⟩ :=
    hk_split_ctx_ops_m2 hc40 (Nat.le_of_lt hcFit) ho56 (Nat.le_of_lt hoFit) (by fperm hm2)
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
    Eq mRest2, hRoMatch, by fperm hm2Eq, fun m3 hm3Eq => ?_⟩
  have hDisj3 : m3.inter ro.mem = ∅ := hk_write_ctx_ops_disj hDisj2 hm2Eq (by fperm hm3Eq)
  have hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
      td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have t := sep_mono_r (fun _ he => he ▸ hRest2) (by fperm hm3Eq :
      ((lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRest2) m3)
    fperm t
  let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mHx =>
    v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
      st hB mHx ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
    (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → st.2 q = some c)
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have ⟨hRun3, hLoop3⟩ := hk_build_run3_and_loop3 hrt hCtxNe hOpsNe hOps48 hCtxNone hOpsNone
    hleEd1 hEnv1 hTc1 hInv1 hBlk1 hSp hQi_i hTl_i hSnd_i hCmp_i hL hm3
  have hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mHx : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB bagEmpty))) HA HB →
      (∀ q c, (q ∈ mHx ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mHx → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mHx → HookInv (HB, extB) hB mHx := by
    intro HA HB extA extB hB mHx hle hK _ ⟨hM, hC, hO, hSE⟩
    exact ⟨dl_mvBlkMem_mono (hle.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) (fun q c hq => hK q c (Or.inl hq)) hM,
      hK ctxRaw cCap (Or.inr (Or.inl rfl)) hC, hK opsRaw oCap (Or.inr (Or.inr (Or.inl rfl))) hO,
      fun q c hq h0 => hK q c (Or.inr (Or.inr (Or.inr hq))) (hSE q c hq h0)⟩
  have hTc4Pin := gfNi_mv_tc4_safe_pin (ext0 := ext_out) (extSE := ext_i) (mOut := mOut_i)
    (rt := rt) (blk := blk) (envRaw := envRaw) (stRaw := stRaw) (ctxRaw := ctxRaw)
    (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
    (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl)
    (ev := ev) (csH := csH) (blkCap := blkCap) (pinCap := pinCap) (pes := pes) (mvM := mvM)
    api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl hB hBP
    hPresPlain hMonoPlain hPresΨ hCb0 hc40 hcFit ho56 hoFit hCb hΨAd
  have hTc4Safe := hk_tc4Pin_to_tc4Safe hTc4Pin.1 hTc4Pin.2.1 hTc4Pin.2.2.1 hTc4Pin.2.2.2
  have hSafeAd : ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
      (fun (_, ()) m4 =>
        ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (ex2 hBag2 : Bag) (ed2 : LkDecodeEnvData)
          (td2 : LkDecodeTcStateData) (le2 es2 : BitVec 32),
          LkHeapLeOn (HeapReach H1 (rcSupp rest_i)) H1 H2 ∧
          v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            HookInv rest_i F_out H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m4)
      (fun _ _ _ _ => False) :=
    hAdSafePre _ m3 _ _
      (v2AddDeclNonInd_preserves_align hHookMono hSupD (fun _ h => by simp [bagEmpty] at h)
        ⟨hne, hDecl1⟩ hrtD hTc4Safe
        (fun lps np0 tys iu hEq => absurd hEq (hni lps np0 tys iu)) hRun3)
  have hKeepCO : ∀ q c, ext_i q = some c → extCO q = some c := fun q c hq => by
    have hne1 : q ≠ ctxRaw := fun he => by rw [he, hCtxNone] at hq; cases hq
    have h1 : extC q = some c := by dsimp only [extC]; rw [AllocMap.insert_ne _ hne1]; exact hq
    have hne2 : q ≠ opsRaw := fun he => by
      dsimp only [extC] at h1; rw [he, hOpsNone] at h1; cases h1
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hne2]; exact h1
  have hMvStale3 : v2MvBlkCacheClearedOrStale envRaw blk rt ed_i H1 extCO m3 :=
    hk_mvStale_lift_to_m3 hInv_i (by fperm hm) (by fperm hm3) hleH1 hKeepCO hBlk hMvStale
  have hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0 mvM0 ext_out0 mOut0 mTbl0,
        univDecodeModeVBlobPure mv_kissat = some mvM0 ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
        (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0 mvM0
          ext_out0 mOut0 st hB mH := fun _ _ _ ⟨hM, _, _, _⟩ =>
    ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut_i, mTbl,
     hMvKissat, hCbAddr, hExAddr, hTblAddr, hTbl.1, hTbl.2, hM⟩
  have hSoundAd := v2All5Tc4Fuse_addDecl_nonInd_tc4Le_sound api ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm
    hΨAdA hM0 hPresΓ0 hPresΨad hL1 hPresL2 hMonoL2 hB hOpsAl8 hRoMatch hΨAd hHkMv
    (fun hle ⟨hM, hC, hO, hSE⟩ => ⟨dl_mvBlkMem_mono hle (fun _ _ _ h => h) hM, hC, hO, hSE⟩)
    (fun he hRe hlp hRlp hR hC => hTc4Pin.1 he hRe hlp hRlp hR hC)
    (fun hse hRse hoe hR hC => hTc4Pin.2.1 hse hRse hoe hR hC)
    (fun hty hRty hR hC => hTc4Pin.2.2.1 hty hRty hR hC)
    (fun ht hRt hs hRs hR hC => hTc4Pin.2.2.2 ht hRt hs hRs hR hC)
    hB8 hSupD hGate hRef1 hDecl1 hrtD hDisj3 hRun3 hLoop3 hMeta hBud hBudDe hQUv hNoSh hLkNi
    hNoEqNe hTdStale hMvStale3 hTc4
  refine hAdM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hConjDH hSafeAd hSoundAd)
    fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩, hSnd4⟩ => ?_
  rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨hBlk2, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
  have hSp2' := hk_sp2_simplify hc40 hcFit ho56 hoFit hCtxE2 hOpsE2 hSp2
    (by dsimp only [F_out] at hm4; fperm hm4)
  refine dl_free_co_generic (F_extra := emp) hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hSp2' hEnv2 hTc2 (by rw [sep_emp]; dsimp only [F_out] at hm4; fperm hm4)
    fun m6 _ hEnv3 _ _ hm6 hrc0 => ?_
  obtain ⟨budSub', bud', lkenv', env', H4, F4, hwf', hMeta', hBud', hBudDe', hQUv', hNoSh', hLkNi',
    hNoEqNe', htr', hal', hle', hCL', hCV', hCore4, ⟨ver', Rv, hRv, hBump⟩, ⟨Rtd, hRtd⟩,
    ⟨H_m, ext_m, mvEnv_m, mvTc_m, Rmv, hInvM, hTcM, hmMvM, hSm⟩⟩ := hSnd4 hrc0
  exact hk_nonInd_post_package hL.2.2.2.1 hle' hwf' hMeta' hBud' hBudDe' hQUv' hNoSh' hLkNi'
    hNoEqNe' htr' hal' hCL' hCV' hCore4 hRv hBump hRtd hInvM hTcM hmMvM hSm hEnv2 hInv2 hBlk2 hm4
    hEnv3 hm6

/-! ## 2. Phase-2 0-Hyp `.quotDecl` & Unified Phase-2 `lk_sf_v2_check_decl_hooks` Closure -/

/-- **Zero-Hypothesis `.quotDecl` Closure at `lk_sf_v2_check_decl_hooks`
(`v2All5Tc4Fuse_checkDeclHooks_quot_zeroHyp`):**
works for ANY `SfDeclLoopInvCastB` (including Phase 2 AFTER inductive `Eq` has been declared,
genuinely accepting `.quotDecl` and adding `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`!). -/
theorem v2All5Tc4Fuse_checkDeclHooks_quot_zeroHyp
    {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64} {mTbl : Mem 64}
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
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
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
      ∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X)
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H_i H_s : LkHeapMap}
    {ext_i ext_out : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mOut_i mH_i m_i : Mem 64}
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64) (hld : LiveDeclIn H_i dP .quotDecl) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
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
          LkEnvContainsDecl lkenv' .quotDecl ∧ VEnvContainsDecl env' .quotDecl ∧
          (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
      (fun _ _ _ _ => False) := by
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hΨm : CodeSpecMono Ψ_ad := fun p as bs xs mx Q1 Q2 h hi =>
    hΨAdM p as bs xs mx Q1 Q2 _ _ h hi (fun _ _ _ _ hx => hx)
  have hConjDH : v2ObsEnvConj ΓpreDH :=
    v2PreDeclHooks_conj ro hΨAdM hΨAdA hM0 (v2Obs_envXFree_to_xMono hxb) hA0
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
    hk_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  have hAdSafePre : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ_ad) :=
    hk_preDeclHooks_has_addDecl_v2 ro Ψ_ad hxb hL1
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
    hk_reflects_of_sfLoop hE hInv_i hL (by fperm hm)
  have ⟨hQi_i, hTl_i, hSnd_i, hCmp_i⟩ :=
    gfNi_init_slots_of_loopInv hE hInv_i hRef_i hL (by fperm hm)
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := hk_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    hk_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))),
    .quotDecl, ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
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
  refine ⟨H_i, ext_i, restS3, ed_i, .quotDecl,
    td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hE, hld, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 H1 m0b hS3Rc _ _ hGate1 hleS3 hEnv1 hInvS3' hm0b => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := hS3Rc.elim (fun h => absurd h hs3_0)
    (fun h => h.elim id (fun h => absurd h hs3_2))
  have hGate : LkDeclStd3GateOk H1 ed_i .quotDecl := hGate1 hs3_1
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
  have hDecl1 : LiveDeclIn H1 dP .quotDecl :=
    liveDeclIn_mono_on hleRest1 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hld
  have hRef1 : LkEnvDataReflectsLkEnv H1 ed_i lkenv :=
    hk_reflects_mono hInv1.1.1 hleEd1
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
  rcases hresO with ⟨rfl, hm2⟩ | ⟨oCap, hOpsNe, _, ho56, _, _, _, hoFit, hOpsNone, _, hm2⟩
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
  have hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0 := fun hCase hg => hAdRo hRoMatch hCase hg
  obtain ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2, hm2Eq, hRest2⟩ :=
    hk_split_ctx_ops_m2 hc40 (Nat.le_of_lt hcFit) ho56 (Nat.le_of_lt hoFit) (by fperm hm2)
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
    Eq mRest2, hRoMatch, by fperm hm2Eq, fun m3 hm3Eq => ?_⟩
  have hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
      td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have t := sep_mono_r (fun _ he => he ▸ hRest2) (by fperm hm3Eq :
      ((lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRest2) m3)
    fperm t
  let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mHx =>
    v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
      st hB mHx ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
    (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → st.2 q = some c)
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have ⟨hRun3, hLoop3⟩ := hk_build_run3_and_loop3 hrt hCtxNe hOpsNe hOps48 hCtxNone hOpsNone
    hleEd1 hEnv1 hTc1 hInv1 hBlk1 hSp hQi_i hTl_i hSnd_i hCmp_i hL hm3
  have hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mHx : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB bagEmpty))) HA HB →
      (∀ q c, (q ∈ mHx ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mHx → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mHx → HookInv (HB, extB) hB mHx := by
    intro HA HB extA extB hB mHx hle hK _ ⟨hM, hC, hO, hSE⟩
    exact ⟨dl_mvBlkMem_mono (hle.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) (fun q c hq => hK q c (Or.inl hq)) hM,
      hK ctxRaw cCap (Or.inr (Or.inl rfl)) hC, hK opsRaw oCap (Or.inr (Or.inr (Or.inl rfl))) hO,
      fun q c hq h0 => hK q c (Or.inr (Or.inr (Or.inr hq))) (hSE q c hq h0)⟩
  have hTc4Pin := gfNi_mv_tc4_safe_pin (ext0 := ext_out) (extSE := ext_i) (mOut := mOut_i)
    (rt := rt) (blk := blk) (envRaw := envRaw) (stRaw := stRaw) (ctxRaw := ctxRaw)
    (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
    (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl)
    (ev := ev) (csH := csH) (blkCap := blkCap) (pinCap := pinCap) (pes := pes) (mvM := mvM)
    api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl hB hBP
    hPresPlain hMonoPlain hPresΨ hCb0 hc40 hcFit ho56 hoFit hCb hΨAd
  have hTc4Safe := hk_tc4Pin_to_tc4Safe hTc4Pin.1 hTc4Pin.2.1 hTc4Pin.2.2.1 hTc4Pin.2.2.2
  have hSafeAd : ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
      (fun (_, ()) m4 =>
        ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (ex2 hBag2 : Bag) (ed2 : LkDecodeEnvData)
          (td2 : LkDecodeTcStateData) (le2 es2 : BitVec 32),
          LkHeapLeOn (HeapReach H1 (rcSupp rest_i)) H1 H2 ∧
          v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            HookInv rest_i F_out H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m4)
      (fun _ _ _ _ => False) :=
    hAdSafePre _ m3 _ _
      (v2AddDeclNonInd_preserves_align (d := .quotDecl) hHookMono trivial
        (fun _ h => by simp [bagEmpty] at h)
        ⟨hne, hDecl1⟩ hrtD hTc4Safe (fun _ _ _ _ hEq => by cases hEq) hRun3)
  have hSnd1 : ∀ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu; obtain ⟨nm, ci, hn, hh, hc, hcn, hf⟩ := hSnd_i ent hent hu
    have hpos := hk_edBag_slot_pos hent hu
    exact ⟨nm, ci, liveNameIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hn,
      hh, liveCInfoIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hc, hcn, hf⟩
  have hCmp1 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci := by
    intro nm ci hf; obtain ⟨ent, hent, hu, hn, hh, hc⟩ := hCmp_i nm ci hf
    have hpos := hk_edBag_slot_pos hent hu
    exact ⟨ent, hent, hu,
      liveNameIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hn, hh,
      liveCInfoIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hc⟩
  have hSoundAd := v2All5Tc4Fuse_addDecl_quot_general ro Ψ_ad hnd hxb hΨm hL1 hLoop3.1 hLoop3.2.1
    hLoop3.2.2.1 hLoop3.2.2.2.1 hGate hRef1 hDecl1 hQi_i hTl_i hSnd1 hCmp1 hRun3
  refine hAdM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hConjDH hSafeAd hSoundAd)
    fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩, hSnd4⟩ => ?_
  rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
  have hSp2' := hk_sp2_simplify hc40 hcFit ho56 hoFit hCtxE2 hOpsE2 hSp2
    (by dsimp only [F_out] at hm4; fperm hm4)
  refine dl_free_co_generic (F_extra := emp) hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hSp2' hEnv2 hTc2 (by rw [sep_emp]; dsimp only [F_out] at hm4; fperm hm4)
    fun m6 _ hEnv3 _ _ hm6 hrc0 => ?_
  obtain ⟨_, budSub', bud', oc', lkenv', env', H4, F4, hwf', htr', hal', hle', hCL', hCV',
    hCore4⟩ := hSnd4 hrc0
  have hInv2m4 : LkLiveHeapInv rt H2 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv2.1.2.2.2.2.2.1
  have hLoop4 : SfDeclLoopInvCastB rt envRaw budSub' bud' oc' lkenv' env' H4 m4 :=
    gfa_sfEnvLiveCore_to_loopInv hwf' htr' hal' (Spec.VEnv.le_trans hL.2.2.2.1 hle') hCore4
  have hRef2 : LkEnvDataReflectsLkEnv H2 ed2 lkenv' :=
    hk_reflects_of_sfLoop hEnv2 hInv2m4 hLoop4 (by fperm hm4)
  have ⟨hQi2, hTl2, hSnd2, hCmp2⟩ :=
    gfNi_init_slots_of_loopInv hEnv2 hInv2m4 hRef2 hLoop4 (by fperm hm4)
  obtain ⟨F_s', hCore6⟩ := gfNi_twoZone_to_sfEnvLiveCore (rt := rt) (m := m6)
    (F := td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)
    (R_bag := bagAdd ex2 (bagAdd td2.bag (bagAdd hBag2 rest_i))) hEnv3
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv2) hQi2 hTl2 hSnd2 hCmp2
    (by rw [sep_emp] at hm6; fperm hm6)
  exact ⟨budSub', bud', oc', lkenv', env', H2, F_s', hwf', htr', hal', hle', hCL', hCV', hCore6⟩

/-- **Unified Phase-2 `lk_sf_v2_check_decl_hooks` Closure
(`v2All5Tc4Fuse_checkDeclHooks_phase2_closed`):**
discharges `sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0` for EVERY `v2All5Tc4FusePhase2Decl d = true`
(`.inductDecl` via `v2IndObsAdAddIndLeaf`, `.quotDecl` via 0-hyp
`v2All5Tc4Fuse_checkDeclHooks_quot_zeroHyp`, `.opaqueDecl`/`.mutualDefnDecl` via 0-hyp
`v2IndObs_checkDeclHooks_unsupported_zeroHyp`)! -/
theorem v2All5Tc4Fuse_checkDeclHooks_phase2_closed
    {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64} {mTbl : Mem 64}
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
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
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
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {d : LkDecl}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (hP2 : v2All5Tc4FusePhase2Decl d = true)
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
      hΨAdM hΨAdA hM0 hB (fun hRo => ⟨(hAdRo hRo).1, (hAdRo hRo).2.2⟩) hAdOps (hIndLeaf rfl) hrt
      hne hld hrtD hE hT hI hCl hBlk hSp hL hm
  | quotDecl =>
    subst hD
    exact v2All5Tc4Fuse_checkDeclHooks_quot_zeroHyp api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hxb
      hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl hB hBP
      hPresPlain hMonoPlain hPresΨ hCb0 hCb (fun hRo => (hAdRo hRo).2.1) hAdOps hrt hne hld hrtD
      hE hT hI hCl hBlk hSp hL hm
  | opaqueDecl ov =>
    subst hD
    exact v2IndObs_checkDeclHooks_unsupported_zeroHyp ro Ψ_ad
      hnd hxb hL1Ro hShortNm hGd hM0 (Or.inl ⟨ov, rfl⟩) hrt hne hld hrtD hE hT hI hCl hSp hm
  | mutualDefnDecl vs =>
    subst hD
    exact v2IndObs_checkDeclHooks_unsupported_zeroHyp ro Ψ_ad
      hnd hxb hL1Ro hShortNm hGd hM0 (Or.inr ⟨vs, rfl⟩) hrt hne hld hrtD hE hT hI hCl hSp hm
  | axDecl _ | defnDecl _ | thmDecl _ => rw [hD] at hP2; cases hP2

end

#assert_std3 v2All5Tc4Fuse_checkDeclHooks_nonInd_tc4Le_closed
#assert_std3 v2All5Tc4Fuse_checkDeclHooks_quot_zeroHyp
#assert_std3 v2All5Tc4Fuse_checkDeclHooks_phase2_closed

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseHooks
