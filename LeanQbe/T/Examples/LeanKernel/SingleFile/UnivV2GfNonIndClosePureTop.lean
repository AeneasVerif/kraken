/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePureStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePack
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignLoop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion Non-Inductive Closure — Pure Non-Inductive Zero-Hook Top Hub
(`SingleFile/UnivV2GfNonIndClosePureTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Exports TWO 100% zero-TC-hook theorems over `lkSfV2SingleFileStd3NoMDataPureNonIndDom` (covering
100% of malformed streams, empty `LKSF` `[]`, `.quotDecl` BOTH `quotInit = false/true`, ALL
pure-term `.defnDecl` / `.thmDecl` streams such as `def idProp : Prop → Prop := fun P => P` and
`theorem idPropThm : ∀ P : Prop, P → P := fun _ h => h`, plus rejected `.opaqueDecl` /
`.mutualDefnDecl`, executing the REAL LIVE Kissat Mode-V branch `hooks = blk + 400#64 ≠ 0#64`):
1. **`gfNi_checkDeclHooks_pureNonInd_zeroHyp`**: discharges `sfV2CapstoneDeclOutSpec` with ZERO
   `hTcTriad`, ZERO `hChkTr`, ZERO `deps`, and ZERO memory-safety hooks!
2. **`gfPureNonInd_checkSingleFileStd3_zeroHyp`**: end-to-end `ArenaSpecLiftNoWrap` on
   `lk_sf_v2_check_single_file_std3` with ZERO `hDeclSoundNonInd`, ZERO `hTcTriad`, ZERO `hChkTr`,
   ZERO `deps`, ZERO `TcCastMeta`, and ZERO memory-safety hooks!

**Semantic scope:** `.quotDecl` carries full unconditional CIC soundness; pure `.defnDecl` /
`.thmDecl` are closed under `okVal := fun _ => False` (syntactic `gfPureExpr_tr` + TC memory safety
+ `std3` gate + freshness, preserving `WFStd3CastB` consistency via `bud'.okConst = False` rather
than compiled TC typing soundness).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePureTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp2
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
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
open UnivV2DriverWpRo UnivV2DriverWpDeclStep
open UnivV2DriverWpLoop
open UnivV2DriverWpModeV UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsEnvConj v2ObsCodeSpecMono
  v2ObsCodeSpecAll v2Obs_envXFree_to_xMono)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks sfV2CapstoneDeclOutSpec
  sfV2CapstoneDeclOutSpec_of_preDeclHooks sfV2CapstoneDeclOutSpec_has sfV2CapstoneDeclOutSpec_mono
  v2PreDeclHooks_conj)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj core_isScalar_of_liveCtor sameMem_ctor_eq sameMem_nat_det
  sameMem_name_det sameMem_list_det sameMem_expr_det sameMem_cval_det)
open UnivV2LoopInvAlignState UnivV2LoopInvAlignDecode UnivV2LoopAlignDecodeWpOps
open UnivV2LoopAlignDecodeWpFile UnivV2LoopAlignDecodeWp
open UnivV2LoopAlignPostLeavesBase
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverLoopStep
open UnivV2LoopAlignDriverLoop UnivV2LoopAlignDriverDom UnivV2LoopAlignDriverTopBase
open UnivV2LoopAlignDriverRoDisj (v2Drv_has_roDisj_of_pres)
open UnivV2LoopAlignDriverTop
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  SfBytesSoundDeclContainsCastB8 lkSfV2SingleFileStd3DeclContainsPost)
open UnivV2GrandFusionStd3Gate (v2CheckStd3DeclSoundSpec v2CheckStd3DeclSoundSpec_mono
  sfV2Std3GateEnv_has_v2_check_std3_decl_sound)
open UnivV2GrandFusionAlignBase (gfa_sfEnvLiveCore_to_loopInv)
open UnivV2GrandFusionAlignLoop (gfAlign_checkFileModeVWithJit_sound)
open UnivV2GrandFusionTopBase
open UnivV2GfNonIndClosePack
open UnivV2GfNonIndCloseWalk
open UnivV2GfNonIndCloseStep
open UnivV2GfNonIndClosePureStep
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GfNonIndClosePureTop leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem pt_bool_of_u8 {a b : Bool}
    (h : ([if a then (1 : UInt8) else 0] : List UInt8) = [if b then 1 else 0]) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

private theorem pt_sameMem_hints_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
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

private theorem pt_sameMem_cinfo_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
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
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, pt_bool_of_u8 (hScV rfl)]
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
        pt_sameMem_hints_det hRo1 hRo2 hm1 hm2 hh1 hh2, hsEq,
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
        pt_bool_of_u8 (hScV rfl),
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
      have h1r : r1 = r2 := pt_bool_of_u8 (by simp [hScV'.1])
      have h2r : u1 = u2 := pt_bool_of_u8 (by simp [hScV'.2.1])
      have h3r : n1 = n2 := pt_bool_of_u8 (by simp [hScV'.2.2.1])
      have h4r : p1 = p2 := pt_bool_of_u8 (by simp [hScV'.2.2.2.1])
      have h5r : k1 = k2 := pt_bool_of_u8 (by simp [hScV'.2.2.2.2.1])
      have h6r : e1 = e2 := pt_bool_of_u8 (by simp [hScV'.2.2.2.2.2.1])
      have h7r : l1 = l2 := pt_bool_of_u8 (by simp [hScV'.2.2.2.2.2.2.1])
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
        pt_bool_of_u8 (hScV rfl)]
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
      have hkEq : k1 = k2 := pt_bool_of_u8 (by simp [hScV'.1])
      have huEq : u1 = u2 := pt_bool_of_u8 (by simp [hScV'.2.1])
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

private theorem pt_liveHeapInv_cinfo_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {c1 c2 : LkConstInfo}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hc1 : LiveCInfoIn H1 p c1) (hc2 : LiveCInfoIn H2 p c2) : c1 = c2 := by
  obtain ⟨F1, hm1⟩ := h1; obtain ⟨F2, hm2⟩ := h2
  have hm1' : ∃ live1, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H1 live1 ⋆ F1) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm1
    obtain ⟨lv1, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv1, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  have hm2' : ∃ live2, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H2 live2 ⋆ F2) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm2
    obtain ⟨lv2, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv2, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  obtain ⟨_, hm1At⟩ := hm1'; obtain ⟨_, hm2At⟩ := hm2'
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm1At
  obtain ⟨_, _, mObj2, hRo2, hmSp2, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm2At
  exact pt_sameMem_cinfo_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2) hc1 hc2

private theorem pt_liveHeapInv_name_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : LkName}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hn1 : LiveNameIn H1 p n1) (hn2 : LiveNameIn H2 p n2) : n1 = n2 := by
  obtain ⟨F1, hm1⟩ := h1; obtain ⟨F2, hm2⟩ := h2
  have hm1' : ∃ live1, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H1 live1 ⋆ F1) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm1
    obtain ⟨lv1, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv1, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  have hm2' : ∃ live2, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H2 live2 ⋆ F2) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm2
    obtain ⟨lv2, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv2, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  obtain ⟨_, hm1At⟩ := hm1'; obtain ⟨_, hm2At⟩ := hm2'
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm1At
  obtain ⟨_, _, mObj2, hRo2, hmSp2, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm2At
  exact sameMem_name_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2) hn1 hn2

private theorem pt_reflects_of_sfLoop {rt envRaw : BitVec 64} {budSub bud : VBudget}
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
    · rw [ite_eq_left hes] at hED
      have hcap0 := (hEnv.1.2.1 hes).1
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
  have hsMem : ⟨s.name, s.hash, s.cinfo, s.state⟩ ∈ slots' := by
    rw [hSlEq]; exact List.mem_map_of_mem hs
  obtain ⟨nmS, ciS, hnmS, _, hciS, _, hfind⟩ := hsnd' _ hsMem hu
  have hnmEq := pt_liveHeapInv_name_det hInvI hInvS hnmI hnmS; subst hnmEq
  have hciEq := pt_liveHeapInv_cinfo_det hInvI hInvS hciI hciS; subst hciEq
  exact hfind

private theorem pt_reflects_mono {H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hwf2 : LkHeapWf H2) (hle : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 H2)
    (hAll : ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H1 s.name nm ∧ LiveCInfoIn H1 s.cinfo ci ∧ ci.name = nm)
    (hRef1 : LkEnvDataReflectsLkEnv H1 ed lkenv) :
    LkEnvDataReflectsLkEnv H2 ed lkenv := by
  intro nm ci ⟨s, hs, hu, hnm2, hci2, _⟩
  have hpos : 0 < ed.bag s.name ∧ 0 < ed.bag s.cinfo := by
    unfold LkDecodeEnvData.bag; generalize ed.slots = xs at hs ⊢
    induction xs with
    | nil => cases hs
    | cons a as ih =>
      unfold bagOfEnvSlots
      rcases List.mem_cons.mp hs with rfl | htl
      · rw [ite_eq_left hu]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
      · obtain ⟨h1, h2⟩ := ih htl
        by_cases ha : (a.state &&& 3#64) = 1#64
        · rw [ite_eq_left ha]; dsimp only [bagAdd]; omega
        · rw [ite_eq_right ha]; exact ⟨h1, h2⟩
  obtain ⟨nm1, ci1, hnm1, hci1, hcn1⟩ := hAll s hs hu
  have hnm1_2 := liveNameIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hnm1
  have hci1_2 := liveCInfoIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hci1
  have hnmEq := liveNameIn_func hwf2 hnm2 hnm1_2; subst hnmEq
  have hciEq := liveCInfoIn_func hwf2 hci2 hci1_2; subst hciEq
  exact hRef1 nm ci ⟨s, hs, hu, hnm1, hci1, hcn1⟩

private def ptStd3L1Callees : List SigEntry :=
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

private theorem pt_preDeclHooks_has_std3_sound (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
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
        (g, a, b) ∈ ptStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · have hninG : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hD : ptStd3L1Callees.all (fun s =>
              !((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
                lk_v2_ind_mk_short_name]).map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hninP : g ∉ preStd3.map Fn.name := by
          intro hbad
          have hD : ptStd3L1Callees.all (fun s =>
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
    let A0 := ptStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig]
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

private theorem pt_preDeclHooks_has_addDecl_v2 (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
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

private theorem pt_edBag_slot_pos {slots : List LkEnvSlot} {ent : LkEnvSlot}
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

private theorem pt_free_co_preserve_core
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
    pt_reflects_of_sfLoop hEnv2 hInv2m4 hLoop4 (by fperm hm4)
  have ⟨hQi2, hTl2, hSnd2, hCmp2⟩ :=
    gfNi_init_slots_of_loopInv hEnv2 hInv2m4 hRef2 hLoop4 (by fperm hm4)
  obtain ⟨F_s', hCore6⟩ := gfNi_twoZone_to_sfEnvLiveCore (rt := rt) (m := m6)
    (F := td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)
    (R_bag := bagAdd ex2 (bagAdd td2.bag (bagAdd hBag2 rest_i))) hEnv3
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv2) hQi2 hTl2 hSnd2 hCmp2
    (by rw [sep_emp] at hm6; fperm hm6)
  exact ⟨budSub', bud', oc', lkenv', env', H2, F_s', hwf', htr', hal', hle', hCL', hCV', hCore6⟩

/-! ## 1. Zero-TC-Hook Direct `sfV2CapstoneDeclOutSpec` Closure for Pure Non-Inductive Decls -/

public section

/-- **Zero-TC-Hook Pure Non-Inductive `sfV2CapstoneDeclOutSpec` Closure
(`gfNi_checkDeclHooks_pureNonInd_zeroHyp`):**
discharges `sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0 (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i`
for EVERY pure non-inductive declaration (`gfPureNonIndDecl d = true`: `.quotDecl` BOTH
`quotInit = false/true`, pure-term `.defnDecl` / `.thmDecl`, plus rejected `.opaqueDecl` /
`.mutualDefnDecl`), with **ZERO `hTcTriad`**, **ZERO `hChkTr`**, **ZERO `deps`**, and
**ZERO memory-safety hooks** (`.quotDecl` carries full unconditional CIC soundness; pure
`.defnDecl` / `.thmDecl` close under `okVal := fun _ => False` via syntactic `gfPureExpr_tr` +
TC memory safety + `std3` gate + freshness, preserving consistency via `bud'.okConst = False`)! -/
theorem gfNi_checkDeclHooks_pureNonInd_zeroHyp
    {semL2 semL2Plain : Env → Env}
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
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {d : LkDecl}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (hPure : gfPureNonIndDecl d = true)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64) (hld : LiveDeclIn H_i dP d) (hrtD : 0 < rest_i dP)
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
          LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
          (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
      (fun _ _ _ _ => False) := by
  have hni : ∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu := fun lps np0 tys iu he => by
    rw [he] at hPure; cases hPure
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
    pt_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  have hAdSafePre : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ_ad) :=
    pt_preDeclHooks_has_addDecl_v2 ro Ψ_ad hxb hL1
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
    pt_reflects_of_sfLoop hE hInv_i hL (by fperm hm)
  have ⟨hQi_i, hTl_i, hSnd_i, hCmp_i⟩ :=
    gfNi_init_slots_of_loopInv hE hInv_i hRef_i hL (by fperm hm)
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  have hmCells0 :
      ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R0) m_i := by
    obtain ⟨mT, mR, huT, hdT, hT0, hR0⟩ := sep_iff.mp (by fperm hm :
      (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ _) m_i)
    obtain ⟨Ru, hmu⟩ := ed_i.upEnv_zero (by fperm hR0 : (ed_i.mem (H_i, ext_i) envRaw ⋆ _) mR)
    unfold LkDecodeTcStateData.mem at hT0
    have h2 := sep_iff.mpr ⟨mT, mR, huT, hdT, hT0, hmu⟩
    exact ⟨_, by fperm h2⟩
  obtain ⟨R0, hmR0⟩ := hmCells0
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  dsimp only [lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    gf_top_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))), d,
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, hld, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  dsimp only [lkCps, v2CheckStd3DeclSoundSpec]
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
    fun s3 H1 m0b hS3Rc _ hSup1 hGate1 hleS3 hEnv1 hInvS3' hm0b => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := by
    rcases hS3Rc with rfl | rfl | rfl
    · exact absurd rfl hs3_0
    · rfl
    · exact absurd rfl hs3_2
  have hGate : LkDeclStd3GateOk H1 ed_i d := hGate1 hs3_1
  have hSupD : SfSupportedDecl d := by
    have ⟨h1, h2⟩ := hSup1 hs3_0 hs3_2
    cases d <;> simp [SfSupportedDecl] at *
  have hleEd1 : LkHeapLeOn (HeapReach H_i (rcSupp ed_i.bag)) H_i H1 :=
    hleS3.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleRest1 : LkHeapLeOn (HeapReach H_i (rcSupp rest_i)) H_i H1 :=
    hleS3.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleH1 : LkHeapLeOn (HeapReach H_i (rcSupp hBag_i)) H_i H1 :=
    hleS3.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleTd1 : LkHeapLeOn (HeapReach H_i (rcSupp td_i.bag)) H_i H1 :=
    hleS3.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hTc1 : v2AlignTcInv (H1, ext_i) stRaw envRaw td_i := dl_alignTc_heap_mono hleTd1 hT
  have hBlk1 := dl_mvBlkMem_mono hleH1 (fun _ _ _ h => h) hBlk
  have hInv1 :
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInvS3'
  have hDecl1 : LiveDeclIn H1 dP d :=
    liveDeclIn_mono_on hleRest1 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hld
  have hRef1 : LkEnvDataReflectsLkEnv H1 ed_i lkenv :=
    pt_reflects_mono hInv1.1.1 hleEd1
      (fun s hs hu =>
        let ⟨nm, ci, hn, _, hc, hcn, _⟩ := hSnd_i s hs hu; ⟨nm, ci, hn, hc, hcn⟩)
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
  dsimp only; rw [ite_eq_right hCtxNe]
  rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc40
  let extC := ext_i.insert ctxRaw cCap
  have hKeepC : ∀ q c, ext_i q = some c → extC q = some c := fun q c hq => by
    have hne' : q ≠ ctxRaw := fun he => by rw [he, hCtxNone] at hq; cases hq
    exact by dsimp only [extC]; rw [AllocMap.insert_ne _ hne']; exact hq
  refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun opsRaw m2 hresO => ?_
  rcases hresO with ⟨rfl, hm2⟩ | ⟨oCap, hOpsNe, hOpsAl16, ho56, _, _, _, hoFit, hOpsNone, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hEraseC : extC.erase ctxRaw = ext_i := by
      funext q; by_cases hq : q = ctxRaw
      · subst hq; simp [extC, AllocMap.erase, hCtxNone]
      · simp [extC, AllocMap.erase, hq]
    have hFrFreeC : LkExtFramed ext_i (ed_i.mem (H1, ext_i) envRaw ⋆
        (td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := 0#64) hSp q c hq mx (by fperm hmx)
    refine lkTwoZoneExt_free_buf (ext := extC) (cap := cCap) hCtxNe (by omega)
      (AllocMap.insert_self ext_i ctxRaw cCap) (by rw [hEraseC]; exact hFrFreeC)
      (by dsimp only [extC]; fperm hm2) fun _ _ h => absurd h (by decide)
  dsimp only; rw [ite_eq_right hOpsNe]
  rw [show (56#64 : BitVec 64).toNat = 56 from rfl] at ho56
  have hOpsAl8 : opsRaw.toNat % 8 = 0 := by omega
  let extCO := extC.insert opsRaw oCap
  have hKeepCO : ∀ q c, ext_i q = some c → extCO q = some c := fun q c hq => by
    have h1 := hKeepC q c hq
    have hne' : q ≠ opsRaw := fun he => by
      dsimp only [extC] at h1; rw [he, hOpsNone] at h1; cases h1
    exact by dsimp only [extCO]; rw [AllocMap.insert_ne _ hne']; exact h1
  have hCtxNeOps : ctxRaw ≠ opsRaw := fun he => by
    rw [← he] at hOpsNone; simp [AllocMap.insert_self] at hOpsNone
  have hCtxE_CO : extCO ctxRaw = some cCap := by
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hCtxNeOps]; exact AllocMap.insert_self _ _ _
  have hOpsE_CO : extCO opsRaw = some oCap := AllocMap.insert_self _ _ _
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := by
    intro h; have h1 := congrArg BitVec.toNat h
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
  have hm2a := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
    (by omega) (by omega) (by fperm hm2 : (region ctxRaw cCap ⋆ _) m2)
  have hm2b := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
    (by omega) (by omega) (by fperm hm2a : (region opsRaw oCap ⋆ _) m2)
  obtain ⟨mC40, mRC40, huC40, hdC40, hC40, hRC40⟩ := sep_iff.mp (by fperm hm2b :
    (region ctxRaw 40 ⋆ _) m2)
  obtain ⟨c0, c1, c2, c3, c4, c5, hmC40⟩ := dl_region40_to_ctx hC40
  have hm2c := sep_iff.mpr ⟨mC40, mRC40, huC40, hdC40, hmC40, hRC40⟩
  obtain ⟨mO56, mRO56, huO56, hdO56, hO56, hRO56⟩ := sep_iff.mp (by fperm hm2c :
    (region opsRaw 56 ⋆ _) m2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmO56⟩ := dl_region56_to_ops hO56
  have hm2d := sep_iff.mpr ⟨mO56, mRO56, huO56, hdO56, hmO56, hRO56⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
    LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
    td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56),
    hRoMatch, by fperm hm2d, fun m3 hm3 => ?_⟩
  let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mHx =>
    v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
      st hB mHx ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
    (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → st.2 q = some c)
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have hEnvCO : v2AlignEnvInv (H1, extCO) envRaw ed_i := hEnv1
  have hTcCO : v2AlignTcInv (H1, extCO) stRaw envRaw td_i := hTc1
  have hSpCO : ∀ q c, extCO q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) ∨
      v2TcCacheBufs td_i q = some c ∨ q ∈ mH_i ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := by
    intro q c hq
    by_cases hqo : q = opsRaw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqo))))))
    by_cases hqc : q = ctxRaw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqc)))))
    dsimp only [extCO, extC] at hq
    rw [AllocMap.insert_ne _ hqo, AllocMap.insert_ne _ hqc] at hq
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
  have hRun3 : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3 :=
    ⟨hrt, hCtxNe, hOpsNe, hOps48, hEnvCO, hTcCO, hInv1, mH_i,
     ⟨dl_mvBlkMem_mono (LkHeapLeOn.refl _ H1) (fun q c _ h => hKeepCO q c h) hBlk1,
      hCtxE_CO, hOpsE_CO, fun q c _ h => hKeepCO q c h⟩, hSpCO, hm3'⟩
  have hSnd1 : ∀ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    obtain ⟨nm, ci, hn, hh, hc, hcn, hf⟩ := hSnd_i ent hent hu
    have hpos := pt_edBag_slot_pos hent hu
    exact ⟨nm, ci, liveNameIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hn,
      hh, liveCInfoIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hc, hcn, hf⟩
  have hCmp1 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed_i.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci := by
    intro nm ci hf
    obtain ⟨ent, hent, hu, hn, hh, hc⟩ := hCmp_i nm ci hf
    have hpos := pt_edBag_slot_pos hent hu
    exact ⟨ent, hent, hu,
      liveNameIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.1) hn, hh,
      liveCInfoIn_mono_on hleEd1 (heapClosed_reach _ _) (TwoZoneReach.root hpos.2) hc⟩
  obtain ⟨F_l1, hCore3⟩ := gfNi_twoZone_to_sfEnvLiveCore
    (R_bag := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))) hEnvCO
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1) hQi_i hTl_i hSnd1 hCmp1
    (by fperm hm3')
  have hLoop3 : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H1 m3 :=
    gfa_sfEnvLiveCore_to_loopInv hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hCore3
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
  have hTc4Safe : UnivV2LoopAlignPostLeavesNonInd.v2AdAlignTc4Safe Ψ_ad rt (blk + 400#64) envRaw
      stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv bagEmpty F_out :=
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hRe hlp hRlp hR hC =>
       hTc4Pin.1 he hRe hlp hRlp hR
       fun r H' ext' ex' hB' ed' td' eo m' _ hle hL hR' =>
         hC r H' ext' ex' hB' ed' td' _ eo m'
           (hle.anti fun _ => heapReach_mono_roots fun q hq => by
             dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hL hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hse hRse hoe hR hC =>
       hTc4Pin.2.1 hse hRse hoe hR
       fun r H' ext' ex' hB' ed' td' eo m' _ hle hL hR' =>
         hC r H' ext' ex' hB' ed' td' _ eo m'
           (hle.anti fun _ => heapReach_mono_roots fun q hq => by
             dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hL hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hty hRty hR hC =>
       hTc4Pin.2.2.1 hty hRty hR
       fun res H' ext' ex' hB' ed' td' eo m' _ hle hR' =>
         hC res H' ext' ex' hB' ed' td' _ eo m'
           (hle.anti fun _ => heapReach_mono_roots fun q hq => by
             dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hRt hs hRs hR hC =>
       hTc4Pin.2.2.2 ht hRt hs hRs hR
       fun res H' ext' ex' hB' ed' td' eo m' _ hle hR' =>
         hC res H' ext' ex' hB' ed' td' _ eo m'
           (hle.anti fun _ => heapReach_mono_roots fun q hq => by
             dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hR'⟩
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
  have hSoundAd := gfNi_addDecl_pureNonInd_sound ro Ψ_ad hnd hxb hΨm hL1 hOpsAl8
    (fun hle ⟨hM, hC, hO, hSE⟩ => ⟨dl_mvBlkMem_mono hle (fun _ _ _ h => h) hM, hC, hO, hSE⟩)
    (fun he hRe hlp hRlp hR hC => hTc4Pin.1 he hRe hlp hRlp hR hC)
    (fun hse hRse hoe hR hC => hTc4Pin.2.1 hse hRse hoe hR hC)
    (fun hty hRty hR hC => hTc4Pin.2.2.1 hty hRty hR hC)
    (fun ht hRt hs hRs hR hC => hTc4Pin.2.2.2 ht hRt hs hRs hR hC)
    hPure hSupD hGate hRef1 hDecl1 hrtD hRun3 hLoop3
  refine hAdM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hConjDH hSafeAd hSoundAd)
    fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩, hSnd4⟩ => ?_
  rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
  exact pt_free_co_preserve_core hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hEnv2 hTc2 hInv2 hSp2 hm4 hSnd4 hL.2.2.2.1

end

/-! ## 2. 100% Zero-Hook End-to-End Arena Driver for Pure Non-Inductive Streams -/

private theorem pt_init_arena_buf_inv
    {G_slab : List RegionEntry → Prop} {slabPtr filePtr ab : BitVec 64}
    {abCap : Nat} {bs : List UInt8} {regs3 : List RegionEntry}
    {F_keep0 : Mem 64 → Prop} {m4 : Mem 64}
    (hG_slab : ∀ r1 r2, SameRegionsGeom r1 r2 → G_slab r1 → G_slab r2)
    (hG3 : G_slab regs3)
    (hm4Full : ((cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32) ⋆
      (region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
        (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr ⟨0#64, 0, 0, 0, 0, 0⟩ ⋆
        (bytes filePtr bs ⋆ F_keep0))) m4) :
    (lkV2NoMdGeomInv G_slab slabPtr (LkHeapMap.empty, AllocMap.empty.insert ab abCap) bagEmpty ⋆
      bytes filePtr bs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      (FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)) m4 := by
  have t0 := sep_mono (fun _ h => lkDecodeInv_of_single_raw h) (by fperm hm4Full :
    ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
      lkRtMetaMem slabPtr ⟨0#64, 0, 0, 0, 0, 0⟩) ⋆
      ((bytes filePtr bs ⋆ F_keep0) ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
       lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       region (ab + 88#64) (abCap - 88))) m4)
  have t1 := lkDecodeInv_with_noMdGeom hG_slab t0 v2NoMdHeap_empty
    (by fperm hm4Full : (MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆ _) m4) hG3
  have hSl : region (ab + 88#64) (abCap - 88) = lkDecodeModel.rawSlack ab 88 abCap := rfl
  rw [hSl] at t1
  unfold FullWpDecode.sfModeVSpecMem; unfold lkSfModeVSpecMem at t1; fperm t1

private theorem pt_decode_err_teardown
    {G_slab : List RegionEntry → Prop} {slabPtr filePtr ab : BitVec 64} {drc : BitVec 32}
    {abCap : Nat} {bs : List UInt8} {stE : DecodeSt} {exE : Bag}
    {F_keep0 : Mem 64 → Prop} {mE : Mem 64} {Q : Post [i64]}
    (hdrc : drc ≠ 0#32) (habE : lkDecodeModel.rawLive stE ab 88 abCap)
    (hmE : ((lkDecodeModelV2NoMdGeom G_slab).inv slabPtr stE (bagAdd exE bagEmpty) ⋆
      bytes filePtr bs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      (FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)) mE)
    (hEnd : ∀ rc' mEnd Rh, rc' ≠ 0#64 → (F_keep0 ⋆ Rh) mEnd → Q (rc', ()) mEnd) :
    lkCps c0MheapFreeSpec (slabPtr, ab, ())
      (fun () m6 => ∃ lk Rl, (cell64 (slabPtr + 1576#64) lk ⋆ Rl) m6 ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () m7 =>
          Q (if drc.setWidth 64 = 0#64 ∧ lk ≠ 0#64 then 13#64 else drc.setWidth 64, ()) m7) m6)
      mE := by
  have hmEDec := (lkV2NoMdGeomInv_to_decodeInv (rt := slabPtr) (st := stE)
    (roots := bagAdd exE bagEmpty) (m := mE)
    (R := bytes filePtr bs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)
    (by dsimp only [lkDecodeModelV2NoMdGeom] at hmE; fperm hmE)).1
  have hdrc64 : drc.setWidth 64 ≠ 0#64 := fun h0 => hdrc (by
    apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth] at h1
    have hlt : drc.toNat < 2 ^ 32 := drc.isLt
    rw [Nat.mod_eq_of_lt (by omega : drc.toNat < 2 ^ 64)] at h1; exact h1)
  exact lkSfV2FreeAbRtDestroy (rc := drc) (Q := Q) (F_keep := F_keep0)
    (R_drop := bytes filePtr bs) habE
    (by fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel] hmEDec)
    fun lk mEnd Rh hmEnd => hEnd _ mEnd Rh (fun h0 => by
      by_cases hc : drc.setWidth 64 = 0#64 ∧ lk ≠ 0#64
      · rw [ite_eq_left hc] at h0; cases h0
      · rw [ite_eq_right hc] at h0; exact absurd h0 hdrc64) hmEnd

private theorem pt_adPost_has_single_file_std3_declOut
    {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (S_dom : BitVec 64 → Prop)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E) :
    let Γfin := foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns
    let S_decl := sfV2CapstoneDeclOutSpec ro Ψ Γ0
    let S_declsH := lkSfCheckDeclsHooksSpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)
      c0MheapFreeSpec (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec)
      lkTcStateDestroyExtSpec S_decl
    let S_file := lkSfCheckFileFromEmptySpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)
      c0MheapFreeSpec (lkSfV2RoDisjSpec ro.mem sfEnvInitSpec) lkEnvDestroyExtSpec S_declsH
    let S_modeV := lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
      (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec) lkTcStateDestroyExtSpec
      (lkSfV2RoDisjSpec ro.mem lkCpp0AccelHooksInitSpec) S_file
    let S_run := lkSfV2RunArenaDecodedSpec ro
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)) c0MheapFreeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G))))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G))))
      S_modeV S_file v2FreeModeVSpecSpec v2FreeObjArraySpec
    let S_runShort := lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec sfDecodeFileShortSpec
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    let S_arena := lkSfCheckArenaNativeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
      S_run lkRtDestroySpec
    let S_arenaShort := lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      S_runShort lkRtDestroySpec
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arena) ∧
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arenaShort) := by
  intro Γfin S_decl S_declsH S_file S_modeV S_run S_runShort S_arena S_arenaShort
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1RoHas : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1Ro _ _ _ xs m Q X (h xs m Q X hs)
  have hFree := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hndRt)
  have hEnvInitRo := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpL1Check.sfCanonΓL1_has_env_init ro hndRt))
  have hStInitRo : Γ0.Has "lk_tc_state_init" (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec) :=
    v2Drv_has_roDisj_of_pres hPresΓ0 (fun g a b xs m P Q E h hImp => hM0 g a b xs m P Q E hImp h)
      hStInit
  have hHkInitRo : Γ0.Has "lk_cpp0_accel_hooks_init"
      (lkSfV2RoDisjSpec ro.mem lkCpp0AccelHooksInitSpec) :=
    v2Drv_has_roDisj_of_pres hPresΓ0 (fun g a b xs m P Q E h hImp => hM0 g a b xs m P Q E hImp h)
      hHkInit
  have hEnvDest := hL1RoHas (UnivArenaDriverWpExt.sfCanonΓL1_has_env_destroy_ext ro hndRt)
  have hRtInit := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_rt_init ro hndRt))
  have hRtInitDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_rt_init ro hndRt)))
  have hAddReg := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_rt_add_region ro hndRt))
  have hAddRegDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_rt_add_region ro hndRt)))
  have hRtDest := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_rt_destroy ro hndRt)
  have hMalRo := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt))
  have hMalRoDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt)))
  have hDecFile := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (sfCanonΓL1_has_decode_file_roDisj_v2NoMdGeom hG ro hndRt))
  have hDecShort := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_decode_file_short ro hndRt)
  have hDecMv := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMdGeom hG ro hndRt))
  have hFreeMv := hL1RoHas (sfCanonΓL1_has_v2_free_mode_v_spec ro hndRt)
  have hFreeArr := hL1RoHas (sfCanonΓL1_has_v2_free_obj_array ro hndRt)
  have hDeclAt : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      S_decl := sfV2CapstoneDeclOutSpec_has ro Ψ Γ0
  have hDeclM : SpecMono S_decl := sfV2CapstoneDeclOutSpec_mono ro Ψ hxb
  have hMalRoM := lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2
  have hStInitRoM := lkSfV2RoDisjSpec_mono ro.mem lkTcStateInitExtSpec_mono
  have hEnvInitRoM := lkSfV2RoDisjSpec_mono ro.mem sfEnvInitSpec_mono_d2
  have hHkInitRoM := lkSfV2RoDisjSpec_mono ro.mem lkCpp0AccelHooksInitSpec_mono_m
  have hDeclsM := lkSfCheckDeclsHooksSpec_mono hMalRoM c0MheapFreeSpec_mono_d2
    hStInitRoM lkTcStateDestroyExtSpec_mono hDeclM
  have hFileM := lkSfCheckFileFromEmptySpec_mono hMalRoM c0MheapFreeSpec_mono_d2
    hEnvInitRoM lkEnvDestroyExtSpec_mono hDeclsM
  have hTblPtrM : SpecMono (lkSfV2NativeBinTablePtrRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩
  have hTblCntM : SpecMono (lkSfV2NativeBinTableCountRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩
  have hMvLenM : SpecMono (lkSfV2BuiltinMvLenRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩
  have hMvPtrM : SpecMono (lkSfV2BuiltinMvPtrRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩
  have hMvM := @lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ hTblPtrM hTblCntM
    hMalRoM c0MheapFreeSpec_mono_d2 hStInitRoM
    lkTcStateDestroyExtSpec_mono hHkInitRoM hFileM
  have hMalDomM := dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
  have hDecFM : SpecMono (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
      (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G)))) :=
    dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem fun xs m Q1 Q2 X1 X2 h hi =>
      univDecodeFileNo13Spec_mono (lkDecodeModelV2NoMdGeom G) xs m Q1 Q2 X1 X2 h hi)
  have hDecMvM : SpecMono (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
      (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G)))) :=
    dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem fun xs m Q1 Q2 X1 X2 h hi =>
      univDecodeModeVBlobRoNo13Spec_mono ro (lkDecodeModelV2NoMdGeom G) xs m Q1 Q2 X1 X2 h hi)
  have hShM : SpecMono sfDecodeFileShortSpec :=
    fun _ _ _ _ _ _ h hi => sfDecodeFileShortSpec_mono _ _ _ _ _ _ h hi
  have hRunM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    hMalDomM c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM hFileM
    v2FreeModeVSpecSpec_mono v2FreeObjArraySpec_mono
  have hRunSM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hShM
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h)
  have hRtInitDomM := dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
  have hAddRegDomM := dtDomPresSpec_mono S_dom
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2)
  have hArMono : ∀ {SI : Spec [i64] []} {SA : Spec [i64, i64, i64] [i64]}
      {SR : Spec [i64, i64, i64, i64, i64] [i64]} {SD : Spec [i64] []},
      SpecMono SI → SpecMono SA → SpecMono SR → SpecMono SD →
      SpecMono (lkSfCheckArenaNativeSpec SI SA SR SD) := by
    intro SI SA SR SD hI hA hR hD
    rintro ⟨rt, sl, fp, fl, mp, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkSfCheckArenaNativeSpec] at h ⊢
    have hWr : ∀ {k1 k2 : Mem 64 → Prop},
        sfWriteOptU64 oh 0#64 m k1 → (∀ m', k1 m' → k2 m') → sfWriteOptU64 oh 0#64 m k2 := by
      intro k1 k2 h1 h2; dsimp only [sfWriteOptU64] at h1 ⊢
      by_cases h0 : oh = 0#64
      · rw [ite_eq_left h0] at h1 ⊢; exact h2 _ h1
      · rw [ite_eq_right h0] at h1 ⊢; rcases h1 with ⟨v, R, hm, hk⟩
        exact ⟨v, R, hm, fun m' hm' => h2 _ (hk m' hm')⟩
    refine hWr h fun m1 h1 => ?_
    by_cases hb : rt = 0#64 ∨ sl.ult 4096#64 = true
    · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right hb] at h1 ⊢
    refine hI _ _ _ _ _ _ h1 fun () m2 h2 => hA _ _ _ _ _ _ h2 fun ⟨ok, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases ho : ok = 0#64
    · rw [ite_eq_left ho] at h3 ⊢; exact hD _ _ _ _ _ _ h3 fun () _ => hi _ _
    rw [ite_eq_right ho] at h3 ⊢
    refine hR _ _ _ _ _ _ h3 fun ⟨rc, ⟨⟩⟩ m4 ⟨lk, Rl, hm4, h4⟩ =>
      ⟨lk, Rl, hm4, hD _ _ _ _ _ _ h4 fun () _ => hi _ _⟩
  have hArM := hArMono hRtInitDomM hAddRegDomM hRunM lkRtDestroySpec_mono_d2
  have hArSM := hArMono
    (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
  have hStdM := lkSfV2CheckSingleFileStd3Spec_mono hMvLenM hMvPtrM hArM
  have hStdSM := lkSfV2CheckSingleFileStd3Spec_mono hMvLenM hMvPtrM hArSM
  have hExtSelf : ∀ {Γ : Env} {f : Fn} {S : Spec f.as f.rs}, SpecMono S →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      (extendFnEnv ro Ψ Γ f).Has f.name S := fun {_ f _} hM hwp xs m Q X hs => by
    dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
    exact ⟨rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) (fun _ _ _ _ h => False.elim h) _ _
      (hwp xs m Q (hM xs m Q Q X (fun _ _ _ _ => False) hs fun _ _ hq => hq))⟩
  have hFoldPrev : ∀ {Γ : Env} {fs : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree Γ → Γ.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ Γ fs).Has g S := by
    intro Γ fs g as bs S hxf hG hnin
    induction fs generalizing Γ with
    | nil => exact fun xs m Q X hs => hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
    | cons f fs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      exact ih (extendFnEnv_xFree ro Ψ Γ f)
        (fun xs m Q X hs => by
          dsimp only [extendFnEnv]; rw [ite_eq_right hnin.1]
          exact hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)) hnin.2
  have hPreNot : ∀ {pre suf : List Fn}, lkSfV2AdPostFns = pre ++ suf →
      ∀ {g : Sym} {as bs : List Ty} {S : Spec as bs}, Γ0.Has g S →
      g ∉ lkSfV2AdPostFns.map Fn.name → (foldFnEnv ro Ψ Γ0 pre).Has g S := by
    intro pre suf hSp g as bs S hG hN
    exact hFoldPrev hxb hG fun hm =>
      hN (by rw [hSp, List.map_append]; exact List.mem_append_left _ hm)
  let pFE := lkSfV2AdPostPreDeclsHooks ++ [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls]
  let pMV := pFE ++
    [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native]
  let pRA := pMV ++ [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v]
  let pAr := pRA ++ [lk_sf_v2_run_arena_decoded]
  let pS3 := pAr ++ [lk_sf_v2_check_arena_native]
  have hSp1 : lkSfV2AdPostFns = lkSfV2AdPostPreDeclsHooks ++ lkSfV2EntrySrc_fns.drop 3 := by
    dsimp only [lkSfV2AdPostFns, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp2 : lkSfV2AdPostFns = pFE ++ lkSfV2EntrySrc_fns.drop 5 := by
    dsimp only [lkSfV2AdPostFns, pFE, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp3 : lkSfV2AdPostFns = pMV ++ lkSfV2EntrySrc_fns.drop 8 := by
    dsimp only [lkSfV2AdPostFns, pMV, pFE, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp4 : lkSfV2AdPostFns = pRA ++ lkSfV2EntrySrc_fns.drop 10 := by
    dsimp only [lkSfV2AdPostFns, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns,
      List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp5 : lkSfV2AdPostFns = pAr ++ lkSfV2EntrySrc_fns.drop 11 := by
    dsimp only [lkSfV2AdPostFns, pAr, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns,
      List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp6 : lkSfV2AdPostFns = pS3 ++ [lk_sf_v2_check_single_file_std3] := by
    dsimp only [lkSfV2AdPostFns, pS3, pAr, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks,
      lkSfV2EntrySrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hPicIn : ∀ (pre : List Fn) (f : Fn) (suf : List Fn) {S : Spec f.as f.rs},
      f.name ∉ suf.map Fn.name → SpecMono S →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro (foldFnEnv ro Ψ Γ0 pre) Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      (foldFnEnv ro Ψ Γ0 (pre ++ f :: suf)).Has f.name S := fun pre f suf {_} hns hM hwp => by
    rw [foldFnEnv_append ro Ψ hxb]; dsimp only [foldFnEnv]
    exact hFoldPrev (extendFnEnv_xFree _ _ _ _) (hExtSelf hM hwp) hns
  have hDecls1 : (foldFnEnv ro Ψ Γ0 pFE).Has "lk_sf_v2_check_decls_hooks" S_declsH := by
    dsimp only [pFE]; rw [foldFnEnv_append ro Ψ hxb]
    refine hFoldPrev (fs := [lk_sf_v2_check_decls]) (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact hExtSelf hDeclsM fun xs m Q hs =>
      lk_sf_v2_check_decls_hooks_wp ro _ Ψ hMalRoM c0MheapFreeSpec_mono_d2
        hStInitRoM lkTcStateDestroyExtSpec_mono hDeclM
        (hPreNot hSp1 hMalRo (by decide)) (hPreNot hSp1 hFree (by decide))
        (hPreNot hSp1 hStInitRo (by decide)) (hPreNot hSp1 hStDest (by decide)) hDeclAt xs m Q _ hs
  have hFile2 : (foldFnEnv ro Ψ Γ0 pMV).Has "lk_sf_v2_check_file_from_empty" S_file := by
    dsimp only [pMV]; rw [foldFnEnv_append ro Ψ hxb]
    refine hFoldPrev (fs := [lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native])
      (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact hExtSelf hFileM fun xs m Q hs =>
      lk_sf_v2_check_file_from_empty_wp ro _ Ψ hMalRoM c0MheapFreeSpec_mono_d2
        hEnvInitRoM lkEnvDestroyExtSpec_mono hDeclsM
        (hPreNot hSp2 hMalRo (by decide)) (hPreNot hSp2 hFree (by decide))
        (hPreNot hSp2 hEnvInitRo (by decide)) (hPreNot hSp2 hEnvDest (by decide)) hDecls1
        xs m Q _ hs
  let pRo0 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns
  have hTblPtr2 : (foldFnEnv ro Ψ Γ0 pMV).Has "lk_sf_v2_native_bin_table_ptr"
      (lkSfV2NativeBinTablePtrRoSpec ro) := by
    let suf := [lk_sf_v2_native_bin_table_count, lk_sf_v2_builtin_mv_ptr,
      lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hSp : pMV = pRo0 ++ lk_sf_v2_native_bin_table_ptr :: suf := by
      dsimp only [pMV, pFE, lkSfV2AdPostPreDeclsHooks, pRo0, suf, lkSfV2NbRoAccessor_fns,
        lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) hTblPtrM
      (fun xs m Q hs => lk_sf_v2_native_bin_table_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hTblCnt2 : (foldFnEnv ro Ψ Γ0 pMV).Has "lk_sf_v2_native_bin_table_count"
      (lkSfV2NativeBinTableCountRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] ++
      lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hSp : pMV = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr]) ++
        lk_sf_v2_native_bin_table_count :: suf := by
      dsimp only [pMV, pFE, lkSfV2AdPostPreDeclsHooks, pRo0, suf, lkSfV2NbRoAccessor_fns,
        lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) hTblCntM
      (fun xs m Q hs => lk_sf_v2_native_bin_table_count_wpRoInd ro _ _ xs m Q _ hs)
  have hMv3 : (foldFnEnv ro Ψ Γ0 pRA).Has "lk_sf_v2_check_file_mode_v_with_jit" S_modeV := by
    dsimp only [pRA]; rw [foldFnEnv_append ro Ψ hxb]
    refine hFoldPrev (fs := [lk_sf_v2_check_file_mode_v]) (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact hExtSelf hMvM fun xs m Q hs =>
      lk_sf_v2_check_file_mode_v_with_jit_wp ro _ Ψ hTblPtrM hTblCntM
        hMalRoM c0MheapFreeSpec_mono_d2 hStInitRoM
        lkTcStateDestroyExtSpec_mono hHkInitRoM hFileM
        hTblPtr2 hTblCnt2 (hPreNot hSp3 hMalRo (by decide)) (hPreNot hSp3 hFree (by decide))
        (hPreNot hSp3 hStInitRo (by decide)) (hPreNot hSp3 hStDest (by decide))
        (hPreNot hSp3 hHkInitRo (by decide)) hFile2 xs m Q _ hs
  have hFile3 : (foldFnEnv ro Ψ Γ0 pRA).Has "lk_sf_v2_check_file_from_empty" S_file := by
    dsimp only [pRA]; rw [foldFnEnv_append ro Ψ hxb]
    exact hFoldPrev (foldFnEnv_xFree _ _ _ _) hFile2 (by decide)
  have hRun4 : (foldFnEnv ro Ψ Γ0 pAr).Has "lk_sf_v2_run_arena_decoded" S_run := by
    dsimp only [pAr]; rw [foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hRunM fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro _ Ψ hMalDomM c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM
        hFileM v2FreeModeVSpecSpec_mono v2FreeObjArraySpec_mono
        (hPreNot hSp4 hMalRoDom (by decide)) (hPreNot hSp4 hFree (by decide))
        (hPreNot hSp4 hDecFile (by decide)) (hPreNot hSp4 hDecMv (by decide))
        hMv3 hFile3 (hPreNot hSp4 hFreeMv (by decide)) (hPreNot hSp4 hFreeArr (by decide))
        xs m Q _ hs
  have hRun4S : (foldFnEnv ro Ψ Γ0 pAr).Has "lk_sf_v2_run_arena_decoded" S_runShort := by
    dsimp only [pAr]; rw [foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hRunSM fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro _ Ψ (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
        c0MheapFreeSpec_mono_d2 hShM (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (hPreNot hSp4 hMalRo (by decide)) (hPreNot hSp4 hFree (by decide))
        (hPreNot hSp4 hDecShort (by decide)) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) xs m Q _ hs
  have hAr5 : (foldFnEnv ro Ψ Γ0 pS3).Has "lk_sf_v2_check_arena_native" S_arena := by
    dsimp only [pS3]; rw [foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hArM fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro _ Ψ hRtInitDomM hAddRegDomM hRunM lkRtDestroySpec_mono_d2
        (hPreNot hSp5 hRtInitDom (by decide)) (hPreNot hSp5 hAddRegDom (by decide)) hRun4
        (hPreNot hSp5 hRtDest (by decide)) xs m Q _ hs
  have hAr5S : (foldFnEnv ro Ψ Γ0 pS3).Has "lk_sf_v2_check_arena_native" S_arenaShort := by
    dsimp only [pS3]; rw [foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hArSM fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro _ Ψ
        (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
        (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
        (hPreNot hSp5 hRtInit (by decide)) (hPreNot hSp5 hAddReg (by decide)) hRun4S
        (hPreNot hSp5 hRtDest (by decide)) xs m Q _ hs
  have hMvPtr5 : (foldFnEnv ro Ψ Γ0 pS3).Has "lk_sf_v2_builtin_mv_ptr"
      (lkSfV2BuiltinMvPtrRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hSp : pS3 = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]) ++
        lk_sf_v2_builtin_mv_ptr :: suf := by
      dsimp only [pS3, pAr, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks, pRo0, suf,
        lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) hMvPtrM
      (fun xs m Q hs => lk_sf_v2_builtin_mv_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hMvLen5 : (foldFnEnv ro Ψ Γ0 pS3).Has "lk_sf_v2_builtin_mv_len"
      (lkSfV2BuiltinMvLenRoSpec ro) := by
    let suf := lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hSp : pS3 = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
          lk_sf_v2_builtin_mv_ptr]) ++ lk_sf_v2_builtin_mv_len :: suf := by
      dsimp only [pS3, pAr, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks, pRo0, suf,
        lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) hMvLenM
      (fun xs m Q hs => lk_sf_v2_builtin_mv_len_wpRoInd ro _ _ xs m Q _ hs)
  constructor
  · dsimp only [Γfin]; rw [hSp6, foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hStdM fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro _ Ψ hMvLenM hMvPtrM hArM hMvLen5 hMvPtr5 hAr5
        xs m Q _ hs
  · dsimp only [Γfin]; rw [hSp6, foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hStdSM fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro _ Ψ hMvLenM hMvPtrM hArSM hMvLen5 hMvPtr5 hAr5S
        xs m Q _ hs

public section

/-- **100% Zero-Hook End-to-End Pure Non-Inductive Grand Fusion
(`gfPureNonInd_checkSingleFileStd3_zeroHyp`):**
over `lkSfV2SingleFileStd3NoMDataPureNonIndDom slabLen maxArena` (100% of malformed streams,
empty `LKSF` `[]`, `.quotDecl` BOTH `quotInit = false/true`, ALL pure-term `.defnDecl` /
`.thmDecl` streams such as `def idProp : Prop → Prop := fun P => P` and
`theorem idPropThm : ∀ P : Prop, P → P := fun _ h => h`, plus rejected `.opaqueDecl` /
`.mutualDefnDecl`), executing the REAL LIVE Kissat Mode-V branch (`mvLen = 2018#64 ≠ 0#64`,
`hooks = blk + 400#64 ≠ 0#64`), proves simultaneous total memory safety (`XPost := False`, `0`
leaks, `8`-byte `hits`) + declaration containment + `WFStd3CastB` consistency with **ZERO
`hDeclSoundNonInd`**, **ZERO `hTcTriad`**, **ZERO `hChkTr`**, **ZERO `deps`**,
**ZERO `TcCastMeta`**, and **ZERO memory-safety hooks** (`.quotDecl` has unconditional CIC
soundness; pure `.defnDecl` / `.thmDecl` close under `okVal := fun _ => False`, preserving
consistency via `bud'.okConst = False` rather than compiled TC typing soundness)! -/
theorem gfPureNonInd_checkSingleFileStd3_zeroHyp
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl cntPtr mvPtr mvLenPtr : BitVec 64} {mTbl : Mem 64}
    {slabLen maxArena : Nat}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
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
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntMem : ∃ Rro, (cell64 cntPtr 1#64 ⋆ Rro) ro.mem)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvNe : mvPtr ≠ 0#64)
    (hMvMem : ∃ Rro, (bytes mvPtr mv_kissat ⋆ Rro) ro.mem)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenMem : ∃ Rro, (cell64 mvLenPtr 2018#64 ⋆ Rro) ro.mem)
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
    (hCb0 : pCb ≠ 0#64) (hTblNe : nbTbl ≠ 0#64)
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
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3NoMDataPureNonIndDom slabLen maxArena)
      lkSfV2SingleFileStd3DeclContainsPost
      (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  intro ins hdom inBufs scrBufs hin hscr _ hnwScr m0 hm hdisjRo
  obtain ⟨hNoMdDom, hStreamP⟩ := lkSfV2SingleFileStd3NoMDataPureNonIndDom_props hdom
  obtain ⟨hStdDom, hNo13All⟩ := lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom hNoMdDom
  obtain ⟨hA, _, hsz⟩ := lkSfV2SingleFileStd3Dom_implies_arenaDom hStdDom
  have hIns0 : ins[0]? = some ins[0]! := by
    rw [getElem!_pos ins 0 (by omega), Array.getElem?_eq_getElem (by omega)]
  have hNo13 : sfLksfNoTag13 ins[0]! = true := hNo13All ins[0]! hIns0
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    unfold nativeArenaDom NativeAbi.guardDom lkSfV2SingleFileStd3Abi NativeAbi.ofArgs at hA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA; have hTot := hA.2
    cases ins with
    | mk l =>
      rcases l with _ | ⟨bs, _ | _⟩ <;> try (simp at hsz)
      dsimp only [Array.toList] at hTot
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hTot
      change bs.length < 2 ^ 64; omega
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  subst hfb; subst hsb; subst hhb
  have hInsArrEq : ins = #[ins[0]!] := by
    cases ins with
    | mk l => rcases l with _ | ⟨_, _ | _⟩ <;> try (simp at hsz)
              rfl
  have hSlabNoWrap : slabPtr.toNat + slabLen < 2 ^ 64 := by
    simpa [List.length_replicate] using
      hnwScr (slabPtr, List.replicate slabLen 0) List.mem_cons_self
  let G_slab : List RegionEntry → Prop := fun regs =>
    ∀ r ∈ regs, r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600
  have hG_slab : ∀ r1 r2, SameRegionsGeom r1 r2 → G_slab r1 → G_slab r2 := by
    rintro r1 r2 ⟨hlen, hEq⟩ h1 r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi1 : i < r1.length := hlen ▸ hi; have ⟨_, hb, hc⟩ := hEq i hi1 hi
    have h0 := h1 (r1[i]'hi1) (List.getElem_mem hi1); exact ⟨hb.trans h0.1, hc.trans h0.2⟩
  have ⟨hStdFull, hStdShort⟩ := pt_adPost_has_single_file_std3_declOut hG_slab (fun k => k ∈ m0)
    ro Ψ_ad hxb hL1Ro hStInit hStDest hHkInit hM0 hPresΓ0
  have hArgs : nativeArgs [(filePtr, ins[0]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfV2SingleFileStd3Abi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs,
      List.length_replicate]; rfl
  rw [hArgs]
  have hdisj0 : m0.inter ro.mem = ∅ := gf_top_disj_symm hdisjRo
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hReg : (bytes filePtr ins[0]! ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0 := by
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
    rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have h1 : (bytes filePtr ins[0]! ⋆ (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    fperm h1
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  have hMvLenLd : loadVal (roLoadMem ro.mem m0) i64 mvLenPtr = some 2018#64 :=
    let ⟨_, hmRo⟩ := hMvLenMem; loadVal_roLoadMem_of_ro hdisj0 (loadVal_cell64 hmRo)
  have hMkOut : ∀ (rc : BitVec 64) (m' : Mem 64) (hits : BitVec 64) (Rh : Mem 64 → Prop),
      (rc = 0#64 → SfBytesSoundDeclContainsCastB8 ins[0]!) →
      ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
       (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m' →
      ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
        lkSfV2SingleFileStd3DeclContainsPost ins ⟨rc, outs⟩ :=
    fun _ _ _ _ hSnd hm' => hInsArrEq ▸ gf_top_mk_out hSnd hm'
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0; rw [hInsArrEq]
    exact hStdShort _ _ _ _ (gf_top_null_file_ptr hSlabFit hMvAddr hMvLenAddr hMvLenLd hdisj0 hReg)
  · apply hStdFull
    dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
      lkSfV2BuiltinMvLenRoSpec]
    refine ⟨mvLenPtr, 2018#64, hMvLenAddr, hMvLenLd, ?_⟩
    rw [ite_eq_left (by decide : (2018#64 : BitVec 64) ≠ 0#64)]
    dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, lkSfV2BuiltinMvPtrRoSpec]
    refine ⟨mvPtr, hMvAddr, ?_⟩
    let F_init : Mem 64 → Prop := if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp
    have hmFull : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        F_init) m0 := by
      rw [hSlabTn]; dsimp only [F_init]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        have h1 := sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg)
        fperm h1
    dsimp only [lkSfCheckArenaNativeSpec]
    refine gf_top_writeOptU64_init hdisj0 hmFull fun m0b hdisj0b hDom0b hm0b => ?_
    by_cases hBad : slabPtr = 0#64 ∨ (BitVec.ofNat 64 slabLen).ult 4096#64 = true
    · rw [ite_eq_left hBad]
      exact hMkOut 15#64 m0b 0#64
        (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat)
        (fun h => by cases h) (by fperm hm0b)
    rw [ite_eq_right hBad]; have ⟨hslabNe, hultF⟩ := not_or.mp hBad
    have hge4096 : 4096 ≤ (BitVec.ofNat 64 slabLen).toNat := by
      have hf : (BitVec.ofNat 64 slabLen).ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
      simp only [BitVec.ult, decide_eq_false_iff_not,
        show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hf; omega
    have hsubLen : (BitVec.ofNat 64 slabLen - 1600#64).toNat =
        (BitVec.ofNat 64 slabLen).toNat - 1600 := by
      rw [BitVec.toNat_sub_of_le (by change 1600 ≤ (BitVec.ofNat 64 slabLen).toNat; omega)]; rfl
    have hFitRt1600 : slabPtr.toNat + 1600 < 2 ^ 64 := by omega
    have hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600 := by
      rw [BitVec.toNat_add, show (1600#64 : BitVec 64).toNat = 1600 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let F_keep0 := (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆ F_init
    let Rbufs := bytes filePtr ins[0]! ⋆ F_keep0
    have hSlabBodyProps :=
      gf_top_slab_body_props hge4096 (by rw [hSlabTn]; exact hSlabNoWrap) hBase1600 hDom0b hm0b
    have hmInit : (lkRtSlot slabPtr ⋆
        (region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆ Rbufs)) m0b := by
      have hSp0 : region slabPtr (BitVec.ofNat 64 slabLen).toNat = (region slabPtr 1600 ⋆
          region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600)) :=
        (region_merge_eq (by omega) (by have := (BitVec.ofNat 64 slabLen).isLt; omega)).symm
      rw [hSp0] at hm0b
      exact sep_mono (fun _ hr => region_to_lkRtSlot hr)
        (by dsimp only [Rbufs, F_keep0]; fperm hm0b)
    refine ⟨hDom0b, hdisj0b, _, hmInit, fun m1 hm1 hdisj1 hDom1 => ?_⟩
    let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
    refine ⟨hDom1, hdisj1, [], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
      by rw [hsubLen]; fperm hm1, fun ok m2 hres hdisj2 hDom2 => ?_⟩
    rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      refine ⟨[], AllocMap.empty, rm0,
        region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆ Rbufs, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨by rw [hsubLen] at hm2; fperm hm2, fun m3 hm3 => hMkOut 15#64 m3 0#64
        (MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
          region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆
          bytes filePtr ins[0]!) (fun h => by cases h)
        (by dsimp only [Rbufs, F_keep0, F_init] at hm3; fperm hm3)⟩
    · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      refine ⟨hDom2, hdisj2, _, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal hdisj3 hDom3 => ?_⟩
      dsimp only at hmal ⊢
      rcases hmal with ⟨rfl, _, hm3⟩ |
        ⟨regs3, abCap, hGeom3, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
      · rw [ite_eq_left rfl]
        refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
          [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
             base := slabPtr + 1600#64, cap := (BitVec.ofNat 64 slabLen - 1600#64).toNat,
             live := AllocMap.empty }], AllocMap.empty, rm0, Rbufs, ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m4 hm4 => hMkOut 15#64 m4 0#64
          (MultiHeapInv slabPtr _ AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr ins[0]!)
          (fun h => by cases h) (by dsimp only [Rbufs, F_keep0, F_init] at hm4; fperm hm4)⟩
      · rw [ite_eq_right habNe]; have hge88' : 88 ≤ abCap := hge88
        have hG3 : G_slab regs3 := hG_slab _ _ hGeom3 (fun r hr => by
          simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact ⟨rfl, hsubLen⟩)
        have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
          (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
        obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
          region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
        obtain ⟨mAb3, mRest3, hu3, hd3, hAb3, hRest3⟩ := sep_iff.mp (by
          fperm [FullWpPlain.sfArenaBufMem, FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem] hm3Ab :
            ((cell64 ab a0 ⋆ cell64 (ab + 8#64) a1 ⋆
              lkSfModeVSpecMem (ab + 16#64) b0 b1 b2 b3 b4 b5 b6 b7 e0 e1) ⋆
            (region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
              (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ Rbufs)) m3)
        refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Eq mRest3,
          by have t := sep_iff.mpr ⟨mAb3, mRest3, hu3, hd3, hAb3, rfl⟩; fperm t, fun m4 hm4 => ?_⟩
        obtain ⟨hDom4, hdisj4⟩ := gf_top_arena_buf_zero_dom hu3 hAb3 hdisj3 hDom3 (by fperm hm4)
        have hm4Full := sep_mono_r (fun _ h => h ▸ hRest3) (by fperm hm4 : ((cell64 ab 0#64 ⋆
          cell64 (ab + 8#64) 0#64 ⋆ lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#32 0#32) ⋆ Eq mRest3) m4)
        have hInv4 := pt_init_arena_buf_inv hG_slab hG3 hm4Full
        have habOff8 : ab + 8#64 ≠ 0#64 := fun h => by
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
        have habOff16 : ab + 16#64 ≠ 0#64 := fun h => by
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
            Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
        refine ⟨hDom4, hdisj4, hslabNe, hfp0, habNe, habOff8, ins[0]!,
          (LkHeapMap.empty, AllocMap.empty.insert ab abCap), bagEmpty, 0#64, 0#64,
          FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0,
          hBsFit, rfl, hNo13, hInv4, ?_, ?_⟩
        · intro drc stE exE mE hdrc hprE hmE _ _
          dsimp only; rw [ite_eq_left hdrc]
          exact pt_decode_err_teardown
            (Q := fun (rc, ()) m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr,
                List.replicate 8 0)] (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
              lkSfV2SingleFileStd3DeclContainsPost ins ⟨rc, outs⟩)
            hdrc (hprE.2 ab 88 abCap ⟨AllocMap.insert_self _ _ _, habNe, hge88', hge16, hnwAb⟩)
            hmE fun rc' mEnd Rh hrc' hmEnd => hMkOut rc' mEnd 0#64 Rh (fun h0 => absurd h0 hrc')
              (by dsimp only [F_keep0] at hmEnd; fperm hmEnd)
        · intro st5 ex5 declsPtr dPtrs tokD declsM m5 hpr5 hdecF hdLen hmax hden5 hm5 hdisj5 hDom5
          dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
            ite_eq_left hMvNe]
          have hab5 : lkDecodeModel.rawLive st5 ab 88 abCap :=
            hpr5.2 ab 88 abCap ⟨AllocMap.insert_self _ _ _, habNe, hge88', hge16, hnwAb⟩
          obtain ⟨Rmv, hmMvRo⟩ := hMvMem
          have hMvLen8 : 8 ≤ mv_kissat.length := by rw [mv_kissat_length_eq]; decide
          have hMvFit : mv_kissat.length < 2 ^ 64 := by rw [mv_kissat_length_eq]; decide
          have hMvTl : ∀ totalLen rest, univDecU64 mv_kissat = some (totalLen, rest) →
              32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ mv_kissat.length :=
            fun totalLen rest hu _ _ => gf_top_mv_kissat_tl totalLen rest hu
          refine ⟨hDom5, hdisj5, Or.inr ⟨hslabNe, hMvNe, habOff16, hdisj5, mv_kissat, st5,
            bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty), 0#32,
            optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
              bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
              cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
              lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0,
            Rmv, hMvLen8, hMvFit, sfLkmvNoTag13_mv_kissat, hMvTl, hmMvRo,
            by dsimp only [lkDecodeModelV2NoMdGeom] at hm5 ⊢; fperm hm5, ?_, ?_⟩⟩
          · intro mrc stE exE mE hmrc hprE hmE _ hDomE
            refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hmE, ?_⟩
            rw [ite_eq_left hmrc]
            exact gf_top_mv_err_teardown (tokD := tokD) (mrc := mrc)
              (Q := fun (rc, ()) m' => ∃ outs : NativeOutputs,
                ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr,
                  List.replicate 8 0)] (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
                lkSfV2SingleFileStd3DeclContainsPost ins ⟨rc, outs⟩)
              hslabNe habNe hge88' hnwAb hFitRt1600 hBase1600 hdLen hmax hmrc
              hSlabBodyProps (hprE.2 ab 88 abCap hab5) hprE hDomE
              (by dsimp only [G_slab] at hmE; fperm [lkDecodeModelV2NoMdGeom] hmE)
              fun rc' mEnd Rh hrc'Ne hmEnd => hMkOut rc' mEnd 0#64 Rh
                (fun h0 => absurd h0 hrc'Ne) (by fperm hmEnd)
          · intro st6 ex6 rsl ev roH pm cw csH pins np pes (pinCap : Nat) mvM m6 hpr6 hdecMv
              ⟨hnp1, hnpLe, hPinsNe, hPesL, hPinLive6, hMvDen6⟩ hm6 hdisj6 hDom6
            obtain ⟨mvM0, hdec0, _, _, hroNone, hpmNone, hcwNone, _, _, _, _, _, _⟩ :=
              univDecodeModeVBlobPure_mv_kissat
            rw [hdec0] at hdecMv; cases hdecMv
            have hro0 : roH = 0#64 := by have h := hMvDen6.2.2.1; rw [hroNone] at h; exact h
            have hpm0 : pm = 0#64 := by have h := hMvDen6.2.2.2.1; rw [hpmNone] at h; exact h
            have hcw0 : cw = 0#64 := by have h := hMvDen6.2.2.2.2.1; rw [hcwNone] at h; exact h
            subst hro0; subst hpm0; subst hcw0
            refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6, ?_⟩
            rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
            refine ⟨pExec, hExAddr, ?_⟩
            have hab6 : lkDecodeModel.rawLive st6 ab 88 abCap := hpr6.2 ab 88 abCap hab5
            have ⟨htz6, hInv6, hCl6⟩ := dt_v2NoMdGeomInv_to_twoZoneExt_v2HeapInv
              (G := G_slab) (rt := slabPtr) (st := st6)
              (roots := bagAdd ex6 (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
                (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
                  (bagAdd (bagOfOpt csH) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                    (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty))))))))))
              (m := m6)
              (F := FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np
                1#32 0#32 ⋆ univPinArrayMem pins pes ⋆
                region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
                optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
                bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
                cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)
              (by fperm [lkDecodeModelV2NoMdGeom, lkDecodeRawSlack] hm6)
            have hSp6 := gf_top_mv_ok_ext_support (tokD := tokD) (pinCap := pinCap) hge88' hnwAb
              hFitRt1600 hBase1600 hPesL hSlabBodyProps hab6 hPinLive6
              (fun p sz cap h => hpr6.2 p sz cap h) hDom6
              (by dsimp only [G_slab] at htz6; fperm htz6)
              (by dsimp only [G_slab] at hm6; fperm [lkDecodeModelV2NoMdGeom, lkDecodeRawSlack] hm6)
            obtain ⟨mOutBase, mRem6, hu6, hd6, hmOut6, hmRem6⟩ := sep_iff.mp (by
              dsimp only [F_keep0] at htz6
              fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel,
                lkDecodeRawSlack] htz6 :
              ((optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
                bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
                cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                region (ab + 88#64) (abCap - 88) ⋆ F_init) ⋆
               (LkTwoZoneExtInv slabPtr st6.1 LkPersistMap.empty st6.2 ⋆
                lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
                univPinArrayMem pins pes ⋆
                region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
                (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64))) m6)
            let rest6 := bagAdd ex6 (bagAdd ex5 (bagOfNzList dPtrs))
            have hInv6' : v2HeapInv st6.1
                (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest6) :=
              v2HeapInv_weaken (fun q => by
                dsimp only [rest6, sfModeVRootsBag, bagAdd, bagOfOpt, bagEmpty]; omega) hInv6
            have hCl6' : LkMpzAllocClosedOn st6.1
                (rcSupp (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest6)) :=
              gf_top_mpzClosed_anti (fun q hq => by
                dsimp only [rcSupp, rest6, sfModeVRootsBag, bagAdd, bagOfOpt,
                  bagEmpty] at hq ⊢; omega) hCl6
            have hLenP6 : dPtrs.length = (BitVec.ofNat 64 declsM.length).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hdLen
            have hArrOut6 := gf_top_arr_out_of_mOutBase hdLen hmOut6
            have hDecls6 : ∀ (i : Nat) (hi : i < dPtrs.length),
                dPtrs[i]'hi ≠ 0#64 ∧
                  LiveDeclIn st6.1 (dPtrs[i]'hi) (declsM[i]'(hdLen.symm ▸ hi)) := by
              intro i hi
              have hd5 := hden5 i (hdLen.symm ▸ hi)
              exact hpr6.1 (dPtrs[i]'hi) (.decl (declsM[i]'(hdLen.symm ▸ hi))) (by
                dsimp only [bagAdd]; have := gf_top_bagOfNzList_pos
                  (List.getElem_mem hi) hd5.1; omega) hd5
            have hDeclsInRest6 : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest6 q := fun q hq => by
              dsimp only [rest6, bagAdd]; omega
            have hCsD6 : csH ≠ 0#64 →
                ∃ shE : LkExpr, lkDecodeModel.den (st6.1, AllocMap.empty) csH (.expr shE) := by
              intro hne; have hcs := hMvDen6.2.2.2.2.2.1
              cases hc : mvM.csHead with
              | none => rw [hc] at hcs; exact absurd hcs hne
              | some shE => rw [hc] at hcs; exact ⟨shE, hcs.2⟩
            have hSpOut6 : ∀ q c, st6.2 q = some c → q = pins ∨ q ∈ mOutBase := fun q c hq => by
              rcases hSp6 q c hq with rfl | rfl | ⟨hneD, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (sep_mem_of_left (by fperm hmOut6 : (cell64 q declsPtr ⋆ _) mOutBase)
                  fun _ hc => dl_cell64_base hc)
              · exact Or.inr (sep_mem_of_left
                  (by fperm hmOut6 :
                    (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 q dPtrs tokD ⋆
                    (bytes filePtr ins[0]! ⋆ cell64 ab q ⋆
                      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                      region (ab + 88#64) (abCap - 88) ⋆ F_init)) mOutBase)
                  fun _ hO => gf_top_optRawArray64_base hneD hO)
            have hdecSf : sfDecodeFilePure ins[0]! = some declsM :=
              (univDecodeFilePure_eq_sfDecodeFilePure ins[0]!).symm.trans hdecF
            have hPureAll := hStreamP ins[0]! declsM hIns0 hdecSf
            refine gfAlign_checkFileModeVWithJit_sound api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad
              hnd hxb hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM hΨM1 hΨLe
              hΨNb hCkM hDqM hTbl hTblAddr hCntAddr
              (let ⟨_, hmRo⟩ := hCntMem; loadVal_roLoadMem_of_ro hdisj6 (loadVal_cell64 hmRo))
              hCbAddr hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hTblNe hCb hAdRo hAdOps
              (fun _ _ _ _ d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdMem hne hld hrtD hE hT hI hCl
                  hBlk hSp _ _ hL hm =>
                gfNi_checkDeclHooks_pureNonInd_zeroHyp api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad
                  hnd hxb hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hΨM hΨM1 hΨLe hΨNb hCkM hDqM
                  hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb (fun hRo => (hAdRo hRo).2.1)
                  hAdOps (hPureAll d hdMem) hslabNe hne hld hrtD hE hT hI hCl hBlk hSp hL hm)
              hslabNe habOff16 hdisj6 hPinsNe hnp1 hnpLe hPesL hPinLive6.2.2.1 hPinLive6.2.2.2.2
              hPinLive6.1 hLenP6 hdLen.symm (by omega) hArrOut6 hDecls6 hDeclsInRest6 hMvDen6 hCsD6
              hInv6' hCl6' hSpOut6
              (by have h0 := sep_iff.mpr ⟨mOutBase, mRem6, hu6, hd6, rfl, hmRem6⟩; fperm h0)
              fun rc H7 ext7 ex7 hitsOut m7 hSound7 _ hInv7 hKeep7 hFr7 hm7 =>
                gf_top_post_jit_teardown (rc := rc)
                  (Q := fun (rc', ()) m' => ∃ outs : NativeOutputs,
                    ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0),
                      (hitsPtr, List.replicate 8 0)]
                      (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
                    lkSfV2SingleFileStd3DeclContainsPost ins ⟨rc', outs⟩)
                  hslabNe habNe habOff16 hPinsNe hge88' hnwAb hnp1 hPesL
                  hdLen hmax hab6 hPinLive6 (fun p sz cap h => hpr6.2 p sz cap h) hKeep7 hmOut6
                  hInv7 hFr7 hm7 fun rc' mEnd Rh hrcImp hmEnd =>
                    hMkOut rc' mEnd hitsOut Rh
                      (fun h0 => ⟨declsM, hdecSf, hSound7 (hrcImp h0)⟩) hmEnd

end

#assert_std3 gfNi_checkDeclHooks_pureNonInd_zeroHyp
#assert_std3 gfPureNonInd_checkSingleFileStd3_zeroHyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePureTop
