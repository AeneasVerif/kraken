/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseSound
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Phase-4 V2 Capstone Memory-Safety Closure on `lkSfV2KissatX64Img`
(`Lk4fSfV2CapstoneMemSafeX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3` (`6/6`), `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and compile-time `MetaM` guard
verifying BOTH raw `ci.type.isForall = false` AND `(← Lean.Meta.whnf ci.type).isForall = false`:

1. **`86 / 86` (`100.0%`!) ZERO-EXTERN & ZERO-`hΓ1b` `SimpleInductV2` on Real
   `lkSfV2KissatX64Img`:**
   - `lkSfV2X64_simpleIndEnv_le_kissatCanonΓ_and_adCode`: `0`-hypothesis lifting of all `32`
     functions in `sfV2SimpleIndEnv` into `lkSfV2X64CanonΓPre ro`, `lkSfV2X64CanonΓ ro`, and
     `lkSfV2AdCodeSpec ... ro pAI` (`fnNoCallInd` + `lkSfV2SimpleInd_fns_wf`).
   - `lkSfV2X64_simpleInd_wired86_Γ1b_total_safe`: **ZERO-HYPOTHESIS** (`0` `hΓ1b`, `0` `hTcClrC`,
     `0` extern hyps!) total safety of `lk_sf_v2_ad_add_inductive` (`lkSfV2AdAddInductiveSpec`)
     directly in `lkSfV2X64CanonΓPre ro`, `lkSfV2X64CanonΓ ro`, and `lkSfV2AdCodeSpec ... ro pAI`!
   - `lkSfV2X64_indDispatch_wired86_Γ1b`: unified Plain (`hooks = 0#64`) & Mode-V
     (`hooks = blk + 400#64`) `lkTcAddInductiveExtSpec` dispatch discharge directly on real
     `lkSfV2AdCodeSpec` (**ZERO `hΓ1b`, ZERO `hTcClrC`, ZERO extern hyps**)!
2. **Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge` Plain & Mode-V `4`-Adapter Closure on Real
   `lkSfV2KissatX64Img`:**
   - `lkSfV2X64_ad4_plain_Γ1b_uncond`: discharges ALL `4` Plain V2 TC adapters over
     `v2AdPlainRunMem` directly into BOTH `lkSfV2X64CanonΓ ro` AND `lkSfV2AdCodeSpec`
     (**ZERO `hΓ1b`, ZERO `hCacheWfBridge`, ZERO `hTcClrC`**)!
   - `lkSfV2X64_ad4_mvPlug_live_Γ1b_uncond`: discharges ALL `4` Mode-V live hit/miss V2 TC
     adapters over `v2AdMvPlugRunMem` directly into `lkSfV2AdCodeSpec`
     (**ZERO `hΓ1b`, ZERO `hCacheWfBridge`, ZERO `hCbMiss`, ZERO `hNb5Safe`**)!
3. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
   Capstone Master Witness (`lkSfV2CapstoneMemSafeX64_zero_hyp_witness`).**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2CapstoneMemSafeX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec TypeChecker.State TypeChecker.AccelHook TypeChecker.Proofs
open TypeChecker.EngineProofs TypeChecker.LiveAccelWp
open TypeChecker.EngineWpFullCic (kBudget)
open Accel.Hook.Spec
open Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinMulti SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp
open SingleFile.FullWpCanon SingleFile.FullWpDecode SingleFile.FullWpBadHdr
open SingleFile.FullWpL1Check SingleFile.FullWpL1Env SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp2
open SingleFile.UnivDecodeHelpersWp6 SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8 SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivAddDeclIndWpBase SingleFile.UnivAddDeclIndWp
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaDriverWpExt
open SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivArenaTotalSafetyWpBase SingleFile.UnivArenaTotalSafetyWpLoop
open SingleFile.UnivDeclStepTotalSafeBase SingleFile.UnivDeclStepTotalSafeDec
open SingleFile.UnivDeclStepTotalSafeAddDeclBase
open SingleFile.UnivAddDeclLeafTotalSafeStructBase SingleFile.UnivAddDeclLeafTotalSafeStruct
open SingleFile.UnivLeafUpdQuotSafeUpd SingleFile.UnivLeafQuotSafeCore
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open SingleFile.UnivTcFullCicBase (WFStd3CastB)
open SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open SingleFile.UnivAddDeclCoreWpBase (AddDeclCoreExtCompat)
open SingleFile.UnivAddDeclCoreWpWitness (sfRealC0AddDeclCoreExtEnv)
open SingleFile.UnivV2PinDynWitness (lkenvPinWit8K)
open SingleFile.UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open SingleFile.UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivModeVTotalSafeBase hiding sfSafeEnvInv
open SingleFile.UnivModeVTotalSafeRo
open SingleFile.UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open SingleFile.UnivSingleFileTcBase SingleFile.UnivSingleFileDeclLoop
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpDeclStep
open SingleFile.UnivV2DriverWpLoop SingleFile.UnivV2DriverWpModeV
open SingleFile.UnivV2DriverWpTopBase SingleFile.UnivV2DriverWpTop
open SingleFile.UnivV2Std3GateWpBase SingleFile.UnivV2Std3GateWpTop
open SingleFile.UnivV2CapstoneWireGates
open SingleFile.UnivV2AccelSoundTop (SfV2AdOpsRoMatch)
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open SingleFile.UnivV2AccelTcSafeTop (lkSfV2AdTc_fns sfV2AdTcEnv)
open SingleFile.UnivV2AccelTcPlugRo SingleFile.UnivV2AccelTcPlugRo3 SingleFile.UnivV2AccelTcPlugStd3
open SingleFile.UnivV2AccelTcPlugBridge SingleFile.UnivV2AccelTcPlugTop
open SingleFile.UnivV2PinRoDecode SingleFile.UnivV2PinRoDecodeTop
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynKissat SingleFile.UnivV2PinFullLink
open SingleFile.UnivV2SimpleIndSafeState SingleFile.UnivV2SimpleIndSafeSpecs
open SingleFile.UnivV2SimpleIndSafeAddIndBase SingleFile.UnivV2SimpleIndSafeTop
open SingleFile.UnivV2CacheDriverPlug
open SingleFile.UnivV2Layer1bGlue SingleFile.UnivV2Layer1bGlueTop
open SingleFile.UnivV2DecMvRoTop
open SingleFile.UnivV2DriverBodyCloseSound
open SingleFile.UnivV2CapstoneMemSafe
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
open LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2CapstoneMemSafeX64Test"

/-! ## 0. Private Stage Inclusion, `fnNoCallInd` Lifting, & Lifecycle Helpers -/

private theorem cmX64_rtLive_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
  SingleFile.UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup

private theorem cmX64_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem cmX64_tcBudget_nodup :
    (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.1.2

private theorem cmX64_full6_nodup :
    (lkSfRtLiveMod.fns.map Fn.name ++
     (lkSfAccHookMod.fns.map Fn.name ++
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
       (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2AdPre_fns.map Fn.name ++ lkSfV2AdPost_fns.map Fn.name))))).Nodup := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  have hSplit : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hSplit] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨h1, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, ⟨hpost, _, _⟩, dPrePost⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩,
    d1Rest⟩ := hnd
  have hTc := cmX64_tcNames_iff
  have hPostPre := List.nodup_append.mpr
    ⟨hpre, hpost, fun a ha b hb => dPrePost a ha b (List.mem_append_left _ hb)⟩
  have hNbRest := List.nodup_append.mpr ⟨hnb, hPostPre, fun a ha b hb => dNbAd a ha b
    ((List.mem_append.mp hb).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_append_left _ h)))⟩
  have hTcRest := List.nodup_append.mpr ⟨cmX64_tcBudget_nodup, hNbRest, fun a ha b hb =>
    dTcRest a ((hTc a).mp ha) b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))⟩
  have h1bRest := List.nodup_append.mpr ⟨h1b, hTcRest, fun a ha b hb => d1bRest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h
    · exact Or.inl ((hTc b).mp h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  exact List.nodup_append.mpr ⟨h1, h1bRest, fun a ha b hb => d1Rest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hTc b).mp h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩

private theorem cmX64_adPre_split_ind :
    lkSfV2AdPre_fns = lkSfV2SimpleInd_fns ++ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
  dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns]
  simp only [List.append_assoc]

private theorem cmX64_simpleInd_noCallInd :
    ∀ f ∈ lkSfV2SimpleInd_fns, f.Wf ∧ fnNoCallInd f = true := by
  have h1 : lkSfV2SyncSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
  have h2 : lkSfV2IndHelperSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
  have h3 : lkSfV2IndCheckSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
  have h4 : lkSfV2IndBuildSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
  have h5 : lkSfV2IndEntrySrc_fns.all fnNoCallInd = true := by t_kernel_rfl
  intro f hf
  refine ⟨lkSfV2SimpleInd_fns_wf f hf, ?_⟩
  simp only [lkSfV2SimpleInd_fns, List.mem_append, or_assoc] at hf
  rcases hf with h | h | h | h | h
  · exact List.all_eq_true.mp h1 f h
  · exact List.all_eq_true.mp h2 f h
  · exact List.all_eq_true.mp h3 f h
  · exact List.all_eq_true.mp h4 f h
  · exact List.all_eq_true.mp h5 f h

mutual
private theorem cmX64_wpRoInd_noCallInd_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → exprNoCallInd e₂ = true →
      ∀ {Q : Post rs} {X : XPost} m,
        wpRoInd ro Γ₁ Ψ₁ Q X e₁ m → wpRoInd ro Γ₂ Ψ₂ Q X e₁ m := by
  intro G D e₁ e₂ hwf hno
  cases hwf with
  | let_ _ hk =>
    intro Q X m h
    exact Op.wp_mono (fun r => cmX64_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m) h
  | roAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩
    exact ⟨p, hp, cmX64_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | fnAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩
    exact ⟨p, hp, cmX64_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | load _ _ hk =>
    intro Q X m ⟨v, hv, h⟩
    exact ⟨v, hv, cmX64_wpRoInd_noCallInd_aux hΓ (hk v ()) hno m h⟩
  | store _ _ hk =>
    intro Q X m ⟨hok, h⟩
    exact ⟨hok, cmX64_wpRoInd_noCallInd_aux hΓ hk hno _ h⟩
  | call _ _ hk =>
    intro Q X m ⟨P, E, hcall, hP, hE⟩
    exact ⟨P, E, hΓ _ _ _ _ _ _ _ hcall,
      fun r m' hr => cmX64_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callTable _ _ _ hk =>
    intro Q X m ⟨f, hf, P, E, hcall, hP, hE⟩
    exact ⟨f, hf, P, E, hΓ _ _ _ _ _ _ _ hcall,
      fun r m' hr => cmX64_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callInd _ _ _ => simp [exprNoCallInd] at hno
  | @stackalloc _ _ _ _ _ _ body₂ _ k₂ hbody hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hd mall hm done hdone => ?_⟩
    exact cmX64_wpRoInd_noCallInd_aux hΓ (hbody p () done ()) hno.1 mall
      (h p bs hal hlen hd mall hm done fun res mout ⟨m', hm', hk'⟩ =>
        hdone res mout ⟨m', hm',
          cmX64_wpRoInd_noCallInd_aux hΓ (hk res (Tup.units _)) hno.2 m' hk'⟩)
  | @jnz _ _ _ _ _ t₂ _ e₂ _ ht he =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m ⟨h1, h2⟩
    exact ⟨fun c => cmX64_wpRoInd_noCallInd_aux hΓ ht hno.1 m (h1 c),
      fun c => cmX64_wpRoInd_noCallInd_aux hΓ he hno.2 m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ bs₂ _ k₂ hbs hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m h Js hcl
    refine cmX64_wpRoInd_noCallInd_aux hΓ (hk Js (Tup.units _)) hno.2 m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢
    intro _ i xs m' hb
    exact hcl i xs m' (cmX64_wpRoInd_noCallInd_blocks hΓ (hbs Js (Tup.units _)) hno.1 i xs m' hb)

private theorem cmX64_wpRoInd_noCallInd_blocks {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)} {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → blocksNoCallInd bs₂ = true →
      ∀ {Q : Post rs} {X : XPost} {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) m,
        wpRoInd ro Γ₁ Ψ₁ Q X (bs₁.get i xs) m → wpRoInd ro Γ₂ Ψ₂ Q X (bs₁.get i xs) m := by
  intro G D sig bs₁ bs₂ hwfb hno
  cases hwfb with
  | nil => intro _ _ _ i; cases i
  | @cons _ _ _ _ _ b₂ _ bs₂' hb hbs =>
    simp only [blocksNoCallInd, Bool.and_eq_true] at hno
    intro Q X ts i xs m h
    cases i with
    | here => exact cmX64_wpRoInd_noCallInd_aux hΓ (hb xs (Tup.units _)) hno.1 m h
    | there i' => exact cmX64_wpRoInd_noCallInd_blocks hΓ hbs hno.2 i' xs m h
end

private theorem cmX64_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    ∀ (fs : List Fn), (∀ f ∈ fs, f.Wf ∧ fnNoCallInd f = true) →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [], _ => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs, hwf => by
    obtain ⟨hfWf, hfNo⟩ := hwf f List.mem_cons_self
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h
      dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢
        rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, cmX64_wpRoInd_noCallInd_aux hle
          (hfWf Val (fun _ => Unit) Cont (fun _ => Unit) (ha ▸ xs) (Tup.units f.as)) hfNo m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢
        exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact cmX64_foldFnEnv_noCallInd_le hstep fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

private theorem cmX64_canon_disj :
    (∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2NbHelperMod.fns.map Fn.name,
      nm ∉ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) ∧
    (∀ nm ∈ lkSfV2AdPre_fns.map Fn.name,
      nm ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) ∧
    (∀ nm ∈ lkSfV2AdPost_fns.map Fn.name,
      nm ∉ lkSfV2AdPre_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) := by
  have hnd := cmX64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, dPP⟩, dNA⟩, dTR⟩, d1bR⟩, d1R⟩ := hnd
  refine ⟨fun n hn h => d1R n h n (List.mem_append_left _ hn) rfl,
    fun n hn h => (List.mem_append.mp h).elim
      (fun h => d1bR n h n (List.mem_append_left _ hn) rfl)
      (fun h => d1R n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl),
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h
      · exact dTR n h n (List.mem_append_left _ hn) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h
      · exact dNA n h n (List.mem_append_left _ hn) rfl
      · exact dTR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hn)))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h | h
      · exact dPP n h n hn rfl
      · exact dNA n h n (List.mem_append_right _ hn) rfl
      · exact dTR n h n (List.mem_append_right _ (List.mem_append_right _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ hn)))) rfl⟩

private theorem cmX64_sfCanonΓL1_xFree (ro : RoState) :
    EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) :=
  foldFnEnv_xFree _ _ _ _

private theorem cmX64_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  dsimp only [sfCanonΓL1]
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot

attribute [local irreducible] sfCanonΓL1 kBudget

private def cmX64_Γ2 (ro : RoState) : Env :=
  extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) (lkSfV2X64CanonΓ1b ro)

private def cmX64_Γnb (ro : RoState) : Env :=
  foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (cmX64_Γ2 ro)
    lkSfV2NbHelperMod.fns

private theorem cmX64_canonΓPre_eq (ro : RoState) :
    lkSfV2X64CanonΓPre ro = foldFnEnv ro lkSfBotCodeSpec (cmX64_Γnb ro) lkSfV2AdPre_fns := rfl

private theorem cmX64_Γnb_xFree (ro : RoState) : EnvXFree (cmX64_Γnb ro) := by
  unfold cmX64_Γnb; exact foldFnEnv_xFree _ _ _ _

private theorem cmX64_stage_inclusions (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓ1b ro) ∧
    Env.le (lkSfV2X64CanonΓ1b ro) (cmX64_Γ2 ro) ∧
    Env.le (cmX64_Γ2 ro) (cmX64_Γnb ro) ∧
    Env.le (cmX64_Γnb ro) (lkSfV2X64CanonΓPre ro) ∧
    Env.le (lkSfV2X64CanonΓPre ro) (lkSfV2X64CanonΓ ro) := by
  have hnd := cmX64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, hpost, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2, dNb, dPre', dPost'⟩ := cmX64_canon_disj
  have hdom1 := cmX64_sfCanonΓL1_dom ro
  have hdom1b : EnvDomSub (lkSfV2X64CanonΓ1b ro)
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub (cmX64_Γ2 ro)
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
      (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb : EnvDomSub (cmX64_Γnb ro)
      (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomPre : EnvDomSub (lkSfV2X64CanonΓPre ro)
      (lkSfV2AdPre_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2AdPre_fns) hdomNb
  exact ⟨foldFnEnv_le (cmX64_sfCanonΓL1_xFree ro) hdom1 h1b d1b,
    extendSemEnv_le (foldFnEnv_xFree _ _ _ _) hdom1b d2,
    foldFnEnv_le (extendSemEnv_xFree _ _ _) hdom2 hnb dNb,
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomNb hpre dPre',
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomPre hpost dPost'⟩

private theorem cmX64_canonΓPre_has_decode_mode_v_blob_ro (ro : RoState) :
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) := by
  obtain ⟨h1_1b, h1b_2, h2_nb, hnb_pre, _⟩ := cmX64_stage_inclusions ro
  intro xs m Q X hs
  exact hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X (h1b_2 _ _ _ xs m Q X (h1_1b _ _ _ xs m Q X
    (sfCanonΓL1_has_decode_mode_v_blob_ro ro cmX64_rtLive_nodup xs m Q X hs))))

attribute [local irreducible] cmX64_Γ2 cmX64_Γnb
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

/-! ## 1. `86 / 86` ZERO-EXTERN & ZERO-`hΓ1b` `SimpleInductV2` on Real `lkSfV2KissatX64Img` -/

/-- **Exact `0`-Hypothesis Lifting of `sfV2SimpleIndEnv` (`32` Fns) into Real `lkSfV2X64CanonΓPre`,
`lkSfV2X64CanonΓ`, & `lkSfV2AdCodeSpec` (`lkSfV2X64_simpleIndEnv_le_kissatCanonΓ_and_adCode`):**
uses `lkSfV2SimpleInd_fns.all fnNoCallInd = true` + `lkSfV2SimpleInd_fns_wf` to lift all `32`
compiled `SimpleInductV2` functions directly into the real `1,345`-fn x86-64 binary environments
and indirect-call dispatch table `lkSfV2AdCodeSpec ... ro pAI`! -/
theorem lkSfV2X64_simpleIndEnv_le_kissatCanonΓ_and_adCode (ro : RoState) (Ψ_ind : CodeSpecEnv) :
    let ΓInd := sfV2SimpleIndEnv ro Ψ_ind
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
        (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro))
    Env.le ΓInd (lkSfV2X64CanonΓPre ro) ∧
    Env.le ΓInd (lkSfV2X64CanonΓ ro) ∧
    (∀ {pAI : BitVec 64}, ro.codeAddr "lk_sf_v2_ad_add_inductive" = some pAI →
      ∀ xs m Q X,
        ΓInd "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X →
        lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro pAI
          [i64, i64, i64, i64, i64, i64] [i32] xs m Q X) := by
  have hnd := cmX64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨hnb, ⟨hpre, hpost, dPrePost⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩, d1Rest⟩ := hnd
  obtain ⟨_, _, h2_nb, _, hpre_fin⟩ := cmX64_stage_inclusions ro
  let Γ1b := lkSfV2X64CanonΓ1b ro
  let Γ2s := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
    (fun G => lkSfV2TcX64SccCert.sem G) Γ1b
  have hΓ2s_le_2 : Env.le Γ2s (cmX64_Γ2 ro) := by
    intro g a b xs m Q X h
    dsimp only [Γ2s] at h; unfold cmX64_Γ2; dsimp only [extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h
      rw [ite_eq_left ((cmX64_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((cmX64_tcNames_iff g).mp h'))]; exact h
  have h2s_nb : Env.le Γ2s (cmX64_Γnb ro) :=
    fun g a b xs m Q X h => h2_nb g a b xs m Q X (hΓ2s_le_2 g a b xs m Q X h)
  have hIndToNb : Env.le (sfV2SimpleIndEnv ro Ψ_ind Γ2s)
      (foldFnEnv ro lkSfBotCodeSpec (cmX64_Γnb ro) lkSfV2SimpleInd_fns) :=
    cmX64_foldFnEnv_noCallInd_le h2s_nb lkSfV2SimpleInd_fns cmX64_simpleInd_noCallInd
  have hdom1 := cmX64_sfCanonΓL1_dom ro
  have hdom1b : EnvDomSub Γ1b (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub (cmX64_Γ2 ro)
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) := by
    unfold cmX64_Γ2; exact envDomSub_extendSem hdom1b
  have hdomNb : EnvDomSub (cmX64_Γnb ro)
      (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) := by
    unfold cmX64_Γnb
    exact envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomInd : EnvDomSub (foldFnEnv ro lkSfBotCodeSpec (cmX64_Γnb ro) lkSfV2SimpleInd_fns)
      (lkSfV2SimpleInd_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2SimpleInd_fns) hdomNb
  have hpre' := hpre
  rw [cmX64_adPre_split_ind, List.map_append, List.nodup_append] at hpre'
  obtain ⟨_, hTailNd, dIndTail⟩ := hpre'
  have hTailMemPre : ∀ nm ∈ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns).map Fn.name,
      nm ∈ lkSfV2AdPre_fns.map Fn.name := fun nm hm => by
    rw [cmX64_adPre_split_ind, List.map_append]; exact List.mem_append_right _ hm
  have dTail : ∀ nm ∈ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns).map Fn.name,
      nm ∉ lkSfV2SimpleInd_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) := fun nm hnm hm => by
    simp only [List.mem_append] at hm
    rcases hm with h | h | h | h | h
    · exact dIndTail nm h nm hnm rfl
    · exact dNbAd nm h nm (List.mem_append_left _ (hTailMemPre nm hnm)) rfl
    · exact dTcRest nm h nm (List.mem_append_right _ (List.mem_append_left _ (hTailMemPre nm hnm)))
        rfl
    · exact d1bRest nm h nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (hTailMemPre nm hnm)))) rfl
    · exact d1Rest nm h nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (hTailMemPre nm hnm))))) rfl
  have hPreEq : lkSfV2X64CanonΓPre ro =
      foldFnEnv ro lkSfBotCodeSpec
        (foldFnEnv ro lkSfBotCodeSpec (cmX64_Γnb ro) lkSfV2SimpleInd_fns)
        (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
    rw [cmX64_canonΓPre_eq]
    change foldFnEnv ro lkSfBotCodeSpec (cmX64_Γnb ro) lkSfV2AdPre_fns = _
    rw [cmX64_adPre_split_ind, foldFnEnv_append _ _ (cmX64_Γnb_xFree ro)]
  have hLePre : Env.le (sfV2SimpleIndEnv ro Ψ_ind Γ2s) (lkSfV2X64CanonΓPre ro) := by
    rw [hPreEq]
    exact fun g a b xs m Q X h =>
      foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomInd hTailNd dTail g a b xs m Q X
        (hIndToNb g a b xs m Q X h)
  exact ⟨hLePre,
    fun g a b xs m Q X h => hpre_fin g a b xs m Q X (hLePre g a b xs m Q X h),
    fun {pAI} hAI xs m Q X h => Or.inr (Or.inl ⟨hAI, rfl, rfl, hLePre _ _ _ xs m Q X h⟩)⟩

/-- **`86 / 86` (`100.0%`!) ZERO-HYPOTHESIS `SimpleInductV2` Total Memory Safety on Real
`lkSfV2KissatX64Img` (`lkSfV2X64_simpleInd_wired86_Γ1b_total_safe`):**
discharges `lk_sf_v2_ad_add_inductive` (`lkSfV2AdAddInductiveSpec rt pool`) directly in
`lkSfV2X64CanonΓPre ro`, `lkSfV2X64CanonΓ ro`, AND `lkSfV2AdCodeSpec ... ro pAI` with
**ZERO `hΓ1b`**, **ZERO `hTcClrC`**, **ZERO cache-exit hyps**, and **ZERO extern hypotheses**! -/
theorem lkSfV2X64_simpleInd_wired86_Γ1b_total_safe (ro : RoState) (rt pool : BitVec 64) :
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) ∧
    (∀ {pAI : BitVec 64}, ro.codeAddr "lk_sf_v2_ad_add_inductive" = some pAI →
      ∀ xs m Q X, lkSfV2AdAddInductiveSpec rt pool xs m Q (fun _ _ _ _ => False) →
        lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro pAI
          [i64, i64, i64, i64, i64, i64] [i32] xs m Q X) := by
  have hB : 4194304 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ 7864320 := by decide
  have hSafe := lk_sf_v2_ad_add_inductive_wired86_Γ1b_total_safe lkSfV2TcX64BudgetApi ro
    sfBotCodeSpec (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) rt pool cmX64_rtLive_nodup hB
  obtain ⟨hLePre, hLeFin, hLeCode⟩ :=
    lkSfV2X64_simpleIndEnv_le_kissatCanonΓ_and_adCode ro sfBotCodeSpec
  exact ⟨fun xs m Q X hs => hLePre _ _ _ xs m Q X (hSafe xs m Q _ hs),
    fun xs m Q X hs => hLeFin _ _ _ xs m Q X (hSafe xs m Q _ hs),
    fun hAI xs m Q X hs => hLeCode hAI xs m Q X (hSafe xs m Q _ hs)⟩

/-- **Unified Real-X64 Plain & Mode-V `lkTcAddInductiveExtSpec` Dispatch Discharge
(`lkSfV2X64_indDispatch_wired86_Γ1b`, ZERO `hΓ1b`, ZERO `hTcClrC`, ZERO externs!):**
discharges `lkTcAddInductiveExtSpec ΨAd (rt, opsRaw, 0#64, envRaw, declPtr, ())` directly on
real `lkSfV2AdCodeSpec` for BOTH Plain (`hooks = 0#64`) AND Mode-V (`hooks = blk + 400#64`)! -/
theorem lkSfV2X64_indDispatch_wired86_Γ1b (ro : RoState)
    {rt hooks envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {le pad oe0 : BitVec 32} {H0 : LkHeapMap} {ext0 : AllocMap}
    {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {declV : LkDecl} {R0 : Bag}
    {F_rest : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]}
    (hAI : ro.codeAddr "lk_sf_v2_ad_add_inductive" = some pAI)
    (hOpsNe : opsRaw ≠ 0#64) (hOps48Ne : opsRaw + 48#64 ≠ 0#64) (hAINe : pAI ≠ 0#64)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hEnvNe : envRaw ≠ 0#64)
    (hStNe : stRaw ≠ 0#64) (hDeclNe : declPtr ≠ 0#64)
    (hEnv : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr : v2EnvRecArityOk (H0, ext0) ed0) (hNg : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hDecl : LiveDeclIn H0 declPtr declV) (hDeclR : HeapReach H0 (rcSupp R0) declPtr)
    (hInv : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hSplit : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0
      (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw oe0 0#32 ⋆ F_rest))
    (hFr : LkExtFramed ext0
      (td0.mem (H0, ext0) stRaw rt 0#64 envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw oe0 0#32 ⋆ F_rest))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt 0#64 envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw oe0 0#32 ⋆ F_rest) m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (errSlot' : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (∀ mF, (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_rest) mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF',
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le pad ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32 ⋆ F_rest) mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext'
          (td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (ok, err, ()) m') :
    lkTcAddInductiveExtSpec
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
      (rt, opsRaw, 0#64, envRaw, declPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hB : 4194304 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ 7864320 := by decide
  obtain ⟨_, _, hLeCode⟩ := lkSfV2X64_simpleIndEnv_le_kissatCanonΓ_and_adCode ro sfBotCodeSpec
  exact v2IndDispatch_of_wired86_Γ1b lkSfV2TcX64BudgetApi ro sfBotCodeSpec
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
    cmX64_rtLive_nodup hB (fun xs m0 Q0 X0 h => hLeCode hAI xs m0 Q0 X0 h)
    hOpsNe hOps48Ne hAINe hrtNe hCtxNe hEnvNe hStNe hDeclNe
    hEnv hTc hAr hNg hDecl hDeclR hInv hSplit hFr hm
    (fun ok err H' ext' ed' td' errSlot' m' hle hKeep =>
      hQ ok err H' ext' ed' td' errSlot' m' hle (fun q c hq => hKeep q c (Or.inr (Or.inr hq))))

/-! ## 2. Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge` Plain & Mode-V `4`-Adapters on X64 -/

/-- **Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge`, `0`-`hTcClrC` ALL-4 Plain V2 TC Adapters on
Real `lkSfV2KissatX64Img` (`lkSfV2X64_ad4_plain_Γ1b_uncond`):**
discharges `lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop`, and
`lk_sf_v2_ad_is_def_eq` over `v2AdPlainRunMem` directly into BOTH `lkSfV2X64CanonΓ ro` AND
`lkSfV2AdCodeSpec` with **ZERO `hΓ1b`, ZERO `hCacheWfBridge`, ZERO `hTcClrC`**! -/
theorem lkSfV2X64_ad4_plain_Γ1b_uncond (ro : RoState)
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop}
    (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let ΨAd := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    (∀ {rest : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (fun q => 0 < rest q) e →
      LiveLpsIn H lp lpsV → HeapReach H (fun q => 0 < rest q) lp →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
        td le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (fun q => 0 < rest q) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧ HeapReach H (fun q => 0 < rest q) oe) →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
        td le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (fun q => 0 < rest q) ty →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
        td le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H' ext' ex
          ed td' le errOut m' → Q (res, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (fun q => 0 < rest q) t →
      LiveExprIn H s sV → HeapReach H (fun q => 0 < rest q) s →
      v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H ext ex ed
        td le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out H' ext' ex
          ed td' le errOut m' → Q (res, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  have hB : 4194304 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ 7864320 := by decide
  have h4 := v2AdPlain_4adapters_Γ1b_uncond (rt := rt) (envRaw := envRaw) (stRaw := stRaw)
    (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
    (pAI := pAI) (F_out := F_out) lkSfV2TcX64BudgetApi ro sfBotCodeSpec
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) cmX64_rtLive_nodup hB
  obtain ⟨_, hLeΓ, hLeCode⟩ := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro sfBotCodeSpec
  have hM1 : lk_sf_v2_ad_check ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]; exact List.mem_cons_self
  have hM2 : lk_sf_v2_ad_ensure_sort ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hM3 : lk_sf_v2_ad_is_prop ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hM4 : lk_sf_v2_ad_is_def_eq ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  exact ⟨fun he hre hlp hrlp hRun hCont =>
      let h := h4.1 he hre hlp hrlp hRun hCont
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_check hM1 hAd.1 _ _ _ _ h⟩,
    fun hse hrse hoe hRun hCont =>
      let h := h4.2.1 hse hrse hoe hRun hCont
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_ensure_sort hM2 hAd.2.1 _ _ _ _ h⟩,
    fun hty hrty hRun hCont =>
      let h := h4.2.2.1 hty hrty hRun hCont
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_is_prop hM3 hAd.2.2.1 _ _ _ _ h⟩,
    fun ht hrt hs hrs hRun hCont =>
      let h := h4.2.2.2 ht hrt hs hrs hRun hCont
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_is_def_eq hM4 hAd.2.2.2 _ _ _ _ h⟩⟩

/-- **Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge`, `0`-`hCbMiss`, `0`-`hNb5Safe` ALL-4 Mode-V
Live Hit/Miss V2 TC Adapters on Real `lkSfV2KissatX64Img`
(`lkSfV2X64_ad4_mvPlug_live_Γ1b_uncond`):**
lifts `UnivV2CapstoneMemSafe.v2AdMvPlug_4adapters_Γ1b_uncond` directly onto real `8 MiB`
`lkSfV2TcX64BudgetApi` and real `lkSfV2AdCodeSpec`! -/
theorem lkSfV2X64_ad4_mvPlug_live_Γ1b_uncond
    (ro : RoState) (Ψ_inner : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {shWords : List (BitVec 64)} {R_env rest : Bag} {rawBase rawOuter : AllocMap}
    {F_outer : Mem 64 → Prop}
    (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (blk + 296#64 + 64#64) 0#64 ⋆
        cell64 (blk + 296#64 + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (blk + 296#64 + 64#64) 0#64 ⋆ cell64 (blk + 296#64 + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (blk + 296#64 + 64#64) rcN ⋆ cell64 (blk + 296#64 + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, blk + 296#64 + 64#64, blk + 296#64 + 72#64, ()) m1 Qj
        (fun _ _ _ _ => False)) :
    let ΨAd := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    let run := v2AdMvPlugRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H lkenv pes mvM shWords R_env
    (∀ {R_ad : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
      LiveLpsIn H lp lpsV → HeapReach H (rcSupp R_env) lp →
      run R_ad rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          td' mvTc' le errOut m' → Q (r, ()) m') →
      ΨAd pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {td mvTc : LkDecodeTcStateData}
        {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧
        HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
      run R_ad rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          td' mvTc' le errOut m' → Q (r, ()) m') →
      ΨAd pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {td mvTc : LkDecodeTcStateData}
        {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
      run R_ad rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        run R_ad rest rawBase rawOuter F_outer H' ext' ex' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      ΨAd pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {td mvTc : LkDecodeTcStateData}
        {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
      LiveExprIn H s sV → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
      run R_ad rest rawBase rawOuter F_outer H ext ex td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        run R_ad rest rawBase rawOuter F_outer H' ext' ex' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      ΨAd pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  have hB : 4194304 + tcMemSafeDagConst 0 * 129 * 1024 ≤ 7864320 := by decide
  obtain ⟨_, _, hLeCode⟩ := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
  have hM1 : lk_sf_v2_ad_check ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]; exact List.mem_cons_self
  have hM2 : lk_sf_v2_ad_ensure_sort ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hM3 : lk_sf_v2_ad_is_prop ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hM4 : lk_sf_v2_ad_is_def_eq ∈ lkSfV2AdCbSrc_fns := by
    dsimp only [lkSfV2AdCbSrc_fns]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  have hSig : ∀ {g as bs xs m Q X},
      sfV2AdTcEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
        (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro) g as bs xs m Q X →
      (g = "lk_sf_v2_ad_check" → lk_sf_v2_ad_check.as = as ∧ lk_sf_v2_ad_check.rs = bs) ∧
      (g = "lk_sf_v2_ad_ensure_sort" →
        lk_sf_v2_ad_ensure_sort.as = as ∧ lk_sf_v2_ad_ensure_sort.rs = bs) ∧
      (g = "lk_sf_v2_ad_is_prop" →
        lk_sf_v2_ad_is_prop.as = as ∧ lk_sf_v2_ad_is_prop.rs = bs) ∧
      (g = "lk_sf_v2_ad_is_def_eq" →
        lk_sf_v2_ad_is_def_eq.as = as ∧ lk_sf_v2_ad_is_def_eq.rs = bs) := by
    intro g as bs xs m Q X h
    unfold sfV2AdTcEnv lkSfV2AdTc_fns at h
    dsimp only [lkSfV2AdCbSrc_fns, List.cons_append, List.nil_append, foldFnEnv, List.foldl,
      extendFnEnv] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hg; subst hg
      rw [ite_eq_right (by decide : "lk_sf_v2_ad_check" ≠ lk_sf_v2_ad_is_def_eq.name),
          ite_eq_right (by decide : "lk_sf_v2_ad_check" ≠ lk_sf_v2_ad_is_prop.name),
          ite_eq_right (by decide : "lk_sf_v2_ad_check" ≠ lk_sf_v2_ad_ensure_sort.name),
          ite_eq_left (by decide : "lk_sf_v2_ad_check" = lk_sf_v2_ad_check.name)] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
    · intro hg; subst hg
      rw [ite_eq_right (by decide : "lk_sf_v2_ad_ensure_sort" ≠ lk_sf_v2_ad_is_def_eq.name),
          ite_eq_right (by decide : "lk_sf_v2_ad_ensure_sort" ≠ lk_sf_v2_ad_is_prop.name),
          ite_eq_left (by decide : "lk_sf_v2_ad_ensure_sort" = lk_sf_v2_ad_ensure_sort.name)] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
    · intro hg; subst hg
      rw [ite_eq_right (by decide : "lk_sf_v2_ad_is_prop" ≠ lk_sf_v2_ad_is_def_eq.name),
          ite_eq_left (by decide : "lk_sf_v2_ad_is_prop" = lk_sf_v2_ad_is_prop.name)] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
    · intro hg; subst hg
      rw [ite_eq_left (by decide : "lk_sf_v2_ad_is_def_eq" = lk_sf_v2_ad_is_def_eq.name)] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
  exact v2AdMvPlug_4adapters_Γ1b_uncond lkSfV2TcX64BudgetApi ro Ψ_inner
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
    Γbase hxb hΨM (lkSfV2X64_kissatAccelCodeSpec_mono ro) (fun _ _ _ _ _ _ _ h => h) hΓ₀_in hΨNb
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd (rt := rt) (blk := blk)
    (envRaw := envRaw) (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
    (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (pCb := pCb)
    (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev)
    (roH := roH) (pm := pm) (cw := cw) (csH := csH) (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H)
    (lkenv := lkenv) (pes := pes) (mvM := mvM) (shWords := shWords) (R_env := R_env)
    (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
    hB hCb0 hCb hRoGnd hPmGnd hJitExec
    fun {g as bs p xs m Q X} hgp hAdCall => by
      rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := (hSig hAdCall).1 rfl
        exact hLeCode lk_sf_v2_ad_check hM1 hAd.1 xs m Q X hAdCall
      · obtain ⟨rfl, rfl⟩ := (hSig hAdCall).2.1 rfl
        exact hLeCode lk_sf_v2_ad_ensure_sort hM2 hAd.2.1 xs m Q X hAdCall
      · obtain ⟨rfl, rfl⟩ := (hSig hAdCall).2.2.1 rfl
        exact hLeCode lk_sf_v2_ad_is_prop hM3 hAd.2.2.1 xs m Q X hAdCall
      · obtain ⟨rfl, rfl⟩ := (hSig hAdCall).2.2.2 rfl
        exact hLeCode lk_sf_v2_ad_is_def_eq hM4 hAd.2.2.2 xs m Q X hAdCall

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) X64 Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
Phase-4 Capstone Memory-Safety Master Witness (`<= std3`, `0` Arm64 imports, `0` open structures):**
jointly certifies with **ZERO hypotheses** on real compiled `1,345`-fn `lkSfV2KissatX64Img` at
`baseAddr = 2^63`:
1. **`86 / 86` (`100.0%`!) ZERO-EXTERN & ZERO-`hΓ1b` `SimpleInductV2`** directly in BOTH
   `lkSfV2X64CanonΓPre ro` AND `lkSfV2X64CanonΓ ro` (`lkSfV2AdAddInductiveSpec 0x10000#64 0#64`)!
2. **Gap 1 (`hDecMvRo`) & Gap 2 (`hΓ1b` lifecycle)** closed unconditionally on real
   `lkSfV2KissatX64Img`!
3. **Arch-free `lk_sf_v2_capstone_mem_safe_zero_hyp`**
   (`86/86` `v2SimpleIndL12ExternsOk_wired86_Γ1b` + `v2PlainTc5SafeEx_of_budgetApi_Γ1b` +
   `v2Mr128CacheExitBridge`)!
4. Real compiled C0 `AddDeclCoreExtCompat`, dynamic 12-pin `lkenvPinWit8K` match, and
   `WFStd3CastB` consistency! -/
theorem lkSfV2CapstoneMemSafeX64_zero_hyp_witness :
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
       (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) (lkSfV2X64CanonΓ1b ro)
     (lkSfV2X64CanonΓPre ro).Has "lk_sf_v2_ad_add_inductive"
       (lkSfV2AdAddInductiveSpec 0x10000#64 0#64) ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_ad_add_inductive"
       (lkSfV2AdAddInductiveSpec 0x10000#64 0#64) ∧
     (lkSfV2X64CanonΓPre ro).Has "lk_sf_decode_mode_v_blob"
       (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) ∧
     Γ2.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
     Γ2.Has "c0_mheap_free" c0MheapFreeSpec ∧
     Γ2.Has "lk_inc" lkIncSpec ∧
     Γ2.Has "lk_tc_init" lkTcInitSpec ∧
     Γ2.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec) ∧
    (v2Mr128CacheExitBridge 0x10000#64 0#64 ∧
     AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv ∧
     LkEnvBlobPinsMatch lkenvPinWit8K (kwPinBlob kissatWorkCap8K 20) ∧
     lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
     WFStd3CastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
       (fun _ _ _ _ _ _ => False)) := by
  let ro := lkSfV2KissatX64Img.roStateAtWith (Int64.ofNat (2 ^ 63)) (fun _ => none)
  obtain ⟨hIndPre, hIndFin, _⟩ := lkSfV2X64_simpleInd_wired86_Γ1b_total_safe ro 0x10000#64 0#64
  have hDecPre := cmX64_canonΓPre_has_decode_mode_v_blob_ro ro
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ := sfV2AdBridge_extSem_has_lifecycle_Γ1b
    lkSfV2TcX64BudgetApi ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) (by decide)
  obtain ⟨_, hBridge⟩ := lk_sf_v2_capstone_mem_safe_zero_hyp
  obtain ⟨hExt, _, ⟨hBlob, hPass, _⟩, ⟨hWf, _⟩⟩ :=
    lk_sf_v2_driver_body_close_sound_zero_hyp_witness
  exact ⟨⟨hIndPre, hIndFin, hDecPre, hMal, hFree, hInc, hInit, hDest⟩,
    ⟨hBridge, hExt, hBlob, hPass, hWf⟩⟩

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) & `#assert_std3` -/

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2CapstoneMemSafeX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing headline theorem {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2CapstoneMemSafeX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#assert_std3 lkSfV2X64_simpleIndEnv_le_kissatCanonΓ_and_adCode
#assert_std3 lkSfV2X64_simpleInd_wired86_Γ1b_total_safe
#assert_std3 lkSfV2X64_indDispatch_wired86_Γ1b
#assert_std3 lkSfV2X64_ad4_plain_Γ1b_uncond
#assert_std3 lkSfV2X64_ad4_mvPlug_live_Γ1b_uncond
#assert_std3 lkSfV2CapstoneMemSafeX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2CapstoneMemSafeX64Test
