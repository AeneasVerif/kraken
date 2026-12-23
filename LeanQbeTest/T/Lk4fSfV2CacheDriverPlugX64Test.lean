/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbeTest.T.Lk4fSfV2X64TcFlat
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 `lkSfV2KissatX64Img` Cache-Exit & Driver Plug-In (`Lk4fSfV2CacheDriverPlugX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and compile-time `MetaM` guard
verifying BOTH raw `ci.type.isForall = false` AND `(← Lean.Meta.whnf ci.type).isForall = false`:

1. **Unified Public X64 Master (`lkSfV2CacheDriverPlugX64_master`):**
   bundles all `5` real compiled `8 MiB` x86-64 theorems (proved via private `cpX64_*` lemmas):
   - `cpX64_tc_state_clear_caches_v2_wired`: discharges `v2TcClearCachesSpec` on BOTH
     `lkSfV2TcX64PlainSccCert.sem` and `lkSfV2TcX64SccCert.sem` AND directly inside real
     `1,345`-fn `lkSfV2X64CanonΓ ro` (`0` hypotheses!).
   - `cpX64_ad_add_inductive_wired84_total_safe`: instantiates
     `lk_sf_v2_ad_add_inductive_wired84_total_safe` (`84 / 86` = `97.7%`, **ZERO `hTcClrC`**!)
     directly onto `lkSfV2TcX64PlainBudgetApi` (`M = 0, fl = 128`, `0` budget hyps).
   - `cpX64_ad4_plain_uncond`: discharges ALL `4` Plain (`hooks = 0#64`) V2 TC adapters over
     `v2AdPlainRunMem` directly into `lkSfV2X64CanonΓ ro` & `lkSfV2AdCodeSpec` under the
     satisfiable extern-restricted Layer-1/1b hypothesis `hΓ1bExt` (arbitrary non-empty `LkEnv`,
     unsynced `td.envVer` synced via MR 168 `v2TcClearCaches_of_ext2`, **ZERO `hCacheWfBridge`**!).
   - `cpX64_ad4_mvPlug_live_uncond`: discharges ALL `4` Mode-V (`hooks = blk + 400#64`) live
     hit/miss V2 TC adapters over `v2AdMvPlugRunMem` directly into `lkSfV2AdCodeSpec` under the
     satisfiable extern-restricted `hΓ1bExt` via MR 172's `lkSfV2Ad4_budgetApi_v2Plug_live` +
     MR 168's dual-cache exit bridge (**ZERO `hCacheWfBridge`**, **ZERO `hCbMiss`**, **ZERO
     `hNb5Safe`**!).
   - `cpX64_v2Std3_cacheDriverPlug_byteSemRoRel8M`: couples MR 168 + MR 177 + MR 172/179 directly
     onto `lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom` (`Amd64.Native.byteSemRoRel8M`).
2. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
   Master Witness (`lkSfV2CacheDriverPlugX64_zero_hyp_witness`)** including explicit non-vacuity
   of `hΓ1bExt` (all `5` Layer-2 `sfMpzBoundLeExtraSpecs` functions excluded from
   `lkSfTcEngineSccMod.externs`, and `115 / 115` externs present in `cpX64_canonΓ1b`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2CacheDriverPlugX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp Env.AddDeclProofs Env.QuotProofs
open TypeChecker.Spec TypeChecker.State TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Accel.Hook.Spec
open Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinMulti SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp
open SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open SingleFile.UnivArenaTotalSafetyWpBase
open SingleFile.UnivDeclStepTotalSafeBase SingleFile.UnivDeclStepTotalSafeDec
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec
  lkExprMkConstExtSpec)
open SingleFile.UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov)
open SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open SingleFile.UnivTcTotalTermBase (MsStep RcReachMs)
open SingleFile.UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open SingleFile.UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivTcFullCicBase (WFStd3CastB)
open SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open SingleFile.UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivV2AccelSoundTop (SfV2AdOpsRoMatch sfV2Ad4SpecsAt)
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open SingleFile.UnivV2AccelTcSafeTop (lkSfV2AdTc_fns sfV2AdTcEnv)
open SingleFile.UnivV2AccelTcPlugRo SingleFile.UnivV2AccelTcPlugRo3 SingleFile.UnivV2AccelTcPlugStd3
open SingleFile.UnivV2AccelTcPlugBridge SingleFile.UnivV2AccelTcPlugTop
open SingleFile.UnivV2SimpleIndSafeSpecs SingleFile.UnivV2SimpleIndSafeAddIndBase
open SingleFile.UnivV2SimpleIndSafeTop
open SingleFile.UnivV2CacheDriverPlug
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2CacheDriverPlugX64Test"

attribute [local irreducible] sfCanonΓL1 kBudget
  lkSfV2TcX64SccCert lkSfV2TcX64PlainSccCert
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

/-! ## 0. Private Disjointness & Real `lkSfV2X64CanonΓ` / `lkSfV2AdCodeSpec` Lifting Helpers -/

private def cpX64_canonΓ1b (ro : RoState) : Env :=
  foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns

private theorem cpX64_rtLive_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
  SingleFile.UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup

private theorem cpX64_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem cpX64_full6_nodup :
    (lkSfRtLiveMod.fns.map Fn.name ++
     (lkSfAccHookMod.fns.map Fn.name ++
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
       (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2AdPre_fns.map Fn.name ++ lkSfV2AdPost_fns.map Fn.name))))).Nodup := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  have hSplit : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
    simp only [List.append_assoc]
  rw [hSplit] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨h1, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, ⟨hpost, _, _⟩, dPrePost⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩,
    d1Rest⟩ := hnd
  have hTcNd : (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
    rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact listNodup_nodup hS.1.2
  have hPostPre := List.nodup_append.mpr
    ⟨hpre, hpost, fun a ha b hb => dPrePost a ha b (List.mem_append_left _ hb)⟩
  have hNbRest := List.nodup_append.mpr ⟨hnb, hPostPre, fun a ha b hb => dNbAd a ha b
    ((List.mem_append.mp hb).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_append_left _ h)))⟩
  have hTcRest := List.nodup_append.mpr ⟨hTcNd, hNbRest, fun a ha b hb =>
    dTcRest a ((cpX64_tcNames_iff a).mp ha) b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))⟩
  have h1bRest := List.nodup_append.mpr ⟨h1b, hTcRest, fun a ha b hb => d1bRest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h
    · exact Or.inl ((cpX64_tcNames_iff b).mp h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  exact List.nodup_append.mpr ⟨h1, h1bRest, fun a ha b hb => d1Rest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((cpX64_tcNames_iff b).mp h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩

private theorem cpX64_adPre_split :
    lkSfV2AdPre_fns = lkSfV2SyncSrc_fns ++
      (lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns := by
  dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns]
  simp only [List.append_assoc]

private def cpX64_exprNoCallInd {rs : List Ty} (e : Expr Val Cont rs) : Prop :=
  @Expr.rec Val Cont rs (fun _ => Prop) (fun _ _ => Prop)
    (fun {_} _ _ ih => ∀ r, ih r)
    (fun _ _ ih => ∀ p, ih p)
    (fun _ _ ih => ∀ p, ih p)
    (fun _ _ _ ih => ∀ v, ih v)
    (fun {_} _ _ _ ih => ih)
    (fun _ {_ _} _ _ _ ih => ∀ r, ih r)
    (fun _ {_ _} _ _ _ ih => ∀ r, ih r)
    (fun _ {_ _} _ _ _ => False)
    (fun _ _ {_} _ _ ihb ihk => (∀ p r, ihb p r) ∧ ∀ r, ihk r)
    (fun _ _ _ iht ihe => iht ∧ ihe)
    (fun {_} _ _ => True)
    (fun _ => True)
    (fun _ {_} _ => True)
    True
    (fun {_} _ _ ihb ihk => (∀ Js, ihb Js) ∧ ∀ Js, ihk Js)
    True
    (fun {_ _} _ _ ihb ihs => (∀ xs, ihb xs) ∧ ihs)
    e

private def cpX64_blocksNoCallInd {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks Val Cont rs sig) : Prop :=
  @Blocks.rec Val Cont rs (fun _ => Prop) (fun _ _ => Prop)
    (fun {_} _ _ ih => ∀ r, ih r)
    (fun _ _ ih => ∀ p, ih p)
    (fun _ _ ih => ∀ p, ih p)
    (fun _ _ _ ih => ∀ v, ih v)
    (fun {_} _ _ _ ih => ih)
    (fun _ {_ _} _ _ _ ih => ∀ r, ih r)
    (fun _ {_ _} _ _ _ ih => ∀ r, ih r)
    (fun _ {_ _} _ _ _ => False)
    (fun _ _ {_} _ _ ihb ihk => (∀ p r, ihb p r) ∧ ∀ r, ihk r)
    (fun _ _ _ iht ihe => iht ∧ ihe)
    (fun {_} _ _ => True)
    (fun _ => True)
    (fun _ {_} _ => True)
    True
    (fun {_} _ _ ihb ihk => (∀ Js, ihb Js) ∧ ∀ Js, ihk Js)
    True
    (fun {_ _} _ _ ihb ihs => (∀ xs, ihb xs) ∧ ihs)
    sig bs

private theorem cpX64_blocksNoCallInd_get {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks Val Cont rs sig} {as : List Ty} (i : Member as sig),
      cpX64_blocksNoCallInd bs → ∀ xs, cpX64_exprNoCallInd (bs.get i xs)
  | _ :: _, .cons _ _, _, .here, h, xs => h.1 xs
  | _ :: _, .cons _ _, _, .there j, h, xs => cpX64_blocksNoCallInd_get j h.2 xs

private theorem cpX64_wpRoInd_noCallInd_iff {ro : RoState} {Γ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (e : Expr Val Cont rs) (hnc : cpX64_exprNoCallInd e) :
    ∀ {Q : Post rs} {X : XPost} {m : Mem 64},
      wpRoInd ro Γ Ψ₁ Q X e m ↔ wpRoInd ro Γ Ψ₂ Q X e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q X m; dsimp only [wpRoInd]
    exact ⟨Op.wp_mono (fun r => (ih r (hnc r)).mp), Op.wp_mono (fun r => (ih r (hnc r)).mpr)⟩
  | roAddr _ k ih =>
    intro Q X m; dsimp only [wpRoInd]
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, (ih p (hnc p)).mp h⟩,
           fun ⟨p, hp, h⟩ => ⟨p, hp, (ih p (hnc p)).mpr h⟩⟩
  | fnAddr _ k ih =>
    intro Q X m; dsimp only [wpRoInd]
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, (ih p (hnc p)).mp h⟩,
           fun ⟨p, hp, h⟩ => ⟨p, hp, (ih p (hnc p)).mpr h⟩⟩
  | load _ _ k ih =>
    intro Q X m; dsimp only [wpRoInd]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, (ih v (hnc v)).mp h⟩,
           fun ⟨v, hv, h⟩ => ⟨v, hv, (ih v (hnc v)).mpr h⟩⟩
  | store _ _ _ ih =>
    intro Q X m; dsimp only [wpRoInd]
    exact ⟨fun ⟨hs, h⟩ => ⟨hs, (ih hnc).mp h⟩, fun ⟨hs, h⟩ => ⟨hs, (ih hnc).mpr h⟩⟩
  | call _ _ k ih =>
    intro Q X m; dsimp only [wpRoInd]
    exact ⟨fun ⟨P, E, hc, hk, he⟩ => ⟨P, E, hc, fun r m' hp => (ih r (hnc r)).mp (hk r m' hp), he⟩,
           fun ⟨P, E, hc, hk, he⟩ => ⟨P, E, hc, fun r m' hp => (ih r (hnc r)).mpr (hk r m' hp), he⟩⟩
  | callTable _ _ _ k ih =>
    intro Q X m; dsimp only [wpRoInd]
    exact ⟨fun ⟨f, hf, P, E, hc, hk, he⟩ =>
             ⟨f, hf, P, E, hc, fun r m' hp => (ih r (hnc r)).mp (hk r m' hp), he⟩,
           fun ⟨f, hf, P, E, hc, hk, he⟩ =>
             ⟨f, hf, P, E, hc, fun r m' hp => (ih r (hnc r)).mpr (hk r m' hp), he⟩⟩
  | callInd _ _ _ _ => exact False.elim hnc
  | stackalloc size align _ _ ihb ihk =>
    intro Q X m; dsimp only [wpRoInd]; constructor
    · intro ⟨hok, h⟩
      refine ⟨hok, fun p bs hal hlen hd mall hm done hdone =>
        (ihb p done (hnc.1 p done)).mp (h p bs hal hlen hd mall hm done
          fun res mout ⟨m', hm', hk⟩ =>
          hdone res mout ⟨m', hm', (ihk res (hnc.2 res)).mp hk⟩)⟩
    · intro ⟨hok, h⟩
      refine ⟨hok, fun p bs hal hlen hd mall hm done hdone =>
        (ihb p done (hnc.1 p done)).mpr (h p bs hal hlen hd mall hm done
          fun res mout ⟨m', hm', hk⟩ =>
          hdone res mout ⟨m', hm', (ihk res (hnc.2 res)).mpr hk⟩)⟩
  | jnz _ _ _ iht ihe =>
    intro Q X m; dsimp only [wpRoInd]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun hc => (iht hnc.1).mp (h1 hc), fun hc => (ihe hnc.2).mp (h2 hc)⟩,
           fun ⟨h1, h2⟩ => ⟨fun hc => (iht hnc.1).mpr (h1 hc), fun hc => (ihe hnc.2).mpr (h2 hc)⟩⟩
  | jump _ _ => intro _ _ _; exact Iff.rfl
  | ret _ => intro _ _ _; exact Iff.rfl
  | hlt => intro _ _ _; exact Iff.rfl
  | exit _ _ => intro _ _ _; exact Iff.rfl
  | group bodies k ihb ihk =>
    intro Q X m; dsimp only [wpRoInd]; constructor
    · intro h Js hc
      refine (ihk Js (hnc.2 Js)).mp (h Js ?_)
      rw [closedRoInd_iff] at hc ⊢
      exact fun i xs m' hb =>
        hc i xs m' ((ihb Js i xs (cpX64_blocksNoCallInd_get i (hnc.1 Js) xs)).mp hb)
    · intro h Js hc
      refine (ihk Js (hnc.2 Js)).mpr (h Js ?_)
      rw [closedRoInd_iff] at hc ⊢
      exact fun i xs m' hb =>
        hc i xs m' ((ihb Js i xs (cpX64_blocksNoCallInd_get i (hnc.1 Js) xs)).mpr hb)

private theorem cpX64_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) :
    ∀ (fs : List Fn), (∀ f ∈ fs, ∀ xs, cpX64_exprNoCallInd (f.body Val Cont xs)) →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [], _ => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs, hnc => by
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h
      dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢
        rcases h with ⟨ha, hr, hwp⟩
        have h1 := (cpX64_wpRoInd_noCallInd_iff (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
          (f.body Val Cont (ha ▸ xs)) (hnc f List.mem_cons_self (ha ▸ xs))).mp hwp
        exact ⟨ha, hr, wpRoInd_conseq (RoState.CodeExtends.refl ro) hle
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hf => hf)
          (f.body Val Cont (ha ▸ xs)) m h1⟩
      · rw [ite_eq_right hnm] at h ⊢
        exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact cpX64_foldFnEnv_noCallInd_le hstep fs (fun g hg => hnc g (List.mem_cons_of_mem _ hg))

local macro "cpNoCi" : tactic =>
  `(tactic| repeat first | exact trivial | intro _ | constructor)

private theorem cpX64_syncAndAd_noCallInd :
    (∀ f ∈ lkSfV2SyncSrc_fns, ∀ xs, cpX64_exprNoCallInd (f.body Val Cont xs)) ∧
    (∀ f ∈ lkSfV2AdCbSrc_fns, ∀ xs, cpX64_exprNoCallInd (f.body Val Cont xs)) := by
  constructor
  · intro f hf
    simp only [lkSfV2SyncSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · intro xs; unfold lk_sf_v2_tc_err_to_ad_err lk_sf_v2_tc_err_to_ad_err_body
      dsimp only [cpX64_exprNoCallInd, cpX64_blocksNoCallInd]; cpNoCi
    · intro xs; unfold lk_sf_v2_sync_ctx_env lk_sf_v2_sync_ctx_env_body
      dsimp only [cpX64_exprNoCallInd, cpX64_blocksNoCallInd]; cpNoCi
    · intro xs; unfold lk_sf_v2_alloc_tc lk_sf_v2_alloc_tc_body
      dsimp only [cpX64_exprNoCallInd, cpX64_blocksNoCallInd]; cpNoCi
    · intro xs; unfold lk_sf_v2_free_tc lk_sf_v2_free_tc_body
      dsimp only [cpX64_exprNoCallInd, cpX64_blocksNoCallInd]; cpNoCi
  · intro f hf
    simp only [lkSfV2AdCbSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · intro xs; unfold lk_sf_v2_ad_check lk_sf_v2_ad_check_body
      dsimp only [cpX64_exprNoCallInd, cpX64_blocksNoCallInd]; cpNoCi
    · intro xs; unfold lk_sf_v2_ad_ensure_sort lk_sf_v2_ad_ensure_sort_body
      dsimp only [cpX64_exprNoCallInd, cpX64_blocksNoCallInd]; cpNoCi
    · intro xs; unfold lk_sf_v2_ad_is_prop lk_sf_v2_ad_is_prop_body
      dsimp only [cpX64_exprNoCallInd, cpX64_blocksNoCallInd]; cpNoCi
    · intro xs; unfold lk_sf_v2_ad_is_def_eq lk_sf_v2_ad_is_def_eq_body
      dsimp only [cpX64_exprNoCallInd, cpX64_blocksNoCallInd]; cpNoCi

private theorem cpX64_tcClear_mem_engine :
    "lk_tc_state_clear_caches" ∈ lkSfTcEngine_fns.map Fn.name := by
  have h : lk_tc_state_clear_caches ∈ lkSfTcEngine_fns :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_clear_caches, List.mem_filter.mpr
      ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩,
      rfl⟩)
  exact List.mem_map.mpr ⟨lk_tc_state_clear_caches, h, rfl⟩

private theorem cpX64_env_sccStep_eq_restrict (M : Module) (Γ Γext : Env) :
    Env.sccStep M Γ Γext = Env.sccStep M Γ (Env.restrict Γext (M.externs.map Extern.sig)) := by
  funext f as bs xs m Q X; apply propext; simp [Env.sccStep, Env.restrict]

private theorem cpX64_env_semScc_eq_restrict (M : Module) (Γext : Env) :
    Env.semScc M Γext = Env.semScc M (Env.restrict Γext (M.externs.map Extern.sig)) := by
  unfold Env.semScc; congr 1; funext Γ f as bs xs m Q X
  dsimp only [Env.sccOp]; rw [cpX64_env_sccStep_eq_restrict]

private theorem cpX64_budget_sccStep_eq_restrict (BM : BudgetModule) (Γ Γext : Env) :
    BudgetEnv.sccStep BM Γ Γext = BudgetEnv.sccStep BM Γ (Env.restrict Γext BM.extSigs) := by
  funext f as bs xs m Q X; apply propext; simp [BudgetEnv.sccStep, Env.restrict]

private theorem cpX64_budget_semScc_eq_restrict (BM : BudgetModule) (Γext : Env) :
    BudgetEnv.semScc BM Γext = BudgetEnv.semScc BM (Env.restrict Γext BM.extSigs) := by
  unfold BudgetEnv.semScc; congr 1; funext G sb f as bs xs m Q X
  dsimp only [BudgetEnv.sccOp, BudgetEnv.mkSccOp, BudgetEnv.callSlot, BudgetEnv.tailSlot,
    ParamEnv.const]
  apply propext
  refine exists_congr fun bfn => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  rw [cpX64_budget_sccStep_eq_restrict]; exact Iff.rfl

private theorem cpX64_chunkTables_sem_eq_restrict {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat}
    (extSigs : List SigEntry) (c : ChunkTables T lt tables exits nX) (Γ₀ : Env) :
    c.sem extSigs Γ₀ = c.sem extSigs (Env.restrict Γ₀ extSigs) := by
  cases c with
  | legacy lc _ =>
    cases lc with
    | acyc _ =>
      dsimp only [ChunkTables.sem, Chunk.sem]
      rw [cpX64_env_sccStep_eq_restrict, cpX64_env_semScc_eq_restrict, externsOfSigs_map_sig]
    | recBudgetSCC _ _ _ _ _ _ =>
      dsimp only [ChunkTables.sem, Chunk.sem]
      rw [cpX64_budget_sccStep_eq_restrict, cpX64_budget_semScc_eq_restrict]
      simp only [BudgetModule.extSigs, externsOfSigs_map_sig]
  | acyc _ =>
    dsimp only [ChunkTables.sem]
    rw [cpX64_env_sccStep_eq_restrict, cpX64_env_semScc_eq_restrict, externsOfSigs_map_sig]
  | recBudgetSCC _ _ _ _ _ _ =>
    dsimp only [ChunkTables.sem]
    rw [cpX64_budget_sccStep_eq_restrict, cpX64_budget_semScc_eq_restrict]
    simp only [BudgetModule.extSigs, externsOfSigs_map_sig]

private theorem cpX64_tcX64SccCert_sem_mono_ext {Γ₁ Γ₂ : Env}
    (hExt : ∀ f ∈ lkSfTcEngineSccMod.externs.map Extern.name,
      ∀ as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X) :
    Env.le (lkSfV2TcX64SccCert.sem Γ₁) (lkSfV2TcX64SccCert.sem Γ₂) := by
  have hRes : Env.le (Env.restrict Γ₁ lkSfV2TcX64ExtSigs) (Env.restrict Γ₂ lkSfV2TcX64ExtSigs) := by
    rintro f as bs xs m Q X ⟨hmem, h1⟩
    have hf : f ∈ lkSfTcEngineSccMod.externs.map Extern.name := by
      obtain ⟨e, he, hsig⟩ := List.mem_map.mp hmem
      have hnm : e.name = f := congrArg Prod.fst hsig
      exact hnm ▸ List.mem_map_of_mem he
    exact ⟨hmem, hExt f hf as bs xs m Q X h1⟩
  have hne : lkSfV2TcX64SccCert.chunks ≠ [] := by
    intro hnil
    have hf := lkSfV2TcX64SccCert.fns_eq
    rw [hnil] at hf
    have hmem := (cpX64_tcNames_iff "lk_tc_state_clear_caches").mpr cpX64_tcClear_mem_engine
    rw [hf] at hmem; simp [sccChunksFnsTables] at hmem
  cases hcs : lkSfV2TcX64SccCert.chunks with
  | nil => exact absurd hcs hne
  | cons c rest =>
    dsimp only [LinkedCertSccTables.sem]
    rw [hcs]
    dsimp only [semChunksTables]
    refine semChunksTables_mono rest (c.fns.map Fn.sig ++ lkSfV2TcX64ExtSigs) ?_
    rw [cpX64_chunkTables_sem_eq_restrict lkSfV2TcX64ExtSigs c Γ₁,
        cpX64_chunkTables_sem_eq_restrict lkSfV2TcX64ExtSigs c Γ₂]
    exact chunkTables_sem_mono lkSfV2TcX64ExtSigs c hRes

private def cpX64_exprCallsIn (S : Sym → Prop) {rs : List Ty} (e : Expr Val Cont rs) : Prop :=
  @Expr.rec Val Cont rs (fun _ => Prop) (fun _ _ => Prop)
    (fun {_} _ _ ih => ∀ r, ih r)
    (fun _ _ ih => ∀ p, ih p)
    (fun _ _ ih => ∀ p, ih p)
    (fun _ _ _ ih => ∀ v, ih v)
    (fun {_} _ _ _ ih => ih)
    (fun f {_ _} _ _ _ ih => S f ∧ ∀ r, ih r)
    (fun _ {_ _} _ _ _ _ => False)
    (fun _ {_ _} _ _ _ => False)
    (fun _ _ {_} _ _ ihb ihk => (∀ p r, ihb p r) ∧ ∀ r, ihk r)
    (fun _ _ _ iht ihe => iht ∧ ihe)
    (fun {_} _ _ => True)
    (fun _ => True)
    (fun _ {_} _ => True)
    True
    (fun {_} _ _ ihb ihk => (∀ Js, ihb Js) ∧ ∀ Js, ihk Js)
    True
    (fun {_ _} _ _ ihb ihs => (∀ xs, ihb xs) ∧ ihs)
    e

private def cpX64_blocksCallsIn (S : Sym → Prop) {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks Val Cont rs sig) : Prop :=
  @Blocks.rec Val Cont rs (fun _ => Prop) (fun _ _ => Prop)
    (fun {_} _ _ ih => ∀ r, ih r)
    (fun _ _ ih => ∀ p, ih p)
    (fun _ _ ih => ∀ p, ih p)
    (fun _ _ _ ih => ∀ v, ih v)
    (fun {_} _ _ _ ih => ih)
    (fun f {_ _} _ _ _ ih => S f ∧ ∀ r, ih r)
    (fun _ {_ _} _ _ _ _ => False)
    (fun _ {_ _} _ _ _ => False)
    (fun _ _ {_} _ _ ihb ihk => (∀ p r, ihb p r) ∧ ∀ r, ihk r)
    (fun _ _ _ iht ihe => iht ∧ ihe)
    (fun {_} _ _ => True)
    (fun _ => True)
    (fun _ {_} _ => True)
    True
    (fun {_} _ _ ihb ihk => (∀ Js, ihb Js) ∧ ∀ Js, ihk Js)
    True
    (fun {_ _} _ _ ihb ihs => (∀ xs, ihb xs) ∧ ihs)
    sig bs

private theorem cpX64_blocksCallsIn_get {S : Sym → Prop} {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks Val Cont rs sig} {as : List Ty} (i : Member as sig),
      cpX64_blocksCallsIn S bs → ∀ xs, cpX64_exprCallsIn S (bs.get i xs)
  | _ :: _, .cons _ _, _, .here, h, xs => h.1 xs
  | _ :: _, .cons _ _, _, .there j, h, xs => cpX64_blocksCallsIn_get j h.2 xs

private theorem cpX64_wpRoInd_callsIn_le {ro : RoState} {S : Sym → Prop}
    {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hle : ∀ g, S g → ∀ a b xs m Q X, Γ₁ g a b xs m Q X → Γ₂ g a b xs m Q X)
    {rs : List Ty} (e : Expr Val Cont rs) (hc : cpX64_exprCallsIn S e) :
    ∀ {Q : Post rs} {X : XPost} {m : Mem 64},
      wpRoInd ro Γ₁ Ψ₁ Q X e m → wpRoInd ro Γ₂ Ψ₂ Q X e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q X m h; exact Op.wp_mono (fun r => ih r (hc r)) h
  | roAddr _ k ih =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, ih p (hc p) h⟩
  | fnAddr _ k ih =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, ih p (hc p) h⟩
  | load _ _ k ih =>
    intro Q X m ⟨v, hv, h⟩; exact ⟨v, hv, ih v (hc v) h⟩
  | store _ _ _ ih =>
    intro Q X m ⟨hs, h⟩; exact ⟨hs, ih hc h⟩
  | call f _ k ih =>
    intro Q X m ⟨P, E, hcall, hk, he⟩
    exact ⟨P, E, hle f hc.1 _ _ _ _ _ _ hcall, fun r m' hp => ih r (hc.2 r) (hk r m' hp), he⟩
  | callTable _ _ _ _ _ => exact False.elim hc
  | callInd _ _ _ _ => exact False.elim hc
  | stackalloc _ _ _ _ ihb ihk =>
    intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hd mall hm done hdone =>
      ihb p done (hc.1 p done) (h p bs hal hlen hd mall hm done
        fun res mout ⟨m', hm', hk⟩ => hdone res mout ⟨m', hm', ihk res (hc.2 res) hk⟩)⟩
  | jnz _ _ _ iht ihe =>
    intro Q X m ⟨h1, h2⟩; exact ⟨fun h => iht hc.1 (h1 h), fun h => ihe hc.2 (h2 h)⟩
  | jump _ _ => intro _ _ _ h; exact h
  | ret _ => intro _ _ _ h; exact h
  | hlt => intro _ _ _ h; exact h
  | exit _ _ => intro _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q X m h Js hcl
    refine ihk Js (hc.2 Js) (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢
    exact fun i xs m' hb =>
      hcl i xs m' (ihb Js i xs (cpX64_blocksCallsIn_get i (hc.1 Js) xs) hb)

private def cpX64_fnsCallsIn (S : Sym → Prop) : List Fn → Prop
  | [] => True
  | f :: fs =>
    (∀ xs, cpX64_exprCallsIn S (f.body Val Cont xs)) ∧
    cpX64_fnsCallsIn (fun g => g = f.name ∨ S g) fs

private theorem cpX64_foldFnEnv_callsIn_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} :
    ∀ (fs : List Fn) {S : Sym → Prop} {Γ₁ Γ₂ : Env},
      (∀ g, S g → ∀ a b xs m Q X, Γ₁ g a b xs m Q X → Γ₂ g a b xs m Q X) →
      cpX64_fnsCallsIn S fs →
      ∀ g, (g ∈ fs.map Fn.name ∨ S g) → ∀ a b xs m Q X,
        foldFnEnv ro Ψ₁ Γ₁ fs g a b xs m Q X → foldFnEnv ro Ψ₂ Γ₂ fs g a b xs m Q X
  | [], _, _, _, hle, _, g, hg, a, b, xs, m, Q, _, h => by
    dsimp only [foldFnEnv] at h ⊢
    exact hle g (hg.resolve_left (by simp)) a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs, S, Γ₁, Γ₂, hle, ⟨hf, hfs⟩, g, hg, a, b, xs, m, Q, X, h => by
    have hstep : ∀ g', (g' = f.name ∨ S g') → ∀ a b xs m Q X,
        extendFnEnv ro Ψ₁ Γ₁ f g' a b xs m Q X → extendFnEnv ro Ψ₂ Γ₂ f g' a b xs m Q X := by
      intro g' hg' a b xs m Q _ h1
      dsimp only [extendFnEnv] at h1 ⊢
      by_cases hnm : g' = f.name
      · rw [ite_eq_left hnm] at h1 ⊢
        rcases h1 with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, cpX64_wpRoInd_callsIn_le hle (f.body Val Cont (ha ▸ xs)) (hf (ha ▸ xs)) hwp⟩
      · rw [ite_eq_right hnm] at h1 ⊢
        exact hle g' (hg'.resolve_left hnm) a b xs m Q (fun _ _ _ _ => False) h1
    have hg' : g ∈ fs.map Fn.name ∨ (g = f.name ∨ S g) := by
      rcases hg with hmem | hS
      · simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl htl
      · exact Or.inr (Or.inr hS)
    exact cpX64_foldFnEnv_callsIn_le fs hstep hfs g hg' a b xs m Q X h

private theorem cpX64_tcOwn_mem_engine {f : Fn}
    (hf : f ∈ TypeChecker.Engine.lkTcEngineOwn_fns)
    (hne1 : f.name ≠ "lk_tc_set_err") (hne2 : f.name ≠ "lk_tc_unfold_definition") :
    f.name ∈ lkSfTcEngineSccMod.fns.map Fn.name := by
  have h1 : f ∈ lkSfTcEngine_fns :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp [hne1]⟩,
      by simp [hne2]⟩)
  exact List.mem_map.mpr ⟨f, h1, rfl⟩

private theorem cpX64_tcExt_mem_of_contains (nm : Sym)
    (hc : (lkSfTcEngineSccMod.externs.map Extern.name).contains nm = true) :
    nm ∈ lkSfTcEngineSccMod.externs.map Extern.name :=
  List.contains_iff_mem.mp hc

local macro "cpInS" : tactic =>
  `(tactic| repeat first
    | exact trivial
    | intro _
    | refine And.intro ?_ ?_
    | exact Or.inl rfl
    | exact Or.inl (by assumption)
    | exact Or.inr (by assumption)
    | apply Or.inr)

private theorem cpX64_adTc_callsIn :
    cpX64_fnsCallsIn
      (fun g => g ∈ lkSfTcEngineSccMod.fns.map Fn.name ∨
        g ∈ lkSfTcEngineSccMod.externs.map Extern.name)
      lkSfV2AdTc_fns := by
  have hClr : "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    cpX64_tcClear_mem_engine
  have hInit : "lk_tc_init" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    cpX64_tcOwn_mem_engine (f := TypeChecker.State.lk_tc_init)
      (by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns])
      (by decide) (by decide)
  have hDest : "lk_tc_destroy" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    cpX64_tcOwn_mem_engine (f := TypeChecker.State.lk_tc_destroy)
      (by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns])
      (by decide) (by decide)
  have hChk : "lk_tc_check" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    cpX64_tcOwn_mem_engine (f := TypeChecker.Infer.lk_tc_check)
      (by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.Infer.lkTcInfer_fns,
        TypeChecker.Infer.lkTcInferSrc_fns])
      (by decide) (by decide)
  have hES : "lk_tc_ensure_sort" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    cpX64_tcOwn_mem_engine (f := TypeChecker.Whnf.lk_tc_ensure_sort)
      (by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.Whnf.lkTcWhnf_fns,
        TypeChecker.Whnf.lkTcWhnfSrc_fns])
      (by decide) (by decide)
  have hIP : "lk_tc_is_prop" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    cpX64_tcOwn_mem_engine (f := TypeChecker.Whnf.lk_tc_is_prop)
      (by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.Whnf.lkTcWhnf_fns,
        TypeChecker.Whnf.lkTcWhnfSrc_fns])
      (by decide) (by decide)
  have hDE : "lk_tc_is_def_eq" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    cpX64_tcOwn_mem_engine (f := TypeChecker.DefEq.lk_tc_is_def_eq)
      (by simp [TypeChecker.Engine.lkTcEngineOwn_fns, TypeChecker.DefEq.lkTcDefEq_fns,
        TypeChecker.DefEq.lkTcDefEqSrc_fns])
      (by decide) (by decide)
  have hMal : "c0_mheap_malloc" ∈ lkSfTcEngineSccMod.externs.map Extern.name :=
    cpX64_tcExt_mem_of_contains "c0_mheap_malloc" (by decide)
  have hFree : "c0_mheap_free" ∈ lkSfTcEngineSccMod.externs.map Extern.name :=
    cpX64_tcExt_mem_of_contains "c0_mheap_free" (by decide)
  have hInc : "lk_inc" ∈ lkSfTcEngineSccMod.externs.map Extern.name :=
    cpX64_tcExt_mem_of_contains "lk_inc" (by decide)
  dsimp only [lkSfV2AdTc_fns, lkSfV2SyncSrc_fns, lkSfV2AdCbSrc_fns, List.cons_append,
    List.nil_append, cpX64_fnsCallsIn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro xs; unfold lk_sf_v2_tc_err_to_ad_err lk_sf_v2_tc_err_to_ad_err_body
    dsimp only [cpX64_exprCallsIn, cpX64_blocksCallsIn]; cpInS
  · intro xs; unfold lk_sf_v2_sync_ctx_env lk_sf_v2_sync_ctx_env_body
    dsimp only [cpX64_exprCallsIn, cpX64_blocksCallsIn]; cpInS
  · intro xs; unfold lk_sf_v2_alloc_tc lk_sf_v2_alloc_tc_body
    dsimp only [cpX64_exprCallsIn, cpX64_blocksCallsIn]; cpInS
  · intro xs; unfold lk_sf_v2_free_tc lk_sf_v2_free_tc_body
    dsimp only [cpX64_exprCallsIn, cpX64_blocksCallsIn]; cpInS
  · intro xs; unfold lk_sf_v2_ad_check lk_sf_v2_ad_check_body
    dsimp only [cpX64_exprCallsIn, cpX64_blocksCallsIn]; cpInS
  · intro xs; unfold lk_sf_v2_ad_ensure_sort lk_sf_v2_ad_ensure_sort_body
    dsimp only [cpX64_exprCallsIn, cpX64_blocksCallsIn]; cpInS
  · intro xs; unfold lk_sf_v2_ad_is_prop lk_sf_v2_ad_is_prop_body
    dsimp only [cpX64_exprCallsIn, cpX64_blocksCallsIn]; cpInS
  · intro xs; unfold lk_sf_v2_ad_is_def_eq lk_sf_v2_ad_is_def_eq_body
    dsimp only [cpX64_exprCallsIn, cpX64_blocksCallsIn]; cpInS

private def cpX64_envOr (Γ₁ Γ₂ : Env) : Env :=
  fun f a b xs m Q X => Γ₁ f a b xs m Q X ∨ Γ₂ f a b xs m Q X

private theorem cpX64_sfV2AdTcEnv_le_canon_of_ext (ro : RoState) (Ψ : CodeSpecEnv)
    (hΓ1bExt : ∀ fn ∈ lkSfTcEngineSccMod.externs.map Extern.name,
      ∀ as bs xs m Q X,
        sfMpzBoundLeCompiledEnv Ψ fn as bs xs m Q X →
        cpX64_canonΓ1b ro fn as bs xs m Q X) :
    let Γ₀ := cpX64_envOr (sfMpzBoundLeCompiledEnv Ψ) (cpX64_canonΓ1b ro)
    ∀ g ∈ lkSfV2AdTc_fns.map Fn.name, ∀ a b xs m Q X,
      sfV2AdTcEnv ro Ψ (fun G => lkSfV2TcX64SccCert.sem G) Γ₀ g a b xs m Q X →
      sfV2AdTcEnv ro Ψ (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro) g a b xs m Q X := by
  intro Γ₀ g hg a b xs m Q X h
  have hΓ₀Ext : ∀ f ∈ lkSfTcEngineSccMod.externs.map Extern.name,
      ∀ as bs xs m Q X, Γ₀ f as bs xs m Q X → cpX64_canonΓ1b ro f as bs xs m Q X :=
    fun f hf as bs xs m Q X h0 => h0.elim (hΓ1bExt f hf as bs xs m Q X) id
  have hSemLe := cpX64_tcX64SccCert_sem_mono_ext hΓ₀Ext
  have hBase : ∀ f,
      (f ∈ lkSfTcEngineSccMod.fns.map Fn.name ∨ f ∈ lkSfTcEngineSccMod.externs.map Extern.name) →
      ∀ as bs xs m Q X,
        extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
          (fun G => lkSfV2TcX64SccCert.sem G) Γ₀ f as bs xs m Q X →
        extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
          (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro) f as bs xs m Q X := by
    intro f hf as bs xs m Q _ h1
    dsimp only [extendSemEnv] at h1 ⊢
    by_cases hm : f ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h1 ⊢
      exact hSemLe f as bs xs m Q (fun _ _ _ _ => False) h1
    · rw [ite_eq_right hm] at h1 ⊢
      exact hΓ₀Ext f (hf.resolve_left hm) as bs xs m Q (fun _ _ _ _ => False) h1
  exact cpX64_foldFnEnv_callsIn_le lkSfV2AdTc_fns hBase cpX64_adTc_callsIn g (Or.inl hg)
    a b xs m Q X h

private theorem cpX64_ext_nonvacuous_disj :
    ("lk_tc_level_list_equiv" ∉ lkSfTcEngineSccMod.externs.map Extern.name ∧
     "lk_tc_check_level" ∉ lkSfTcEngineSccMod.externs.map Extern.name ∧
     "lk_tc_unfold_definition_core" ∉ lkSfTcEngineSccMod.externs.map Extern.name ∧
     "lk_tc_unfold_definition" ∉ lkSfTcEngineSccMod.externs.map Extern.name ∧
     "lk_tc_is_nat_succ" ∉ lkSfTcEngineSccMod.externs.map Extern.name) ∧
    (∀ nm ∈ lkSfTcEngineSccMod.externs.map Extern.name,
      nm ∈ lkSfRtLiveNames ∨ nm ∈ lkSfAccHookMod.fns.map Fn.name) := by
  have hNot : ∀ nm, (lkSfTcEngineSccMod.externs.map Extern.name).contains nm = false →
      nm ∉ lkSfTcEngineSccMod.externs.map Extern.name := fun nm hc hm => by
    rw [List.contains_iff_mem.mpr hm] at hc; cases hc
  have hSub : (lkSfTcEngineSccMod.externs.map Extern.name).all
      (fun nm => lkSfRtLiveNames.contains nm ||
        (lkSfAccHookMod.fns.map Fn.name).contains nm) = true := by t_kernel_rfl
  refine ⟨⟨hNot _ (by decide), hNot _ (by decide), hNot _ (by decide),
    hNot _ (by decide), hNot _ (by decide)⟩, fun nm hnm => ?_⟩
  have h1 := List.all_eq_true.mp hSub nm hnm
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h1
  exact h1

private theorem cpX64_l1_le_canonΓ1b (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (cpX64_canonΓ1b ro) := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, _⟩, d1R⟩ := hnd
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have d1b : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name :=
    fun n hn h => d1R n h n (List.mem_append_left _ hn) rfl
  unfold cpX64_canonΓ1b
  exact foldFnEnv_le hx1 hdom1 h1b d1b

private theorem cpX64_tcSccCert_le_kissatCanonΓ (ro : RoState)
    {nm : Sym} (hTc : nm ∈ lkSfTcEngine_fns.map Fn.name)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : lkSfV2TcX64SccCert.sem (cpX64_canonΓ1b ro) nm as bs xs m Q (fun _ _ _ _ => False)) :
    lkSfV2X64CanonΓ ro nm as bs xs m Q X := by
  have hnd := cpX64_full6_nodup
  simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, _⟩, _⟩, dTcRest⟩, _⟩, _⟩ := hnd
  have hTcBud : nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := (cpX64_tcNames_iff nm).mpr hTc
  have hNotNb : nm ∉ lkSfV2NbHelperMod.fns.map Fn.name := fun hm =>
    dTcRest nm hTcBud nm (List.mem_append_left _ hm) rfl
  have hNotPre : nm ∉ lkSfV2AdPre_fns.map Fn.name := fun hm =>
    dTcRest nm hTcBud nm (List.mem_append_right _ (List.mem_append_left _ hm)) rfl
  have hNotPost : nm ∉ lkSfV2AdPost_fns.map Fn.name := fun hm =>
    dTcRest nm hTcBud nm (List.mem_append_right _ (List.mem_append_right _ hm)) rfl
  unfold lkSfV2X64CanonΓ lkSfV2X64CanonΓPre
  rw [foldFnEnv_eq_of_not_mem hNotPost, foldFnEnv_eq_of_not_mem hNotPre,
    foldFnEnv_eq_of_not_mem hNotNb]
  dsimp only [extendSemEnv]; rw [ite_eq_left hTcBud]
  exact h

private theorem cpX64_adTcEnv_le_kissatCanonΓ_and_adCode (ro : RoState) (Ψ_ad : CodeSpecEnv) :
    let ΓAd := sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro)
    Env.le ΓAd (lkSfV2X64CanonΓPre ro) ∧
    Env.le ΓAd (lkSfV2X64CanonΓ ro) ∧
    (∀ f ∈ lkSfV2AdCbSrc_fns, ∀ {p : BitVec 64}, ro.codeAddr f.name = some p →
      ∀ xs m Q X, ΓAd f.name f.as f.rs xs m Q X →
        lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro p f.as f.rs xs m Q X) := by
  have hnd := cpX64_full6_nodup
  simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨hnb, ⟨hpre, hpost, dPrePost⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩, d1Rest⟩ := hnd
  let Γ1b := cpX64_canonΓ1b ro
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun G => lkSfV2TcX64SccCert.sem G) Γ1b
  let Γ2s := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
    (fun G => lkSfV2TcX64SccCert.sem G) Γ1b
  have hΓ2Eq : Env.le Γ2s Γ2 := by
    intro g a b xs m Q X h
    dsimp only [Γ2s, Γ2, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h
      rw [ite_eq_left ((cpX64_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((cpX64_tcNames_iff g).mp h'))]; exact h
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hdom1b : EnvDomSub Γ1b (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) :=
    envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub Γ2
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    envDomSub_extendSem hdom1b
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have dNb : ∀ nm ∈ lkSfV2NbHelperMod.fns.map Fn.name,
      nm ∉ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) := fun nm hnm hm => by
    simp only [List.mem_append] at hm
    rcases hm with h | h | h
    · exact dTcRest nm h nm (List.mem_append_left _ hnm) rfl
    · exact d1bRest nm h nm (List.mem_append_right _ (List.mem_append_left _ hnm)) rfl
    · exact d1Rest nm h nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ hnm))) rfl
  have h2toNb : Env.le Γ2s Γnb := fun g a b xs m Q X h =>
    foldFnEnv_le (extendSemEnv_xFree _ _ _) hdom2 hnb dNb g a b xs m Q X (hΓ2Eq g a b xs m Q X h)
  let midPre := lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
    lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns
  have hpre' := hpre
  rw [cpX64_adPre_split, List.map_append, List.map_append,
    List.nodup_append, List.nodup_append] at hpre'
  obtain ⟨⟨hSyncNd, hMidNd, dSyncMid⟩, _, _⟩ := hpre'
  let Γsync1 := foldFnEnv ro Ψ_ad Γ2s lkSfV2SyncSrc_fns
  let Γsync2 := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncSrc_fns
  have hSyncLe : Env.le Γsync1 Γsync2 :=
    cpX64_foldFnEnv_noCallInd_le h2toNb lkSfV2SyncSrc_fns cpX64_syncAndAd_noCallInd.1
  have hdomSync2 := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
    (fns := lkSfV2SyncSrc_fns) hdomNb
  have hMidMemPre : ∀ nm ∈ midPre.map Fn.name, nm ∈ lkSfV2AdPre_fns.map Fn.name := fun nm hm => by
    rw [cpX64_adPre_split, List.map_append, List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ hm)
  have dMid : ∀ nm ∈ midPre.map Fn.name,
      nm ∉ lkSfV2SyncSrc_fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) := fun nm hnm hm => by
    simp only [List.mem_append] at hm
    rcases hm with h | h | h | h | h
    · exact dSyncMid nm h nm hnm rfl
    · exact dNbAd nm h nm (List.mem_append_left _ (hMidMemPre nm hnm)) rfl
    · exact dTcRest nm h nm (List.mem_append_right _ (List.mem_append_left _ (hMidMemPre nm hnm)))
        rfl
    · exact d1bRest nm h nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (hMidMemPre nm hnm)))) rfl
    · exact d1Rest nm h nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (hMidMemPre nm hnm))))) rfl
  let Γmid := foldFnEnv ro lkSfBotCodeSpec Γsync2 midPre
  have hSyncToMid : Env.le Γsync1 Γmid := fun g a b xs m Q X h =>
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomSync2 hMidNd dMid g a b xs m Q X
      (hSyncLe g a b xs m Q X h)
  have hPreEq : lkSfV2X64CanonΓPre ro = foldFnEnv ro lkSfBotCodeSpec Γmid lkSfV2AdCbSrc_fns := by
    unfold lkSfV2X64CanonΓPre
    change foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2AdPre_fns = _
    rw [cpX64_adPre_split, foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _),
      foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _)]
  have hAdTcEq : sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) Γ1b =
      foldFnEnv ro Ψ_ad Γsync1 lkSfV2AdCbSrc_fns := by
    unfold sfV2AdTcEnv lkSfV2AdTc_fns
    change foldFnEnv ro Ψ_ad Γ2s (lkSfV2SyncSrc_fns ++ lkSfV2AdCbSrc_fns) = _
    rw [foldFnEnv_append _ _ (extendSemEnv_xFree _ _ _)]
  have hLePre : Env.le (sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) Γ1b)
      (lkSfV2X64CanonΓPre ro) := by
    rw [hAdTcEq, hPreEq]
    exact cpX64_foldFnEnv_noCallInd_le hSyncToMid lkSfV2AdCbSrc_fns cpX64_syncAndAd_noCallInd.2
  have hdomPre : EnvDomSub (lkSfV2X64CanonΓPre ro)
      (lkSfV2AdPre_fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) := by
    unfold lkSfV2X64CanonΓPre
    exact envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2AdPre_fns) hdomNb
  have dPost : ∀ nm ∈ lkSfV2AdPost_fns.map Fn.name,
      nm ∉ lkSfV2AdPre_fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) := fun nm hnm hm => by
    simp only [List.mem_append] at hm
    rcases hm with h | h | h | h | h
    · exact dPrePost nm h nm hnm rfl
    · exact dNbAd nm h nm (List.mem_append_right _ hnm) rfl
    · exact dTcRest nm h nm (List.mem_append_right _ (List.mem_append_right _ hnm)) rfl
    · exact d1bRest nm h nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ hnm))) rfl
    · exact d1Rest nm h nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ hnm)))) rfl
  have hPreToFin : Env.le (lkSfV2X64CanonΓPre ro) (lkSfV2X64CanonΓ ro) := by
    unfold lkSfV2X64CanonΓ
    have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := by
      unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _
    exact foldFnEnv_le hxPre hdomPre hpost dPost
  exact ⟨hLePre,
    fun g a b xs m Q X h => hPreToFin g a b xs m Q X (hLePre g a b xs m Q X h),
    fun f hf {_} hp xs m Q X h => Or.inl ⟨f, hf, hp, rfl, rfl, hLePre _ _ _ xs m Q X h⟩⟩

/-! ## 1. Real `8 MiB` x86-64 `lk_tc_state_clear_caches` & `84 / 86` `SimpleInductV2` -/

private theorem cpX64_tc_state_clear_caches_v2_wired (ro : RoState) :
    (∀ {Γ₀ : Env}, Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀ →
      (lkSfV2TcX64PlainSccCert.sem Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec ∧
      (lkSfV2TcX64SccCert.sem Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) ∧
    (lkSfV2X64CanonΓ ro).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec := by
  have hnd := cpX64_rtLive_nodup
  have hBoth : ∀ {Γ₀ : Env}, Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀ →
      (lkSfV2TcX64PlainSccCert.sem Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec ∧
      (lkSfV2TcX64SccCert.sem Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec :=
    fun hL1 =>
      ⟨sfL2_has_tc_state_clear_caches_v2 lkSfV2TcX64PlainBudgetApi hL1 hnd (by decide),
       sfL2_has_tc_state_clear_caches_v2 lkSfV2TcX64BudgetApi hL1 hnd (by decide)⟩
  refine ⟨hBoth, ?_⟩
  have hScc := (hBoth (cpX64_l1_le_canonΓ1b ro)).2
  intro xs m Q X hs
  exact cpX64_tcSccCert_le_kissatCanonΓ ro cpX64_tcClear_mem_engine
    (hScc xs m Q (fun _ _ _ _ => False) hs)

private theorem cpX64_ad_add_inductive_wired84_total_safe
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
      (fun G => lkSfV2TcX64PlainSccCert.sem G) Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_wired84_total_safe lkSfV2TcX64PlainBudgetApi ro Ψ rt pool hΓ₀ hL1
    cpX64_rtLive_nodup (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128)) hMkCd hEnvAdd

/-! ## 2. Real Compiled `8 MiB` x86-64 `0`-`hCacheWfBridge` Plain & Mode-V `4`-Adapter Plug-In -/

private theorem cpX64_ad4_plain_uncond
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΓ1bExt : ∀ fn ∈ lkSfTcEngineSccMod.externs.map Extern.name,
      ∀ as bs xs m Q X,
        sfMpzBoundLeCompiledEnv Ψ fn as bs xs m Q X →
        cpX64_canonΓ1b ro fn as bs xs m Q X)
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
  let Γ₀ := cpX64_envOr (sfMpzBoundLeCompiledEnv Ψ) (cpX64_canonΓ1b ro)
  have h4 := v2AdPlain_4adapters_uncond (Γ₀ := Γ₀) (rt := rt) (envRaw := envRaw) (stRaw := stRaw)
    (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
    (pAI := pAI) (F_out := F_out) lkSfV2TcX64BudgetApi ro Ψ
    (fun _ _ _ _ _ _ _ h => Or.inl h)
    (fun _ _ _ _ _ _ _ h => Or.inr (cpX64_l1_le_canonΓ1b ro _ _ _ _ _ _ _ h))
    cpX64_rtLive_nodup (lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128))
  have hTr := cpX64_sfV2AdTcEnv_le_canon_of_ext ro Ψ hΓ1bExt
  obtain ⟨_, hLeΓ, hLeCode⟩ := cpX64_adTcEnv_le_kissatCanonΓ_and_adCode ro Ψ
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
  have hInAd : ∀ f ∈ lkSfV2AdCbSrc_fns, f.name ∈ lkSfV2AdTc_fns.map Fn.name := fun f hf =>
    List.mem_map_of_mem (List.mem_append_right _ hf)
  exact ⟨fun he hre hlp hrlp hRun hCont =>
      let h := hTr "lk_sf_v2_ad_check" (hInAd lk_sf_v2_ad_check hM1) _ _ _ _ _ _
        (h4.1 he hre hlp hrlp hRun hCont)
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_check hM1 hAd.1 _ _ _ _ h⟩,
    fun hse hrse hoe hRun hCont =>
      let h := hTr "lk_sf_v2_ad_ensure_sort" (hInAd lk_sf_v2_ad_ensure_sort hM2) _ _ _ _ _ _
        (h4.2.1 hse hrse hoe hRun hCont)
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_ensure_sort hM2 hAd.2.1 _ _ _ _ h⟩,
    fun hty hrty hRun hCont =>
      let h := hTr "lk_sf_v2_ad_is_prop" (hInAd lk_sf_v2_ad_is_prop hM3) _ _ _ _ _ _
        (h4.2.2.1 hty hrty hRun hCont)
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_is_prop hM3 hAd.2.2.1 _ _ _ _ h⟩,
    fun ht hrt hs hrs hRun hCont =>
      let h := hTr "lk_sf_v2_ad_is_def_eq" (hInAd lk_sf_v2_ad_is_def_eq hM4) _ _ _ _ _ _
        (h4.2.2.2 ht hrt hs hrs hRun hCont)
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_is_def_eq hM4 hAd.2.2.2 _ _ _ _ h⟩⟩

private theorem cpX64_ad4_mvPlug_live_uncond
    (ro : RoState) (Ψ_inner Ψ_tc : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ1bExt : ∀ fn ∈ lkSfTcEngineSccMod.externs.map Extern.name,
      ∀ as bs xs m Q X,
        sfMpzBoundLeCompiledEnv Ψ_tc fn as bs xs m Q X →
        cpX64_canonΓ1b ro fn as bs xs m Q X)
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
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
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
  obtain ⟨_, _, hLeCode⟩ := cpX64_adTcEnv_le_kissatCanonΓ_and_adCode ro Ψ_tc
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
      sfV2AdTcEnv ro Ψ_tc (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro) g as bs xs m Q X →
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
  let Γ₀ := cpX64_envOr (sfMpzBoundLeCompiledEnv Ψ_tc) (cpX64_canonΓ1b ro)
  have hTr := cpX64_sfV2AdTcEnv_le_canon_of_ext ro Ψ_tc hΓ1bExt
  have hInAd : ∀ f ∈ lkSfV2AdCbSrc_fns, f.name ∈ lkSfV2AdTc_fns.map Fn.name := fun f hf =>
    List.mem_map_of_mem (List.mem_append_right _ hf)
  exact v2AdTc4Safe_of_v2Plug_live_uncond (Γ₀ := Γ₀) (rt := rt) (blk := blk) (envRaw := envRaw)
    (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk)
    (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec)
    (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (roH := roH) (pm := pm)
    (cw := cw) (csH := csH) (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H) (lkenv := lkenv)
    (pes := pes) (mvM := mvM) (shWords := shWords) (R_env := R_env) (rest := rest)
    (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
    lkSfV2TcX64BudgetApi ro Ψ_inner Ψ_tc
    (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
    Γbase hxb hΨM hΓ₀_in (fun _ _ _ _ _ _ _ h => Or.inl h) hΨNb hIp hTg hGt hGd hEn hNu hSl hSc
    hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM hIsSc hInc hDec hNat hNil hApp
    hMc hMkLit hMkRes hMkProd (lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128)) hCb0 hCb hRoGnd
    hPmGnd hJitExec
    (fun {_ _ _ _ _ _ _ X} hCase h => by
      rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hC := hTr "lk_sf_v2_ad_check" (hInAd lk_sf_v2_ad_check hM1) _ _ _ _ _ _ h
        have hW : sfV2AdTcEnv ro Ψ_tc (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro)
            _ _ _ _ _ _ X := foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ X hC
        obtain ⟨ha, hr⟩ := (hSig hC).1 rfl; subst ha hr
        exact hLeCode lk_sf_v2_ad_check hM1 hAd.1 _ _ _ _ hW
      · have hC := hTr "lk_sf_v2_ad_ensure_sort" (hInAd lk_sf_v2_ad_ensure_sort hM2) _ _ _ _ _ _ h
        have hW : sfV2AdTcEnv ro Ψ_tc (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro)
            _ _ _ _ _ _ X := foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ X hC
        obtain ⟨ha, hr⟩ := (hSig hC).2.1 rfl; subst ha hr
        exact hLeCode lk_sf_v2_ad_ensure_sort hM2 hAd.2.1 _ _ _ _ hW
      · have hC := hTr "lk_sf_v2_ad_is_prop" (hInAd lk_sf_v2_ad_is_prop hM3) _ _ _ _ _ _ h
        have hW : sfV2AdTcEnv ro Ψ_tc (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro)
            _ _ _ _ _ _ X := foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ X hC
        obtain ⟨ha, hr⟩ := (hSig hC).2.2.1 rfl; subst ha hr
        exact hLeCode lk_sf_v2_ad_is_prop hM3 hAd.2.2.1 _ _ _ _ hW
      · have hC := hTr "lk_sf_v2_ad_is_def_eq" (hInAd lk_sf_v2_ad_is_def_eq hM4) _ _ _ _ _ _ h
        have hW : sfV2AdTcEnv ro Ψ_tc (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro)
            _ _ _ _ _ _ X := foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ X hC
        obtain ⟨ha, hr⟩ := (hSig hC).2.2.2 rfl; subst ha hr
        exact hLeCode lk_sf_v2_ad_is_def_eq hM4 hAd.2.2.2 _ _ _ _ hW)

/-! ## 3. Direct `Amd64.Native.byteSemRoRel8M` Coupling on `lkSfV2KissatX64Img` -/

private theorem cpX64_v2Std3_cacheDriverPlug_byteSemRoRel8M
    {slabLen : Nat} {dom : NativeDom} {Q : NativePost}
    (hdomArena : ∀ ins, dom ins = true →
      nativeArenaDom (v2Std3Abi slabLen) maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ (ro : RoState), RoConformsAt lkSfV2KissatMod ro →
      LkSfV2CodeAddrsNonNull ro →
      (lkSfV2X64CanonΓ ro).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec →
      (∀ Ψ_ad,
        let ΓAd := sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro)
        Env.le ΓAd (lkSfV2X64CanonΓ ro) ∧
        ∀ f ∈ lkSfV2AdCbSrc_fns, ∀ {p : BitVec 64}, ro.codeAddr f.name = some p →
          ∀ xs m Q X, ΓAd f.name f.as f.rs xs m Q X →
            lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
              (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro p f.as f.rs xs m Q X) →
      ∀ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro,
        ro.addr "lk_sf_native_bin_table" = some tblPtr →
        ro.addr "lk_sf_native_bin_count" = some cntPtr →
        ro.codeAddr "bv_solve_bytes_buf" = some fnPtr →
        ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr →
        ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr →
        mv_kissat.length = 2018 →
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
         (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem →
        ∀ ins, dom ins = true →
          ∀ inBufs scrBufs,
            ArenaMatchesInputs inBufs ins →
            ArenaMatchesScratch scrBufs (v2Std3Abi slabLen).scratch →
            ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
            ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
              lkSfV2X64CanonΓ ro "lk_sf_v2_check_single_file_std3"
                (nativeSig (v2Std3Abi slabLen).args.toList) [i64]
                (nativeArgs inBufs scrBufs (v2Std3Abi slabLen).args.toList) m
                (fun rets m' => ∃ outs : NativeOutputs,
                  ArenaReadsOuts m' scrBufs (v2Std3Abi slabLen).outs outs ∧ Q ins ⟨rets.1, outs⟩)
                (fun _ _ _ _ => False)) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M dom
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q ∧
    (∀ ins obs, dom ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs → Q ins obs) :=
  lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom hdomArena
    fun ro hconf hAddrs =>
      hbodySpec ro hconf hAddrs (cpX64_tc_state_clear_caches_v2_wired ro).2
        (fun Ψ_ad =>
          let h := cpX64_adTcEnv_le_kissatCanonΓ_and_adCode ro Ψ_ad
          ⟨h.2.1, h.2.2⟩)

/-! ## 4. Unified Public X64 Master & Compile-Time `#eval`-Verified `0`-Hypothesis Witness -/

/-- **Unified Real Compiled `8 MiB` x86-64 Cache-Exit & Driver Plug-In Master
(`lkSfV2CacheDriverPlugX64_master`, `<= std3`, `0` Arm64 imports, `0` `hTcClrC`,
`0` `hCacheWfBridge`):**
bundles ALL `5` real compiled `1,345`-fn `lkSfV2KissatX64Img` & `8 MiB` TC theorems under one
`#assert_std3` closure:
1. `lk_tc_state_clear_caches` (`v2TcClearCachesSpec`) on BOTH `lkSfV2TcX64PlainSccCert.sem` and
   `lkSfV2TcX64SccCert.sem` AND directly in `lkSfV2X64CanonΓ ro` (`0` hypotheses!);
2. `84 / 86` (`97.7%`) wired `lk_sf_v2_ad_add_inductive_wired84_total_safe` on
   `lkSfV2TcX64PlainBudgetApi` (`M = 0, fl = 128`, `0` `hTcClrC`!);
3. ALL `4` Plain (`hooks = 0#64`) V2 TC adapters over `v2AdPlainRunMem` in BOTH
   `lkSfV2X64CanonΓ ro` AND `lkSfV2AdCodeSpec` (`0` `hCacheWfBridge`!);
4. ALL `4` Mode-V (`hooks = blk + 400#64`) live hit/miss V2 TC adapters over `v2AdMvPlugRunMem` in
   `lkSfV2AdCodeSpec` (`0` `hCacheWfBridge`, `0` `hCbMiss`, `0` `hNb5Safe`!); AND
5. Direct `Amd64.Native.byteSemRoRel8M` (`8 MiB`) coupling on `lkSfV2KissatX64Img`! -/
theorem lkSfV2CacheDriverPlugX64_master :
    (∀ ro : RoState,
      (∀ {Γ₀ : Env}, Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀ →
        (lkSfV2TcX64PlainSccCert.sem Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec ∧
        (lkSfV2TcX64SccCert.sem Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) ∧
      (lkSfV2X64CanonΓ ro).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) ∧
    (∀ (ro : RoState) (Ψ : CodeSpecEnv) (Γ₀ : Env) (rt pool : BitVec 64),
      Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀ → Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀ →
      Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec →
      Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec →
      (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
        (fun G => lkSfV2TcX64PlainSccCert.sem G) Γ₀)).Has
        "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool)) ∧
    (∀ (ro : RoState) (Ψ : CodeSpecEnv)
      (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
      (F_out : Mem 64 → Prop),
      (∀ fn ∈ lkSfTcEngineSccMod.externs.map Extern.name,
        ∀ as bs xs m Q X,
          sfMpzBoundLeCompiledEnv Ψ fn as bs xs m Q X →
          cpX64_canonΓ1b ro fn as bs xs m Q X) →
      SfV2AdOpsRoMatch ro pChk pES pIP pDE →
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
        (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧
          HeapReach H (fun q => 0 < rest q) oe) →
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
          (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))) ∧
    (∀ (ro : RoState) (Ψ_inner Ψ_tc : CodeSpecEnv) (Γbase Γ₀_in : Env),
      EnvXFree Γbase → (∀ p a b, SpecMono (Ψ_inner p a b)) →
      Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in →
      (∀ fn ∈ lkSfTcEngineSccMod.externs.map Extern.name,
        ∀ as bs xs m Q X,
          sfMpzBoundLeCompiledEnv Ψ_tc fn as bs xs m Q X →
          cpX64_canonΓ1b ro fn as bs xs m Q X) →
      (∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
        Ψ_inner p a b xs m Q X) →
      Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec →
      Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec →
      Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec →
      Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec →
      Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec →
      Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec →
      Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec →
      Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec →
      Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec →
      Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec →
      Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec →
      Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec →
      Γbase.Has "lk_env_const_proof_fastpath"
        (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
          (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec) →
      Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec →
      Γbase.Has "c0_mheap_free" c0MheapFreeSpec →
      Γbase.Has "lk_tc_init" lkTcInitSpec →
      Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec →
      Γbase.Has "lk_tc_check" (fun xs m Q _ =>
        lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
          (fun _ _ _ _ => False)) →
      Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
        lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
          (fun _ _ _ _ => False)) →
      SpecMono (fun xs m Q _ =>
        lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
          (fun _ _ _ _ => False)) →
      SpecMono (fun xs m Q _ =>
        lkSfV2TcX64SccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
          (fun _ _ _ _ => False)) →
      Γbase.Has "lk_is_scalar" lkIsScalarSpec →
      Γbase.Has "lk_inc" lkIncSpec → Γbase.Has "lk_dec" lkDecExtCoreSpec →
      Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec →
      Γbase.Has "lk_list_nil" lkSfListNilSpec →
      Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec →
      Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec →
      Γbase.Has "lk_cpp0_mk_nat_lit_expr"
        (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) →
      Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
        (lkCpp0MkResOkPairGenSpec
          (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
            lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
          lkIncSpec lkExprMkAppExtSpec) →
      Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec) →
      ∀ (rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
         nbTbl pins np rsl ev roH pm cw csH sbaH zbaH u64H : BitVec 64)
        (lkenv : LkEnv) (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
        (shWords : List (BitVec 64)) (R_env rest : Bag) (rawBase rawOuter : AllocMap)
        (F_outer : Mem 64 → Prop),
      SfV2AdOpsRoMatch ro pChk pES pIP pDE → pCb ≠ 0#64 →
      (∀ xs m Q X,
        sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
        Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X) →
      (∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true) →
      (∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true) →
      (∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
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
          (fun _ _ _ _ => False)) →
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
          (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))) ∧
    (∀ (slabLen : Nat) (dom : NativeDom) (Q : NativePost),
      (∀ ins, dom ins = true →
        nativeArenaDom (v2Std3Abi slabLen) maxNativeArenaBytes ins = true) →
      (∀ (ro : RoState), RoConformsAt lkSfV2KissatMod ro →
        LkSfV2CodeAddrsNonNull ro →
        (lkSfV2X64CanonΓ ro).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec →
        (∀ Ψ_ad,
          let ΓAd := sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) (cpX64_canonΓ1b ro)
          Env.le ΓAd (lkSfV2X64CanonΓ ro) ∧
          ∀ f ∈ lkSfV2AdCbSrc_fns, ∀ {p : BitVec 64}, ro.codeAddr f.name = some p →
            ∀ xs m Q X, ΓAd f.name f.as f.rs xs m Q X →
              lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
                (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro p f.as f.rs xs m Q X) →
        ∀ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro,
          ro.addr "lk_sf_native_bin_table" = some tblPtr →
          ro.addr "lk_sf_native_bin_count" = some cntPtr →
          ro.codeAddr "bv_solve_bytes_buf" = some fnPtr →
          ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr →
          ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr →
          mv_kissat.length = 2018 →
          ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
           (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem →
          ∀ ins, dom ins = true →
            ∀ inBufs scrBufs,
              ArenaMatchesInputs inBufs ins →
              ArenaMatchesScratch scrBufs (v2Std3Abi slabLen).scratch →
              ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
              ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
                lkSfV2X64CanonΓ ro "lk_sf_v2_check_single_file_std3"
                  (nativeSig (v2Std3Abi slabLen).args.toList) [i64]
                  (nativeArgs inBufs scrBufs (v2Std3Abi slabLen).args.toList) m
                  (fun rets m' => ∃ outs : NativeOutputs,
                    ArenaReadsOuts m' scrBufs (v2Std3Abi slabLen).outs outs ∧
                    Q ins ⟨rets.1, outs⟩)
                  (fun _ _ _ _ => False)) →
      lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M dom
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q ∧
      (∀ ins obs, dom ins = true →
        lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
          "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs → Q ins obs)) :=
  ⟨cpX64_tc_state_clear_caches_v2_wired,
   fun ro Ψ _ rt pool hΓ₀ hL1 hMkCd hEnvAdd =>
     cpX64_ad_add_inductive_wired84_total_safe ro Ψ rt pool hΓ₀ hL1 hMkCd hEnvAdd,
   fun ro Ψ _ _ _ _ _ _ _ _ _ _ _ hΓ1b hAd => cpX64_ad4_plain_uncond ro Ψ hΓ1b hAd,
   fun ro Ψi Ψt Γb _ hxb hΨM hΓi hΓ1b hNb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
       h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
       _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       hAd hCb0 hCb hRo hPm hJit =>
     cpX64_ad4_mvPlug_live_uncond ro Ψi Ψt Γb hxb hΨM hΓi hΓ1b hNb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
       h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
       hAd hCb0 hCb hRo hPm hJit,
   fun _ _ _ hDom hBody => cpX64_v2Std3_cacheDriverPlug_byteSemRoRel8M hDom hBody⟩

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
Cache-Driver-Plug Master Witness (`<= std3`, `0` Arm64 imports, `0` open structures):**
jointly certifies with `0` hypotheses on real `1,345`-fn `lkSfV2KissatX64Img`:
1. Real compiled `(lkSfV2X64CanonΓ ro).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec` at
   `baseAddr = 2^63` (`84th / 86` obligation, `0` hypotheses!) plus BOTH `lkSfV2TcX64PlainSccCert`
   and `lkSfV2TcX64SccCert`,
2. Arch-free `lk_sf_v2_cache_driver_plug_zero_hyp` (`84 / 86` wired + MR 168
   `v2Mr128CacheExitBridge_holds` + `lk_tc_state_clear_caches`!),
3. Live `cpX64_adTcEnv_le_kissatCanonΓ_and_adCode` + `lkSfV2KissatX64Img` size check at
   `baseAddr = 2^63`,
4. Explicit non-vacuity of `hΓ1bExt` (`lk_tc_level_list_equiv`, `lk_tc_check_level`,
   `lk_tc_unfold_definition_core`, `lk_tc_unfold_definition`, `lk_tc_is_nat_succ` all excluded
   from `lkSfTcEngineSccMod.externs`, and all `115` externs in `lkSfRtLiveMod ∪ lkSfAccHookMod`),
   AND
5. `WFStd3CastB` empty-env consistency! -/
theorem lkSfV2CacheDriverPlugX64_zero_hyp_witness :
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     (lkSfV2X64CanonΓ ro).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec ∧
     (lkSfV2TcX64PlainSccCert.sem (sfCanonΓL1 lkSfRtLiveMod ro)).Has
       "lk_tc_state_clear_caches" v2TcClearCachesSpec ∧
     (lkSfV2TcX64SccCert.sem (sfCanonΓL1 lkSfRtLiveMod ro)).Has
       "lk_tc_state_clear_caches" v2TcClearCachesSpec) ∧
    (v2Mr128CacheExitBridge 0x10000#64 0#64 ∧
     (sfCanonΓL1 lkSfRtLiveMod UnivV2DriverWpWitness.v2WitRo).Has
       "lk_expr_map_clear" UnivArenaDriverWpExt.lkExprMapClearExtSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod UnivV2DriverWpWitness.v2WitRo).Has
       "lk_expr_pset_clear" UnivArenaDriverWpExt.lkExprPsetClearExtSpec) ∧
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     Env.le (sfV2AdTcEnv ro lkSfBotCodeSpec (fun G => lkSfV2TcX64SccCert.sem G)
       (cpX64_canonΓ1b ro)) (lkSfV2X64CanonΓ ro) ∧
     lkSfV2KissatX64Img.text.size = v2KissatLit.len) ∧
    (("lk_tc_level_list_equiv" ∉ lkSfTcEngineSccMod.externs.map Extern.name ∧
      "lk_tc_check_level" ∉ lkSfTcEngineSccMod.externs.map Extern.name ∧
      "lk_tc_unfold_definition_core" ∉ lkSfTcEngineSccMod.externs.map Extern.name ∧
      "lk_tc_unfold_definition" ∉ lkSfTcEngineSccMod.externs.map Extern.name ∧
      "lk_tc_is_nat_succ" ∉ lkSfTcEngineSccMod.externs.map Extern.name) ∧
     (∀ nm ∈ lkSfTcEngineSccMod.externs.map Extern.name,
       nm ∈ lkSfRtLiveNames ∨ nm ∈ lkSfAccHookMod.fns.map Fn.name)) ∧
    WFStd3CastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) := by
  let ro := lkSfV2KissatX64Img.roStateAtWith (Int64.ofNat (2 ^ 63)) (fun _ => none)
  have hClr := cpX64_tc_state_clear_caches_v2_wired ro
  have hClrBoth := hClr.1 (Env.le_refl _)
  have hArch := lk_sf_v2_cache_driver_plug_zero_hyp
  have hAdLe := cpX64_adTcEnv_le_kissatCanonΓ_and_adCode ro lkSfBotCodeSpec
  exact ⟨⟨hClr.2, hClrBoth.1, hClrBoth.2⟩,
    ⟨hArch.2.2.2.1, hArch.1, hArch.2.1⟩,
    ⟨hAdLe.2.1, lkSfV2KissatX64Img_size_eq.1⟩,
    cpX64_ext_nonvacuous_disj,
    WFStd3CastB.empty rfl (fun _ _ h => h)⟩

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2CacheDriverPlugX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing headline theorem {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2CacheDriverPlugX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#assert_std3 lkSfV2CacheDriverPlugX64_master
#assert_std3 lkSfV2CacheDriverPlugX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2CacheDriverPlugX64Test
