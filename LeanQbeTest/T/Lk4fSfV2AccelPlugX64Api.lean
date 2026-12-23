/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugWitness
public import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 Live `lk_sf_v2_accel_cb` Total Memory Safety API (`Lk4fSfV2AccelPlugX64Api`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), `<= std3`, `100%` direct `#assert_std3`
on ALL public declarations, ZERO new open hypothesis
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations, and ZERO edits to existing files.

Wires MR 172 (`S2-D-Plug8`, `UnivV2AccelTcPlug*`) live hit/miss 32-fn `lk_sf_v2_accel_cb` total
memory safety (`XPost := False`, `0` leaks, ZERO `hNb5Safe`, ZERO `hCbMiss`) directly onto
`Lk4fSfV2SoundCapstoneBase`'s real compiled `1,345`-fn `670 KB` x86-64 binary `lkSfV2KissatX64Img`
(`lkSfV2TcX64BudgetApi`, `lkSfV2TcX64PlainBudgetApi`, `lkSfV2X64CanonΓ`,
`Amd64.Native.byteSemRoRel8M`, `8 MiB` `x64Target.FnSpecGen`, MR 170 `Lk4fSfV2PinDynX64Api`, and
`JitWpX64`):

1. **Direct Real Compiled `8 MiB` x86-64 MR 172 Instantiations (`M = 0, fl <= 128`):**
   - `lkSfV2X64Plain_accelCb_mr128_live_safe` & `lkSfV2X64_accelCb_mr128_live_safe`
   - `lkSfV2X64Plain_memSafeAccelReachExtOk_v2Plug_live` &
     `lkSfV2X64_memSafeAccelReachExtOk_v2Plug_live`
   - `lkSfV2X64_tc7entries_v2Plug_live_M0_fl128` &
     `lkSfV2X64_tc7entries_twoPass_v2Plug_live_M0_fl128`
   - `lkSfV2X64_ad4_v2Plug_live_M0_fl128` & `lkSfV2X64_ad4_twoPass_v2Plug_live_M0_fl128`
2. **Direct Real `lkSfV2X64CanonΓ` & `lkSfV2AdCodeSpec` Lifting (`1,345`-Fn Binary Envs):**
   - `lkSfV2X64CanonΓ1b`, `lkSfV2X64_tcSccCert_le_kissatCanonΓ`,
     `lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode`
   - `lkSfV2X64_kissatCanonΓ_tc7entries_v2Plug_live_M0_fl128` &
     `lkSfV2X64_kissatCanonΓ_ad4_v2Plug_live_M0_fl128`
3. **Exact `sfBudgetWitSemL2` -> Real Compiled `8 MiB` `lkSfV2TcX64SccCert.sem` Embedding:**
   - `lkSfV2X64_budgetWitSemL2_le_tcSccCert` (`4_194_304 + 3584 * 1024 = 7_864_320` exact byte fit!)
   - `lkSfV2X64_adTcEnv_budgetWit_le_tcSccCert`, `lkSfV2X64PlugCbBaseΓ`, and
     `lkSfV2X64_accelCbEnv_witPlug_le_tcSccCert`
4. **Direct `Amd64.Native.byteSemRoRel8M` + `8 MiB` `FnSpecGen` + `PinDyn` + `JitWpX64` Coupling:**
   - `lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M`,
     `lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M_dom`, and
     `lkSfV2KissatX64_modeVWithJit_accelPlug_pinDyn_fnSpecGen_8M`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkDataIsGround lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker TypeChecker.Spec TypeChecker.Proofs TypeChecker.Engine TypeChecker.EngineWpState
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open TypeChecker.EngineWpFullRec (lkTcFullRecBelow lkTcFullRecMod_mem_core)
open TypeChecker.EngineWpFullCic (kBudget)
open Accel.Hook.Spec Accel.Hook.DispatchWp Accel.JitWpX64
open SingleFile SingleFile.Kernel SingleFile.KernelV2 SingleFile.SimpleInductV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8
open SingleFile.UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open SingleFile.UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open SingleFile.UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open SingleFile.UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov)
open SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp)
open SingleFile.UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open SingleFile.UnivTcEnvBridgeBase (CodeSpecLe)
open SingleFile.UnivTcTotalTermBase
open SingleFile.UnivTcBudgetStepSoundBase (lkTcFullRecMod_fns_sub_l2)
open SingleFile.UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivMpzBoundLeBase SingleFile.UnivMpzBoundLeReach
open SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open SingleFile.UnivMpzBoundLePart3a (SfMemSafeAccelReachExtOk)
open SingleFile.UnivTcBudgetStepMemSafeBase SingleFile.UnivTcBudgetStepMemSafeTop
open SingleFile.UnivTcBudgetStepMemSafeWitness
  (sfBudgetWitSemStep sfBudgetWitSemAt sfBudgetWitSemL2 sfBudgetWitM0PlainMaxB)
open SingleFile.UnivV2AccelSoundBase (V2ModeVJitExecSound)
open SingleFile.UnivV2AccelSoundTop (SfV2AdOpsRoMatch sfV2Ad4SpecsAt)
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec SfV2AdPreInv sfV2AdMkCfg)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open SingleFile.UnivV2AccelTcSafeTop (lkSfV2AdTc_fns sfV2AdTcEnv)
open SingleFile.UnivV2AccelTcSafeTopBridge
  (lkSfV2AdCheck_budgetApi_rawExt lkSfV2AdEnsureSort_budgetApi_rawExt
   lkSfV2AdIsProp_budgetApi_rawExt lkSfV2AdIsDefEq_budgetApi_rawExt)
open SingleFile.UnivV2AccelTcPlugRo SingleFile.UnivV2AccelTcPlugRo3 SingleFile.UnivV2AccelTcPlugStd3
open SingleFile.UnivV2AccelTcPlugBridge SingleFile.UnivV2AccelTcPlugTop
open SingleFile.UnivV2AccelTcPlugWitness
  (witPlugAddSpec witPlugRo witPlugPsiBase witPlugCbBaseΓ witPlugPsi)
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2AccelPlugX64Api"

attribute [local irreducible] sfCanonΓL1 kBudget
  lkSfV2TcX64SccCert lkSfV2TcX64PlainSccCert
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

/-! ## 0. Private Disjointness, CallInd-Free Lifting, and `SfL2BudgetApi` Step Helpers -/

private theorem apX64_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem apX64_full6_nodup :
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
    dTcRest a ((apX64_tcNames_iff a).mp ha) b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))⟩
  have h1bRest := List.nodup_append.mpr ⟨h1b, hTcRest, fun a ha b hb => d1bRest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h
    · exact Or.inl ((apX64_tcNames_iff b).mp h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  exact List.nodup_append.mpr ⟨h1, h1bRest, fun a ha b hb => d1Rest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((apX64_tcNames_iff b).mp h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩

private theorem apX64_adPre_split :
    lkSfV2AdPre_fns = lkSfV2SyncSrc_fns ++
      (lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns := by
  dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns]
  simp only [List.append_assoc]

private theorem apX64_foldFnEnv_mono_base {ro : RoState} {Ψ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) :
    ∀ (fs : List Fn), Env.le (foldFnEnv ro Ψ Γ₁ fs) (foldFnEnv ro Ψ Γ₂ fs)
  | [] => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs => by
    have hstep : Env.le (extendFnEnv ro Ψ Γ₁ f) (extendFnEnv ro Ψ Γ₂ f) := by
      intro g a b xs m Q _ h
      dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢
        rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, wpRoInd_conseq (RoState.CodeExtends.refl ro) hle
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hf => hf)
          (f.body Val Cont (ha ▸ xs)) m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢
        exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact apX64_foldFnEnv_mono_base hstep fs

private def apX64_exprNoCallInd {rs : List Ty} (e : Expr Val Cont rs) : Prop :=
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

private def apX64_blocksNoCallInd {rs : List Ty} {sig : List (List Ty)}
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

private theorem apX64_blocksNoCallInd_get {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks Val Cont rs sig} {as : List Ty} (i : Member as sig),
      apX64_blocksNoCallInd bs → ∀ xs, apX64_exprNoCallInd (bs.get i xs)
  | _ :: _, .cons _ _, _, .here, h, xs => h.1 xs
  | _ :: _, .cons _ _, _, .there j, h, xs => apX64_blocksNoCallInd_get j h.2 xs

private theorem apX64_wpRoInd_noCallInd_iff {ro : RoState} {Γ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (e : Expr Val Cont rs) (hnc : apX64_exprNoCallInd e) :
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
        hc i xs m' ((ihb Js i xs (apX64_blocksNoCallInd_get i (hnc.1 Js) xs)).mp hb)
    · intro h Js hc
      refine (ihk Js (hnc.2 Js)).mpr (h Js ?_)
      rw [closedRoInd_iff] at hc ⊢
      exact fun i xs m' hb =>
        hc i xs m' ((ihb Js i xs (apX64_blocksNoCallInd_get i (hnc.1 Js) xs)).mpr hb)

private theorem apX64_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) :
    ∀ (fs : List Fn), (∀ f ∈ fs, ∀ xs, apX64_exprNoCallInd (f.body Val Cont xs)) →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [], _ => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs, hnc => by
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h
      dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢
        rcases h with ⟨ha, hr, hwp⟩
        have h1 := (apX64_wpRoInd_noCallInd_iff (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
          (f.body Val Cont (ha ▸ xs)) (hnc f List.mem_cons_self (ha ▸ xs))).mp hwp
        exact ⟨ha, hr, wpRoInd_conseq (RoState.CodeExtends.refl ro) hle
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hf => hf)
          (f.body Val Cont (ha ▸ xs)) m h1⟩
      · rw [ite_eq_right hnm] at h ⊢
        exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact apX64_foldFnEnv_noCallInd_le hstep fs (fun g hg => hnc g (List.mem_cons_of_mem _ hg))

local macro "apNoCi" : tactic =>
  `(tactic| repeat first | exact trivial | intro _ | constructor)

private theorem apX64_syncAndAd_noCallInd :
    (∀ f ∈ lkSfV2SyncSrc_fns, ∀ xs, apX64_exprNoCallInd (f.body Val Cont xs)) ∧
    (∀ f ∈ lkSfV2AdCbSrc_fns, ∀ xs, apX64_exprNoCallInd (f.body Val Cont xs)) := by
  constructor
  · intro f hf
    simp only [lkSfV2SyncSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · intro xs; unfold lk_sf_v2_tc_err_to_ad_err lk_sf_v2_tc_err_to_ad_err_body
      dsimp only [apX64_exprNoCallInd, apX64_blocksNoCallInd]; apNoCi
    · intro xs; unfold lk_sf_v2_sync_ctx_env lk_sf_v2_sync_ctx_env_body
      dsimp only [apX64_exprNoCallInd, apX64_blocksNoCallInd]; apNoCi
    · intro xs; unfold lk_sf_v2_alloc_tc lk_sf_v2_alloc_tc_body
      dsimp only [apX64_exprNoCallInd, apX64_blocksNoCallInd]; apNoCi
    · intro xs; unfold lk_sf_v2_free_tc lk_sf_v2_free_tc_body
      dsimp only [apX64_exprNoCallInd, apX64_blocksNoCallInd]; apNoCi
  · intro f hf
    simp only [lkSfV2AdCbSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · intro xs; unfold lk_sf_v2_ad_check lk_sf_v2_ad_check_body
      dsimp only [apX64_exprNoCallInd, apX64_blocksNoCallInd]; apNoCi
    · intro xs; unfold lk_sf_v2_ad_ensure_sort lk_sf_v2_ad_ensure_sort_body
      dsimp only [apX64_exprNoCallInd, apX64_blocksNoCallInd]; apNoCi
    · intro xs; unfold lk_sf_v2_ad_is_prop lk_sf_v2_ad_is_prop_body
      dsimp only [apX64_exprNoCallInd, apX64_blocksNoCallInd]; apNoCi
    · intro xs; unfold lk_sf_v2_ad_is_def_eq lk_sf_v2_ad_is_def_eq_body
      dsimp only [apX64_exprNoCallInd, apX64_blocksNoCallInd]; apNoCi

private theorem apX64_tcCore_mem_tcEngine {f : Fn} (hf : f ∈ lkTcCoreRecFns) :
    f.name ∈ lkSfTcEngine_fns.map Fn.name :=
  List.mem_map_of_mem (lkTcFullRecMod_fns_sub_l2 f (lkTcFullRecMod_mem_core hf))

private theorem apX64_budgetWitSemStep_le_api
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hFloor : stepCost ≤ minFloor) (Γ₀ : Env) :
    ∀ n, minFloor + n * stepCost ≤ maxB →
      Env.le (sfBudgetWitSemStep Γ₀ n) (semAt Γ₀ (minFloor + n * stepCost))
  | 0, _ => fun g a b xs m Q X ⟨hsig, hnin, hΓ⟩ =>
      api.hext Γ₀ (minFloor + 0 * stepCost) g a b hsig hnin xs m Q X hΓ
  | n + 1, hle => by
    have hmul : n * stepCost + stepCost = (n + 1) * stepCost := by
      rw [Nat.add_mul, Nat.one_mul]
    have hprev : minFloor + n * stepCost ≤ maxB := by omega
    have ih := apX64_budgetWitSemStep_le_api api hFloor Γ₀ n hprev
    intro g a b xs m Q X h
    rcases h with hp | ⟨f, hf, hnm, rfl, rfl, hwp⟩
    · exact api.hbmono Γ₀ (minFloor + n * stepCost) (minFloor + (n + 1) * stepCost)
        (by omega) g a b xs m Q X (ih g a b xs m Q X hp)
    · subst hnm
      have hkSub : minFloor + (n + 1) * stepCost - stepCost = minFloor + n * stepCost := by omega
      refine api.hstep Γ₀ (minFloor + (n + 1) * stepCost) f hf
        (Nat.le_add_right _ _) (Nat.le_trans hFloor (Nat.le_add_right _ _)) hle xs m Q X ?_
      rw [hkSub]
      exact wp_env_mono ih _ m hwp

attribute [local irreducible] sfBudgetWitSemStep

public section

/-! ## 1. Direct Real Compiled `8 MiB` x86-64 Instantiations of MR 172 (`M = 0, fl <= 128`) -/

/-- **Pass-1 Plain Real `8 MiB` x86-64 Live Hit/Miss `lk_sf_v2_accel_cb` Total Memory Safety:**
instantiates MR 172 `UnivV2AccelTcPlugTop.lkSfV2AccelCb_mr128_live_safe` directly onto real
compiled `8 MiB` x86-64 `lkSfV2TcX64PlainBudgetApi` (`lkSfV2TcX64PlainSccCert.sem`, `M = 0`,
`4096 + 26 * 129 * 1024 = 3_438_592 <= 3_670_016`, `0` budget hypotheses!). -/
theorem lkSfV2X64Plain_accelCb_mr128_live_safe
    (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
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
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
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
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hPlug : SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
      pExec R_env pes mvM shWords rest rawOuter F_outer inHook H R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) :=
  lkSfV2AccelCb_mr128_live_safe lkSfV2TcX64PlainBudgetApi ro Ψ Γbase hxb hΨM hΓ₀ hΨNb
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128)) hrt0 hwctx0 he0 (Or.inl rfl) hRecAr
    hRoGnd hPmGnd hJitExec hPlug hmEnv hDisjBE hDisjBA hDisjEA hFrRest hAlg hMpzR hE hRE hm hOut

/-- **Pass-2 Mode-V Real `8 MiB` x86-64 Live Hit/Miss `lk_sf_v2_accel_cb` Total Memory Safety:**
instantiates MR 172 `UnivV2AccelTcPlugTop.lkSfV2AccelCb_mr128_live_safe` directly onto real
compiled `8 MiB` x86-64 `lkSfV2TcX64BudgetApi` (`lkSfV2TcX64SccCert.sem`, `M = 0`,
`4_194_304 + 26 * 129 * 1024 = 7_628_800 <= 7_864_320`, `0` budget hypotheses!). -/
theorem lkSfV2X64_accelCb_mr128_live_safe
    (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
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
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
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
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hPlug : SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
      pExec R_env pes mvM shWords rest rawOuter F_outer inHook H R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) :=
  lkSfV2AccelCb_mr128_live_safe lkSfV2TcX64BudgetApi ro Ψ Γbase hxb hΨM hΓ₀ hΨNb
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
    (lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128)) hrt0 hwctx0 he0 (Or.inl rfl) hRecAr
    hRoGnd hPmGnd hJitExec hPlug hmEnv hDisjBE hDisjBA hDisjEA hFrRest hAlg hMpzR hE hRE hm hOut

/-- **Pass-1 Plain `8 MiB` x86-64 `SfMemSafeAccelReachExtOk` Discharge (`M = 0`, ZERO `hCbMiss`):**
discharges MR 128's `SfMemSafeAccelReachExtOk` for LIVE hit/miss 32-fn `lk_sf_v2_accel_cb` backed
by Pass-1 Plain `lkSfV2TcX64PlainBudgetApi` (`lkSfV2TcX64PlainSccCert.sem`), matching
`lkSfV2KissatX64Img`'s exact Pass-1 -> Pass-2 stratification! -/
theorem lkSfV2X64Plain_memSafeAccelReachExtOk_v2Plug_live
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀)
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
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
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
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap) (hM0 : cfg.M = 0)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hHk0 : cfg.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    SfMemSafeAccelReachExtOk cfg Ψ rawBase
      (SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer cfg.hooks
        pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH
        sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32) :=
  sfMemSafeAccelReachExtOk_v2Plug_live lkSfV2TcX64PlainBudgetApi ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀
    hΨNb hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM
    hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd cfg rawBase
    (hM0.symm ▸ lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128)) hHk0 hCb0 hCb hRoGnd hPmGnd
    hJitExec hEP hHP

/-- **Pass-2 Mode-V `8 MiB` x86-64 `SfMemSafeAccelReachExtOk` Discharge (`M = 0`, ZERO `hCbMiss`):**
instantiates MR 172 `UnivV2AccelTcPlugTop.sfMemSafeAccelReachExtOk_v2Plug_live` directly onto
real compiled `8 MiB` x86-64 `lkSfV2TcX64BudgetApi` (`lkSfV2TcX64SccCert.sem`). -/
theorem lkSfV2X64_memSafeAccelReachExtOk_v2Plug_live
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀)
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
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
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
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap) (hM0 : cfg.M = 0)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hHk0 : cfg.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    SfMemSafeAccelReachExtOk cfg Ψ rawBase
      (SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer cfg.hooks
        pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH
        sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32) :=
  sfMemSafeAccelReachExtOk_v2Plug_live lkSfV2TcX64BudgetApi ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀ hΨNb
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd cfg rawBase
    (hM0.symm ▸ lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128)) hHk0 hCb0 hCb hRoGnd hPmGnd hJitExec
    hEP hHP

/-- **Real `8 MiB` x86-64 ALL-7 MR 128 TC Entries with LIVE Hit/Miss `lk_sf_v2_accel_cb`
(`M = 0, fl <= 128`, ZERO `hCbMiss`, ZERO `hNb5Safe`):**
instantiates MR 172 `UnivV2AccelTcPlugTop.sfMpzBoundLe_budgetApi_7entries_v2Plug_live` directly
onto `lkSfV2TcX64BudgetApi` (`lkSfV2TcX64SccCert.sem`, `7_628_800 <= 7_864_320`, `0` budget
hypotheses!). -/
theorem lkSfV2X64_tc7entries_v2Plug_live_M0_fl128
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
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
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap) (hM0 : cfg.M = 0)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    {fl : Nat} (hfl : fl ≤ 128)
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer
      cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm
      cw csH sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] (cfg.tc, e, lp, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfg.tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_prop" [i64, i64] [i32] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfg.tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_whnf" [i64, i64] [i64] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧ ∃ rE, LiveExprIn H' r rE) →
        Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_infer" [i64, i64] [i64] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (cfg.tc, e, s, ())
        m Q (fun _ _ _ _ => False)) :=
  sfMpzBoundLe_budgetApi_7entries_v2Plug_live lkSfV2TcX64BudgetApi ro Ψ_inner Ψ Γbase hxb hΨM
    hΓ₀_in hΓ₀ hΨNb hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk
    hDeq hCkM hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd cfg rawBase hCb0 hCb
    hRoGnd hPmGnd hJitExec (hM0.symm ▸ lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128))
    (hM0.symm ▸ lkSfV2TcX64_budget_fl128_ok hfl) hEP hHP

/-- **Two-Pass Stratified Real `8 MiB` x86-64 ALL-7 MR 128 TC Entries (`M = 0, fl <= 128`):**
exact `lkSfV2KissatX64Img` two-pass stratification: Pass-1 Plain `lkSfV2TcX64PlainBudgetApi`
(`minFloor = 4096, maxB = 3_670_016`) discharges live hit/miss `lk_sf_v2_accel_cb` via
`lkSfV2X64Plain_memSafeAccelReachExtOk_v2Plug_live`, feeding directly into Pass-2 Mode-V
`lkSfV2TcX64_memSafe_7entries_fl128_rawExt` (`lkSfV2TcX64SccCert.sem`, `minFloor = 4_194_304,
maxB = 7_864_320`, ZERO `hCbMiss`, ZERO `hNb5Safe`!). -/
theorem lkSfV2X64_tc7entries_twoPass_v2Plug_live_M0_fl128
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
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
      lkSfV2TcX64PlainSccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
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
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap) (hM0 : cfg.M = 0)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    {fl : Nat} (hfl : fl ≤ 128)
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer
      cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm
      cw csH sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_check" [i64, i64, i64] [i64] (cfg.tc, e, lp, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfg.tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_prop" [i64, i64] [i32] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfg.tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_whnf" [i64, i64] [i64] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧ ∃ rE, LiveExprIn H' r rE) →
        Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_infer" [i64, i64] [i64] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2TcX64SccCert.sem Γ₀ "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (cfg.tc, e, s, ())
        m Q (fun _ _ _ _ => False)) :=
  lkSfV2TcX64_memSafe_7entries_fl128_rawExt cfg rawBase
    (SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer cfg.hooks
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH
      sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32)
    (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
    Ψ hM0 hΓ₀
    (fun hHk0 => lkSfV2X64Plain_memSafeAccelReachExtOk_v2Plug_live ro Ψ_inner Ψ Γbase hxb hΨM
      hΓ₀_in hΨNb hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk
      hDeq hCkM hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd cfg rawBase hM0 hHk0
      hCb0 hCb hRoGnd hPmGnd hJitExec hEP hHP)
    hfl

/-- **Real `8 MiB` x86-64 ALL-4 V2 TC Adapters with LIVE Hit/Miss `lk_sf_v2_accel_cb`
(`M = 0, fl = 128`, ZERO `hCbMiss`, ZERO `hNb5Safe`):**
instantiates MR 172 `UnivV2AccelTcPlugTop.lkSfV2Ad4_budgetApi_v2Plug_live` directly onto
`lkSfV2TcX64BudgetApi` (`sfV2AdTcEnv ro Ψ (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Γ₀`,
`0` budget hypotheses!). -/
theorem lkSfV2X64_ad4_v2Plug_live_M0_fl128
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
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
    {rt pool envP envVer stRaw ctxRaw hooks mrd fuel
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
      actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH
      u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    let ΓAd := sfV2AdTcEnv ro Ψ (fun G => lkSfV2TcX64SccCert.sem G) Γ₀
    (∀ {safety oldErr : BitVec 32} {e lps outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {lpV : List LkName} {m : Mem 64}
        {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveLpsIn H lps lpV →
      HeapReach H (rcSupp R_env) lps →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {se oe outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {seE : LkExpr} {m : Mem 64} {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H se seE → RcReachMs R_env R H se →
      LkLiveObjAtH H oe → (oe = 0#64 ∨ RcReachMs R_env R H oe) →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {ty outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H ty tyE → RcReachMs R_env R H ty →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {t s outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H t tE → RcReachMs R_env R H t → LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False)) :=
  lkSfV2Ad4_budgetApi_v2Plug_live lkSfV2TcX64BudgetApi ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΓ₀
    hΨNb hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM
    hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
    (lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128)) hCb0 hCb hRoGnd hPmGnd hJitExec hRawOrig

/-- **Two-Pass Stratified Real `8 MiB` x86-64 ALL-4 V2 TC Adapters (`M = 0, fl = 128`):**
Pass-1 Plain `lkSfV2TcX64PlainBudgetApi` discharges live hit/miss `lk_sf_v2_accel_cb`, feeding
directly into Pass-2 Mode-V `sfV2AdTcEnv ro Ψ (fun G => lkSfV2TcX64SccCert.sem G) Γ₀` for ALL `4`
V2 TC adapters (`ZERO hCbMiss`, `ZERO hNb5Safe`!). -/
theorem lkSfV2X64_ad4_twoPass_v2Plug_live_M0_fl128
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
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
      lkSfV2TcX64PlainSccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ =>
      lkSfV2TcX64PlainSccCert.sem Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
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
    {rt pool envP envVer stRaw ctxRaw hooks mrd fuel
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
      actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH
      u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    let ΓAd := sfV2AdTcEnv ro Ψ (fun G => lkSfV2TcX64SccCert.sem G) Γ₀
    (∀ {safety oldErr : BitVec 32} {e lps outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {lpV : List LkName} {m : Mem 64}
        {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveLpsIn H lps lpV →
      HeapReach H (rcSupp R_env) lps →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {se oe outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {seE : LkExpr} {m : Mem 64} {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H se seE → RcReachMs R_env R H se →
      LkLiveObjAtH H oe → (oe = 0#64 ∨ RcReachMs R_env R H oe) →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {ty outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H ty tyE → RcReachMs R_env R H ty →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {t s outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H t tE → RcReachMs R_env R H t → LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False)) := by
  let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
    actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH
    u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
  have hAcc : ∀ {safety : BitVec 32} tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr, hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg 0 rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv :=
    fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
      lkSfV2X64Plain_memSafeAccelReachExtOk_v2Plug_live ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΨNb
        hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM
        hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
        (sfV2AdMkCfg 0 rt pool envP envVer stRaw tcRaw hooks _ lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        (rawBase.insert tcRaw tcCap) rfl hHk0 hCb0 hCb hRoGnd hPmGnd hJitExec
  have hB := lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128)
  exact ⟨fun hPre he hRe hlp hRlp hOut =>
      lkSfV2AdCheck_budgetApi_rawExt (extInv := extInv) lkSfV2TcX64BudgetApi ro Ψ hΓ₀
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre he hRe hlp hRlp hOut,
    fun hPre hse hRse hoe hRoe hOut =>
      lkSfV2AdEnsureSort_budgetApi_rawExt (extInv := extInv) lkSfV2TcX64BudgetApi ro Ψ hΓ₀
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre hse hRse hoe hRoe hOut,
    fun hPre hty hRty hOut =>
      lkSfV2AdIsProp_budgetApi_rawExt (extInv := extInv) lkSfV2TcX64BudgetApi ro Ψ hΓ₀
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre hty hRty hOut,
    fun hPre ht hRt hs hRs hOut =>
      lkSfV2AdIsDefEq_budgetApi_rawExt (extInv := extInv) lkSfV2TcX64BudgetApi ro Ψ hΓ₀
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre ht hRt hs hRs hOut⟩

/-! ## 2. Direct Real `lkSfV2X64CanonΓ` & `lkSfV2AdCodeSpec` Lifting (`lkSfV2KissatX64Img`) -/

/-- Exact Layer-1b Pass-2 environment feeding `lkSfV2TcX64SccCert.sem` inside `lkSfV2X64CanonΓ ro`
(`lkSfRtLiveMod` + `lkSfAccHookMod` with live `lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro`). -/
@[expose] def lkSfV2X64CanonΓ1b (ro : RoState) : Env :=
  foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns

/-- Exact zero-hypothesis lifting of ANY Layer-2 TC function (`nm ∈ lkSfTcEngine_fns.map Fn.name`,
including ALL `7` MR 128 TC entries!) from `lkSfV2TcX64SccCert.sem (lkSfV2X64CanonΓ1b ro)` directly
into the closed Pass-2 binary environment `lkSfV2X64CanonΓ ro`! -/
theorem lkSfV2X64_tcSccCert_le_kissatCanonΓ (ro : RoState)
    {nm : Sym} (hTc : nm ∈ lkSfTcEngine_fns.map Fn.name)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : lkSfV2TcX64SccCert.sem (lkSfV2X64CanonΓ1b ro) nm as bs xs m Q
      (fun _ _ _ _ => False)) :
    lkSfV2X64CanonΓ ro nm as bs xs m Q X := by
  have hnd := apX64_full6_nodup
  simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, _⟩, _⟩, dTcRest⟩, _⟩, _⟩ := hnd
  have hTcBud : nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := (apX64_tcNames_iff nm).mpr hTc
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

/-- Exact zero-hypothesis lifting of `sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G)
(lkSfV2X64CanonΓ1b ro)` into `lkSfV2X64CanonΓPre ro`, `lkSfV2X64CanonΓ ro`, AND
`lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
(lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro` (for ALL `4` `lk_sf_v2_ad_*` adapters)! -/
theorem lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode (ro : RoState) (Ψ_ad : CodeSpecEnv) :
    let ΓAd := sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
    Env.le ΓAd (lkSfV2X64CanonΓPre ro) ∧
    Env.le ΓAd (lkSfV2X64CanonΓ ro) ∧
    (∀ f ∈ lkSfV2AdCbSrc_fns, ∀ {p : BitVec 64}, ro.codeAddr f.name = some p →
      ∀ xs m Q X, ΓAd f.name f.as f.rs xs m Q X →
        lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro p f.as f.rs xs m Q X) := by
  have hnd := apX64_full6_nodup
  simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨hnb, ⟨hpre, hpost, dPrePost⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩, d1Rest⟩ := hnd
  let Γ1b := lkSfV2X64CanonΓ1b ro
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun G => lkSfV2TcX64SccCert.sem G) Γ1b
  let Γ2s := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
    (fun G => lkSfV2TcX64SccCert.sem G) Γ1b
  have hΓ2Eq : Env.le Γ2s Γ2 := by
    intro g a b xs m Q X h
    dsimp only [Γ2s, Γ2, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h
      rw [ite_eq_left ((apX64_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((apX64_tcNames_iff g).mp h'))]; exact h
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
  rw [apX64_adPre_split, List.map_append, List.map_append,
    List.nodup_append, List.nodup_append] at hpre'
  obtain ⟨⟨hSyncNd, hMidNd, dSyncMid⟩, hAdNd, dSM_Ad⟩ := hpre'
  let Γsync1 := foldFnEnv ro Ψ_ad Γ2s lkSfV2SyncSrc_fns
  let Γsync2 := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncSrc_fns
  have hSyncLe : Env.le Γsync1 Γsync2 :=
    apX64_foldFnEnv_noCallInd_le h2toNb lkSfV2SyncSrc_fns apX64_syncAndAd_noCallInd.1
  have hdomSync2 := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
    (fns := lkSfV2SyncSrc_fns) hdomNb
  have hMidMemPre : ∀ nm ∈ midPre.map Fn.name, nm ∈ lkSfV2AdPre_fns.map Fn.name := fun nm hm => by
    rw [apX64_adPre_split, List.map_append, List.map_append]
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
    rw [apX64_adPre_split, foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _),
      foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _)]
  have hAdTcEq : sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) Γ1b =
      foldFnEnv ro Ψ_ad Γsync1 lkSfV2AdCbSrc_fns := by
    unfold sfV2AdTcEnv lkSfV2AdTc_fns
    change foldFnEnv ro Ψ_ad Γ2s (lkSfV2SyncSrc_fns ++ lkSfV2AdCbSrc_fns) = _
    rw [foldFnEnv_append _ _ (extendSemEnv_xFree _ _ _)]
  have hLePre : Env.le (sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) Γ1b)
      (lkSfV2X64CanonΓPre ro) := by
    rw [hAdTcEq, hPreEq]
    exact apX64_foldFnEnv_noCallInd_le hSyncToMid lkSfV2AdCbSrc_fns apX64_syncAndAd_noCallInd.2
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

/-- **Real Compiled `1,345`-Fn `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ ro`) ALL-7 MR 128 TC Entries
with LIVE Hit/Miss `lk_sf_v2_accel_cb` (`M = 0, fl <= 128`, ZERO `hCbMiss`, ZERO `hNb5Safe`):**
instantiates MR 172 `sfMpzBoundLe_budgetApi_7entries_v2Plug_live` directly onto
`lkSfV2TcX64BudgetApi` AND lifts ALL `7` TC entries directly into `lkSfV2X64CanonΓ ro`! -/
theorem lkSfV2X64_kissatCanonΓ_tc7entries_v2Plug_live_M0_fl128
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ1b : Env.le (sfMpzBoundLeCompiledEnv Ψ) (lkSfV2X64CanonΓ1b ro))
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
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap) (hM0 : cfg.M = 0)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    {fl : Nat} (hfl : fl ≤ 128)
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer
      cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm
      cw csH sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_check" [i64, i64, i64] [i64] (cfg.tc, e, lp, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfg.tc, e, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_is_prop" [i64, i64] [i32] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfg.tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_whnf" [i64, i64] [i64] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧ ∃ rE, LiveExprIn H' r rE) →
        Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_infer" [i64, i64] [i64] (cfg.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (cfg.tc, e, s, ())
        m Q (fun _ _ _ _ => False)) := by
  have h7 := lkSfV2X64_tc7entries_v2Plug_live_M0_fl128 ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΓ1b
    hΨNb hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM
    hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd cfg rawBase hM0
    (pAccelCb := pAccelCb) (actx := actx) (tcSt := tcSt) (hkCfg := hkCfg) (mvTrig := mvTrig)
    (mctx := mctx) (nbTrig := nbTrig) (nbCtx := nbCtx) (pins := pins) (np := np) (tbl := tbl)
    (singH := singH) (rsl := rsl) (ev := ev) (roH := roH) (pm := pm) (cw := cw) (csH := csH)
    (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H) (pExec := pExec) (pes := pes) (mvM := mvM)
    (shWords := shWords) (rest := rest) (rawOuter := rawOuter) (F_outer := F_outer)
    hCb0 hCb hRoGnd hPmGnd hJitExec hfl hEP hHP
  have hM : ∀ {f : Fn}, f ∈ lkTcCoreRecFns → f.name ∈ lkSfTcEngine_fns.map Fn.name :=
    fun hf => apX64_tcCore_mem_tcEngine hf
  have h1 : "lk_tc_check" ∈ lkSfTcEngine_fns.map Fn.name :=
    hM (f := lk_tc_check) (by
      dsimp only [lkTcCoreRecFns]
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h2 : "lk_tc_ensure_sort" ∈ lkSfTcEngine_fns.map Fn.name :=
    hM (f := lk_tc_ensure_sort) (by
      dsimp only [lkTcCoreRecFns]
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h3 : "lk_tc_is_prop" ∈ lkSfTcEngine_fns.map Fn.name :=
    hM (f := lk_tc_is_prop) (by
      dsimp only [lkTcCoreRecFns]
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h4 : "lk_tc_is_def_eq" ∈ lkSfTcEngine_fns.map Fn.name :=
    hM (f := lk_tc_is_def_eq) (by
      dsimp only [lkTcCoreRecFns]
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h5 : "lk_tc_whnf" ∈ lkSfTcEngine_fns.map Fn.name :=
    hM (f := lk_tc_whnf) (by
      dsimp only [lkTcCoreRecFns]
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h6 : "lk_tc_infer" ∈ lkSfTcEngine_fns.map Fn.name :=
    hM (f := lk_tc_infer) (by
      dsimp only [lkTcCoreRecFns]
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h7m : "lk_tc_ensure_sort_core" ∈ lkSfTcEngine_fns.map Fn.name :=
    hM (f := lk_tc_ensure_sort_core) (by
      dsimp only [lkTcCoreRecFns]
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact ⟨fun hk hi he hre hlp hrlp hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro h1 (h7.1 hk hi he hre hlp hrlp hq),
    fun hk hi he hre hs hrs hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro h2 (h7.2.1 hk hi he hre hs hrs hq),
    fun hk hi he hre hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro h3 (h7.2.2.1 hk hi he hre hq),
    fun hk hi ht hrt hs hrs hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro h4 (h7.2.2.2.1 hk hi ht hrt hs hrs hq),
    fun hk hi he hre hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro h5 (h7.2.2.2.2.1 hk hi he hre hq),
    fun hk hi he hre hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro h6 (h7.2.2.2.2.2.1 hk hi he hre hq),
    fun hk hi he hre hs hrs hq =>
      lkSfV2X64_tcSccCert_le_kissatCanonΓ ro h7m (h7.2.2.2.2.2.2 hk hi he hre hs hrs hq)⟩

/-- **Real Compiled `1,345`-Fn `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ ro` & `lkSfV2AdCodeSpec`)
ALL-4 V2 TC Adapters with LIVE Hit/Miss `lk_sf_v2_accel_cb` (`M = 0, fl = 128`, ZERO `hCbMiss`,
ZERO `hNb5Safe`):**
instantiates MR 172 `lkSfV2Ad4_budgetApi_v2Plug_live` directly onto `lkSfV2TcX64BudgetApi` AND
lifts ALL `4` V2 TC adapters directly into BOTH `lkSfV2X64CanonΓ ro` AND
`lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
(lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro`! -/
theorem lkSfV2X64_kissatCanonΓ_ad4_v2Plug_live_M0_fl128
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ1b : Env.le (sfMpzBoundLeCompiledEnv Ψ) (lkSfV2X64CanonΓ1b ro))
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
    {rt pool envP envVer stRaw ctxRaw hooks mrd fuel
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec pChk pES pIP pDE : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
      actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH
      u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    let ΨAd := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    (∀ {safety oldErr : BitVec 32} {e lps outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {lpV : List LkName} {m : Mem 64}
        {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveLpsIn H lps lpV →
      HeapReach H (rcSupp R_env) lps →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {se oe outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {seE : LkExpr} {m : Mem 64} {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H se seE → RcReachMs R_env R H se →
      LkLiveObjAtH H oe → (oe = 0#64 ∨ RcReachMs R_env R H oe) →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {ty outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H ty tyE → RcReachMs R_env R H ty →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {t s outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H t tE → RcReachMs R_env R H t → LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False) ∧
      ΨAd pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False)) := by
  have h4 := lkSfV2X64_ad4_v2Plug_live_M0_fl128 ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΓ1b hΨNb
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd (rt := rt) (pool := pool)
    (envP := envP)
    (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (hooks := hooks) (mrd := mrd)
    (fuel := fuel) (pAccelCb := pAccelCb) (actx := actx) (tcSt := tcSt) (hkCfg := hkCfg)
    (mvTrig := mvTrig) (mctx := mctx) (nbTrig := nbTrig) (nbCtx := nbCtx) (pins := pins) (np := np)
    (tbl := tbl) (singH := singH) (rsl := rsl) (ev := ev) (roH := roH) (pm := pm) (cw := cw)
    (csH := csH) (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H) (pExec := pExec) (le := le)
    (pad := pad) (lkenv := lkenv) (R_env := R_env) (pes := pes) (mvM := mvM) (shWords := shWords)
    (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
    hCb0 hCb hRoGnd hPmGnd hJitExec hRawOrig
  obtain ⟨_, hLeΓ, hLeCode⟩ := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro Ψ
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
  exact ⟨fun hPre he hre hlp hrlp hOut =>
      let h := h4.1 hPre he hre hlp hrlp hOut
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_check hM1 hAd.1 _ _ _ _ h⟩,
    fun hPre hse hrse hoe hroe hOut =>
      let h := h4.2.1 hPre hse hrse hoe hroe hOut
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_ensure_sort hM2 hAd.2.1 _ _ _ _ h⟩,
    fun hPre hty hrty hOut =>
      let h := h4.2.2.1 hPre hty hrty hOut
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_is_prop hM3 hAd.2.2.1 _ _ _ _ h⟩,
    fun hPre ht hrt hs hrs hOut =>
      let h := h4.2.2.2 hPre ht hrt hs hrs hOut
      ⟨hLeΓ _ _ _ _ _ _ _ h, hLeCode lk_sf_v2_ad_is_def_eq hM4 hAd.2.2.2 _ _ _ _ h⟩⟩

/-! ## 3. Exact `sfBudgetWitSemL2` -> Real Compiled `8 MiB` `lkSfV2TcX64SccCert.sem` Bridge -/

/-- Exact byte-for-byte embedding (`4_194_304 + (3_670_016 / 1024) * 1024 = 7_864_320 = maxB`!)
from `sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB Γ₀` directly into real compiled `8 MiB` x86-64
`lkSfV2TcX64SccCert.sem Γ₀` for ANY base environment `Γ₀`! -/
theorem lkSfV2X64_budgetWitSemL2_le_tcSccCert (Γ₀ : Env) :
    Env.le (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB Γ₀) (lkSfV2TcX64SccCert.sem Γ₀) := by
  have hStep := apX64_budgetWitSemStep_le_api lkSfV2TcX64BudgetApi (by omega) Γ₀
    (sfBudgetWitM0PlainMaxB / 1024) (by unfold sfBudgetWitM0PlainMaxB; omega)
  have hEq : 4194304 + sfBudgetWitM0PlainMaxB / 1024 * 1024 = 7864320 := by
    unfold sfBudgetWitM0PlainMaxB; omega
  rw [hEq] at hStep
  exact fun g a b xs m Q X h =>
    lkSfV2TcX64BudgetApi.hsem Γ₀ g a b xs m Q X (hStep g a b xs m Q X h)

/-- Exact embedding of `sfV2AdTcEnv ro Ψ (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB) Γ₀`
directly into real compiled `8 MiB` x86-64
`sfV2AdTcEnv ro Ψ (fun G => lkSfV2TcX64SccCert.sem G) Γ₀`! -/
theorem lkSfV2X64_adTcEnv_budgetWit_le_tcSccCert (ro : RoState) (Ψ : CodeSpecEnv) (Γ₀ : Env) :
    Env.le (sfV2AdTcEnv ro Ψ (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB) Γ₀)
      (sfV2AdTcEnv ro Ψ (fun G => lkSfV2TcX64SccCert.sem G) Γ₀) := by
  have hBase : Env.le
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
        (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB) Γ₀)
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
        (fun G => lkSfV2TcX64SccCert.sem G) Γ₀) := by
    intro g a b xs m Q X h
    dsimp only [extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h ⊢
      exact lkSfV2X64_budgetWitSemL2_le_tcSccCert Γ₀ g a b xs m Q (fun _ _ _ _ => False) h
    · rw [ite_eq_right hm] at h ⊢; exact h
  exact apX64_foldFnEnv_mono_base hBase lkSfV2AdTc_fns

/-- Concrete 29-spec MR 128 callback base environment identical to `witPlugCbBaseΓ` except
`lk_tc_check` and `lk_tc_is_def_eq` dispatch directly to real compiled `8 MiB` x86-64
`lkSfV2TcX64SccCert.sem`! -/
@[expose] def lkSfV2X64PlugCbBaseΓ : Env :=
  let Γ₀ := sfMpzBoundLeCompiledEnv witPlugPsiBase
  let sem := lkSfV2TcX64SccCert.sem Γ₀
  let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
  let S_pr := lkCpp0MkProdNatNatGenSpec S_ml lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
  let S_ro := lkCpp0MkResOkPairGenSpec S_pr lkIncSpec lkExprMkAppExtSpec
  let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
    (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
  witPlugAddSpec "lk_ro_is_ptr" lkRoIsPtrSpec <|
  witPlugAddSpec "lk_ro_obj_tag" lkRoObjTagSpec <|
  witPlugAddSpec "lk_ro_ctor_get" lkRoCtorGetSpec <|
  witPlugAddSpec "lk_ro_expr_is_ground" lkRoExprIsGroundSpec <|
  witPlugAddSpec "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec <|
  witPlugAddSpec "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec <|
  witPlugAddSpec "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec <|
  witPlugAddSpec "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec <|
  witPlugAddSpec "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec <|
  witPlugAddSpec "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec <|
  witPlugAddSpec "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec <|
  witPlugAddSpec "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec <|
  witPlugAddSpec "lk_env_const_proof_fastpath" S_fp <|
  witPlugAddSpec "c0_mheap_malloc" c0MheapMallocSpec <|
  witPlugAddSpec "c0_mheap_free" c0MheapFreeSpec <|
  witPlugAddSpec "lk_tc_init" lkTcInitSpec <|
  witPlugAddSpec "lk_tc_destroy" lkTcDestroyExtCoreSpec <|
  witPlugAddSpec "lk_tc_check" (fun xs m Q _ =>
    sem "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)) <|
  witPlugAddSpec "lk_tc_is_def_eq" (fun xs m Q _ =>
    sem "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)) <|
  witPlugAddSpec "lk_is_scalar" lkIsScalarSpec <|
  witPlugAddSpec "lk_inc" lkIncSpec <|
  witPlugAddSpec "lk_dec" lkDecExtCoreSpec <|
  witPlugAddSpec "lk_nat_from_u64" lkNatFromU64Spec <|
  witPlugAddSpec "lk_list_nil" lkSfListNilSpec <|
  witPlugAddSpec "lk_expr_mk_app" lkExprMkAppExtSpec <|
  witPlugAddSpec "lk_expr_mk_const" lkExprMkConstExtSpec <|
  witPlugAddSpec "lk_cpp0_mk_nat_lit_expr" S_ml <|
  witPlugAddSpec "lk_cpp0_mk_res_ok_pair_expr" S_ro <|
  witPlugAddSpec "lk_cpp0_mk_prod_nat_nat_expr" S_pr <|
  fun _ _ _ _ _ _ _ => False

/-- Exact embedding of real 32-fn `sfV2AccelCbEnv witPlugRo witPlugPsiBase witPlugCbBaseΓ` into
`sfV2AccelCbEnv witPlugRo witPlugPsiBase lkSfV2X64PlugCbBaseΓ` (routing internal `lk_tc_check` &
`lk_tc_is_def_eq` directly to real compiled `8 MiB` x86-64 `lkSfV2TcX64SccCert.sem`)! -/
theorem lkSfV2X64_accelCbEnv_witPlug_le_tcSccCert :
    Env.le (sfV2AccelCbEnv witPlugRo witPlugPsiBase witPlugCbBaseΓ)
      (sfV2AccelCbEnv witPlugRo witPlugPsiBase lkSfV2X64PlugCbBaseΓ) := by
  have hAddMono : ∀ {nm : Sym} {as bs : List Ty} {S₁ S₂ : Spec as bs} {Γ₁ Γ₂ : Env},
      (∀ xs m Q X, S₁ xs m Q X → S₂ xs m Q X) → Env.le Γ₁ Γ₂ →
      Env.le (witPlugAddSpec nm S₁ Γ₁) (witPlugAddSpec nm S₂ Γ₂) := by
    intro nm as bs S₁ S₂ Γ₁ Γ₂ hS hΓ g a b xs m Q X h
    rcases h with ⟨h1, h2, h3, hs⟩ | hg
    · exact Or.inl ⟨h1, h2, h3, hS _ _ _ _ hs⟩
    · exact Or.inr (hΓ g a b xs m Q X hg)
  have hId : ∀ {as bs : List Ty} {S : Spec as bs} xs m Q X, S xs m Q X → S xs m Q X :=
    fun _ _ _ _ h => h
  have hBaseLe : Env.le witPlugCbBaseΓ lkSfV2X64PlugCbBaseΓ := by
    unfold witPlugCbBaseΓ lkSfV2X64PlugCbBaseΓ
    refine hAddMono hId <| hAddMono hId <| hAddMono hId <| hAddMono hId <| hAddMono hId <|
      hAddMono hId <| hAddMono hId <| hAddMono hId <| hAddMono hId <| hAddMono hId <|
      hAddMono hId <| hAddMono hId <| hAddMono hId <| hAddMono hId <| hAddMono hId <|
      hAddMono hId <| hAddMono hId <|
      hAddMono (fun xs m Q _ h => lkSfV2X64_budgetWitSemL2_le_tcSccCert _ _ _ _ xs m Q _ h) <|
      hAddMono (fun xs m Q _ h => lkSfV2X64_budgetWitSemL2_le_tcSccCert _ _ _ _ xs m Q _ h) <|
      Env.le_refl _
  exact apX64_foldFnEnv_mono_base hBaseLe _

/-! ## 4. Direct `byteSemRoRel8M`, `8 MiB` `FnSpecGen`, `PinDyn`, & `JitWpX64` Coupling -/

/-- **Real `1,345`-Fn `lkSfV2KissatX64Img` `Amd64.Native.byteSemRoRel8M` Live AccelPlug + Dynamic
12-Pin Capstone Lift (`nativeArenaDom`):**
couples MR 172's live hit/miss 32-fn `lk_sf_v2_accel_cb` total memory safety (`lkSfV2TcX64BudgetApi`
+ `lkSfV2X64_tcSccCert_le_kissatCanonΓ` + `lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode`) directly
with MR 170's `lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M` on `Amd64.Native.byteSemRoRel8M`! -/
theorem lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M
    {slabLen maxBytes : Nat} {Q : NativePost} (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hbodySpec : ∀ (ro : RoState), RoConformsAt lkSfV2KissatMod ro →
      LkSfV2CodeAddrsNonNull ro →
      (∀ p as bs, SpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p as bs)) →
      (∀ {Ψ : CodeSpecEnv}, (∀ p as bs, SpecMono (Ψ p as bs)) →
        CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) →
        ∀ {pChk pES pIP pDE : BitVec 64}, SfV2AdOpsRoMatch ro pChk pES pIP pDE →
          let K := kBudget 0 128 6 0 + 1
          let Γr : Env := fun g a b xs m Q _ =>
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
          sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
            (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
              (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
            (Γr "lk_tc_check" [i64, i64, i64] [i64])
            (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
            (Γr "lk_tc_is_prop" [i64, i64] [i32])
            (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32])) →
      (∀ Ψ_ad,
        let ΓAd := sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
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
        ∀ ins, nativeArenaDom (v2Std3Abi slabLen) maxBytes ins = true →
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
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi slabLen) maxBytes)
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q ∧
    (∀ ins obs, nativeArenaDom (v2Std3Abi slabLen) maxBytes ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs → Q ins obs) :=
  lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M hmax fun ro hconf hAddrs hMono hAd4 =>
    hbodySpec ro hconf hAddrs hMono hAd4 fun Ψ_ad =>
      let h := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro Ψ_ad
      ⟨h.2.1, h.2.2⟩

/-- **Custom-Domain `lkSfV2KissatX64Img` `Amd64.Native.byteSemRoRel8M` Live AccelPlug + Dynamic
12-Pin Capstone Lift (`dom` + `Returns -> Q`):**
custom-domain counterpart wrapping `lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M_dom`. -/
theorem lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M_dom
    {slabLen : Nat} {dom : NativeDom} {Q : NativePost}
    (hdomArena : ∀ ins, dom ins = true →
      nativeArenaDom (v2Std3Abi slabLen) maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ (ro : RoState), RoConformsAt lkSfV2KissatMod ro →
      LkSfV2CodeAddrsNonNull ro →
      (∀ p as bs, SpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p as bs)) →
      (∀ {Ψ : CodeSpecEnv}, (∀ p as bs, SpecMono (Ψ p as bs)) →
        CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) →
        ∀ {pChk pES pIP pDE : BitVec 64}, SfV2AdOpsRoMatch ro pChk pES pIP pDE →
          let K := kBudget 0 128 6 0 + 1
          let Γr : Env := fun g a b xs m Q _ =>
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
          sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
            (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
              (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
            (Γr "lk_tc_check" [i64, i64, i64] [i64])
            (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
            (Γr "lk_tc_is_prop" [i64, i64] [i32])
            (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32])) →
      (∀ Ψ_ad,
        let ΓAd := sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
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
  lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M_dom hdomArena fun ro hconf hAddrs hMono hAd4 =>
    hbodySpec ro hconf hAddrs hMono hAd4 fun Ψ_ad =>
      let h := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro Ψ_ad
      ⟨h.2.1, h.2.2⟩

/-- **Real `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit` Coupled
with MR 172 Live AccelPlug + MR 170 Dynamic 12-Pin + `JitWpX64` Tier-3 Soundness:**
simultaneously packages `lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M`, live MR 172
`lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode` + `lkSfV2X64_tcSccCert_le_kissatCanonΓ` at the
exact `ro = lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)`, AND closed SysV x86-64
`lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64`! -/
theorem lkSfV2KissatX64_modeVWithJit_accelPlug_pinDyn_fnSpecGen_8M
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecGen h (some ro)
      (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
      (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
        [i64, i64, i64, i64, i64, i64] [i32])
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 ∧
    (∀ p as bs, SpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p as bs)) ∧
    (∀ {Ψ : CodeSpecEnv}, (∀ p as bs, SpecMono (Ψ p as bs)) →
      CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) →
      ∀ {pChk pES pIP pDE : BitVec 64}, SfV2AdOpsRoMatch ro pChk pES pIP pDE →
        let K := kBudget 0 128 6 0 + 1
        let Γr : Env := fun g a b xs m Q _ =>
          lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
        sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
          (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
            (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
          (Γr "lk_tc_check" [i64, i64, i64] [i64])
          (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
          (Γr "lk_tc_is_prop" [i64, i64] [i32])
          (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32])) ∧
    (∀ Ψ_ad,
      let ΓAd := sfV2AdTcEnv ro Ψ_ad (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
      Env.le ΓAd (lkSfV2X64CanonΓPre ro) ∧ Env.le ΓAd (lkSfV2X64CanonΓ ro) ∧
      ∀ f ∈ lkSfV2AdCbSrc_fns, ∀ {p : BitVec 64}, ro.codeAddr f.name = some p →
        ∀ xs m Q X, ΓAd f.name f.as f.rs xs m Q X →
          lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
            (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro p f.as f.rs xs m Q X) ∧
    V2ModeVJitExecSound (lkSfV2X64_jitWpX64RealizedExecRel jitWpX64EmitX64Real) :=
  let hPD := lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M baseAddr halign hfit
  ⟨hPD.1, hPD.2.1, hPD.2.2,
   fun Ψ_ad => lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode _ Ψ_ad,
   lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64⟩

end -- public section

#assert_std3 lkSfV2X64Plain_accelCb_mr128_live_safe
#assert_std3 lkSfV2X64_accelCb_mr128_live_safe
#assert_std3 lkSfV2X64Plain_memSafeAccelReachExtOk_v2Plug_live
#assert_std3 lkSfV2X64_memSafeAccelReachExtOk_v2Plug_live
#assert_std3 lkSfV2X64_tc7entries_v2Plug_live_M0_fl128
#assert_std3 lkSfV2X64_tc7entries_twoPass_v2Plug_live_M0_fl128
#assert_std3 lkSfV2X64_ad4_v2Plug_live_M0_fl128
#assert_std3 lkSfV2X64_ad4_twoPass_v2Plug_live_M0_fl128
#assert_std3 lkSfV2X64CanonΓ1b
#assert_std3 lkSfV2X64_tcSccCert_le_kissatCanonΓ
#assert_std3 lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode
#assert_std3 lkSfV2X64_kissatCanonΓ_tc7entries_v2Plug_live_M0_fl128
#assert_std3 lkSfV2X64_kissatCanonΓ_ad4_v2Plug_live_M0_fl128
#assert_std3 lkSfV2X64_budgetWitSemL2_le_tcSccCert
#assert_std3 lkSfV2X64_adTcEnv_budgetWit_le_tcSccCert
#assert_std3 lkSfV2X64PlugCbBaseΓ
#assert_std3 lkSfV2X64_accelCbEnv_witPlug_le_tcSccCert
#assert_std3 lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M
#assert_std3 lkSfV2KissatX64_v2Std3_accelPlug_pinDyn_byteSemRoRel8M_dom
#assert_std3 lkSfV2KissatX64_modeVWithJit_accelPlug_pinDyn_fnSpecGen_8M

end LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
