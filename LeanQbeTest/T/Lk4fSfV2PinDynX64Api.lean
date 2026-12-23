/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynKissat
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Cert
public import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
meta import Lean
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 Dynamic 12-Pin Soundness API (`Lk4fSfV2PinDynX64Api`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), `<= std3`, `100%` direct `#assert_std3`
on all public declarations, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new open
hypothesis `structure`/`inductive`/`class`/`abbrev .*Hyp` declarations.

Wires `MR 163` (`UnivV2PinDyn*`) zero-global-hypothesis dynamic 12-pin soundness directly onto
`Lk4fSfV2SoundCapstoneBase`'s real compiled `1,345`-fn `670 KB` x86-64 binary `lkSfV2KissatX64Img`
(`Amd64.Native.byteSemRoRel8M` & `8 MiB` `x64Target.FnSpecGen`):

1. **Direct Upgrades of `lkSfV2X64_accel_all4_ad_master_sound_M0_fl128` (`0` Global Pin Hyps):**
   - `lkSfV2X64_dyn_all4_ad_master_sound_M0_fl128` (`UnivV2PinDynTop` on `lkSfV2X64CanonΨ1b`),
   - `lkSfV2X64_mvKissatCic_all4_ad_master_sound_M0_fl128` (`UnivV2PinDynKissat` concrete
     `mv_kissat_cic` 12-pin soundness with `bvSolve_kissatUnsat_alignedSlabIndep_20`),
   - `lkSfV2X64_dynNb5PF_all4_ad_master_sound_M0_fl128` (parametric dynamic
     `V2Nb5EnvPinnedFaithfulB8` theorem ready for arbitrary-circuit Milestone-4 pin blobs).
2. **Direct `lkSfV2X64CanonΓ` / `lkSfV2X64CanonΓPlain` Realization (Exact `lkSfV2KissatX64Img`
   Environments):**
   - `lkSfV2X64_kissatAccelCodeSpec_mono` & `lkSfV2X64_kissatAccelCodeSpec_nonvacuous_null`,
   - `lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128` (all `4/4` `lk_sf_v2_ad_*` adapters
     directly in `lkSfV2X64CanonΓ ro` & `lkSfV2AdCodeSpec ... ro`),
   - `lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128`,
     `lkSfV2X64_kissatCanonΓ_mvKissatCic_all4_ad_master_sound_M0_fl128`, and
     `lkSfV2X64_kissatCanonΓ_dynNb5PF_all4_ad_master_sound_M0_fl128`.
3. **Direct `Amd64.Native.byteSemRoRel8M`, `8 MiB` `FnSpecGen`, & `JitWpX64` Coupling:**
   - `lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M` &
     `lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M_dom`,
   - `lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M`,
   - `lkSfV2X64_jitWpX64RealizedExecRel` & `lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2PinDynX64Api

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Examples.LeanKernel
open Runtime.ProofsTwoZoneExt (LkExtFramed)
open Core.Spec Env.Spec Env.AddDeclProofs Spec Spec.Model Spec.ModelCast Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound TypeChecker.Spec
open TypeChecker.LocalCtxProofs TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.Engine TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpState
open TypeChecker.EngineWpState2 TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineProofs TypeChecker.LiveAccelWp
open Accel Accel.JitCommon Accel.JitWp Accel.JitWpX64 Accel.Qbe3WpKernelSound
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2 SingleFile.Wp
open SingleFile.Wp2 SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.FullWpL3Plain SingleFile.UnivArenaDriverWpPlain SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcDefEqDeltaWpBase
open SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase SingleFile.UnivTcFullCicBase
open SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3
open SingleFile.UnivTcFullCicClose SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcFullAssemblyWpBase SingleFile.UnivTcZeroAlgBase SingleFile.UnivCbBridgeWpBase
open SingleFile.UnivTcCbUnifiedBase SingleFile.UnivTcEnvBridgeBase SingleFile.UnivTcStrictBridgeBase
open SingleFile.UnivModeVAccelStrictBase SingleFile.UnivModeVAccelStrictDispatch
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundL1
open SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5Recog
open SingleFile.UnivV2AccelSoundNb5 SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2AccelSoundCb
open SingleFile.UnivV2AccelSoundL2Lift SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb SingleFile.UnivV2PinDynTop
open SingleFile.UnivV2PinDynKissat SingleFile.UnivNativeBinSlabIndepBitblast
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileSoundCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtCert LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2PinDynX64Api"

local macro "mlistT" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
local macro "mcoreT" : tactic =>
  `(tactic| exact lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistT))

attribute [local irreducible] sfCanonΓL1 sfV2CanonΓ1bOf sfV2CanonΓ2Of kBudget sfTcNonRecDepth
  lkSfV2TcX64SccCert lkSfV2TcX64PlainSccCert

private theorem pdX64_tcScc_sub_flatten :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ (sccOrder lkSfTcEngine_fns).flatten := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
      a.name = b.name → a = b := by
    intro fs hnd; induction fs with
    | nil => exact fun ha => nomatch ha
    | cons _ _ ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 ha' hb' hnm
  exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem pdX64_tcScc_sub_budgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64BudgetMod.toModule.fns := fun f hf =>
  lkSfV2TcX64BudgetMod_fns_scc_eq ▸ pdX64_tcScc_sub_flatten f hf

private theorem pdX64_budget_M0_fl128 : 4194304 + 26 * 129 * 1024 ≤ 7864320 :=
  lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)

private theorem pdX64_budget_4_le : 4194304 + 4 * 1024 ≤ 7864320 := by decide

private theorem pdX64_budget_k_le {j : Nat} (hj : j < kBudget 0 128 6 0 + 1) :
    4194304 + (sfTcNonRecDepth + j) * 1024 ≤ 7864320 := by
  have hstep := sfTcSound_steps_le_C 0 128 6 (by decide)
  have h1 : sfTcNonRecDepth + j ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have hEq : sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 := rfl
  have h2 : (sfTcNonRecDepth + j) * 1024 ≤ 26 * 129 * 1024 :=
    Nat.mul_le_mul_right 1024 (hEq ▸ h1)
  exact Nat.le_trans (Nat.add_le_add_left h2 4194304) pdX64_budget_M0_fl128

private theorem pdX64_satSplit {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

private theorem pdX64_hasOfSat {Γ : Env} {s : List SpecEntry} (h : Γ.Sat s) (nm : Sym)
    {as bs : List Ty} (S : Spec as bs) (hm : ⟨nm, as, bs, S, false⟩ ∈ s) : Γ.Has nm S :=
  h ⟨nm, as, bs, S, false⟩ hm

private theorem pdX64_liveCert_has_6 {Ψ : CodeSpecEnv} :
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_state_clear_caches" lkTcStateClearCachesSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_init" lkTcInitSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_destroy" lkTcDestroySpec ∧
    (sfFullCompiledTcEnv Ψ).Has "c0_mheap_free" c0MheapFreeSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_inc" lkIncSpec := by
  obtain ⟨hFull, _⟩ := pdX64_satSplit (lkTcStateLiveCertEnv_sat Ψ)
  obtain ⟨h0, hSt⟩ := pdX64_satSplit hFull
  obtain ⟨h1, _⟩ := pdX64_satSplit h0
  obtain ⟨h2, _⟩ := pdX64_satSplit h1
  obtain ⟨hEnv, _⟩ := pdX64_satSplit h2
  obtain ⟨hE0, _⟩ := pdX64_satSplit hEnv
  obtain ⟨hE1, _⟩ := pdX64_satSplit hE0
  obtain ⟨hE2, _⟩ := pdX64_satSplit hE1
  obtain ⟨hE3, _⟩ := pdX64_satSplit hE2
  obtain ⟨hMh, hRt⟩ := pdX64_satSplit hE3
  refine ⟨lkTcStateLiveCert_lift_full
      (pdX64_hasOfSat hSt _ _ (by dsimp only [lkTcStateClosedSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (pdX64_hasOfSat hMh _ _ (by dsimp only [multiHeapSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (pdX64_hasOfSat hSt _ _ (by dsimp only [lkTcStateClosedSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (pdX64_hasOfSat hSt _ _ (by dsimp only [lkTcStateClosedSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (pdX64_hasOfSat hMh _ _ (by dsimp only [multiHeapSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (pdX64_hasOfSat hRt _ _
        (by dsimp only [LeanQbe.T.Examples.LeanKernel.Env.CertSegs.lkEnvRuntimeSpecs]; mlistT))⟩

private theorem pdX64_mTcEnsureErr_mono {Γc : Env} {tc : BitVec 64} {err : BitVec 32} {m1 : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : mTcEnsureErr Γc tc err P1 m1) (hi : ∀ m', P1 m' → P2 m') :
    mTcEnsureErr Γc tc err P2 m1 := by
  rcases h with ⟨cur, R3, h3, hbr⟩; refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc] at hbr ⊢; rcases hbr with ⟨P, h1, h2⟩
    exact ⟨P, h1, fun r m2 hp => hi m2 (h2 r m2 hp)⟩
  · rw [ite_eq_right hc] at hbr ⊢; exact hi _ hbr

private theorem pdX64_wrapExpE_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact pdX64_mTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; rcases hs with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r2 m2 hp2 => himp _ _ (hk2 r2 m2 hp2)⟩

private theorem pdX64_wrapExpB_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact pdX64_mTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; exact himp _ _ hs

private theorem pdX64_lkTcFullRecBelow_core_mono {Γext : Env} {K : Nat} {fn : Fn}
    (hcore : fn ∈ lkTcCoreRecFns)
    (hspec : ∀ Γ xs m Q1 X1 Q2 X2, lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q2 X2) :
    SpecMono (fun xs m Q _ =>
      lkTcFullRecBelow Γext K fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) := by
  intro xs m Q1 Q2 _ _ h himp
  obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff Γext K _ _ _ _ _ _ _).mp h
  refine (lkTcFullRecBelow_iff Γext K _ _ _ _ _ _ _).mpr ⟨j, hj, ?_⟩
  cases j with
  | zero => exact hrec.elim
  | succ _ =>
    exact lkTcFullRecEnv_core_intro hcore
      (hspec _ xs m Q1 _ Q2 _ ((lkTcFullStepEnv_core hcore).mp hrec) himp)

private theorem pdX64_exprMapClearLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprMapSlot} {m : Mem 64},
      lkExprMapClearLoop rt es i ss k1 m → lkExprMapClearLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => pdX64_exprMapClearLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact pdX64_exprMapClearLoop_mono hi hbr

private theorem pdX64_exprMapClearSpec_mono : SpecMono lkExprMapClearSpec := by
  rintro ⟨rt, mp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, pdX64_exprMapClearLoop_mono
      (fun m1 ⟨oldL, R1, hm1, hk1⟩ => ⟨oldL, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem pdX64_exprPsetClearLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprPsetSlot} {m : Mem 64},
      lkExprPsetClearLoop rt es i ss k1 m → lkExprPsetClearLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => pdX64_exprPsetClearLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact pdX64_exprPsetClearLoop_mono hi hbr

private theorem pdX64_exprPsetClearSpec_mono : SpecMono lkExprPsetClearSpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, pdX64_exprPsetClearLoop_mono
      (fun m1 ⟨oldL, R1, hm1, hk1⟩ => ⟨oldL, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem pdX64_clearSpec_mono : SpecMono lkTcStateClearCachesSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, hc⟩ himp
  refine ⟨rt, R, hm, lkCps_mono pdX64_exprMapClearSpec_mono hc fun () _ h =>
    lkCps_mono pdX64_exprMapClearSpec_mono h fun () _ h =>
    lkCps_mono pdX64_exprMapClearSpec_mono h fun () _ h =>
    lkCps_mono pdX64_exprMapClearSpec_mono h fun () _ h =>
    lkCps_mono pdX64_exprMapClearSpec_mono h fun () _ h =>
    lkCps_mono pdX64_exprPsetClearSpec_mono h fun () _ h =>
    lkCps_mono pdX64_exprPsetClearSpec_mono h himp⟩

private theorem pdX64_mallocSpec_mono : SpecMono c0MheapMallocSpec := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ himp
  exact ⟨regs, live, R, hm, fun p m' hres => himp _ _ (hk p m' hres)⟩

private theorem pdX64_freeSpec_mono : SpecMono c0MheapFreeSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ himp
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hlv, hm, hk⟩
    exact ⟨cap, hlv, hm, fun regs' m' hg hm' => himp _ _ (hk regs' m' hg hm')⟩

private theorem pdX64_tcInitSpec_mono : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, saf, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pool, R, hm, hk1⟩ himp
  exact ⟨pool, R, hm, fun m1 hm1 => himp _ _ (hk1 m1 hm1)⟩

private theorem pdX64_tcClearErrSpec_mono : SpecMono lkTcClearErrSpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rt, err, pad, e1, e2, nm, R, hm, hk⟩ himp
  refine ⟨st, rt, err, pad, e1, e2, nm, R, hm, fun m1 hm1 => ?_⟩
  have h1 := hk m1 hm1
  by_cases he1 : e1 ≠ 0#64
  · rw [ite_eq_left he1] at h1 ⊢
    refine lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => ?_
    by_cases he2 : e2 ≠ 0#64
    · rw [ite_eq_left he2] at h2 ⊢
      refine lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => ?_
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h3 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h3 fun _ m4 h4 => himp _ _ h4
      · rw [ite_eq_right hnm] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right he2] at h2 ⊢
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h2 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => himp _ _ h3
      · rw [ite_eq_right hnm] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right he1] at h1 ⊢
    by_cases he2 : e2 ≠ 0#64
    · rw [ite_eq_left he2] at h1 ⊢
      refine lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => ?_
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h2 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => himp _ _ h3
      · rw [ite_eq_right hnm] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right he2] at h1 ⊢
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h1 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => himp _ _ h2
      · rw [ite_eq_right hnm] at h1 ⊢; exact himp _ _ h1

private theorem pdX64_lctxDestroySpec_mono : SpecMono lkLctxDestroySpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hd, ni, pool, R, hm, hk⟩ himp
  exact ⟨hd, ni, pool, R, hm, fun m1 hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 hq => himp _ _ hq⟩

private theorem pdX64_tcDestroySpec_mono : SpecMono lkTcDestroySpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcDestroySpec] at h ⊢
  exact pdX64_tcClearErrSpec_mono _ _ _ _ _ _ h fun () m1 ⟨st, rt, R1, hm1, hd⟩ =>
    ⟨st, rt, R1, hm1, pdX64_lctxDestroySpec_mono _ _ _ _ _ _ hd fun () m2 ⟨lp, hk, R2, hm2, hk2⟩ =>
      ⟨lp, hk, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩⟩

private theorem pdX64_syncMid_eq :
    lkSfV2AdPre_fns = lkSfV2SyncSrc_fns ++
      (lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns := by
  dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns]
  simp only [List.append_assoc]

private theorem pdX64_l1OrL2_disj_rest :
    (∀ nm, nm ∈ lkSfRtLiveMod.fns.map Fn.name ∨ nm ∈ lkSfTcEngine_fns.map Fn.name →
      nm ∉ lkSfV2NbHelperMod.fns.map Fn.name ∧
      nm ∉ lkSfV2AdPre_fns.map Fn.name ∧
      nm ∉ lkSfV2AdPost_fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2SyncSrc_fns.map Fn.name,
      nm ∉ (lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns).map Fn.name) ∧
    (∀ nm ∈ lkSfV2AdCbSrc_fns.map Fn.name, nm ∉ lkSfV2AdPost_fns.map Fn.name) := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  have hSplit : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hSplit] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨hPreNd, _, dPrePost⟩, _⟩, dTcRest⟩, _⟩, dRtRest⟩ := hnd
  have hSyncDisj : ∀ nm ∈ lkSfV2SyncSrc_fns.map Fn.name,
      nm ∉ (lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns).map Fn.name := by
    rw [pdX64_syncMid_eq] at hPreNd
    simp only [List.map_append, List.append_assoc, List.nodup_append] at hPreNd
    intro nm hnm hm
    simp only [List.map_append, List.append_assoc] at hm
    exact hPreNd.2.2 nm hnm nm hm rfl
  have hAdPostDisj : ∀ nm ∈ lkSfV2AdCbSrc_fns.map Fn.name, nm ∉ lkSfV2AdPost_fns.map Fn.name := by
    intro nm hnm hm
    have hPreMem : nm ∈ lkSfV2AdPre_fns.map Fn.name := by
      rw [pdX64_syncMid_eq, List.map_append]; exact List.mem_append_right _ hnm
    exact dPrePost nm hPreMem nm (List.mem_append_left _ hm) rfl
  refine ⟨fun nm hnm => ?_, hSyncDisj, hAdPostDisj⟩
  rcases hnm with hRt | hTc
  · exact ⟨fun h => dRtRest nm hRt nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ h))) rfl,
      fun h => dRtRest nm hRt nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ h)))) rfl,
      fun h => dRtRest nm hRt nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))) rfl⟩
  · exact ⟨fun h => dTcRest nm hTc nm (List.mem_append_left _ h) rfl,
      fun h => dTcRest nm hTc nm (List.mem_append_right _ (List.mem_append_left _ h)) rfl,
      fun h => dTcRest nm hTc nm (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ h))) rfl⟩

private theorem pdX64_sccName_mem_tcEngine {nm : Sym}
    (h : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name) :
    nm ∈ lkSfTcEngine_fns.map Fn.name := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten (pdX64_tcScc_sub_flatten f hf))

private theorem pdX64_reachL1_mem_rt {nm : Sym} {as bs : List Ty}
    (h : (sfTcReachL1Fns.map Fn.sig).contains (nm, as, bs) = true) :
    nm ∈ lkSfRtLiveMod.fns.map Fn.name := by
  obtain ⟨f, hf, hsig⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  have hnm : f.name = nm := congrArg Prod.fst hsig
  exact hnm ▸ List.mem_map_of_mem (sfL1L2_checks_all.2.2.2.2.1.subset hf)

private theorem pdX64_cleanL2_mem_tc {nm : Sym} {as bs : List Ty}
    (h : sfTcCleanL2Sigs.contains (nm, as, bs) = true) :
    nm ∈ lkSfTcEngine_fns.map Fn.name := by
  obtain ⟨f, hf, hsig⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  have hnm : f.name = nm := congrArg Prod.fst hsig
  exact hnm ▸ pdX64_sccName_mem_tcEngine (List.mem_map_of_mem (List.mem_filter.mp hf).1)

private theorem pdX64_cal6_in_l1OrL2 :
    ("lk_tc_state_clear_caches" ∈ lkSfTcEngine_fns.map Fn.name) ∧
    ("c0_mheap_malloc" ∈ lkSfRtLiveMod.fns.map Fn.name) ∧
    ("lk_tc_init" ∈ lkSfTcEngine_fns.map Fn.name) ∧
    ("lk_tc_destroy" ∈ lkSfTcEngine_fns.map Fn.name) ∧
    ("c0_mheap_free" ∈ lkSfRtLiveMod.fns.map Fn.name) ∧
    ("lk_inc" ∈ lkSfRtLiveMod.fns.map Fn.name) := by
  have hS := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [Bool.and_eq_true] at hS
  exact ⟨pdX64_cleanL2_mem_tc hS.1.1.2, pdX64_reachL1_mem_rt hS.1.1.1.1.1,
    pdX64_cleanL2_mem_tc hS.1.2, pdX64_cleanL2_mem_tc hS.2,
    pdX64_reachL1_mem_rt hS.1.1.1.1.2, pdX64_reachL1_mem_rt hS.1.1.1.2⟩

private theorem pdX64_fullRec_le_Γ2 (Ψ1b : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ Ψ1b)
    {n : Nat} (hB : 4194304 + (sfTcNonRecDepth + n) * 1024 ≤ 7864320) {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) n fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    sfV2CanonΓ2Of lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Ψ1b ro fn.name fn.as fn.rs xs m Q X := by
  have hB' : 4194304 + sfTcNonRecDepth * 1024 + n * 1024 ≤ 7864320 := by
    rw [Nat.add_mul, ← Nat.add_assoc] at hB; exact hB
  have hCore := sfV2TcCompiledLiftCore lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    pdX64_tcScc_sub_budgetMod Ψ1b ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
  have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ y m0 P E,
      sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs y m0 P E →
      semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (sfV2CanonΓ1bOf lkSfRtLiveMod Ψ1b ro) (4194304 + sfTcNonRecDepth * 1024)
        lkSfV2TcX64SccCert.chunks ex.name ex.as ex.rs y m0 P E :=
    fun ex hex y m0 P E h =>
      (hCore.2.1 (Nat.le_trans (Nat.le_add_right _ _) hB')).2 ex hex y m0 P E E h
  unfold sfV2CanonΓ2Of extendSemEnv
  rw [ite_eq_left (List.mem_map_of_mem
    (pdX64_tcScc_sub_budgetMod fn (lkTcFullRecMod_fns_sub_l2 fn hfn)))]
  exact lkTcFullRecEnv_le_semL2 lkSfV2TcX64BudgetApi (Nat.le_add_right _ _) hExt hB' hfn hrec

private theorem pdX64_tcAll7_lift_env {Frame : Type} {InBound bud env oc lkenv v okV tc fl}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γ1 Γ2 : Env}
    (hLift : ∀ f : Fn, f ∈ [lk_tc_check, lk_tc_ensure_sort, lk_tc_is_prop, lk_tc_is_def_eq,
        lk_tc_whnf, lk_tc_infer, lk_tc_ensure_sort_core] →
      ∀ xs m Q X, Γ1 f.name f.as f.rs xs m Q X → Γ2 f.name f.as f.rs xs m Q X)
    (h : sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH fl Γ1) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH fl Γ2 :=
  ⟨fun hk hv hi hfp hSe hd hT => hLift lk_tc_whnf (by mlistT) _ _ _ _
      (h.1 hk hv hi hfp hSe hd hT),
   fun hk hv hi hfp hSe hde hlc hpre => hLift lk_tc_infer (by mlistT) _ _ _ _
      (h.2.1 hk hv hi hfp hSe hde hlc hpre),
   fun hk hv hi hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
      hLift lk_tc_is_def_eq (by mlistT) _ _ _ _
        (h.2.2.1 hk hv hi hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp),
   fun hk hv hi hfp hSe hde hdlp heq hlb => hLift lk_tc_check (by mlistT) _ _ _ _
      (h.2.2.2.1 hk hv hi hfp hSe hde hdlp heq hlb),
   fun hk hv hi hfp hSe hSs hd hBw hx heT =>
      let ⟨hc, hs⟩ := h.2.2.2.2.1 hk hv hi hfp hSe hSs hd hBw hx heT
      ⟨hLift lk_tc_ensure_sort_core (by mlistT) _ _ _ _ hc,
       hLift lk_tc_ensure_sort (by mlistT) _ _ _ _ hs⟩,
   fun hk hv hi hfp hSe hde hlc hpre => hLift lk_tc_is_prop (by mlistT) _ _ _ _
      (h.2.2.2.2.2 hk hv hi hfp hSe hde hlc hpre)⟩

private theorem pdX64_fullRecBelow_all7_cic_in
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH} {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ)) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128
      (fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
        g a b xs m Q (fun _ _ _ _ => False)) := by
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE 128
  have hLift : ∀ {fn : Fn} {rk k : Nat} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs},
      fn ∈ lkTcFullRecMod.fns → rk ≤ 6 → k ≤ 128 →
      lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) (kBudget 0 k rk 0) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) →
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) := by
    intro fn rk k xs m Q _ hrk hk hrec
    refine (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mpr
      ⟨kBudget 0 k rk 0, ?_, hrec⟩
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := rk) hk
    unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right 2 hrk; omega
  exact ⟨fun hk hv hm hfp hSe hd heT => hLift (fn := lk_tc_whnf) (by mcoreT) (by decide) hk
      (hfull.lkWhnf_ok hk hv hm hfp hSe hd heT fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_infer) (by mcoreT) (by decide) hk
      (hfull.lkInfer_ok hk hv hm hfp hSe hd hlc hpre fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
      hLift (fn := lk_tc_is_def_eq) (by mcoreT) (by decide) hk
        (hfull.lkIsDefEq_ok hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp
          fun _ H' _ hbr hm' h =>
            ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩),
    fun hk hv hm hfp hSe hd hdlp hΔ hLvlB => hLift (fn := lk_tc_check) (by mcoreT) (by decide) hk
      (hfull.lkCheck_ok hk hv hm hfp hSe hd hdlp hΔ hLvlB
        fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun {H S Fr k Δ lps _ _ x' _ _ _ _} hk hv hm hfp hSe hSs hd hBw hx heT =>
      let P (H' : LkHeapMap) (r : BitVec 64) : Prop := FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')
      ⟨hLift (fn := lk_tc_ensure_sort_core) (by mcoreT) (by decide) hk
        (hfull.lkEnsureSortCore_ok (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
          fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hr
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩),
       hLift (fn := lk_tc_ensure_sort) (rk := 5) (by mcoreT) (by decide) (Nat.le_refl 128) (by
        have hWrap := hfull.ensureSort_ok (Q := fun (ok, r, _, ()) m' =>
          ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧ (ok = true → P H' r))
          hk hv hm hfp hSe hSs hd hBw heT
          fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', fun hok =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := hr hok
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
        have hpos := kBudget_pos 0 128 5 0
        rw [show kBudget 0 128 5 0 = (kBudget 0 128 5 0 - 1) + 1 by omega]
        refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
          (by dsimp only [lkTcCoreRecFns]; mlistT) ?_
        dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
        have hLe : kBudget 0 k 4 0 ≤ kBudget 0 128 5 0 - 1 := by
          have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 4) hk; unfold kBudget at hm1 ⊢; omega
        exact fullWrapExpEH hs hLe lean__tc_ensure_sort (by mcoreT) _ rfl hm hfp
          (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)⟩,
    fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_is_prop) (by mcoreT) (by decide) hk
      (hfull.lkIsProp_ok hk hv hm hfp hSe hd hlc hpre
        fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩

public section

/-! ## 1. Direct Zero-Global-Hyp Upgrades of `lkSfV2X64_accel_all4_ad_master_sound_M0_fl128` -/

/-- **Master Real Compiled `8 MiB` x86-64 Dynamic 12-Pin Accel + All-`4/4` Adapter Soundness
(`M = 0, fl = 128`, ZERO Global `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!):**
direct drop-in upgrade of `Lk4fSfV2SoundCapstoneBase.lkSfV2X64_accel_all4_ad_master_sound_M0_fl128`
instantiating `MR 163` (`UnivV2PinDynTop.sfV2Accel_dyn_all4_ad_master_sound_M0_fl128`) directly on
real compiled `8 MiB` x86-64 `lkSfV2X64CanonDeps`, `lkSfV2TcX64BudgetApi`, `lkSfV2X64CanonΨ1b`,
`lkSfV2X64CanonΓAd`, and `lkSfV2X64AdCode`. -/
theorem lkSfV2X64_dyn_all4_ad_master_sound_M0_fl128
    {Frame : Type} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓAd Ψexec ro) (lkSfV2X64AdCode Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  sfV2Accel_dyn_all4_ad_master_sound_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    pdX64_tcScc_sub_budgetMod Ψexec ro cfg (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    pdX64_budget_M0_fl128 hmE hCb hs hdI hdE hAd

/-- **Concrete Real Compiled `8 MiB` x86-64 `mv_kissat_cic` (`workCap = 8192`, `stubRet = 20`,
12 Pins) Master Soundness (`M = 0, fl = 128`, ZERO Global Pin Hypotheses!):**
instantiates `MR 163` (`UnivV2PinDynKissat.sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128`)
directly on real compiled `8 MiB` x86-64 `lkSfV2X64CanonDeps`, `lkSfV2TcX64BudgetApi`,
`lkSfV2X64CanonΨ1b`, `lkSfV2X64CanonΓAd`, `lkSfV2X64AdCode`, and `[bvSolveVerifiedBin]` (using
`lkSfV2X64_bvSolve_alignedSlabIndep` + `MR 105` `bvSolve_kissatUnsat_alignedSlabIndep_20`). -/
theorem lkSfV2X64_mvKissatCic_all4_ad_master_sound_M0_fl128
    {Frame : Type} {C : NativeBinSyntaxCodec} {budSub bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {symIdx : VExpr}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓAd Ψexec ro) (lkSfV2X64AdCode Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    pdX64_tcScc_sub_budgetMod Ψexec ro cfg hTr (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    pdX64_budget_M0_fl128 hmE hCb hs hdI hdE hAd

/-- **Parametric Real Compiled `8 MiB` x86-64 Dynamic `V2Nb5EnvPinnedFaithfulB8` Master Soundness
(`M = 0, fl = 128`, ZERO Global Pin Hypotheses!):**
instantiates `MR 163` (`UnivV2PinDynKissat.sfV2Accel_dynNb5PF_all4_ad_master_sound_M0_fl128`)
directly on real compiled `8 MiB` x86-64 `lkSfV2X64CanonDeps`, `lkSfV2TcX64BudgetApi`,
`lkSfV2X64CanonΨ1b`, `lkSfV2X64CanonΓAd`, and `lkSfV2X64AdCode` — ready for both `MR 147`
`envV2Nb5Kissat` and arbitrary-circuit Milestone-4 pin blobs! -/
theorem lkSfV2X64_dynNb5PF_all4_ad_master_sound_M0_fl128
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hPinToPF : PinPass →
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          PinPass ∧
          ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
            V2SymMatchesBin symBs bvSolveVerifiedBin ∧
            eE = lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h ∧
            b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ∧
            (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
            LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkV2Nb5OutExpr rc) ∧
            TrExprS env lkenv lps Δ (lkV2Nb5OutExpr rc) (vV2Nb5OutExpr rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
                (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h'))) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓAd Ψexec ro) (lkSfV2X64AdCode Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  sfV2Accel_dynNb5PF_all4_ad_master_sound_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    pdX64_tcScc_sub_budgetMod Ψexec ro cfg (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    pdX64_budget_M0_fl128 hmE hPinToPF hCb hs hdI hdE hAd

/-! ## 2. Direct `lkSfV2X64CanonΓ` / `lkSfV2X64CanonΓPlain` Dynamic 12-Pin Realization -/

/-- Monotonicity of the live `lkSfV2KissatX64Img` Pass-2 acceleration hook table
`lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro`. -/
theorem lkSfV2X64_kissatAccelCodeSpec_mono (ro : RoState) :
    ∀ p as bs, SpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p as bs) := by
  intro p as bs xs m Q1 Q2 X1 X2 ⟨hAddr, has, hbs, hAcc⟩ himp
  refine ⟨hAddr, has, hbs, ?_⟩
  cases has; cases hbs
  have hNm : "lk_sf_v2_accel_cb" = lk_sf_v2_accel_cb.name := rfl
  dsimp only [lkSfV2X64CanonΓPlain, lkSfV2AccelCbMod, foldFnEnv, extendFnEnv] at hAcc ⊢
  rw [ite_eq_left hNm] at hAcc ⊢
  obtain ⟨ha, hr, hwp⟩ := hAcc
  exact ⟨ha, hr, wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ hf => hf) himp (fun _ _ _ _ hf => hf.elim) _ m hwp⟩

/-- Non-vacuous null-input miss (`0#64`) in the live `lkSfV2KissatX64Img` Pass-1 environment
`lkSfV2X64CanonΓPlain ro` AND indirect hook table `lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro`. -/
theorem lkSfV2X64_kissatAccelCodeSpec_nonvacuous_null (ro : RoState) {pV2 : BitVec 64}
    (hAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pV2) {X : XPost} :
    lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro pV2 [i64, i64, i64, i64] [i64]
      (0#64, 0#64, 0#64, 0#64, ()) ∅ (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) X := by
  refine ⟨hAddr, rfl, rfl, ?_⟩
  have hNm : "lk_sf_v2_accel_cb" = lk_sf_v2_accel_cb.name := rfl
  dsimp only [lkSfV2X64CanonΓPlain, lkSfV2AccelCbMod, foldFnEnv, extendFnEnv]
  rw [ite_eq_left hNm]
  refine ⟨rfl, rfl, ?_⟩
  have hFalseM : ∀ {as bs : List Ty},
      SpecMono (fun (_ : Tup Val as) (_ : Mem 64) (_ : Post bs) (_ : XPost) => False) :=
    fun _ _ _ _ _ _ h _ => h.elim
  refine lk_sf_v2_accel_cb_wp ro _ lkSfBotCodeSpec hFalseM hFalseM hFalseM
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim)
    _ ∅ _ _ ?_
  dsimp only [lkSfV2AccelCbSpec]; simp

/-- Real compiled `8 MiB` x86-64 realization of ALL `4/4` `lk_sf_v2_ad_*` adapters directly inside
`lkSfV2X64CanonΓ ro` AND `lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
(lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro` at `M = 0, fl = 128` with live
`Ψ ≤ lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro`! -/
theorem lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γr : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
      (Γr "lk_tc_check" [i64, i64, i64] [i64])
      (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γr "lk_tc_is_prop" [i64, i64] [i32])
      (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32]) := by
  let Ψ1b := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro
  have hCore := sfV2TcCompiledLiftCore lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    pdX64_tcScc_sub_budgetMod Ψ1b ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
  have hCal := hCore.2.2 pdX64_budget_4_le
  have hLive := pdX64_liveCert_has_6 (Ψ := Ψ)
  let Γ2 := sfV2CanonΓ2Of lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Ψ1b ro
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  have hxf2 : EnvXFree Γ2 := by unfold Γ2 sfV2CanonΓ2Of; exact extendSemEnv_xFree _ _ _
  have hxfNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hDisj := pdX64_l1OrL2_disj_rest
  have hCal6 := pdX64_cal6_in_l1OrL2
  have hLiftNb : ∀ {nm as bs} {S : Spec as bs}, nm ∉ lkSfV2NbHelperMod.fns.map Fn.name →
      Γ2.Has nm S → Γnb.Has nm S := by
    intro nm as bs S hnin h xs m Q X hs
    dsimp only [Γnb]; rw [foldFnEnv_eq_of_not_mem hnin]; exact hxf2 _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hClr : Γnb.Has "lk_tc_state_clear_caches" lkTcStateClearCachesSpec :=
    hLiftNb (hDisj.1 _ (Or.inr hCal6.1)).1 fun xs m Q X hs => hCal.1 xs m Q X (hLive.1 xs m Q _ hs)
  have hMal : Γnb.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hLiftNb (hDisj.1 _ (Or.inl hCal6.2.1)).1 fun xs m Q X hs =>
      hCal.2.1 xs m Q X (hLive.2.1 xs m Q _ hs)
  have hInit : Γnb.Has "lk_tc_init" lkTcInitSpec :=
    hLiftNb (hDisj.1 _ (Or.inr hCal6.2.2.1)).1 fun xs m Q X hs =>
      hCal.2.2.1 xs m Q X (hLive.2.2.1 xs m Q _ hs)
  have hDest : Γnb.Has "lk_tc_destroy" lkTcDestroySpec :=
    hLiftNb (hDisj.1 _ (Or.inr hCal6.2.2.2.1)).1 fun xs m Q X hs =>
      hCal.2.2.2.1 xs m Q X (hLive.2.2.2.1 xs m Q _ hs)
  have hFree : Γnb.Has "c0_mheap_free" c0MheapFreeSpec :=
    hLiftNb (hDisj.1 _ (Or.inl hCal6.2.2.2.2.1)).1 fun xs m Q X hs =>
      hCal.2.2.2.2.1 xs m Q X (hLive.2.2.2.2.1 xs m Q _ hs)
  have hInc : Γnb.Has "lk_inc" lkIncSpec :=
    hLiftNb (hDisj.1 _ (Or.inl hCal6.2.2.2.2.2)).1 fun xs m Q X hs =>
      hCal.2.2.2.2.2 xs m Q X (hLive.2.2.2.2.2 xs m Q _ hs)
  let Γsync := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncSrc_fns
  have hxfSync : EnvXFree Γsync := foldFnEnv_xFree _ _ _ _
  have hSyncEq : lkSfV2SyncSrc_fns =
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc] := rfl
  have hPreNb : ∀ (pre : List Fn) {nm as bs} {S : Spec as bs}, nm ∉ pre.map Fn.name →
      Γnb.Has nm S → (foldFnEnv ro lkSfBotCodeSpec Γnb pre).Has nm S := by
    intro pre nm as bs S hnin h xs m Q X hs
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxfNb _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hSyncSplit : ∀ (pre post : List Fn) (f : Fn) (S : Spec f.as f.rs),
      lkSfV2SyncSrc_fns = pre ++ f :: post → f.name ∉ post.map Fn.name →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wp (foldFnEnv ro lkSfBotCodeSpec Γnb pre) f.body xs m Q (fun _ _ _ _ => False)) →
      (∀ xs m Q X1 X2, S xs m Q X1 → S xs m Q X2) → Γsync.Has f.name S := by
    intro pre post f S hEq hnin hwp hX; unfold Γsync; rw [hEq]
    exact foldFnEnv_has_of_funcWp_split hxfNb hnin hwp hX
  let s1 := [lk_sf_v2_tc_err_to_ad_err]
  let s2 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env]
  let s3 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc]
  have hSyncP2 : (foldFnEnv ro lkSfBotCodeSpec Γnb s2).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) := by
    change (foldFnEnv ro lkSfBotCodeSpec Γnb (s1 ++ lk_sf_v2_sync_ctx_env :: [])).Has _ _
    exact foldFnEnv_has_of_funcWp_split hxfNb (by decide)
      (fun xs m Q hs => lk_sf_v2_sync_ctx_env_wp _ pdX64_clearSpec_mono
        (hPreNb s1 (by decide) hClr) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hErrS : Γsync.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
    hSyncSplit [] [lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc]
      lk_sf_v2_tc_err_to_ad_err lkSfTcErrToAdErrSpec hSyncEq (by decide)
      (fun xs m Q hs => lk_sf_v2_tc_err_to_ad_err_wp _ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAllocS : Γsync.Has "lk_sf_v2_alloc_tc" sfV2CbAllocTcSpec :=
    hSyncSplit s2 [lk_sf_v2_free_tc] lk_sf_v2_alloc_tc sfV2CbAllocTcSpec hSyncEq (by decide)
      (fun xs m Q hs => lk_sf_v2_alloc_tc_wp _ (lkSfSyncCtxEnvSpec_mono pdX64_clearSpec_mono)
        pdX64_mallocSpec_mono pdX64_tcInitSpec_mono hSyncP2
        (hPreNb s2 (by decide) hMal) (hPreNb s2 (by decide) hInit) (hPreNb s2 (by decide) hInc)
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hFreeS : Γsync.Has "lk_sf_v2_free_tc" sfCbFreeTcSpec :=
    hSyncSplit s3 [] lk_sf_v2_free_tc sfCbFreeTcSpec hSyncEq (by decide)
      (fun xs m Q hs => lk_sf_v2_free_tc_wp _ pdX64_tcDestroySpec_mono pdX64_freeSpec_mono
        (hPreNb s3 (by decide) hDest) (hPreNb s3 (by decide) hFree) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  let midPre := lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
    lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns
  let Γmid := foldFnEnv ro lkSfBotCodeSpec Γsync midPre
  have hxfMid : EnvXFree Γmid := foldFnEnv_xFree _ _ _ _
  have hSyncNotMid : ∀ nm ∈ lkSfV2SyncSrc_fns.map Fn.name, nm ∉ midPre.map Fn.name := by
    intro nm hnm hm
    exact hDisj.2.1 nm hnm (by
      have hsub : midPre ++ lkSfV2AdCbSrc_fns =
          lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
          lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns := rfl
      rw [← hsub, List.map_append]; exact List.mem_append_left _ hm)
  have hLiftMidSync : ∀ {nm as bs} {S : Spec as bs}, nm ∈ lkSfV2SyncSrc_fns.map Fn.name →
      Γsync.Has nm S → Γmid.Has nm S := by
    intro nm as bs S hnm h xs m Q X hs
    dsimp only [Γmid]; rw [foldFnEnv_eq_of_not_mem (hSyncNotMid nm hnm)]
    exact hxfSync _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hErrM := hLiftMidSync (by
      rw [hSyncEq]
      exact List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_tc_err_to_ad_err) (by mlistT)) hErrS
  have hAllocM := hLiftMidSync (by
      rw [hSyncEq]
      exact List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_alloc_tc) (by mlistT)) hAllocS
  have hFreeM := hLiftMidSync (by
      rw [hSyncEq]
      exact List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_free_tc) (by mlistT)) hFreeS
  have hL2toMid : ∀ {fn : Fn}, fn ∈ lkTcFullRecMod.fns →
      Γmid.Has fn.name
        (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
          fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) := by
    intro fn hfn xs m Q X hbelow
    obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mp hbelow
    have hInTc : fn.name ∈ lkSfTcEngine_fns.map Fn.name :=
      pdX64_sccName_mem_tcEngine (List.mem_map_of_mem (lkTcFullRecMod_fns_sub_l2 fn hfn))
    have ⟨hNotNb, hNotPre, _⟩ := hDisj.1 fn.name (Or.inr hInTc)
    have hNotSync : fn.name ∉ lkSfV2SyncSrc_fns.map Fn.name := fun h => hNotPre (by
      rw [pdX64_syncMid_eq, List.map_append, List.map_append]
      exact List.mem_append_left _ (List.mem_append_left _ h))
    have hNotMid : fn.name ∉ midPre.map Fn.name := fun h => hNotPre (by
      rw [pdX64_syncMid_eq, List.map_append, List.map_append]
      exact List.mem_append_left _ (List.mem_append_right _ h))
    dsimp only [Γmid, Γsync, Γnb]
    rw [foldFnEnv_eq_of_not_mem hNotMid, foldFnEnv_eq_of_not_mem hNotSync,
      foldFnEnv_eq_of_not_mem hNotNb]
    exact pdX64_fullRec_le_Γ2 Ψ1b ro hΨM hΨLe (pdX64_budget_k_le hj) hfn hrec
  have hPreEq : lkSfV2X64CanonΓPre ro = foldFnEnv ro lkSfBotCodeSpec Γmid lkSfV2AdCbSrc_fns := by
    have hΓ2Eq : extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
        (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀)
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) = Γ2 := by
      unfold Γ2 sfV2CanonΓ2Of sfV2CanonΓ1bOf; rfl
    unfold lkSfV2X64CanonΓPre
    dsimp only; rw [hΓ2Eq]
    change foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2AdPre_fns = _
    rw [pdX64_syncMid_eq, foldFnEnv_append _ _ hxfNb, foldFnEnv_append _ _ hxfNb]
  have hPreMid : ∀ (pre : List Fn) {nm as bs} {S : Spec as bs}, nm ∉ pre.map Fn.name →
      Γmid.Has nm S → (foldFnEnv ro lkSfBotCodeSpec Γmid pre).Has nm S := by
    intro pre nm as bs S hnin h xs m Q X hs
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxfMid _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hAdSplit : ∀ (pre post : List Fn) (f : Fn) (S : Spec f.as f.rs),
      lkSfV2AdCbSrc_fns = pre ++ f :: post → f.name ∉ post.map Fn.name →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wp (foldFnEnv ro lkSfBotCodeSpec Γmid pre) f.body xs m Q (fun _ _ _ _ => False)) →
      (∀ xs m Q X1 X2, S xs m Q X1 → S xs m Q X2) →
      (lkSfV2X64CanonΓPre ro).Has f.name S := by
    intro pre post f S hEq hnin hwp hX; rw [hPreEq, hEq]
    exact foldFnEnv_has_of_funcWp_split hxfMid hnin hwp hX
  let Γr : Env := fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ)
    (kBudget 0 128 6 0 + 1) g a b xs m Q (fun _ _ _ _ => False)
  have hAdEq : lkSfV2AdCbSrc_fns =
      [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq] :=
    rfl
  let p1 := [lk_sf_v2_ad_check]
  let p2 := [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort]
  let p3 := [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop]
  have hChkP := hAdSplit [] [lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq]
    lk_sf_v2_ad_check
    (lkSfAdExprCbSpec sfV2CbAllocTcSpec (Γr "lk_tc_check" [i64, i64, i64] [i64])
      sfCbFreeTcSpec 13#32)
    hAdEq (by decide)
    (fun xs m Q hs => lk_sf_v2_ad_check_wp _ sfV2CbAllocTcSpec_mono
      (pdX64_lkTcFullRecBelow_core_mono (fn := lk_tc_check) (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => pdX64_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPreMid [] (by decide) hAllocM)
      (hPreMid [] (by decide) (hL2toMid (fn := lk_tc_check) (by mcoreT)))
      (hPreMid [] (by decide) hErrM) (hPreMid [] (by decide) hFreeM) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
  have hEsP := hAdSplit p1 [lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq]
    lk_sf_v2_ad_ensure_sort
    (lkSfAdExprCbSpec sfV2CbAllocTcSpec (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      sfCbFreeTcSpec 7#32)
    hAdEq (by decide)
    (fun xs m Q hs => lk_sf_v2_ad_ensure_sort_wp _ sfV2CbAllocTcSpec_mono
      (pdX64_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort)
        (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => pdX64_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPreMid p1 (by decide) hAllocM)
      (hPreMid p1 (by decide) (hL2toMid (fn := lk_tc_ensure_sort) (by mcoreT)))
      (hPreMid p1 (by decide) hErrM) (hPreMid p1 (by decide) hFreeM) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
  have hIpP := hAdSplit p2 [lk_sf_v2_ad_is_def_eq]
    lk_sf_v2_ad_is_prop
    (lkSfAdIsPropSpec sfV2CbAllocTcSpec (Γr "lk_tc_is_prop" [i64, i64] [i32]) sfCbFreeTcSpec)
    hAdEq (by decide)
    (fun xs m Q hs => lk_sf_v2_ad_is_prop_wp _ sfV2CbAllocTcSpec_mono
      (pdX64_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop)
        (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => pdX64_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPreMid p2 (by decide) hAllocM)
      (hPreMid p2 (by decide) (hL2toMid (fn := lk_tc_is_prop) (by mcoreT)))
      (hPreMid p2 (by decide) hErrM) (hPreMid p2 (by decide) hFreeM) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
  have hDeqP := hAdSplit p3 []
    lk_sf_v2_ad_is_def_eq
    (lkSfAdIsDefEqSpec sfV2CbAllocTcSpec (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32])
      sfCbFreeTcSpec)
    hAdEq (by decide)
    (fun xs m Q hs => lk_sf_v2_ad_is_def_eq_wp _ sfV2CbAllocTcSpec_mono
      (pdX64_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq)
        (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => pdX64_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPreMid p3 (by decide) hAllocM)
      (hPreMid p3 (by decide) (hL2toMid (fn := lk_tc_is_def_eq) (by mcoreT)))
      (hPreMid p3 (by decide) hErrM) (hPreMid p3 (by decide) hFreeM) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
  have hLiftPost : ∀ {nm as bs} {S : Spec as bs}, nm ∈ lkSfV2AdCbSrc_fns.map Fn.name →
      (lkSfV2X64CanonΓPre ro).Has nm S → (lkSfV2X64CanonΓ ro).Has nm S := by
    intro nm as bs S hnm h xs m Q X hs
    unfold lkSfV2X64CanonΓ; rw [foldFnEnv_eq_of_not_mem (hDisj.2.2 nm hnm)]
    have hxfPre : EnvXFree (lkSfV2X64CanonΓPre ro) := by
      unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _
    exact hxfPre _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hCode : ∀ (f : Fn), f ∈ lkSfV2AdCbSrc_fns → ∀ {p S}, ro.codeAddr f.name = some p →
      (lkSfV2X64CanonΓPre ro).Has f.name S →
      ∀ xs m Q X, S xs m Q X →
        lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro p f.as f.rs xs m Q X :=
    fun f hf {_ _} hp hHas xs m Q X hs => Or.inl ⟨f, hf, hp, rfl, rfl, hHas xs m Q X hs⟩
  exact ⟨⟨hLiftPost (by
        rw [hAdEq]
        exact List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_ad_check) (by mlistT)) hChkP,
      hLiftPost (by
        rw [hAdEq]
        exact List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_ad_ensure_sort) (by mlistT)) hEsP,
      hLiftPost (by
        rw [hAdEq]
        exact List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_ad_is_prop) (by mlistT)) hIpP,
      hLiftPost (by
        rw [hAdEq]
        exact List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_ad_is_def_eq) (by mlistT)) hDeqP⟩,
    hCode lk_sf_v2_ad_check (by rw [hAdEq]; mlistT) hAd.1 hChkP,
    hCode lk_sf_v2_ad_ensure_sort (by rw [hAdEq]; mlistT) hAd.2.1 hEsP,
    hCode lk_sf_v2_ad_is_prop (by rw [hAdEq]; mlistT) hAd.2.2.1 hIpP,
    hCode lk_sf_v2_ad_is_def_eq (by rw [hAdEq]; mlistT) hAd.2.2.2 hDeqP⟩

/-- **Real Compiled `1,345`-Fn `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ`) Zero-Global-Hyp Dynamic
12-Pin Master Soundness (`M = 0, fl = 128`):**
delivers ALL `5` deliverables of `MR 163` (`SfStrictModeVAccelSound`, live `lk_tc_accel_dispatch`,
`bvSolveVerifiedBin` `ModuleOk`, `sfTcAll7CicIn` in BOTH `Γrec` and `lkSfV2X64CanonΓ ro`, and
ALL `4/4` compiled `lk_sf_v2_ad_*` adapters directly in `lkSfV2X64CanonΓ ro` &
`lkSfV2AdCodeSpec ... ro`) over ANY `WFStd3CastB (fun k => k ≤ 8)` env! -/
theorem lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128
    {Frame : Type} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (lkSfV2X64CanonΓ ro) ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) := by
  have hAcc := sfV2Accel_dyn_strictModeVAccelSound cfg hmE hCb
  have h7Rec : sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
        g a b xs m Q (fun _ _ _ _ => False)) :=
    pdX64_fullRecBelow_all7_cic_in hmE hs hdI hdE
  have hDisj := pdX64_l1OrL2_disj_rest.1
  have h7Canon : sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (lkSfV2X64CanonΓ ro) := by
    refine pdX64_tcAll7_lift_env (fun f hf xs m Q X hbelow => ?_) h7Rec
    obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mp hbelow
    have hfm : f ∈ lkTcFullRecMod.fns := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> mcoreT
    have hInTc : f.name ∈ lkSfTcEngine_fns.map Fn.name :=
      pdX64_sccName_mem_tcEngine (List.mem_map_of_mem (lkTcFullRecMod_fns_sub_l2 f hfm))
    obtain ⟨hNotNb, hNotPre, hNotPost⟩ := hDisj f.name (Or.inr hInTc)
    unfold lkSfV2X64CanonΓ lkSfV2X64CanonΓPre
    rw [foldFnEnv_eq_of_not_mem hNotPost, foldFnEnv_eq_of_not_mem hNotPre,
      foldFnEnv_eq_of_not_mem hNotNb]
    have hEq : extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
        (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀)
        (foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
          (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) =
        sfV2CanonΓ2Of lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
          (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀)
          (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) ro := by
      unfold sfV2CanonΓ2Of sfV2CanonΓ1bOf; rfl
    rw [hEq]
    exact pdX64_fullRec_le_Γ2 _ ro hΨM hΨLe (pdX64_budget_k_le hj) hfm hrec
  exact ⟨hAcc, fun hv hm hd heT hQ => sfV2Accel_tcAccelDispatch_sound hΨM hv hAcc hm hd heT hQ,
    fun _ hmem =>
      nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
        lkSfV2X64_bvSolve_alignedSlabIndep hmem,
    h7Rec, h7Canon, lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 ro hΨM hΨLe hAd⟩

/-- **Concrete `mv_kissat_cic` (`workCap = 8192`, `stubRet = 20`, 12 Pins) Master Soundness
Directly in `lkSfV2X64CanonΓ ro` (`1,345`-Fn `lkSfV2KissatX64Img`, `M = 0, fl = 128`, ZERO Global
Pin Hypotheses!):**
connects `V2MvKissatCicHitB8` + `bvSolve_kissatUnsat_alignedSlabIndep_20` directly to
`lkSfV2X64CanonΓ ro` and `lkSfV2AdCodeSpec ... ro`. -/
theorem lkSfV2X64_kissatCanonΓ_mvKissatCic_all4_ad_master_sound_M0_fl128
    {Frame : Type} {C : NativeBinSyntaxCodec} {budSub bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {symIdx : VExpr}
    (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (lkSfV2X64CanonΓ ro) ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128
    (PinPass := lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)) ro cfg hΨM hΨLe hmE
    (fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ =>
      hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
        fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
          hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr
            (fun hw0 hr0 => (v2MvKissatCicHitB8_to_dynHitSound hTr (hhit hw0 hr0)).1) hCore')
    hs hdI hdE hAd

/-- **Parametric Dynamic `V2Nb5EnvPinnedFaithfulB8` Master Soundness Directly in
`lkSfV2X64CanonΓ ro` (`1,345`-Fn `lkSfV2KissatX64Img`, `M = 0, fl = 128`, ZERO Global Pin
Hypotheses!):**
connects arbitrary `PinPass → V2Nb5EnvPinnedFaithfulB8` directly into `lkSfV2X64CanonΓ ro` and
`lkSfV2AdCodeSpec ... ro`. -/
theorem lkSfV2X64_kissatCanonΓ_dynNb5PF_all4_ad_master_sound_M0_fl128
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hPinToPF : PinPass →
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          PinPass ∧
          ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
            V2SymMatchesBin symBs bvSolveVerifiedBin ∧
            eE = lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h ∧
            b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ∧
            (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
            LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkV2Nb5OutExpr rc) ∧
            TrExprS env lkenv lps Δ (lkV2Nb5OutExpr rc) (vV2Nb5OutExpr rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
                (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h'))) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (lkSfV2X64CanonΓ ro) ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128 (PinPass := PinPass) ro cfg hΨM hΨLe
    hmE
    (fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ =>
      hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
        fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
          hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr
            (fun hw0 hr0 => (v2Nb5PFHit_to_dynHitSound hmE hPinToPF (hhit hw0 hr0)).1) hCore')
    hs hdI hdE hAd

/-! ## 3. Direct `Amd64.Native.byteSemRoRel8M`, `8 MiB` `FnSpecGen`, & `JitWpX64` Coupling -/

/-- **Real `1,345`-Fn `lkSfV2KissatX64Img` `Amd64.Native.byteSemRoRel8M` Dynamic 12-Pin Capstone
Lift (`nativeArenaDom`):**
wraps `lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M` + `lkSfV2KissatX64_v2Std3_returns_sound` and
equips the `lkSfV2X64CanonΓ ro` body WP directly with live
`lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128`, `lkSfV2X64_kissatAccelCodeSpec_mono`, and
`rodataMemAt_extract_v2NativeBinTable_and_builtinMv`! -/
theorem lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M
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
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs → Q ins obs) := by
  have hwp : v2Std3ExtractedWpSpec slabLen (nativeArenaDom (v2Std3Abi slabLen) maxBytes) Q :=
    fun ro hconf hAddrs =>
      hbodySpec ro hconf hAddrs (lkSfV2X64_kissatAccelCodeSpec_mono ro)
        (fun {_} hΨM hΨLe {_ _ _ _} hAd =>
          lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 ro hΨM hΨLe hAd)
  have hspec := lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M hmax hwp
  exact ⟨hspec, fun _ _ hdom hret => RoCodeImage.post_of_returns hspec hdom hret⟩

/-- **Custom-Domain `lkSfV2KissatX64Img` `Amd64.Native.byteSemRoRel8M` Dynamic 12-Pin Capstone
Lift (`dom` + `Returns → Q`):**
custom-domain counterpart to `lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M` wrapping
`lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom`. -/
theorem lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M_dom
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
  lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom hdomArena fun ro hconf hAddrs =>
    hbodySpec ro hconf hAddrs (lkSfV2X64_kissatAccelCodeSpec_mono ro)
      (fun {_} hΨM hΨLe {_ _ _ _} hAd =>
        lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 ro hΨM hΨLe hAd)

/-- **Real `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit` on
`lkSfV2KissatX64Img` Coupled with Dynamic 12-Pin Soundness (`M = 0, fl = 128`):**
pairs `lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M` directly with `lkSfV2X64_kissatAccelCodeSpec_mono`
and ALL `4/4` `lk_sf_v2_ad_*` adapters in `lkSfV2X64CanonΓ ro` at the exact
`ro = lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)`! -/
theorem lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M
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
          (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32])) :=
  ⟨lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M baseAddr halign hfit,
   lkSfV2X64_kissatAccelCodeSpec_mono _,
   fun {_} hΨM hΨLe {_ _ _ _} hAd =>
     lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128 _ hΨM hΨLe hAd⟩

/-- Two-stage realized C0 `JitWpX64` execution relation (`emit` under ANY `Realization sem
jitWpX64EmitUnit` followed by execution of emitted x86-64 bytes under `Amd64.Native.byteSem`). -/
@[expose] def lkSfV2X64_jitWpX64RealizedExecRel {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) : Nat → Nat → Nat → Nat → Nat → Prop :=
  fun prog inBuf scrLen rc outBuf =>
    ∃ (progBs inBs : List UInt8) (outCap workWords : Nat) (emitObs jitObs : NativeObs),
      prog = Accel.JitCommon.encodeBytesU8 progBs ∧ inBuf = Accel.JitCommon.encodeBytesU8 inBs ∧
      requiredWpWorkWords progBs.length ≤ workWords ∧
      progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes ∧
      R.image.Returns sem "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords) #[progBs] emitObs ∧
      emitObs.rc.toNat = emitStatusOk ∧
      (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
        Amd64.Native.byteSem jitWpEntrySym
        (jitWpAbi inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen scrLen
          (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth) #[inBs] jitObs ∧
      (rc, outBuf) =
        decodeJitWpOk inBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen jitObs

/-- **Direct `JitWpX64.jitWpX64Emit_realized_sound` → `V2ModeVJitExecSound` Coupling:**
discharges Tier-3 Mode-V JIT execution soundness for ANY realization `R` of `jitWpX64EmitUnit`
(including `jitWpX64EmitX64Real`), complementing Tier-3 null-`prodMk` miss elimination. -/
theorem lkSfV2X64_v2ModeVJitExecSound_of_jitWpX64Emit {sem : NativeSem}
    (R : Realization sem jitWpX64EmitUnit) (hexp : "jitwpx64_emit" ∈ R.exports) :
    V2ModeVJitExecSound (lkSfV2X64_jitWpX64RealizedExecRel R) := by
  intro prog inBuf scrLen rc outBuf hrel hsafe
  rcases hrel with ⟨progBs, inBs, outCap, workWords, emitObs, jitObs,
    rfl, rfl, hws, hfit, hEmit, hrc, hJit, hres⟩
  have hPost := jitWpX64Emit_realized_sound R hexp (Nat.le_trans (Nat.le_max_left _ _) hws)
    hfit hEmit
  have hMetaRel : JitWpEmitMetaRelOf jitWpX64Backend.compileMod progBs outCap emitStatusOk
      (decodeWpEmitMeta emitObs.outs[1]!) emitObs.outs[0]! := by
    have hwork := hPost.2.2.2; unfold JitWpEmitWorkRel at hwork
    have hmeta : JitWpEmitMetaRel progBs outCap emitObs.rc.toNat
        (decodeWpEmitMeta emitObs.outs[1]!) emitObs.outs[0]! := by simpa [hws] using hwork
    rw [hrc] at hmeta; exact hmeta
  exact v2ModeVJitExecSound_of_jitWpEmitC0 jitWpX64Backend
    (Accel.JitCommon.encodeBytesU8 progBs) (Accel.JitCommon.encodeBytesU8 inBs) scrLen rc outBuf
    ⟨progBs, inBs, emitObs.outs[0]!, outCap, decodeWpEmitMeta emitObs.outs[1]!, jitObs,
      rfl, rfl, hMetaRel, hJit, hres⟩ hsafe

/-- **Closed `0`-Hypothesis SysV x86-64 `V2ModeVJitExecSound` on `jitWpX64EmitX64Real`:**
unconditional x86-64 realization of `V2ModeVJitExecSound` paired with `lkSfV2KissatX64Img`. -/
theorem lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64 :
    V2ModeVJitExecSound (lkSfV2X64_jitWpX64RealizedExecRel jitWpX64EmitX64Real) :=
  lkSfV2X64_v2ModeVJitExecSound_of_jitWpX64Emit jitWpX64EmitX64Real List.mem_cons_self

end

#assert_std3 lkSfV2X64_dyn_all4_ad_master_sound_M0_fl128
#assert_std3 lkSfV2X64_mvKissatCic_all4_ad_master_sound_M0_fl128
#assert_std3 lkSfV2X64_dynNb5PF_all4_ad_master_sound_M0_fl128
#assert_std3 lkSfV2X64_kissatAccelCodeSpec_mono
#assert_std3 lkSfV2X64_kissatAccelCodeSpec_nonvacuous_null
#assert_std3 lkSfV2X64_kissatCanonΓ_all4_ad_in_adCode_M0_fl128
#assert_std3 lkSfV2X64_kissatCanonΓ_dyn_all4_ad_master_sound_M0_fl128
#assert_std3 lkSfV2X64_kissatCanonΓ_mvKissatCic_all4_ad_master_sound_M0_fl128
#assert_std3 lkSfV2X64_kissatCanonΓ_dynNb5PF_all4_ad_master_sound_M0_fl128
#assert_std3 lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M
#assert_std3 lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M_dom
#assert_std3 lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M
#assert_std3 lkSfV2X64_jitWpX64RealizedExecRel
#assert_std3 lkSfV2X64_v2ModeVJitExecSound_of_jitWpX64Emit
#assert_std3 lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64

end LeanQbeTest.T.Lk4fSfV2PinDynX64Api
