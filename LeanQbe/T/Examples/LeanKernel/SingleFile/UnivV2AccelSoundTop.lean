/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundL2Lift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Live-Hook Pass-2 Mode-V TC Soundness (`SingleFile/UnivV2AccelSoundTop`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) master functional soundness lifting
unified V2 `lk_sf_v2_accel_cb` (4-arg NativeBin + 5-arg NativeBin + Mode-V CoreVM/JIT) through
**`MR 123` (`UnivTcBudgetStepSound*` at `M = 0, fl = 128`, `minFloor + 26 * 129 * stepCost ≤ maxB`
on `SfL2BudgetApi`!)** to ALL `4` compiled V2 TC adapters:

1. **FrameCalc WPs for ALL `4/4` V2 TC Adapters (`lkSfV2AdCbSrc_fns`):**
   - `lk_sf_v2_ad_check_wp`, `lk_sf_v2_ad_ensure_sort_wp`, `lk_sf_v2_ad_is_prop_wp`,
     `lk_sf_v2_ad_is_def_eq_wp`.
2. **V2 Pass-2 Canonical Realization over `MR 123` (`M = 0, fl = 128`):**
   - `sfV2CanonΓSync_has_v2_helpers` (`lk_sf_v2_{tc_err_to_ad_err,sync_ctx_env,alloc_tc,free_tc}`,
     clamping `max_rec_depth ∈ [1, 64]` and `fuel ∈ [1, 128]`!)
   - `sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128` (direct `sfV2CanonΓAd` + indirect `sfV2AdCode`)
   - `sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128`
3. **ALL `4/4` Live-Hook (`hooks = lk_sf_v2_accel_cb`) V2 TC Adapter CIC Soundness Theorems:**
   - `lk_sf_v2_ad_check_cic_sound_M0_fl128` → `HasTypeCastB` (`TcInferPostCastB`)
   - `lk_sf_v2_ad_ensure_sort_cic_sound_M0_fl128` → `∃ u', HasTypeCastB ... (.sort u')`
   - `lk_sf_v2_ad_is_prop_cic_sound_M0_fl128` → `HasTypeCastB ... (.sort .zero)`
   - `lk_sf_v2_ad_is_def_eq_cic_sound_M0_fl128` → `IsDefEqCastB`
   - `sfV2Accel_all4_ad_master_sound_M0_fl128` (unified capstone combining `SfStrictModeVAccelSound
     cfg Ψ`, live `lk_tc_accel_dispatch` in `sfFullCompiledTcEnv Ψ` & `sfMasterTcCbClosedEnv ro Ψ`,
     unconditional `bvSolveVerifiedBin` `ModuleOk`, `sfTcAll7CicIn`, and ALL `4/4` V2 TC adapters in
     `sfV2CanonΓAd` & `sfV2AdCode` with LIVE `Ψ ≤ sfV2CanonΨ1b` binding `"lk_sf_v2_accel_cb"`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundTop

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.FC LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone Env.Spec Env.AddDeclProofs
open Spec Spec.Model Spec.ModelCast Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.Whnf TypeChecker.Infer
open TypeChecker.DefEq TypeChecker.Engine TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpState TypeChecker.EngineWpState2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic TypeChecker.EngineProofs
open TypeChecker.LiveAccelWp
open Accel Accel.Qbe3WpKernelSound
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.NativeBinCb SingleFile.NativeBinMulti
open SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcDefEqDeltaWpBase
open SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic
open SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicClose
open SingleFile.UnivTcFullCicCastEnv SingleFile.UnivTcFullAssemblyWpBase
open SingleFile.UnivTcZeroAlgBase
open SingleFile.UnivCbBridgeWpBase SingleFile.UnivTcCbUnifiedBase SingleFile.UnivTcEnvBridgeBase
open SingleFile.UnivTcStrictBridgeBase
open SingleFile.UnivModeVAccelStrictBase SingleFile.UnivModeVAccelStrictDispatch
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5Recog
open SingleFile.UnivV2AccelSoundNb5 SingleFile.UnivV2AccelSoundModeVWp
open SingleFile.UnivV2AccelSoundCb SingleFile.UnivV2AccelSoundL2Lift
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelSoundTop leaked arch imports: {arch.toList}"

local macro "mlistT" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
local macro "mcoreT" : tactic =>
  `(tactic| exact lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistT))

attribute [local irreducible] sfCanonΓL1 sfV2CanonΓ1bOf sfV2CanonΓ2Of kBudget

private abbrev t1 : List Ty := [i64]
private abbrev t2 : List Ty := [i64, i64]
private abbrev t3 : List Ty := [i64, i64, i64]

private theorem v2LkTcFullRecBelow_core_mono {Γext : Env} {K : Nat} {fn : Fn}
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

private theorem v2MTcEnsureErr_mono {Γc : Env} {tc : BitVec 64} {err : BitVec 32} {m1 : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : mTcEnsureErr Γc tc err P1 m1) (hi : ∀ m', P1 m' → P2 m') :
    mTcEnsureErr Γc tc err P2 m1 := by
  rcases h with ⟨cur, R3, h3, hbr⟩; refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc] at hbr ⊢; rcases hbr with ⟨P, h1, h2⟩
    exact ⟨P, h1, fun r m2 hp => hi m2 (h2 r m2 hp)⟩
  · rw [ite_eq_right hc] at hbr ⊢; exact hi _ hbr

private theorem v2WrapExpE_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact v2MTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; rcases hs with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩

private theorem v2WrapExpB_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact v2MTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; exact himp _ _ hs

private theorem v2SatSplit {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

private theorem v2HasOfSat {Γ : Env} {s : List SpecEntry} (h : Γ.Sat s) (nm : Sym)
    {as bs : List Ty} (S : Spec as bs) (hm : ⟨nm, as, bs, S, false⟩ ∈ s) : Γ.Has nm S :=
  h ⟨nm, as, bs, S, false⟩ hm

private theorem v2LiveCert_has_6 {Ψ : CodeSpecEnv} :
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_state_clear_caches" lkTcStateClearCachesSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_init" lkTcInitSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_destroy" lkTcDestroySpec ∧
    (sfFullCompiledTcEnv Ψ).Has "c0_mheap_free" c0MheapFreeSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_inc" lkIncSpec := by
  obtain ⟨hFull, _⟩ := v2SatSplit (lkTcStateLiveCertEnv_sat Ψ)
  obtain ⟨h0, hSt⟩ := v2SatSplit hFull
  obtain ⟨h1, _⟩ := v2SatSplit h0
  obtain ⟨h2, _⟩ := v2SatSplit h1
  obtain ⟨hEnv, _⟩ := v2SatSplit h2
  obtain ⟨hE0, _⟩ := v2SatSplit hEnv
  obtain ⟨hE1, _⟩ := v2SatSplit hE0
  obtain ⟨hE2, _⟩ := v2SatSplit hE1
  obtain ⟨hE3, _⟩ := v2SatSplit hE2
  obtain ⟨hMh, hRt⟩ := v2SatSplit hE3
  refine ⟨lkTcStateLiveCert_lift_full
      (v2HasOfSat hSt _ _ (by dsimp only [lkTcStateClosedSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (v2HasOfSat hMh _ _ (by dsimp only [multiHeapSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (v2HasOfSat hSt _ _ (by dsimp only [lkTcStateClosedSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (v2HasOfSat hSt _ _ (by dsimp only [lkTcStateClosedSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (v2HasOfSat hMh _ _ (by dsimp only [multiHeapSpecs]; mlistT)),
    lkTcStateLiveCert_lift_full
      (v2HasOfSat hRt _ _
        (by dsimp only [LeanQbe.T.Examples.LeanKernel.Env.CertSegs.lkEnvRuntimeSpecs]; mlistT))⟩

private theorem v2Sync_names_eq :
    lkSfV2SyncSrc_fns =
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc] :=
  rfl

private theorem v2Ad_names_eq :
    lkSfV2AdCbSrc_fns =
      [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq] :=
  rfl

private theorem v2Budget_M0_fl128_eq :
    sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 := rfl

private theorem v2Budget_4_le_M0_fl128 {minFloor stepCost maxB : Nat}
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB) :
    minFloor + 4 * stepCost ≤ maxB := by
  have h4 : 4 * stepCost ≤ 26 * 129 * stepCost := Nat.mul_le_mul_right stepCost (by decide)
  omega

private theorem v2Budget_k_le_M0_fl128 {minFloor stepCost maxB j : Nat}
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hj : j < kBudget 0 128 6 0 + 1) :
    minFloor + (sfTcNonRecDepth + j) * stepCost ≤ maxB := by
  have hstep := sfTcSound_steps_le_C 0 128 6 (by decide)
  have h1 : sfTcNonRecDepth + j ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have h2 : (sfTcNonRecDepth + j) * stepCost ≤ 26 * 129 * stepCost :=
    Nat.mul_le_mul_right stepCost (v2Budget_M0_fl128_eq ▸ h1)
  omega

private theorem v2ExprMapClearLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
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
          ⟨R2, hm2, fun m3 hm3 => v2ExprMapClearLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact v2ExprMapClearLoop_mono hi hbr

private theorem v2ExprMapClearSpec_mono : SpecMono lkExprMapClearSpec := by
  rintro ⟨rt, mp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, v2ExprMapClearLoop_mono
      (fun m1 ⟨oldL, R1, hm1, hk1⟩ => ⟨oldL, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem v2ExprPsetClearLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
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
          ⟨R2, hm2, fun m3 hm3 => v2ExprPsetClearLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact v2ExprPsetClearLoop_mono hi hbr

private theorem v2ExprPsetClearSpec_mono : SpecMono lkExprPsetClearSpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, v2ExprPsetClearLoop_mono
      (fun m1 ⟨oldL, R1, hm1, hk1⟩ => ⟨oldL, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem v2ClearSpec_mono : SpecMono lkTcStateClearCachesSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, hc⟩ himp
  refine ⟨rt, R, hm, lkCps_mono v2ExprMapClearSpec_mono hc fun () _ h =>
    lkCps_mono v2ExprMapClearSpec_mono h fun () _ h =>
    lkCps_mono v2ExprMapClearSpec_mono h fun () _ h =>
    lkCps_mono v2ExprMapClearSpec_mono h fun () _ h =>
    lkCps_mono v2ExprMapClearSpec_mono h fun () _ h =>
    lkCps_mono v2ExprPsetClearSpec_mono h fun () _ h =>
    lkCps_mono v2ExprPsetClearSpec_mono h himp⟩

private theorem v2MallocSpec_mono : SpecMono c0MheapMallocSpec := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ himp
  exact ⟨regs, live, R, hm, fun p m' hres => himp _ _ (hk p m' hres)⟩

private theorem v2FreeSpec_mono : SpecMono c0MheapFreeSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ himp
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hlv, hm, hk⟩
    exact ⟨cap, hlv, hm, fun regs' m' hg hm' => himp _ _ (hk regs' m' hg hm')⟩

private theorem v2TcInitSpec_mono : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, saf, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pool, R, hm, hk1⟩ himp
  exact ⟨pool, R, hm, fun m1 hm1 => himp _ _ (hk1 m1 hm1)⟩

private theorem v2TcClearErrSpec_mono : SpecMono lkTcClearErrSpec := by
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

private theorem v2LctxDestroySpec_mono : SpecMono lkLctxDestroySpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hd, ni, pool, R, hm, hk⟩ himp
  exact ⟨hd, ni, pool, R, hm, fun m1 hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 hq => himp _ _ hq⟩

private theorem v2TcDestroySpec_mono : SpecMono lkTcDestroySpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcDestroySpec] at h ⊢
  exact v2TcClearErrSpec_mono _ _ _ _ _ _ h fun () m1 ⟨st, rt, R1, hm1, hd⟩ =>
    ⟨st, rt, R1, hm1, v2LctxDestroySpec_mono _ _ _ _ _ _ hd fun () m2 ⟨lp, hk, R2, hm2, hk2⟩ =>
      ⟨lp, hk, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩⟩

public section

/-! ## 1. FrameCalc WPs for ALL `4/4` V2 TC Adapters (`lkSfV2AdCbSrc_fns`) -/

/-- Complete FrameCalc WP for `lk_sf_v2_ad_check` (`KernelV2`). -/
theorem lk_sf_v2_ad_check_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_check" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 13#32 xs m Q X →
      Func.wp Γ lk_sf_v2_ad_check.body xs m Q X := by
  dsimp [lk_sf_v2_ad_check]; rintro ⟨ctx, env, safety, e, lps, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_check_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64
        · subst hr0
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-- Complete FrameCalc WP for `lk_sf_v2_ad_ensure_sort` (`KernelV2`). -/
theorem lk_sf_v2_ad_ensure_sort_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i64]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_ensure_sort" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 7#32 xs m Q X →
      Func.wp Γ lk_sf_v2_ad_ensure_sort.body xs m Q X := by
  dsimp [lk_sf_v2_ad_ensure_sort]; rintro ⟨ctx, env, safety, se, oe, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_ensure_sort_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, R, hm2, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64
        · subst hr0
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
        · simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-- Complete FrameCalc WP for `lk_sf_v2_ad_is_prop` (`KernelV2`). -/
theorem lk_sf_v2_ad_is_prop_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_prop" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdIsPropSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_v2_ad_is_prop.body xs m Q X := by
  dsimp [lk_sf_v2_ad_is_prop]; rintro ⟨ctx, env, safety, ty, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_is_prop_body; dsimp only [lkSfAdIsPropSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h2; subst hr2; rcases h2 with ⟨te, R, hm2, h3⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let e0 := lkSfTcErrToAdErr te
          change sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 _ at h3
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hr2] at h2; dsimp only [sfWriteOptU32] at h2
        by_cases hr1 : r = 1#32 <;>
        · simp only [hr1, ↓reduceIte] at h2
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h2; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h2; rcases h2 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-- Complete FrameCalc WP for `lk_sf_v2_ad_is_def_eq` (`KernelV2`). -/
theorem lk_sf_v2_ad_is_def_eq_wp (Γ : Env)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_op : Spec [i64, i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_def_eq" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdIsDefEqSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_v2_ad_is_def_eq.body xs m Q X := by
  dsimp [lk_sf_v2_ad_is_def_eq]; rintro ⟨ctx, env, safety, t, s, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_is_def_eq_body; dsimp only [lkSfAdIsDefEqSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨old, R, hm1, hk⟩
      sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h2; subst hr2; rcases h2 with ⟨te, R, hm2, h3⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let e0 := lkSfTcErrToAdErr te
          change sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 _ at h3
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨old, R', hm2', hk⟩
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hr2] at h2; dsimp only [sfWriteOptU32] at h2
        by_cases hr1 : r = 1#32 <;>
        · simp only [hr1, ↓reduceIte] at h2
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h2; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h2 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hoe] at h2; rcases h2 with ⟨old, R', hm2', hk⟩
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ hq => by sym => fsteps

/-! ## 2. V2 Pass-2 Mode-V Canonical Environments & `MR 123` (`M = 0, fl = 128`) Realization -/

/-- Canonical V2 `lk_sf_v2_alloc_tc` spec clamping `max_rec_depth ∈ [1, 64]` and `fuel ∈ [1, 128]`.
-/
@[expose] def sfV2CbAllocTcSpec : Spec [i64, i64, i64, i32] [i64] :=
  lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) c0MheapMallocSpec lkTcInitSpec

theorem sfV2CbAllocTcSpec_mono : SpecMono sfV2CbAllocTcSpec :=
  lkSfV2AllocTcSpec_mono (lkSfSyncCtxEnvSpec_mono v2ClearSpec_mono)
    v2MallocSpec_mono v2TcInitSpec_mono

/-- V2 Pass-2 environment extending LIVE `sfV2CanonΓ2` (`hooks = lk_sf_v2_accel_cb`) with the `4`
`lkSfV2SyncSrc_fns` helpers. -/
@[expose] def sfV2CanonΓSync (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec
    (sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) lkSfV2SyncSrc_fns

/-- V2 Pass-2 environment extending `sfV2CanonΓSync` with ALL `4` `lkSfV2AdCbSrc_fns` adapters. -/
@[expose] def sfV2CanonΓAd (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec
    (sfV2CanonΓSync L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) lkSfV2AdCbSrc_fns

/-- Indirect-call `CodeSpecEnv` binding `ro.codeAddr f.name = some p` for `f ∈ lkSfV2AdCbSrc_fns`
directly to `sfV2CanonΓAd`! -/
@[expose] def sfV2AdCode (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (Ψexec : CodeSpecEnv) (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    ∃ f ∈ lkSfV2AdCbSrc_fns, ro.codeAddr f.name = some p ∧
      sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro f.name as bs xs m Q X

/-- Pure `RoState` address-binding predicate for ALL `4` compiled `lk_sf_v2_ad_*` adapters (`0`
open structures!). -/
@[expose] def SfV2AdOpsRoMatch (ro : RoState) (pChk pES pIP pDE : BitVec 64) : Prop :=
  ro.codeAddr "lk_sf_v2_ad_check" = some pChk ∧
  ro.codeAddr "lk_sf_v2_ad_ensure_sort" = some pES ∧
  ro.codeAddr "lk_sf_v2_ad_is_prop" = some pIP ∧
  ro.codeAddr "lk_sf_v2_ad_is_def_eq" = some pDE

/-- Pure `4/4` `lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}` realization predicate in BOTH
direct `Γ` and indirect `Ψc` (with explicit `(64, 128)` clamping via `sfV2CbAllocTcSpec`)! -/
@[expose] def sfV2Ad4SpecsAt (Γ : Env) (Ψc : CodeSpecEnv) (pChk pES pIP pDE : BitVec 64)
    (S_chk : Spec [i64, i64, i64] [i64]) (S_es : Spec [i64, i64, i64] [i64])
    (S_ip : Spec [i64, i64] [i32]) (S_deq : Spec [i64, i64, i64] [i32]) : Prop :=
  (Γ.Has "lk_sf_v2_ad_check" (lkSfAdExprCbSpec sfV2CbAllocTcSpec S_chk sfCbFreeTcSpec 13#32) ∧
   Γ.Has "lk_sf_v2_ad_ensure_sort" (lkSfAdExprCbSpec sfV2CbAllocTcSpec S_es sfCbFreeTcSpec 7#32) ∧
   Γ.Has "lk_sf_v2_ad_is_prop" (lkSfAdIsPropSpec sfV2CbAllocTcSpec S_ip sfCbFreeTcSpec) ∧
   Γ.Has "lk_sf_v2_ad_is_def_eq" (lkSfAdIsDefEqSpec sfV2CbAllocTcSpec S_deq sfCbFreeTcSpec)) ∧
  (∀ xs m Q X, lkSfAdExprCbSpec sfV2CbAllocTcSpec S_chk sfCbFreeTcSpec 13#32 xs m Q X →
    Ψc pChk [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
  (∀ xs m Q X, lkSfAdExprCbSpec sfV2CbAllocTcSpec S_es sfCbFreeTcSpec 7#32 xs m Q X →
    Ψc pES [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
  (∀ xs m Q X, lkSfAdIsPropSpec sfV2CbAllocTcSpec S_ip sfCbFreeTcSpec xs m Q X →
    Ψc pIP [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
  (∀ xs m Q X, lkSfAdIsDefEqSpec sfV2CbAllocTcSpec S_deq sfCbFreeTcSpec xs m Q X →
    Ψc pDE [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)

section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
include deps api hL2Sub

/-- Realize ALL `4/4` `lkSfV2SyncSrc_fns` (`lk_sf_v2_{tc_err_to_ad_err,sync_ctx_env,alloc_tc,
free_tc}`) in `sfV2CanonΓSync` directly over `MR 123` (`sfV2TcCompiledLiftCore`) with LIVE
`Ψ ≤ sfV2CanonΨ1b` binding `"lk_sf_v2_accel_cb"`! -/
theorem sfV2CanonΓSync_has_v2_helpers (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB4 : minFloor + 4 * stepCost ≤ maxB) :
    let ΓS := sfV2CanonΓSync L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
    ΓS.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    ΓS.Has "lk_sf_v2_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) ∧
    ΓS.Has "lk_sf_v2_alloc_tc" sfV2CbAllocTcSpec ∧
    ΓS.Has "lk_sf_v2_free_tc" sfCbFreeTcSpec := by
  have hCal := (sfV2TcCompiledLiftCore deps api hL2Sub
    (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro) ro hL1Le hΨM hΨLe).2.2 hB4
  have hLive := v2LiveCert_has_6 (Ψ := Ψ)
  let Γ2 := sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
  have hxf2 : EnvXFree Γ2 := by
    unfold Γ2 sfV2CanonΓ2 sfV2CanonΓ2Of; exact extendSemEnv_xFree _ _ _
  have hClr : Γ2.Has "lk_tc_state_clear_caches" lkTcStateClearCachesSpec :=
    fun xs m Q X hs => hCal.1 xs m Q X (hLive.1 xs m Q _ hs)
  have hMal : Γ2.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    fun xs m Q X hs => hCal.2.1 xs m Q X (hLive.2.1 xs m Q _ hs)
  have hInit : Γ2.Has "lk_tc_init" lkTcInitSpec :=
    fun xs m Q X hs => hCal.2.2.1 xs m Q X (hLive.2.2.1 xs m Q _ hs)
  have hDest : Γ2.Has "lk_tc_destroy" lkTcDestroySpec :=
    fun xs m Q X hs => hCal.2.2.2.1 xs m Q X (hLive.2.2.2.1 xs m Q _ hs)
  have hFree : Γ2.Has "c0_mheap_free" c0MheapFreeSpec :=
    fun xs m Q X hs => hCal.2.2.2.2.1 xs m Q X (hLive.2.2.2.2.1 xs m Q _ hs)
  have hInc : Γ2.Has "lk_inc" lkIncSpec :=
    fun xs m Q X hs => hCal.2.2.2.2.2 xs m Q X (hLive.2.2.2.2.2 xs m Q _ hs)
  have hPre : ∀ (pre : List Fn) {nm as bs} {S : Spec as bs}, nm ∉ pre.map Fn.name →
      Γ2.Has nm S → (foldFnEnv ro sfBotCodeSpec Γ2 pre).Has nm S := by
    intro pre nm as bs S hnin h xs m Q X hs
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxf2 _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hSplit : ∀ (pre post : List Fn) (f : Fn) (S : Spec f.as f.rs),
      lkSfV2SyncSrc_fns = pre ++ f :: post → f.name ∉ post.map Fn.name →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wp (foldFnEnv ro sfBotCodeSpec Γ2 pre) f.body xs m Q (fun _ _ _ _ => False)) →
      (∀ xs m Q X1 X2, S xs m Q X1 → S xs m Q X2) →
      (sfV2CanonΓSync L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro).Has f.name S := by
    intro pre post f S hEq hnin hwp hX; unfold sfV2CanonΓSync; rw [hEq]
    exact foldFnEnv_has_of_funcWp_split hxf2 hnin hwp hX
  let p1 := [lk_sf_v2_tc_err_to_ad_err]
  let p2 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env]
  let p3 := [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc]
  have hSyncP2 : (foldFnEnv ro sfBotCodeSpec Γ2 p2).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) := by
    change (foldFnEnv ro sfBotCodeSpec Γ2 (p1 ++ lk_sf_v2_sync_ctx_env :: [])).Has _ _
    exact foldFnEnv_has_of_funcWp_split hxf2 (by decide)
      (fun xs m Q hs => lk_sf_v2_sync_ctx_env_wp _ v2ClearSpec_mono
        (hPre p1 (by decide) hClr) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  refine ⟨hSplit [] [lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc]
      lk_sf_v2_tc_err_to_ad_err lkSfTcErrToAdErrSpec v2Sync_names_eq (by decide)
      (fun xs m Q hs => lk_sf_v2_tc_err_to_ad_err_wp _ xs m Q _ hs) (fun _ _ _ _ _ h => h),
    hSplit p1 [lk_sf_v2_alloc_tc, lk_sf_v2_free_tc]
      lk_sf_v2_sync_ctx_env (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) v2Sync_names_eq
      (by decide) (fun xs m Q hs => lk_sf_v2_sync_ctx_env_wp _ v2ClearSpec_mono
        (hPre p1 (by decide) hClr) xs m Q _ hs) (fun _ _ _ _ _ h => h),
    hSplit p2 [lk_sf_v2_free_tc] lk_sf_v2_alloc_tc sfV2CbAllocTcSpec v2Sync_names_eq (by decide)
      (fun xs m Q hs => lk_sf_v2_alloc_tc_wp _ (lkSfSyncCtxEnvSpec_mono v2ClearSpec_mono)
        v2MallocSpec_mono v2TcInitSpec_mono hSyncP2
        (hPre p2 (by decide) hMal) (hPre p2 (by decide) hInit) (hPre p2 (by decide) hInc)
        xs m Q _ hs) (fun _ _ _ _ _ h => h),
    hSplit p3 [] lk_sf_v2_free_tc sfCbFreeTcSpec v2Sync_names_eq (by decide)
      (fun xs m Q hs => lk_sf_v2_free_tc_wp _ v2TcDestroySpec_mono v2FreeSpec_mono
        (hPre p3 (by decide) hDest) (hPre p3 (by decide) hFree) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)⟩

/-- **Complete `4/4` V2 `lk_sf_v2_ad_*` Budget-Stepped Realization at `M = 0, fl = 128`:**
under `minFloor + 26 * 129 * stepCost ≤ maxB` on `SfL2BudgetApi`, lifts ALL `4/4` real compiled
`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}` callbacks directly into `sfV2CanonΓAd` AND
indirect `sfV2AdCode` with LIVE `Ψ ≤ sfV2CanonΨ1b ... Ψexec ro` binding `"lk_sf_v2_accel_cb"`! -/
theorem sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128 (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K "lk_tc_check" t3 t1 xs m Q
        (fun _ _ _ _ => False))
      (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K "lk_tc_ensure_sort" t3 t1 xs m Q
        (fun _ _ _ _ => False))
      (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K "lk_tc_is_prop" t2 [i32] xs m Q
        (fun _ _ _ _ => False))
      (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K "lk_tc_is_def_eq" t3 [i32] xs m Q
        (fun _ _ _ _ => False)) := by
  have hCb := sfV2CanonΓSync_has_v2_helpers deps api hL2Sub Ψexec ro hL1Le hΨM hΨLe
    (v2Budget_4_le_M0_fl128 hB)
  let ΓS := sfV2CanonΓSync L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
  have hxfS : EnvXFree ΓS := by unfold ΓS sfV2CanonΓSync; exact foldFnEnv_xFree _ _ _ _
  have hL2toS : ∀ {fn : Fn}, fn ∈ lkTcFullRecMod.fns → fn.name ∉ lkSfV2SyncSrc_fns.map Fn.name →
      ΓS.Has fn.name
        (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
          fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) := by
    intro fn hfn hnin xs m Q X hbelow
    obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mp hbelow
    unfold ΓS sfV2CanonΓSync; rw [foldFnEnv_eq_of_not_mem hnin]
    exact lkTcFullRecEnv_compiled_le_sfV2CanonΓ2 deps api hL2Sub Ψexec ro hL1Le hΨM hΨLe
      (v2Budget_k_le_M0_fl128 hB hj) hfn hrec
  have hPre : ∀ (pre : List Fn) {nm as bs} {S : Spec as bs}, nm ∉ pre.map Fn.name →
      ΓS.Has nm S → (foldFnEnv ro sfBotCodeSpec ΓS pre).Has nm S := by
    intro pre nm as bs S hnin h xs m Q X hs
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxfS _ _ _ _ _ _ _ _ (h xs m Q X hs)
  have hAdSplit : ∀ (pre post : List Fn) (f : Fn) (S : Spec f.as f.rs),
      lkSfV2AdCbSrc_fns = pre ++ f :: post → f.name ∉ post.map Fn.name →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wp (foldFnEnv ro sfBotCodeSpec ΓS pre) f.body xs m Q (fun _ _ _ _ => False)) →
      (∀ xs m Q X1 X2, S xs m Q X1 → S xs m Q X2) →
      (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro).Has f.name S := by
    intro pre post f S hEq hnin hwp hX; unfold sfV2CanonΓAd; rw [hEq]
    exact foldFnEnv_has_of_funcWp_split hxfS hnin hwp hX
  let Γr : Env := fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ)
    (kBudget 0 128 6 0 + 1) g a b xs m Q (fun _ _ _ _ => False)
  let p1 := [lk_sf_v2_ad_check]
  let p2 := [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort]
  let p3 := [lk_sf_v2_ad_check, lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop]
  have hChk := hAdSplit [] [lk_sf_v2_ad_ensure_sort, lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq]
    lk_sf_v2_ad_check
    (lkSfAdExprCbSpec sfV2CbAllocTcSpec (Γr "lk_tc_check" t3 t1) sfCbFreeTcSpec 13#32)
    v2Ad_names_eq (by decide)
    (fun xs m Q hs => lk_sf_v2_ad_check_wp _ sfV2CbAllocTcSpec_mono
      (v2LkTcFullRecBelow_core_mono (fn := lk_tc_check) (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => v2WrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPre [] (by decide) hCb.2.2.1)
      (hPre [] (by decide) (hL2toS (fn := lk_tc_check) (by mcoreT) (by decide)))
      (hPre [] (by decide) hCb.1) (hPre [] (by decide) hCb.2.2.2) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
  have hEs := hAdSplit p1 [lk_sf_v2_ad_is_prop, lk_sf_v2_ad_is_def_eq]
    lk_sf_v2_ad_ensure_sort
    (lkSfAdExprCbSpec sfV2CbAllocTcSpec (Γr "lk_tc_ensure_sort" t3 t1) sfCbFreeTcSpec 7#32)
    v2Ad_names_eq (by decide)
    (fun xs m Q hs => lk_sf_v2_ad_ensure_sort_wp _ sfV2CbAllocTcSpec_mono
      (v2LkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort)
        (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => v2WrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPre p1 (by decide) hCb.2.2.1)
      (hPre p1 (by decide) (hL2toS (fn := lk_tc_ensure_sort) (by mcoreT) (by decide)))
      (hPre p1 (by decide) hCb.1) (hPre p1 (by decide) hCb.2.2.2) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
  have hIp := hAdSplit p2 [lk_sf_v2_ad_is_def_eq]
    lk_sf_v2_ad_is_prop
    (lkSfAdIsPropSpec sfV2CbAllocTcSpec (Γr "lk_tc_is_prop" t2 [i32]) sfCbFreeTcSpec)
    v2Ad_names_eq (by decide)
    (fun xs m Q hs => lk_sf_v2_ad_is_prop_wp _ sfV2CbAllocTcSpec_mono
      (v2LkTcFullRecBelow_core_mono (fn := lk_tc_is_prop)
        (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => v2WrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPre p2 (by decide) hCb.2.2.1)
      (hPre p2 (by decide) (hL2toS (fn := lk_tc_is_prop) (by mcoreT) (by decide)))
      (hPre p2 (by decide) hCb.1) (hPre p2 (by decide) hCb.2.2.2) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
  have hDeq := hAdSplit p3 []
    lk_sf_v2_ad_is_def_eq
    (lkSfAdIsDefEqSpec sfV2CbAllocTcSpec (Γr "lk_tc_is_def_eq" t3 [i32]) sfCbFreeTcSpec)
    v2Ad_names_eq (by decide)
    (fun xs m Q hs => lk_sf_v2_ad_is_def_eq_wp _ sfV2CbAllocTcSpec_mono
      (v2LkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq)
        (by dsimp only [lkTcCoreRecFns]; mlistT)
        fun _ _ _ _ X1 _ X2 h hi => v2WrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      sfCbFreeTcSpec_mono (hPre p3 (by decide) hCb.2.2.1)
      (hPre p3 (by decide) (hL2toS (fn := lk_tc_is_def_eq) (by mcoreT) (by decide)))
      (hPre p3 (by decide) hCb.1) (hPre p3 (by decide) hCb.2.2.2) xs m Q _ hs)
    (fun _ _ _ _ _ h => h)
  have hCode : ∀ (f : Fn), f ∈ lkSfV2AdCbSrc_fns → ∀ {p S}, ro.codeAddr f.name = some p →
      (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro).Has f.name S →
      ∀ xs m Q X, S xs m Q X →
        sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro p f.as f.rs xs m Q X :=
    fun f hf {_ _} hp hHas xs m Q X hs => ⟨f, hf, hp, hHas xs m Q X hs⟩
  exact ⟨⟨hChk, hEs, hIp, hDeq⟩,
    hCode lk_sf_v2_ad_check (by rw [v2Ad_names_eq]; simp) hAd.1 hChk,
    hCode lk_sf_v2_ad_ensure_sort (by rw [v2Ad_names_eq]; simp) hAd.2.1 hEs,
    hCode lk_sf_v2_ad_is_prop (by rw [v2Ad_names_eq]; simp) hAd.2.2.1 hIp,
    hCode lk_sf_v2_ad_is_def_eq (by rw [v2Ad_names_eq]; simp) hAd.2.2.2 hDeq⟩

/-- **Unified `7/7` TC + `4/4` V2 Adapter CIC Soundness at `M = 0, fl = 128` (`MR 123`):**
combines `sfTcAll7CicIn` at `M = 0, fl = 128` with ALL `4/4` compiled `lk_sf_v2_ad_*` adapters in
`sfV2CanonΓAd` & `sfV2AdCode` under `minFloor + 26 * 129 * stepCost ≤ maxB` and LIVE
`Ψ ≤ sfV2CanonΨ1b` binding `"lk_sf_v2_accel_cb"`! -/
theorem sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" t3 t1) (Γrec "lk_tc_ensure_sort" t3 t1)
      (Γrec "lk_tc_is_prop" t2 [i32]) (Γrec "lk_tc_is_def_eq" t3 [i32]) := by
  have hAd4 := sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
    hΨM hΨLe hB hAd
  -- Directly derive `sfTcAll7CicIn` without requiring V1 `SfAdOpsRoMatch`:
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
  refine ⟨⟨fun hk hv hm hfp hSe hd heT => hLift (fn := lk_tc_whnf) (by mcoreT) (by decide) hk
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
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩, hAd4⟩

/-! ## 3. ALL `4/4` Live-Hook V2 TC Adapter CIC Soundness Master Theorems (`M = 0, fl = 128`) -/

/-- **V2 Live-Hook Adapter 1 (`lk_sf_v2_ad_check` → `HasTypeCastB` at `M = 0, fl = 128`):**
whenever compiled `lk_sf_v2_ad_check` runs in `sfV2CanonΓAd` (and indirectly via `sfV2AdCode` at
`pChk`) with LIVE `hooks = lk_sf_v2_accel_cb` and returns `r ≠ 0#64`, `TcInferPostCastB` holds for
`eE` and `r` (giving `HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] e' ty'`)! -/
theorem lk_sf_v2_ad_check_cic_sound_M0_fl128
    {Frame : Type} {bud env oc lkenv v okV rt pool st}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    {ctx envP e lp outErr : BitVec 64} {safety : BitVec 32} {eE : LkExpr}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {lps : List LkName}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (invHOf : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (hTriad : ∀ tc,
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc) 0
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ))
    (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e) (hde : LiveExprIn H e eE)
    (hdlp : LiveLpsIn H lp lps) (hLvlB : LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE)
    (hEnter : lkCps sfV2CbAllocTcSpec (ctx, envP, 0#64, safety, ())
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#64, ()) m2)
        else ∃ k, k ≤ 128 ∧ invHOf tc H Fr .empty lps k m1 ∧
          ∀ (r : BitVec 64) (H' : LkHeapMap) (m2 : Mem 64),
            BorrowStepH S H H' → invHOf tc H' Fr .empty lps k m2 →
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB (fun k => k ≤ 8) bud env oc lkenv lps v H' .empty eE r) →
            ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
              let e0 := lkSfTcErrToAdErr te
              let err := if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0
              sfWriteOptU32 outErr err m2 (fun m3 =>
                lkCps sfCbFreeTcSpec (tc, ()) (fun () m4 => Q (r, ()) m4) m3)) m) :
    sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
      "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, lp, outErr, ()) m Q X ∧
    sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
      pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, lp, outErr, ()) m Q X := by
  have hAd4 := sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
    hΨM hΨLe hB hAd
  have hSpec : lkSfAdExprCbSpec sfV2CbAllocTcSpec
      (fun xs m0 Q0 _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
        "lk_tc_check" t3 t1 xs m0 Q0 (fun _ _ _ _ => False))
      sfCbFreeTcSpec 13#32 (ctx, envP, safety, e, lp, outErr, ()) m Q X := by
    dsimp only [lkSfAdExprCbSpec]
    refine lkCps_mono sfV2CbAllocTcSpec_mono hEnter fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases htc : tc = 0#64; · rw [ite_eq_left htc] at h1 ⊢; exact h1
    rw [ite_eq_right htc] at h1 ⊢
    rcases h1 with ⟨k, hk, hinv, hPost⟩
    obtain ⟨hs, hdI, hdE⟩ := hTriad tc
    have h7 := (sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
      hΨM hΨLe hB hmE hs hdI hdE hAd).1
    have hChk := h7.2.2.2.1 (X := fun _ _ _ _ => False) hk hv hinv hfp hSe hde hdlp rfl hLvlB
    exact v2LkTcFullRecBelow_core_mono (fn := lk_tc_check) (by dsimp only [lkTcCoreRecFns]; mlistT)
      (fun _ _ _ _ X1 _ X2 h hi => v2WrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hChk
      (fun _ _ ⟨H', hbr, hinv', hr⟩ => hPost _ H' _ hbr hinv' hr)
  exact ⟨hAd4.1.1 _ _ _ _ hSpec, hAd4.2.1 _ _ _ _ hSpec⟩

/-- **V2 Live-Hook Adapter 2 (`lk_sf_v2_ad_ensure_sort` → `∃ u, HasTypeCastB ... (.sort u)` at
`M = 0, fl = 128`):**
whenever compiled `lk_sf_v2_ad_ensure_sort` returns `r ≠ 0#64` with LIVE
`hooks = lk_sf_v2_accel_cb`, `r` is a live `.sort uE` whose denotation `u'` satisfies
`HasTypeCastB ... x' (.sort u')`! -/
theorem lk_sf_v2_ad_ensure_sort_cic_sound_M0_fl128
    {Frame : Type} {bud env oc lkenv v okV rt pool st}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    {ctx envP e s outErr : BitVec 64} {safety : BitVec 32} {x' e' : VExpr} {w : VLevel}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {lps : List LkName}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (invHOf : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (hTriad : ∀ tc,
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc) 0
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ))
    (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H .empty e e')
    (hBw : w.eval v ≤ 8)
    (hx : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' e')
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] e' (.sort w))
    (hEnter : lkCps sfV2CbAllocTcSpec (ctx, envP, 0#64, safety, ())
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#64, ()) m2)
        else ∃ k, k ≤ 128 ∧ invHOf tc H Fr .empty lps k m1 ∧
          ∀ (r : BitVec 64) (H' : LkHeapMap) (m2 : Mem 64),
            BorrowStepH S H H' → invHOf tc H' Fr .empty lps k m2 →
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u')) →
            ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
              let e0 := lkSfTcErrToAdErr te
              let err := if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0
              sfWriteOptU32 outErr err m2 (fun m3 =>
                lkCps sfCbFreeTcSpec (tc, ()) (fun () m4 => Q (r, ()) m4) m3)) m) :
    sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
      "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, s, outErr, ()) m Q X ∧
    sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
      pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, s, outErr, ()) m Q X := by
  have hAd4 := sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
    hΨM hΨLe hB hAd
  have hSpec : lkSfAdExprCbSpec sfV2CbAllocTcSpec
      (fun xs m0 Q0 _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
        "lk_tc_ensure_sort" t3 t1 xs m0 Q0 (fun _ _ _ _ => False))
      sfCbFreeTcSpec 7#32 (ctx, envP, safety, e, s, outErr, ()) m Q X := by
    dsimp only [lkSfAdExprCbSpec]
    refine lkCps_mono sfV2CbAllocTcSpec_mono hEnter fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases htc : tc = 0#64; · rw [ite_eq_left htc] at h1 ⊢; exact h1
    rw [ite_eq_right htc] at h1 ⊢
    rcases h1 with ⟨k, hk, hinv, hPost⟩
    obtain ⟨hs, hdI, hdE⟩ := hTriad tc
    have h7 := (sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
      hΨM hΨLe hB hmE hs hdI hdE hAd).1
    have hEs := (h7.2.2.2.2.1 (X := fun _ _ _ _ => False) hk hv hinv hfp hSe hSs hd hBw hx heT).2
    exact v2LkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort)
      (by dsimp only [lkTcCoreRecFns]; mlistT)
      (fun _ _ _ _ X1 _ X2 h hi => v2WrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hEs
      (fun _ _ ⟨H', hbr, hinv', hr⟩ => hPost _ H' _ hbr hinv' hr)
  exact ⟨hAd4.1.2.1 _ _ _ _ hSpec, hAd4.2.2.1 _ _ _ _ hSpec⟩

/-- **V2 Live-Hook Adapter 3 (`lk_sf_v2_ad_is_prop` → `HasTypeCastB ... (.sort .zero)` at
`M = 0, fl = 128`):**
whenever compiled `lk_sf_v2_ad_is_prop` returns `1#32` with LIVE `hooks = lk_sf_v2_accel_cb`,
`∃ e', TrExprS env lkenv lps .empty eE e' ∧ HasTypeCastB ... e' (.sort .zero)`! -/
theorem lk_sf_v2_ad_is_prop_cic_sound_M0_fl128
    {Frame : Type} {bud env oc lkenv v okV rt pool st}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    {ctx envP e outErr : BitVec 64} {safety : BitVec 32} {eE : LkExpr}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {lps : List LkName}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (invHOf : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (hTriad : ∀ tc,
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc) 0
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ))
    (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e) (hde : LiveExprIn H e eE)
    (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u')
    (hEnter : lkCps sfV2CbAllocTcSpec (ctx, envP, 0#64, safety, ())
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#32, ()) m2)
        else ∃ k, k ≤ 128 ∧ invHOf tc H Fr .empty lps k m1 ∧
          ∀ (res : BitVec 32) (H' : LkHeapMap) (m2 : Mem 64),
            BorrowStepH S H H' → invHOf tc H' Fr .empty lps k m2 →
            (res = 1#32 → ∃ e', TrExprS env lkenv lps .empty eE e' ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] e' (.sort .zero)) →
            if res = 2#32 then
              ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
                let e0 := lkSfTcErrToAdErr te
                sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 (fun m3 =>
                  lkCps sfCbFreeTcSpec (tc, ()) (fun () m4 => Q (0#32, ()) m4) m3)
            else sfWriteOptU32 outErr 0#32 m2 (fun m3 =>
              lkCps sfCbFreeTcSpec (tc, ())
                (fun () m4 => Q (if res = 1#32 then 1#32 else 0#32, ()) m4) m3)) m) :
    sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
      "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
      (ctx, envP, safety, e, outErr, ()) m Q X ∧
    sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
      pIP [i64, i64, i32, i64, i64] [i32]
      (ctx, envP, safety, e, outErr, ()) m Q X := by
  have hAd4 := sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
    hΨM hΨLe hB hAd
  have hSpec : lkSfAdIsPropSpec sfV2CbAllocTcSpec
      (fun xs m0 Q0 _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
        "lk_tc_is_prop" t2 [i32] xs m0 Q0 (fun _ _ _ _ => False))
      sfCbFreeTcSpec (ctx, envP, safety, e, outErr, ()) m Q X := by
    dsimp only [lkSfAdIsPropSpec]
    refine lkCps_mono sfV2CbAllocTcSpec_mono hEnter fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases htc : tc = 0#64; · rw [ite_eq_left htc] at h1 ⊢; exact h1
    rw [ite_eq_right htc] at h1 ⊢
    rcases h1 with ⟨k, hk, hinv, hPost⟩
    obtain ⟨hs, hdI, hdE⟩ := hTriad tc
    have h7 := (sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
      hΨM hΨLe hB hmE hs hdI hdE hAd).1
    have hIp := h7.2.2.2.2.2 (X := fun _ _ _ _ => False) hk hv hinv hfp hSe hde hlc hpre
    exact v2LkTcFullRecBelow_core_mono (fn := lk_tc_is_prop)
      (by dsimp only [lkTcCoreRecFns]; mlistT)
      (fun _ _ _ _ X1 _ X2 h hi => v2WrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hIp
      (fun _ _ ⟨H', hbr, hinv', hr⟩ => hPost _ H' _ hbr hinv' fun h1 => (hr h1).2)
  exact ⟨hAd4.1.2.2.1 _ _ _ _ hSpec, hAd4.2.2.2.1 _ _ _ _ hSpec⟩

/-- **V2 Live-Hook Adapter 4 (`lk_sf_v2_ad_is_def_eq` → `IsDefEqCastB` at `M = 0, fl = 128`):**
whenever compiled `lk_sf_v2_ad_is_def_eq` returns `1#32` with LIVE `hooks = lk_sf_v2_accel_cb`,
`IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' A`! -/
theorem lk_sf_v2_ad_is_def_eq_cic_sound_M0_fl128
    {Frame : Type} {bud env oc lkenv v okV rt pool st}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    {ctx envP t s outErr : BitVec 64} {safety : BitVec 32} {tE sE : LkExpr} {t' s' A : VExpr}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {lps : List LkName}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (invHOf : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (hTriad : ∀ tc,
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc) 0
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ))
    (hv : okV lps) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdt : LiveExprIn H t tE) (hds : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE)
    (hcohS : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hp : TcDefEqPairCastB (fun k => k ≤ 8) bud env oc lps v .empty tE sE t' s' A)
    (hEnter : lkCps sfV2CbAllocTcSpec (ctx, envP, 0#64, safety, ())
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#32, ()) m2)
        else ∃ k, k ≤ 128 ∧ invHOf tc H Fr .empty lps k m1 ∧
          ∀ (res : BitVec 32) (H' : LkHeapMap) (m2 : Mem 64),
            BorrowStepH S H H' → invHOf tc H' Fr .empty lps k m2 →
            (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' A) →
            if res = 2#32 then
              ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
                let e0 := lkSfTcErrToAdErr te
                sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 (fun m3 =>
                  lkCps sfCbFreeTcSpec (tc, ()) (fun () m4 => Q (0#32, ()) m4) m3)
            else sfWriteOptU32 outErr 0#32 m2 (fun m3 =>
              lkCps sfCbFreeTcSpec (tc, ())
                (fun () m4 => Q (if res = 1#32 then 1#32 else 0#32, ()) m4) m3)) m) :
    sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
      "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
      (ctx, envP, safety, t, s, outErr, ()) m Q X ∧
    sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro
      pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctx, envP, safety, t, s, outErr, ()) m Q X := by
  have hAd4 := sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
    hΨM hΨLe hB hAd
  have hSpec : lkSfAdIsDefEqSpec sfV2CbAllocTcSpec
      (fun xs m0 Q0 _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
        "lk_tc_is_def_eq" t3 [i32] xs m0 Q0 (fun _ _ _ _ => False))
      sfCbFreeTcSpec (ctx, envP, safety, t, s, outErr, ()) m Q X := by
    dsimp only [lkSfAdIsDefEqSpec]
    refine lkCps_mono sfV2CbAllocTcSpec_mono hEnter fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases htc : tc = 0#64; · rw [ite_eq_left htc] at h1 ⊢; exact h1
    rw [ite_eq_right htc] at h1 ⊢
    rcases h1 with ⟨k, hk, hinv, hPost⟩
    obtain ⟨hs, hdI, hdE⟩ := hTriad tc
    have h7 := (sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
      hΨM hΨLe hB hmE hs hdI hdE hAd).1
    have hDeq := h7.2.2.1 (X := fun _ _ _ _ => False) hk hv hinv hfp hSt hSs hdt hds hlcT hlcS
      hcohT hcohS htrT htrS hp
    exact v2LkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq)
      (by dsimp only [lkTcCoreRecFns]; mlistT)
      (fun _ _ _ _ X1 _ X2 h hi => v2WrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hDeq
      (fun _ _ ⟨H', hbr, hinv', hr⟩ => hPost _ H' _ hbr hinv' hr)
  exact ⟨hAd4.1.2.2.2 _ _ _ _ hSpec, hAd4.2.2.2.2 _ _ _ _ hSpec⟩

/-- **Capstone S2-E Master Soundness Theorem (`sfV2Accel_all4_ad_master_sound_M0_fl128`, ZERO Open
Structures!):**
unifies all `5` deliverables:
1. Unified V2 `lk_sf_v2_accel_cb` (`4-arg NativeBin` + `5-arg NativeBin` + `Mode-V CoreVm/JIT`)
   → `SfStrictModeVAccelSound cfg Ψ`,
2. Live `lk_tc_accel_dispatch` soundness in `sfFullCompiledTcEnv Ψ` & `sfMasterTcCbClosedEnv ro Ψ`,
3. Unconditional `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`,
4. `MR 123` (`SfL2BudgetApi` at `M = 0, fl = 128`, `minFloor + 26 * 129 * stepCost ≤ maxB`,
   LIVE `Ψ ≤ sfV2CanonΨ1b` binding `"lk_sf_v2_accel_cb"`) → ALL `7/7` compiled TypeChecker entry
   points (`sfTcAll7CicIn`),
5. ALL `4/4` compiled V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}` in
   `sfV2CanonΓAd` & `sfV2AdCode`) with explicit `(64, 128)` budget clamping! -/
theorem sfV2Accel_all4_ad_master_sound_M0_fl128
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {nsL : LkAccelNames}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hpin4 : LkEnvPinnedForNativeBins nsQ C [bvSolveVerifiedBin]
      (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith4 : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] bud env)
    (hPF5 : V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    (hFMv : V2ModeVEnvFaithfulB8 nsL bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    (hExecSound : V2ModeVJitExecSound execRel)
    (hResTyWf : vResPairTy.WF 0 0) (hPairTyWf : vPairTy.WF 0 0)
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
          V2AccelHitWitnessB8 nsQ C evalWpName wpHeadName nsL bud env oc lkenv v lps Δ
            vRunSafeWp vEvalWp vResOkPair vPairNat execRel H' eE r) →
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
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" t3 t1) (Γrec "lk_tc_ensure_sort" t3 t1)
      (Γrec "lk_tc_is_prop" t2 [i32]) (Γrec "lk_tc_is_def_eq" t3 [i32]) :=
  let ⟨hAcc, hBv⟩ := sfV2Accel_strictModeVAccelSound cfg hmE hpin4 hfaith4 hPF5 hFMv hExecSound
    hResTyWf hPairTyWf hCb
  let ⟨h7, h4⟩ := sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
    hΨM hΨLe hB hmE hs hdI hdE hAd
  ⟨hAcc, fun hv hm hd heT hQ => sfV2Accel_tcAccelDispatch_sound hΨM hv hAcc hm hd heT hQ,
   hBv, h7, h4⟩

end
end

#assert_std3 lk_sf_v2_ad_check_wp
#assert_std3 lk_sf_v2_ad_ensure_sort_wp
#assert_std3 lk_sf_v2_ad_is_prop_wp
#assert_std3 lk_sf_v2_ad_is_def_eq_wp
#assert_std3 sfV2CbAllocTcSpec
#assert_std3 sfV2CbAllocTcSpec_mono
#assert_std3 sfV2CanonΓSync
#assert_std3 sfV2CanonΓAd
#assert_std3 sfV2AdCode
#assert_std3 SfV2AdOpsRoMatch
#assert_std3 sfV2Ad4SpecsAt
#assert_std3 sfV2CanonΓSync_has_v2_helpers
#assert_std3 sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128
#assert_std3 sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128
#assert_std3 lk_sf_v2_ad_check_cic_sound_M0_fl128
#assert_std3 lk_sf_v2_ad_ensure_sort_cic_sound_M0_fl128
#assert_std3 lk_sf_v2_ad_is_prop_cic_sound_M0_fl128
#assert_std3 lk_sf_v2_ad_is_def_eq_cic_sound_M0_fl128
#assert_std3 sfV2Accel_all4_ad_master_sound_M0_fl128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundTop
