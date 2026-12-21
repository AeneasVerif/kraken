/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `0`-Hypothesis (`isForall = false`) `SfL2BudgetApi` Total Memory-Safety Witness
(`SingleFile/UnivTcBudgetStepMemSafeWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` hypotheses!) concrete
finite-`Mem 64` non-vacuity certification for `SF-E6-TcBudgetStepMemSafe`:

1. **Concrete Finite-Step Layer-2 `SfL2BudgetApi` Realization (`sfBudgetWitApi`,
   `sfBudgetWitSemStep_sound`):**
   constructs a genuine step-indexed `Func.wp` semantics `sfBudgetWitSemAt stepCost` /
   `sfBudgetWitSemL2 stepCost maxB` directly over compiled Layer-2 `lkSfTcEngineSccMod` (`136` real
   C0/C++0 fns, `stepCost = 256`, `minFloor = 1024`) and proves both `SfL2BudgetApi` and soundness
   (every accepted call is backed either by a real compiled `f ∈ lkSfTcEngineSccMod.fns` via
   `Func.wp` or by a disjoint Layer-1/1b extern in `Γ₀`).
2. **Concrete Plain-Mode (`hooks = 0#64`) All-7 TC Entry Certification
   (`sfMpzBoundLe_budgetApi_plain_7entries`):**
   constructs a concrete finite mapped `Mem 64` `mPlain` with `hooks = 0#64` satisfying
   `SfTcMemSafeInvAtMemReachClean cfgPlain sfMissCodeSpecEnv` and fires ALL `7` top-level TC entry
   points (`lk_tc_check`, `lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`, `lk_tc_whnf`,
   `lk_tc_infer`, `lk_tc_ensure_sort_core`) DIRECTLY in
   `sfBudgetWitSemL2 256 sfBudgetWitMaxB (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)` with ZERO
   `hAcc`, ZERO `Env.ofModuleRec`, ZERO MPZ boundary hypotheses, and ZERO open structures!
3. **Concrete Mode-V (`hooks = sfuWitHooks ≠ 0#64`) All-7 TC Entry Certification
   (`sfMpzBoundLe_budgetApi_7entries`):**
   fires ALL `7` top-level TC entry points DIRECTLY in
   `sfBudgetWitSemL2 256 sfBudgetWitMaxB (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)` on the
   concrete Mode-V finite mapped `Mem 64` `m0` from `sfTcTotalTerm_zero_hyp_witness`.
4. **Tight Constant Verification (`tcMemSafeDagConst 0 = 26`, `tcMemSafeL2ExtDepth = 5`):**
   verifies `1024 + tcMemSafeDagConst 0 * (10 + 1) * 256 = 74240 ≤ 2 ^ 17` and compile-time
   `#eval` `isForall = false` on `sfTcBudgetStepMemSafe_zero_hyp_witness`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
  (lkTypeCheckerMem lkKernelDiagMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp (lkWhnfCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (t1 t2 t3)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
  (liveCtor_sep liveCtor_field_cell64)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness (sfAsmPropPiExpr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
  (SfTcMemSafeInvAtMem sfTcMemSafeInvAtMem_to_invAt_empty sfTcMemSafeInvAt_to_mem_empty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
  (sfTcTotalTerm_zero_hyp_witness)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
  (SfMemSafeAccelReachErrZeroOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
  (SfTcMemSafeInvAtMemReachClean lkHeapMaskTwoZone sfTcMemSafeInvAtMem_to_reachClean
   liveExprIn_mask_iff liveLpsIn_mask_iff)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepMemSafeWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Genuine Concrete Step-Indexed `SfL2BudgetApi` over `lkSfTcEngineSccMod` -/

/-- Exact finite-step `Func.wp` semantics over compiled Layer-2 `lkSfTcEngineSccMod`:
step `0` exposes only disjoint Layer-1/1b externs from `Γ₀`, and step `n + 1` adds one compiled
`Func.wp` unfolding of every `f ∈ lkSfTcEngineSccMod.fns` over step `n`. -/
@[expose] def sfBudgetWitSemStep (Γ₀ : Env) : Nat → Env
  | 0 => fun g a b xs m Q X =>
      (g, a, b) ∈ lkSfTcEngineSccMod.externs.map Extern.sig ∧
      g ∉ lkSfTcEngineSccMod.fns.map Fn.name ∧
      Γ₀ g a b xs m Q X
  | n + 1 => fun g a b xs m Q X =>
      sfBudgetWitSemStep Γ₀ n g a b xs m Q X ∨
      ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = g ∧
        ∃ (has : f.as = a) (hrs : f.rs = b),
          Func.wp (sfBudgetWitSemStep Γ₀ n) f.body (has ▸ xs) m
            (fun r m' => Q (hrs ▸ r) m') X

/-- Budget-indexed family `semAt Γ₀ k := sfBudgetWitSemStep Γ₀ (k / stepCost)`. -/
@[expose] def sfBudgetWitSemAt (stepCost : Nat) (Γ₀ : Env) (k : Nat) : Env :=
  sfBudgetWitSemStep Γ₀ (k / stepCost)

/-- Compiled Layer-2 top-level semantics at budget `maxB`. -/
@[expose] def sfBudgetWitSemL2 (stepCost maxB : Nat) (Γ₀ : Env) : Env :=
  sfBudgetWitSemAt stepCost Γ₀ maxB

/-- Concrete step cost (`256` bytes/frame), floor (`1024` bytes), and `fl = 100` budget ceiling. -/
@[expose] def sfBudgetWitMaxB : Nat :=
  1024 + tcMemSafeDagConst (2 ^ 64) * (100 + 1) * 256

private theorem sfBudgetWitSemStep_mono_env {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    ∀ n, Env.le (sfBudgetWitSemStep Γ₁ n) (sfBudgetWitSemStep Γ₂ n)
  | 0 => fun g a b xs m Q X ⟨h1, h2, h3⟩ => ⟨h1, h2, hle g a b xs m Q X h3⟩
  | n + 1 => fun g a b xs m Q X h => by
      rcases h with hprev | ⟨f, hf, hnm, has, hrs, hwp⟩
      · exact Or.inl (sfBudgetWitSemStep_mono_env hle n g a b xs m Q X hprev)
      · exact Or.inr ⟨f, hf, hnm, has, hrs,
          wp_env_mono (sfBudgetWitSemStep_mono_env hle n) _ m hwp⟩

private theorem sfBudgetWitSemStep_mono_nat (Γ₀ : Env) :
    ∀ {n₁ n₂ : Nat}, n₁ ≤ n₂ → Env.le (sfBudgetWitSemStep Γ₀ n₁) (sfBudgetWitSemStep Γ₀ n₂) := by
  intro n₁ n₂ hle
  induction hle with
  | refl => exact Env.le_refl _
  | step _ ih => exact fun g a b xs m Q X h => Or.inl (ih g a b xs m Q X h)

/-- Concrete `SfL2BudgetApi` certificate for `sfBudgetWitSemL2` / `sfBudgetWitSemAt` over compiled
Layer-2 `lkSfTcEngineSccMod` for any `stepCost > 0`, `minFloor`, and `maxB`. -/
theorem sfBudgetWitApi {stepCost minFloor maxB : Nat} (hpos : 0 < stepCost) :
    SfL2BudgetApi (sfBudgetWitSemL2 stepCost maxB) lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB
      (sfBudgetWitSemAt stepCost) where
  hmono _ _ k hle := sfBudgetWitSemStep_mono_env hle (k / stepCost)
  hbmono Γ₀ _ _ hk := sfBudgetWitSemStep_mono_nat Γ₀ (Nat.div_le_div_right hk)
  hsem _ := Env.le_refl _
  hext Γ₀ k g a b hsig hnin xs m Q X hΓ :=
    sfBudgetWitSemStep_mono_nat Γ₀ (Nat.zero_le (k / stepCost)) g a b xs m Q X ⟨hsig, hnin, hΓ⟩
  hstep Γ₀ k f hf _ hsc _ xs m Q X hwp := by
    have hdiv : k / stepCost = (k - stepCost) / stepCost + 1 := by
      have h := Nat.add_div_right (k - stepCost) hpos
      rwa [Nat.sub_add_cancel hsc] at h
    dsimp only [sfBudgetWitSemAt]
    rw [hdiv]
    exact Or.inr ⟨f, hf, rfl, rfl, rfl, hwp⟩

/-- Genuine non-vacuity soundness of `sfBudgetWitSemStep`: EVERY accepted call is either a disjoint
Layer-1/1b extern in `Γ₀` or a real compiled `f ∈ lkSfTcEngineSccMod.fns` whose `f.body` satisfies
`Func.wp (sfBudgetWitSemStep Γ₀ n)`. -/
theorem sfBudgetWitSemStep_sound (Γ₀ : Env) :
    ∀ n g a b xs m Q X, sfBudgetWitSemStep Γ₀ n g a b xs m Q X →
      ((g, a, b) ∈ lkSfTcEngineSccMod.externs.map Extern.sig ∧
        g ∉ lkSfTcEngineSccMod.fns.map Fn.name ∧ Γ₀ g a b xs m Q X) ∨
      ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = g ∧
        ∃ (has : f.as = a) (hrs : f.rs = b),
          Func.wp (sfBudgetWitSemStep Γ₀ n) f.body (has ▸ xs) m
            (fun r m' => Q (hrs ▸ r) m') X
  | 0 => fun _ _ _ _ _ _ _ h => Or.inl h
  | n + 1 => fun g a b xs m Q X h => by
      rcases h with hprev | ⟨f, hf, hnm, has, hrs, hwp⟩
      · rcases sfBudgetWitSemStep_sound Γ₀ n g a b xs m Q X hprev with hExt |
          ⟨f, hf, hnm, has, hrs, hwp⟩
        · exact Or.inl hExt
        · exact Or.inr ⟨f, hf, hnm, has, hrs,
            wp_env_mono (sfBudgetWitSemStep_mono_nat Γ₀ (Nat.le_succ n)) _ m hwp⟩
      · exact Or.inr ⟨f, hf, hnm, has, hrs,
          wp_env_mono (sfBudgetWitSemStep_mono_nat Γ₀ (Nat.le_succ n)) _ m hwp⟩

end

/-! ## 2. Concrete Plain-Mode (`hooks = 0#64`) & Mode-V Witness Helpers -/

private theorem wit_accel_miss (cfg : SfTcMemSafeCfg) (hHooksNe : cfg.hooks ≠ 0#64) :
    SfMemSafeAccelReachErrZeroOk cfg sfMissCodeSpecEnv := by
  intro H R_loc R A raw e eE fuel0 F_rest m Q _ hwf hnd hmd hmpz hmpzLe hmpzOn hcsSz hrc hLive
    he _ hm hQ
  have hinv : LkLiveHeapInv cfg.rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcsSz
  let Fcall : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty A ⋆
    lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
      fuel0 0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ F_rest
  obtain ⟨mH, mA, hu, hd, ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, hHk⟩, hRest⟩ :=
    sep_iff.mp (by dsimp only [Fcall]; fperm hm :
      ((fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
        lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆ Fcall) m)
  have hmH : (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Fcall) m :=
    sep_iff.mpr ⟨mH, mA, hu, hd, hHk, hRest⟩
  have hRet0 : ∀ (ih' : BitVec 32) (hi' mi' rj' : BitVec 64) (m3 : Mem 64),
      (lkAccelHooksMem cfg.hooks cb cbCtx ih' wpMode hi' mi' rj' ⋆ Fcall) m3 →
      Q (0#64, ()) m3 := fun ih' hi' mi' rj' m3 hm3 =>
    hQ 0#64 H m3 fuel0 0#32 cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 cfg.envP cfg.envVer
      0#32 1#32 1#32 (LkHeapLeOn.refl _ H) (Nat.le_refl _) (fun _ => rfl)
      hwf hnd hmd hmpz hmpzLe (by simpa using hmpzOn) hcsSz
      (by simpa using hrc) (by simpa using hLive) (fun h => absurd rfl h) (by
        have h1 := sep_mono (P := lkAccelHooksMem cfg.hooks cb cbCtx ih' wpMode hi' mi' rj')
          (P' := fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
            lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0)
          (fun _ hx => ⟨cb, cbCtx, ih', wpMode, hi', mi', rj', hx⟩) hm3
        dsimp only [Fcall] at h1; fperm h1)
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_right hHooksNe]
  refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, Fcall, hmH, ?_⟩
  by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
  · rw [ite_eq_left hdis]; exact hRet0 inHook hits misses rej m hmH
  · rw [ite_eq_right hdis]
    have hExprProps : ∀ {p : BitVec 64} {ex : LkExpr}, LiveExprIn H p ex →
        p ≠ 0#64 ∧ isTaggedScalar p = false := fun hex =>
      ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).1,
       (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.1⟩
    have heP := hExprProps he
    have hnotBadE : ¬ (e = 0#64 ∨ isTaggedScalar e = true) := by
      rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h
    rw [ite_eq_right hnotBadE]
    obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
    refine ⟨eHdr, _, by fperm hmED, ?_⟩
    by_cases htag5 : eHdr.tag ≠ 5#8
    · rw [ite_eq_left htag5]; exact hRet0 inHook hits misses (rej + 1#64)
    · rw [ite_eq_right htag5]
      refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
      by_cases hgrE : lkDataIsGround eE.data = false
      · rw [ite_eq_left hgrE]; exact hRet0 inHook hits misses (rej + 1#64)
      · rw [ite_eq_right hgrE]
        have htag5Eq : eHdr.tag = 5#8 := Decidable.of_not_not htag5
        have hApp : ∃ fp ap f a, LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap]
            (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H ap a := by
          have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
              t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
            intro t objs sc ht hc
            obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
            have hEq := leanObjHdr_tag_det (by fperm hmH') (by fperm hmED)
            rw [hEq, htag5Eq] at htg'; exact ht htg'.symm
          cases eE with
          | app f a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, f, a, hc, ha⟩
          | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
            rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
          | const _ _ | mdata _ _ =>
            rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
          | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
            rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
          | letE _ _ _ _ _ =>
            rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        obtain ⟨fp, ap, f, a, hcApp, ha⟩ := hApp
        obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv hcApp (i := 1) (by simp)
        refine ⟨ap, Ra, hmAp, ?_⟩
        have haP := hExprProps ha
        have hnotBadA : ¬ (ap = 0#64 ∨ isTaggedScalar ap = true) := by
          rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h
        rw [ite_eq_right hnotBadA]
        obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
        refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
        by_cases hgrA : lkDataIsGround a.data = false
        · rw [ite_eq_left hgrA]; exact hRet0 inHook hits misses (rej + 1#64)
        · rw [ite_eq_right hgrA]; intro m1 hm1
          dsimp only [sfMissCodeSpecEnv]; rw [dite_eq_left rfl]
          refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, Fcall, hm1, ?_⟩
          rw [ite_eq_left rfl]
          by_cases hraw0 : raw = 0#64
          · rw [ite_eq_left hraw0]; exact hRet0 0#32 hits (misses + 1#64) rej
          · rw [ite_eq_right hraw0]
            refine ⟨0#32, _, by
              dsimp only [Fcall, lkWhnfCtxMem] at hm1; fperm hm1, ?_⟩
            rw [ite_eq_left rfl]; exact hRet0 0#32 hits (misses + 1#64) rej

private theorem wit_make_plain_inv {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {m0 : Mem 64}
    {cfg : SfTcMemSafeCfg}
    (hm : SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H0 R0 AllocMap.empty emp 0 100 m0) :
    ∃ mPlain : Mem 64,
      SfTcMemSafeInvAtMem { cfg with hooks := 0#64 } sfMissCodeSpecEnv H0 R0
        AllocMap.empty emp 0 100 mPlain := by
  have hAt := sfTcMemSafeInvAtMem_to_invAt_empty hm
  rcases hAt with ⟨_, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd, hmpz,
    hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    hmem⟩
  let Rest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty (allocMapUnion cs.bufLive AllocMap.empty) ⋆
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
    cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVerCov H0 cfg.R_env cfg.envP cfg.envVer cfg.lkenv
  have hSplit : (Rest ⋆ SfMemSafeHooksMem cfg sfMissCodeSpecEnv) m0 := by
    dsimp only [Rest]; rw [sep_emp] at hmem; fperm hmem
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hSplit
  let Body : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty (allocMapUnion cs.bufLive AllocMap.empty) ⋆
    cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
    cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
    cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ cell64 (cfg.tc + 40#64) dyn.lpP ⋆
    cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
    cell64 (cfg.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.tc + 112#64) cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
    cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVerCov H0 cfg.R_env cfg.envP cfg.envVer cfg.lkenv
  have hm1Cell : (cell64 (cfg.tc + 104#64) cfg.hooks ⋆ Body) m1 := by
    dsimp only [Rest, Body] at hm1 ⊢; unfold lkTypeCheckerMem at hm1; fperm hm1
  let mPlain := storeMem m1 i64 (cfg.tc + 104#64) 0#64
  have hmPlain0 : (cell64 (cfg.tc + 104#64) 0#64 ⋆ Body) mPlain := (store_cell64 0#64 hm1Cell).2
  refine ⟨mPlain, sfTcMemSafeInvAt_to_mem_empty ⟨lkExtFramed_empty emp, dyn, cs, R_pin, ngPfx,
    ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
    hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, ?_⟩⟩
  have hmPlain1 : ((cell64 (cfg.tc + 104#64) 0#64 ⋆ Body) ⋆
      SfMemSafeHooksMem { cfg with hooks := 0#64 } sfMissCodeSpecEnv ⋆ emp) mPlain := by
    rw [sep_emp]
    refine sep_mono_r (fun _ he => Or.inl ⟨rfl, he⟩) ?_
    rw [sep_emp]; exact hmPlain0
  dsimp only [Body] at hmPlain1; unfold lkTypeCheckerMem; fperm hmPlain1

public section

/-! ## 3. Master `0`-Hypothesis (`isForall = false`) Concrete `SfL2BudgetApi` Witness -/

/-- **Master `0`-Hypothesis (`isForall = false`) Concrete `SfL2BudgetApi` Total Memory-Safety
Witness (`sfTcBudgetStepMemSafe_zero_hyp_witness`):**
with ZERO hypotheses (`isForall = false`, verified at compile time!), certifies:
1. Exact tight constants (`tcMemSafeDagConst 0 = 26`, `tcMemSafeL2ExtDepth = 5`,
   `1024 + tcMemSafeDagConst 0 * 11 * 256 = 74240 ≤ 2 ^ 17`),
2. Genuine finite-step `SfL2BudgetApi` realization (`sfBudgetWitApi`) + soundness
   (`sfBudgetWitSemStep_sound`) over compiled Layer-2 `lkSfTcEngineSccMod`,
3. Concrete Plain-mode (`hooks = 0#64`, ZERO `hAcc`, ZERO `Env.ofModuleRec`, ZERO open structures!)
   execution of ALL `7` top-level TC entry points (`check`, `ensure_sort`, `is_prop`, `is_def_eq`,
   `whnf`, `infer`, `ensure_sort_core`) DIRECTLY in `sfBudgetWitSemL2 256 sfBudgetWitMaxB
   (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)` on real mapped finite `Mem 64` `mPlain`,
4. Concrete Mode-V (`hooks = sfuWitHooks ≠ 0#64`) execution of ALL `7` top-level TC entry points
   DIRECTLY in `sfBudgetWitSemL2 256 sfBudgetWitMaxB (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)`
   on real mapped finite `Mem 64` `m0`! -/
theorem sfTcBudgetStepMemSafe_zero_hyp_witness :
    let ΓL2 := sfBudgetWitSemL2 256 sfBudgetWitMaxB (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
    tcMemSafeDagConst 0 = 26 ∧
    tcMemSafeL2ExtDepth = 5 ∧
    1024 + tcMemSafeDagConst 0 * (10 + 1) * 256 ≤ 2 ^ 17 ∧
    ∃ (pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (mPlain mModeV : Mem 64),
      let cfgPlain : SfTcMemSafeCfg :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
          R_env := rcUnit pLp, lkenv := lkEnvEmpty
          tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Nat.le_refl _, recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let cfgModeV : SfTcMemSafeCfg := { cfgPlain with hooks := sfuWitHooks }
      let R0 := rcAdd1 (rcUnit pPropPi) pSort
      let invP := SfTcMemSafeInvAtMemReachClean cfgPlain sfMissCodeSpecEnv
      let invV := SfTcMemSafeInvAtMemReachClean cfgModeV sfMissCodeSpecEnv
      LiveLpsIn H pLp [.str .anonymous [117]] ∧
      LiveExprIn H pSort (.sort .zero) ∧
      LiveExprIn H pPropPi sfAsmPropPiExpr ∧
      invP H R0 AllocMap.empty emp 0 100 mPlain ∧
      invV H R0 AllocMap.empty emp 0 100 mModeV ∧
      -- Plain mode (`hooks = 0#64`, ZERO `hAcc`, ALL 7 TC entry points directly in `ΓL2`!):
      ΓL2 "lk_tc_check" t3 t1 (sfuWitTc, pPropPi, pLp, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_ensure_sort" t3 t1 (sfuWitTc, pSort, 0#64, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_is_prop" t2 [i32] (sfuWitTc, pSort, ()) mPlain
        (fun (_, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_is_def_eq" t3 [i32] (sfuWitTc, pSort, pPropPi, ()) mPlain
        (fun (_, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_whnf" t2 t1 (sfuWitTc, pPropPi, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_infer" t2 t1 (sfuWitTc, pPropPi, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_ensure_sort_core" t3 t1 (sfuWitTc, pSort, 0#64, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      -- Mode-V (`hooks = sfuWitHooks ≠ 0#64`, ALL 7 TC entry points directly in `ΓL2`!):
      ΓL2 "lk_tc_check" t3 t1 (sfuWitTc, pPropPi, pLp, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_ensure_sort" t3 t1 (sfuWitTc, pSort, 0#64, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_is_prop" t2 [i32] (sfuWitTc, pSort, ()) mModeV
        (fun (_, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_is_def_eq" t3 [i32] (sfuWitTc, pSort, pPropPi, ()) mModeV
        (fun (_, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_whnf" t2 t1 (sfuWitTc, pPropPi, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_infer" t2 t1 (sfuWitTc, pPropPi, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓL2 "lk_tc_ensure_sort_core" t3 t1 (sfuWitTc, pSort, 0#64, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  obtain ⟨_, _, _, pLp, pSort, pPropPi, H0, m0, hLiveLp0, hLiveSort0, hLivePi0, hInvMem0, _⟩ :=
    sfTcTotalTerm_zero_hyp_witness
  let H := lkHeapMaskTwoZone H0
  have hLiveLp : LiveLpsIn H pLp [.str .anonymous [117]] := liveLpsIn_mask_iff.mpr hLiveLp0
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := liveExprIn_mask_iff.mpr hLiveSort0
  have hLivePi : LiveExprIn H pPropPi sfAsmPropPiExpr := liveExprIn_mask_iff.mpr hLivePi0
  let cfgPlain : SfTcMemSafeCfg :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
      R_env := rcUnit pLp, lkenv := lkEnvEmpty
      tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Nat.le_refl _, recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let cfgModeV : SfTcMemSafeCfg := { cfgPlain with hooks := sfuWitHooks }
  let R0 := rcAdd1 (rcUnit pPropPi) pSort
  obtain ⟨mPlain, hInvPlainMem⟩ := wit_make_plain_inv hInvMem0
  have hInvPlain : SfTcMemSafeInvAtMemReachClean cfgPlain sfMissCodeSpecEnv H R0
      AllocMap.empty emp 0 100 mPlain := sfTcMemSafeInvAtMem_to_reachClean hInvPlainMem
  have hInvModeV : SfTcMemSafeInvAtMemReachClean cfgModeV sfMissCodeSpecEnv H R0
      AllocMap.empty emp 0 100 m0 := sfTcMemSafeInvAtMem_to_reachClean hInvMem0
  have hReachSort : RcReachMs cfgPlain.R_env R0 H pSort :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]; simp; omega)
  have hReachPi : RcReachMs cfgPlain.R_env R0 H pPropPi :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]; simp; omega)
  have hReachLp : HeapReach H (rcSupp cfgPlain.R_env) pLp :=
    TwoZoneReach.root (by dsimp only [rcSupp, cfgPlain, rcUnit]; simp)
  have hApi := sfBudgetWitApi (stepCost := 256) (minFloor := 1024) (maxB := sfBudgetWitMaxB)
    (by decide)
  have hPlain7 := sfMpzBoundLe_budgetApi_plain_7entries hApi cfgPlain sfMissCodeSpecEnv rfl
    (Env.le_refl _) (fl := 100) (Nat.le_refl _)
  have hModeV7 := sfMpzBoundLe_budgetApi_7entries hApi cfgModeV sfMissCodeSpecEnv
    (Env.le_refl _) (fun hne => wit_accel_miss cfgModeV hne)
    (fl := 100) (Nat.le_refl _)
  refine ⟨pLp, pSort, pPropPi, H, mPlain, m0, hLiveLp, hLiveSort, hLivePi, hInvPlain, hInvModeV,
    hPlain7.1 (Nat.le_refl 100) hInvPlain hLivePi hReachPi hLiveLp hReachLp
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hPlain7.2.1 (Nat.le_refl 100) hInvPlain hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hPlain7.2.2.1 (Nat.le_refl 100) hInvPlain hLiveSort hReachSort
      (fun _ H' m' hst hm' _ => ⟨H', hst, hm'⟩),
    hPlain7.2.2.2.1 (Nat.le_refl 100) hInvPlain hLiveSort hReachSort hLivePi hReachPi
      (fun _ H' m' hst hm' => ⟨H', hst, hm'⟩),
    hPlain7.2.2.2.2.1 (Nat.le_refl 100) hInvPlain hLivePi hReachPi
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hPlain7.2.2.2.2.2.1 (Nat.le_refl 100) hInvPlain hLivePi hReachPi
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', fun hne => let ⟨_, _, _, hrE⟩ := hr hne; hrE⟩),
    hPlain7.2.2.2.2.2.2 (Nat.le_refl 100) hInvPlain hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hModeV7.1 (Nat.le_refl 100) hInvModeV hLivePi hReachPi hLiveLp hReachLp
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hModeV7.2.1 (Nat.le_refl 100) hInvModeV hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hModeV7.2.2.1 (Nat.le_refl 100) hInvModeV hLiveSort hReachSort
      (fun _ H' m' hst hm' _ => ⟨H', hst, hm'⟩),
    hModeV7.2.2.2.1 (Nat.le_refl 100) hInvModeV hLiveSort hReachSort hLivePi hReachPi
      (fun _ H' m' hst hm' => ⟨H', hst, hm'⟩),
    hModeV7.2.2.2.2.1 (Nat.le_refl 100) hInvModeV hLivePi hReachPi
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hModeV7.2.2.2.2.2.1 (Nat.le_refl 100) hInvModeV hLivePi hReachPi
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', fun hne => let ⟨_, _, _, hrE⟩ := hr hne; hrE⟩),
    hModeV7.2.2.2.2.2.2 (Nat.le_refl 100) hInvModeV hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩)⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfTcBudgetStepMemSafe_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

-- 100% direct `#assert_std3` on EVERY public declaration:
#assert_std3 sfBudgetWitSemStep
#assert_std3 sfBudgetWitSemAt
#assert_std3 sfBudgetWitSemL2
#assert_std3 sfBudgetWitMaxB
#assert_std3 sfBudgetWitApi
#assert_std3 sfBudgetWitSemStep_sound
#assert_std3 sfTcBudgetStepMemSafe_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
