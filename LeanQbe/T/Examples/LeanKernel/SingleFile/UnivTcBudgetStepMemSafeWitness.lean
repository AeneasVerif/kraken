/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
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
5. **Real `8 MiB` Stack Budget Certification at `M = 0, fl = 128`
   (`sfTcBudgetStepMemSafe_m0_8MiB_zero_hyp_witness`, `0` hyps, `isForall = false`!):**
   constructs a genuine `1`-object (`Sort 0`, `M = 0`, `mGe := Or.inl rfl`, `fl = 128`) concrete
   finite `Mem 64` live heap via real `c0MultiHeapMod` (`c0_mheap_add_region` + `c0_mheap_malloc`),
   verifies BOTH real `8 MiB` stack budgets (`4096 + 26 * 129 * 1024 ≤ 3_670_016` Plain and
   `4_194_304 + 26 * 129 * 1024 ≤ 7_864_320` Mode-V at `stepCost = 1024`), and fires ALL `7`
   top-level TC entry points via `sfMpzBoundLe_budgetApi_plain_7entries` and
   `sfMpzBoundLe_budgetApi_7entries` inside a genuine `8 MiB` stack!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
  (liveCtor_sep liveCtor_field_cell64)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (sfMissCodeSpecEnv SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (rcUnit lkEnvLiveMemVerCov SfUnifiedHooksMem sfTcCachesMapRc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitRtBytes sfuWitStBytes sfuWitTcBytes
   sfuWitEnvBytes sfuWitHooksBytes sfuWitMemModeV sfuWitCfgModeV sfuWit_modeV_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull LkLiveObjAtH lkInDeg LkRcInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness (sfAsmPropPiExpr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
  (SfTcMemSafeInvAtMem sfTcMemSafeInvAtMem_to_invAt_empty sfTcMemSafeInvAt_to_mem_empty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
  (sfTcTotalTerm_zero_hyp_witness)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
  (SfTcMemSafeInvAtMemReachEx RawBaseFramedIn rawBaseFramedIn_empty rawBaseFramedIn_insert_tc
   msTcFixedMem lkHeapStrictSub_refl)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
  (SfMemSafeAccelReachErrZeroOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
  (SfTcMemSafeInvAtMemReachCleanEx SfTcMemSafeInvAtMemReachClean lkHeapMaskTwoZone
   sfTcMemSafeInvAtMem_to_reachClean liveExprIn_mask_iff liveLpsIn_mask_iff)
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

/-- Real `8 MiB` stack ceiling (`3.5 MiB`) for Plain mode at `M = 0, fl = 128, stepCost = 1024`
(`4096 + 26 * 129 * 1024 = 3_438_592 ≤ 3_670_016`). -/
@[expose] def sfBudgetWitM0PlainMaxB : Nat := 3_670_016

/-- Real `8 MiB` stack ceiling (`7.5 MiB < 8 MiB`) for Mode-V at `M = 0, fl = 128, stepCost = 1024`
(`4_194_304 + 26 * 129 * 1024 = 7_628_800 ≤ 7_864_320`). -/
@[expose] def sfBudgetWitM0ModeVMaxB : Nat := 7_864_320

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
    {cfg : SfTcMemSafeCfg} {k : Nat}
    (hm : SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H0 R0 AllocMap.empty emp 0 k m0) :
    ∃ mPlain : Mem 64,
      SfTcMemSafeInvAtMem { cfg with hooks := 0#64 } sfMissCodeSpecEnv H0 R0
        AllocMap.empty emp 0 k mPlain := by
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
          mGe := Or.inr (Nat.le_refl _)
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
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
      mGe := Or.inr (Nat.le_refl _)
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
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

/-! ## 4. Genuine `M = 0, fl = 128` Real `8 MiB` Stack Witness (`0` Hyps!) -/

private theorem wit_accel_ok (cfg : SfTcMemSafeCfg) (hHooksNe : cfg.hooks ≠ 0#64) :
    SfMemSafeAccelOk cfg sfMissCodeSpecEnv := by
  intro H R_loc R A raw e eE fuel0 F_rest m Q _ hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
    he _ hm hQ
  have hinv : LkLiveHeapInv cfg.rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcsSz
  let Fcall : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty A ⋆
    Env.Spec.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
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
      0#32 1#32 1#32 (LkHeapLeOn.refl _ H) (Nat.le_refl _) hwf hnd hmd hmpz hmpzB hcsSz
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
              dsimp only [Fcall, Env.Spec.lkWhnfCtxMem] at hm1; fperm hm1, ?_⟩
            rw [ite_eq_left rfl]; exact hRet0 0#32 hits (misses + 1#64) rej

private def wit1Sort0Obj : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)
    cap := 32 }

private theorem at_append_sep_m0 {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
    {p q : BitVec 64} {n1 n2 : Nat}
    (h1len : bs1.length = n1) (h2len : bs2.length = n2)
    (hle : n1 + n2 ≤ 2 ^ 64) (hq : p + BitVec.ofNat 64 n1 = q)
    (h1 : P (bs1.At p)) (h2 : Q (bs2.At q)) :
    (P ⋆ Q) ((bs1 ++ bs2).At p) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← hq, ← h1len] at h2; rw [List.At_append bs1 bs2 p hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 p hlen, h1, h2⟩

private theorem array64_2_m0 (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem region_replace_m0 {a : BitVec 64} {n : Nat} {F P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hP : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, ⟨bs1, hl1, rfl⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨bs2, hl2, rfl⟩ := hReg
  have hd' : (bs2.At a).inter m2 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : ((bs2.At a).inter m2)[k]? with
    | none => rfl
    | some _ =>
      have hmem : k ∈ (bs2.At a).inter m2 :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff] at hmem
      have h1 : k ∈ bs1.At a := by
        obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hmem.1
        exact (mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩
      have hbad : k ∈ (bs1.At a).inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨h1, hmem.2⟩
      rw [hd] at hbad; exact absurd hbad (by simp)
  exact ⟨(bs2.At a).union m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hd', hP, hF⟩⟩

private theorem wit1Sort0Obj_mem (p : BitVec 64) :
    ∃ mObj, wit1Sort0Obj.atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 :=
    bytes64 [wit1Sort0Obj.hdr.toWord, 1#64] ++
    scalarToBytes i64 (LkExpr.sort .zero).data ++ List.replicate 8 0
  have hsc : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := scalarToBytes_length i64 _
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_2_m0 p wit1Sort0Obj.hdr.toWord 1#64
  have h2 : bytes (p + 16#64) (scalarToBytes i64 (LkExpr.sort .zero).data)
      ((scalarToBytes i64 (LkExpr.sort .zero).data).At (p + 16#64)) := rfl
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_m0 (n1 := 8) (n2 := 8) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_m0 (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [wit1Sort0Obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    List.append_assoc]
  fperm s1

private theorem mheap_run_m0 {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem sfuWitMemModeV_cells :
    (cell64 sfuWitRt 0#64 ⋆ fun _ => True) sfuWitMemModeV ∧
    (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ fun _ => True) sfuWitMemModeV := by
  have hLenRt : sfuWitRtBytes.length = 1600 := by
    simp [sfuWitRtBytes, bytes64_length, mheapMaxRegions]
  have hLenSt : sfuWitStBytes.length = 216 := by simp [sfuWitStBytes, bytes64_length]
  have hLenTc : (sfuWitTcBytes sfuWitHooks).length = 120 := by
    simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hLenEnv : sfuWitEnvBytes.length = 64 := by
    simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hLenHk : sfuWitHooksBytes.length = 48 := by
    simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  let tail := sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++ sfuWitHooksBytes
  have hLenTail : tail.length = 448 := by simp [tail, hLenSt, hLenTc, hLenEnv, hLenHk]
  have hModeVEq : sfuWitMemModeV = (sfuWitRtBytes ++ tail).At sfuWitRt := by
    simp [sfuWitMemModeV, tail, List.append_assoc]
  rw [hModeVEq]
  constructor
  · have hEq : sfuWitRtBytes ++ tail =
        bytes64 [0#64] ++ (bytes64 [0#64] ++
        bytes64 (List.replicate mheapMaxRegions 0#64) ++
        bytes64 (List.replicate mheapMaxRegions 0#64) ++
        bytes64 (List.replicate mheapMaxRegions 0#64) ++
        bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ++ tail) := by
      simp [sfuWitRtBytes, bytes64, List.append_assoc]
    rw [hEq]
    have hc : cell64 sfuWitRt 0#64 ((bytes64 [0#64]).At sfuWitRt) := by
      have h := array64_bytes sfuWitRt [0#64] (by simp)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    exact at_append_sep_m0 (n1 := 8) (n2 := 2040) (by simp [bytes64_length])
      (by simp [bytes64_length, mheapMaxRegions, hLenTail]) (by decide) rfl hc trivial
  · let pfx := bytes64 [0#64, 0#64] ++
      bytes64 (List.replicate mheapMaxRegions 0#64) ++
      bytes64 (List.replicate mheapMaxRegions 0#64) ++
      bytes64 (List.replicate mheapMaxRegions 0#64) ++
      bytes64 [0#64, 0#64]
    let sfx := bytes64 [0#64, 0#64, 0#64] ++ tail
    have hEq : sfuWitRtBytes ++ tail = pfx ++ (bytes64 [0#64] ++ sfx) := by
      simp [sfuWitRtBytes, pfx, sfx, bytes64, List.append_assoc]
    rw [hEq]
    have hc : cell64 (sfuWitRt + 1568#64) 0#64 ((bytes64 [0#64]).At (sfuWitRt + 1568#64)) := by
      have h := array64_bytes (sfuWitRt + 1568#64) [0#64] (by simp)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    have hR := at_append_sep_m0 (Q := fun _ => True) (bs2 := sfx) (q := sfuWitRt + 1576#64)
      (n1 := 8) (n2 := 472) (by simp [bytes64_length]) (by simp [sfx, bytes64_length, hLenTail])
      (by decide) (by decide) hc trivial
    have hAll := at_append_sep_m0 (P := fun _ => True) (bs1 := pfx) (p := sfuWitRt)
      (n1 := 1568) (n2 := 480) (by simp [pfx, bytes64_length, mheapMaxRegions])
      (by simp [sfx, bytes64_length, hLenTail]) (by decide) (by decide) trivial hR
    exact sep_mono_r (fun _ _ => trivial)
      (by fperm hAll : (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ ((fun _ => True) ⋆ fun _ => True)) _)

private theorem wit_m0_1obj_inv :
    ∃ (pSort : BitVec 64) (H : LkHeapMap) (mPlain mModeV : Mem 64),
      let cfgPlain : SfTcMemSafeCfg :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
          R_env := rcUnit 1#64, lkenv := lkEnvEmpty
          tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Or.inl rfl
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let cfgModeV : SfTcMemSafeCfg := { cfgPlain with hooks := sfuWitHooks }
      LiveExprIn H pSort (.sort .zero) ∧
      SfTcMemSafeInvAtMem cfgPlain sfMissCodeSpecEnv H (rcUnit pSort) AllocMap.empty emp 0 128
        mPlain ∧
      SfTcMemSafeInvAtMem cfgModeV sfMissCodeSpecEnv H (rcUnit pSort) AllocMap.empty emp 0 128
        mModeV := by
  obtain ⟨budC, oc, _, hInv0⟩ := sfuWit_modeV_inv
  rcases hInv0 with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, hLive0, hcsWf, _, _, _,
    hHead1, hLp1, _, hMem0⟩
  have hHeadEq : dyn.head = 1#64 := hHead1
  have hLpEq : dyn.lpP = 1#64 := hLp1
  let Rest0 : Mem 64 → Prop :=
    lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
    cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
    SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv
  have hSplit0 : (LkTwoZoneExtInv sfuWitRt LkHeapMap.empty LkPersistMap.empty
      (allocMapUnion cs.bufLive AllocMap.empty) ⋆ Rest0) sfuWitMemModeV := by
    rw [sep_emp] at hMem0; dsimp only [Rest0, sfuWitCfgModeV] at hMem0 ⊢; fperm hMem0
  obtain ⟨mTZ, mRest, hu0, hd0, ⟨_, hmCore0⟩, hmRest⟩ := sep_iff.mp hSplit0
  obtain ⟨mCore, mPers, huP, hdP, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, _, _, _, hdomA,
    _, hdl, hdlc, _, _, hdc0, hdcP, hexLive, _, _, hmCore⟩, hPers⟩ := sep_iff.mp hmCore0
  have hmCoreFull : ((MultiHeapInv sfuWitRt regs live ⋆ lkRtMetaMem sfuWitRt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ (Eq mPers ⋆ Rest0)) sfuWitMemModeV := by
    have h1 := sep_iff.mpr ⟨mCore, mPers, huP, hdP, hmCore, rfl⟩
    have h2 := sep_iff.mpr ⟨mTZ, mRest, hu0, hd0, h1, hmRest⟩
    fperm h2
  have hAddrsNil : addrs = [] := by
    cases addrs with
    | nil => rfl
    | cons a _ =>
      obtain ⟨_, ho⟩ := (hdomA a).mpr List.mem_cons_self; simp [LkHeapMap.empty] at ho
  have hRegsNil : regs = [] ∧ live = AllocMap.empty := by
    obtain ⟨mMH, mOth, huM, hdM, ⟨stM, hstWf, hstRegs, hstLive, hmhMem⟩, _⟩ :=
      sep_iff.mp (by fperm hmCoreFull : (MultiHeapInv sfuWitRt regs live ⋆ _) sfuWitMemModeV)
    have hCell1 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True)
        sfuWitMemModeV := by
      unfold mheapMem at hmhMem
      have h1 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True) mMH :=
        sep_mono_r (fun _ _ => trivial) (by fperm hmhMem)
      obtain ⟨ma, mb, hua, hda, hca, _⟩ := sep_iff.mp h1
      have h2 : ((cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True) ⋆
          fun _ => True) sfuWitMemModeV :=
        sep_iff.mpr ⟨mMH, mOth, huM, hdM, sep_iff.mpr ⟨ma, mb, hua, hda, hca, trivial⟩, trivial⟩
      have h3 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆
          ((fun _ => True) ⋆ fun _ => True)) sfuWitMemModeV := by fperm h2
      exact sep_mono_r (fun _ _ => trivial) h3
    have hEqBv : BitVec.ofNat 64 stM.regs.length = 0#64 :=
      Option.some.inj ((loadVal_cell64 hCell1).symm.trans (loadVal_cell64 sfuWitMemModeV_cells.1))
    have hLen0 : stM.regs.length = 0 := by
      have h1 := congrArg BitVec.toNat hEqBv
      have hlt : stM.regs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hstWf.1 (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; exact h1
    have hNil : regs = [] := by rw [← hstRegs]; exact List.eq_nil_of_length_eq_zero hLen0
    exact ⟨hNil, by rw [← hstLive, hNil]; rfl⟩
  rcases hRegsNil with ⟨hRegsEq, hLiveEq⟩
  subst hRegsEq; subst hLiveEq; subst hAddrsNil
  have hDelCap0 : rm.delCap = 0 := by
    have hCellD : (cell64 (sfuWitRt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆ fun _ => True)
        sfuWitMemModeV := by
      have h1 : (lkRtMetaMem sfuWitRt rm ⋆ fun _ => True) sfuWitMemModeV :=
        sep_mono_r (fun _ _ => trivial) (by fperm hmCoreFull)
      unfold lkRtMetaMem at h1
      exact sep_mono_r (fun _ _ => trivial) (by fperm h1)
    have hEqBv : BitVec.ofNat 64 rm.delCap = 0#64 :=
      Option.some.inj ((loadVal_cell64 hCellD).symm.trans (loadVal_cell64 sfuWitMemModeV_cells.2))
    by_cases h0 : rm.delCap = 0
    · exact h0
    · exfalso
      have hpos : 0 < rm.delCap := Nat.pos_of_ne_zero h0
      have hlt : rm.delCap < 2 ^ 64 := by
        have := (hdcP hpos).2.2.1; have := (hdcP hpos).2.2.2.1; omega
      have h1 := congrArg BitVec.toNat hEqBv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; exact h0 h1
  obtain ⟨hDelStk0, hDsRestNil, hDsCap0⟩ := hdc0 hDelCap0
  have hBufEmpty : allocMapUnion cs.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; cases hq : allocMapUnion cs.bufLive AllocMap.empty q with
    | none => rfl
    | some c => have := hexLive q c hq; simp [AllocMap.empty] at this
  have hCsBufNone : ∀ q, cs.bufLive q = none := fun q => by
    have h := congrFun hBufEmpty q
    cases hc : cs.bufLive q with
    | none => rfl
    | some c => simp [allocMapUnion, AllocMap.empty, hc] at h
  let mReg : Mem 64 := (List.replicate 33500 (0 : UInt8)).At 0x20000#64
  have hRegOk : region 0x20000#64 33500 mReg := ⟨List.replicate 33500 0, List.length_replicate, rfl⟩
  have hDisjReg : sfuWitMemModeV.inter mReg = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : (sfuWitMemModeV.inter mReg)[k]? with
    | none => rfl
    | some _ =>
      have hmem : k ∈ sfuWitMemModeV.inter mReg :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff] at hmem
      have hLenModeV : (sfuWitRtBytes ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++
          sfuWitEnvBytes ++ sfuWitHooksBytes).length = 2048 := by
        simp [sfuWitRtBytes, sfuWitStBytes, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes,
          bytes64_length, bytesOf_length, Ty.bytes, Ty.size, mheapMaxRegions]
      obtain ⟨i, hi, hk1⟩ := (mem_At_iff _ sfuWitRt k).mp hmem.1
      obtain ⟨j, hj, hk2⟩ := (mem_At_iff _ 0x20000#64 k).mp hmem.2
      rw [hLenModeV] at hi; rw [List.length_replicate] at hj
      have hk1n : k.toNat = 0x10000 + i := by
        rw [hk1, BitVec.toNat_add, BitVec.toNat_ofNat]
        change (0x10000 + i % 2 ^ 64) % 2 ^ 64 = 0x10000 + i
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hk2n : k.toNat = 0x20000 + j := by
        rw [hk2, BitVec.toNat_add, BitVec.toNat_ofNat]
        change (0x20000 + j % 2 ^ 64) % 2 ^ 64 = 0x20000 + j
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  let Frame0 : Mem 64 → Prop :=
    lkRtMetaMem sfuWitRt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆ Rest0
  have hmBig : (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆ region 0x20000#64 33500 ⋆ Frame0)
      (sfuWitMemModeV.union mReg) := by
    have h1 := sep_iff.mpr ⟨sfuWitMemModeV, mReg, rfl, hDisjReg, hmCoreFull, hRegOk⟩
    dsimp only [Frame0]; fperm h1
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := 0x20000#64 + BitVec.ofNat 64 (initPad 0x20000#64), base := 0x20000#64, cap := 33500
      live := AllocMap.empty }
  have hMemAdd : c0_mheap_add_region ∈ c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])
  have hMemMal : c0_mheap_malloc ∈ c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_m0 hMemAdd
    (has_c0_mheap_add_region hSat (sfuWitRt, 0x20000#64, 33500#64, ()) (sfuWitMemModeV.union mReg)
      (fun (_, ()) m1 => (MultiHeapInv sfuWitRt [rNew] AllocMap.empty ⋆ Frame0) m1) _
      ⟨[], AllocMap.empty, Frame0, by rw [hcap33500]; fperm hmBig, fun _ m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, _⟩
          · exact absurd h1 (by decide)
          · exact absurd h2 (by decide)
          · exact absurd h3 (by decide)
          · rw [hcap33500] at h4; unfold initPad heapBytes pageStride at h4
            exact absurd h4 (by decide)
          · cases hr
        · rw [hcap33500] at hm1; exact hm1⟩)
  obtain ⟨⟨pSort, ⟨⟩⟩, m2, hp0, hpal, regs1, hm2⟩ := mheap_run_m0 hMemMal
    (has_c0_mheap_malloc hSat (sfuWitRt, 32#64, ()) m1
      (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧
        ∃ regs1, (MultiHeapInv sfuWitRt regs1 (AllocMap.empty.insert p 32) ⋆
          region p 32 ⋆ Frame0) m2) _
      ⟨[rNew], AllocMap.empty, Frame0, hm1, fun p m2 hres => by
        rcases hres with ⟨_, hoom, _⟩ |
            ⟨regs1, cap', _, hp0, hpal, _, hcapAc, _, _, _, _, hm2⟩
        · exact False.elim (not_mayOom_small_empty (by decide) (hoom rNew List.mem_cons_self))
        · have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
          rw [hcapAc, hac32] at hm2; exact ⟨hp0, hpal, regs1, hm2⟩⟩)
  have hpNs : isTaggedScalar pSort = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change pSort.toNat % 2 = 0; omega
  have hpNe1 : pSort ≠ 1#64 := fun h => by subst h; exact absurd hpNs (by decide)
  obtain ⟨mObj, hObjAt, hObjReg⟩ := wit1Sort0Obj_mem pSort
  obtain ⟨m3, hm3⟩ := region_replace_m0 (by fperm hm2 : (region pSort 32 ⋆ _) m2)
    mObj hObjAt hObjReg
  have hNgMem : lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ((bytes64 [1#64, 0#64]).At
      (sfuWitSt + 24#64)) := array64_2_m0 (sfuWitSt + 24#64) 1#64 0#64
  obtain ⟨m4, hm4⟩ := region_replace_m0
    (by dsimp only [Frame0, Rest0] at hm3; fperm hm3 : (region (sfuWitSt + 24#64) 16 ⋆ _) m3)
    ((bytes64 [1#64, 0#64]).At (sfuWitSt + 24#64)) hNgMem
    ⟨bytes64 [1#64, 0#64], by simp [bytes64_length], rfl⟩
  have hsLo := (store_cell64 1#64 (by
    unfold lkRtMetaMem at hm4; fperm hm4 :
      (cell64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆ _) m4)).2
  let m5 := storeMem m4 i64 (sfuWitRt + 1576#64) 1#64
  have hsFl := (store_cell64 128#64 (by
    unfold lkTypeCheckerMem at hsLo; fperm hsLo :
      (cell64 (sfuWitTc + 64#64) dyn.fl ⋆ _) m5)).2
  let m6 := storeMem m5 i64 (sfuWitTc + 64#64) 128#64
  have hsD1 := (store_cell64 0#64 (by
    unfold lkKernelDiagMem at hsFl; fperm hsFl :
      (cell64 (sfuWitTc + 72#64 + 8#64) dyn.d1 ⋆ _) m6)).2
  let m7 := storeMem m6 i64 (sfuWitTc + 72#64 + 8#64) 0#64
  have hsD2 := (store_cell64 0#64 (by
    fperm hsD1 : (cell64 (sfuWitTc + 72#64 + 16#64) dyn.d2 ⋆ _) m7)).2
  let m8 := storeMem m7 i64 (sfuWitTc + 72#64 + 16#64) 0#64
  have hsDn := (store_cell64 0#64 (by
    fperm hsD2 : (cell64 (sfuWitTc + 72#64 + 24#64) dyn.dn ⋆ _) m8)).2
  let mModeV := storeMem m8 i64 (sfuWitTc + 72#64 + 24#64) 0#64
  let H : LkHeapMap := LkHeapMap.empty.insert pSort wit1Sort0Obj
  have hHp : H pSort = some wit1Sort0Obj := by simp [H, LkHeapMap.insert]
  have hH_cases : ∀ q o, H q = some o → q = pSort ∧ o = wit1Sort0Obj := fun q o hq => by
    by_cases hqp : q = pSort
    · subst hqp; rw [hHp] at hq; injection hq with e; exact ⟨rfl, e.symm⟩
    · simp [H, LkHeapMap.insert, LkHeapMap.empty, hqp] at hq
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hp0, hpNs, Or.inl ⟨wit1Sort0Obj, hHp, rfl, rfl, rfl⟩⟩, rfl,
     by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  let cfgPlain : SfTcMemSafeCfg :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
      R_env := rcUnit 1#64, lkenv := lkEnvEmpty
      tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inl rfl
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let cfgModeV : SfTcMemSafeCfg := { cfgPlain with hooks := sfuWitHooks }
  let dyn' : SfTcDyn := { dyn with fl := 128#64, d1 := 0#64, d2 := 0#64, dn := 0#64 }
  let rm1 : LkRtMeta := { rm with liveObjs := 1 }
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hEnvLift : lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty =
      lkEnvLiveMemVerCov H (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty := by
    funext m'; apply propext; constructor <;>
    · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sl, h10, h11, h12, h13, h14, h15, h16⟩, hv, hp⟩
      exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sl, h10, h11, h12, h13,
        fun ent hmem hst => by
          obtain ⟨_, _, _, _, _, _, hf⟩ := h14 ent hmem hst; simp [LkEnv.find?, lkEnvEmpty] at hf,
        fun _ _ hf => by simp [LkEnv.find?, lkEnvEmpty] at hf, h16⟩, hv, hp⟩
  have hHooksLift : ∀ mh,
      SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv mh →
      SfMemSafeHooksMem cfgModeV sfMissCodeSpecEnv mh := fun mh hHk => by
    rcases hHk with ⟨h0, _⟩ | ⟨_, cb, cbCtx, inH, wpM, hi, mi, rj, hM, _⟩
    · exact absurd h0 (show sfuWitHooks ≠ 0#64 by decide)
    · have hneC : cfgModeV.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
      exact Or.inr ⟨hneC, ⟨cb, cbCtx, inH, wpM, hi, mi, rj, hM⟩, wit_accel_ok cfgModeV hneC⟩
  have hTwoZoneM : ∀ mCore1,
      (MultiHeapInv sfuWitRt regs1 (AllocMap.empty.insert pSort 32) ⋆
       lkRtMetaMem sfuWitRt rm1 ⋆ lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
       wit1Sort0Obj.atPtr pSort ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers) mCore1 →
      LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
        (allocMapUnion cs.bufLive AllocMap.empty) mCore1 := by
    intro mCore1 hm1'
    rw [hBufEmpty]
    refine ⟨fun _ => Or.inr rfl, ?_⟩
    have hPers1 : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
        LkPersistMem LkPersistMap.empty) mCore1 := by
      refine sep_mono (P := MultiHeapInv sfuWitRt regs1 (AllocMap.empty.insert pSort 32) ⋆
          lkRtMetaMem sfuWitRt rm1 ⋆ lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
          wit1Sort0Obj.atPtr pSort ⋆ lkHeapObjsMem LkHeapMap.empty [])
        (P' := LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0) ?_
        (sep_mono_r (Q := Eq mPers) (Q' := LkPersistMem LkPersistMap.empty)
          (fun _ h => h ▸ hPers) (by fperm hm1'))
      intro mC hmC
      refine ⟨regs1, AllocMap.empty.insert pSort 32, rm1, [pSort], dsRest, dsCapBytes,
        by simp, List.nodup_nil, fun _ => Or.inr rfl,
        fun q => ⟨fun ⟨o, ho⟩ => by rw [(hH_cases q o ho).1]; simp,
          fun hq => by simp at hq; subst hq; exact ⟨_, hHp⟩⟩,
        fun _ => by simp [LkHeapMap.empty], hdl, hdlc, Nat.zero_le _, rfl,
        fun _ => ⟨hDelStk0, hDsRestNil, hDsCap0⟩,
        fun h => absurd hDelCap0 (Nat.ne_of_gt h),
        fun _ _ h => by simp [AllocMap.empty] at h,
        fun q o hqo => by
          rcases hqo with hq | hq
          · rcases hH_cases q o hq with ⟨rfl, rfl⟩
            exact ⟨hp0, hpNs, hpal, by decide, by simp [AllocMap.insert, wit1Sort0Obj],
              ⟨by decide, by decide, by decide, by simp [wit1Sort0Obj, hscSort],
               by simp [wit1Sort0Obj]⟩,
              fun _ _ h => by cases h⟩
          · simp [LkHeapMap.empty] at hq,
        fun q => ⟨fun ⟨c, hc⟩ => by
            by_cases hqp : q = pSort
            · subst hqp; exact Or.inl List.mem_cons_self
            · simp [AllocMap.insert, AllocMap.empty, hqp] at hc,
          fun hq => by
            rcases hq with hm | hm | ⟨hp, _⟩ | ⟨_, hc⟩ | ⟨_, _, _, hq', hmp⟩
            · simp at hm; subst hm; exact ⟨32, by simp [AllocMap.insert]⟩
            · cases hm
            · exact absurd hDelCap0 (Nat.ne_of_gt hp)
            · simp [AllocMap.empty] at hc
            · rcases hq' with h1 | h1
              · rcases hH_cases _ _ h1 with ⟨_, rfl⟩; cases hmp
              · simp [LkHeapMap.empty] at h1⟩, ?_⟩
      simp only [lkHeapObjsMem, hHp, sep_emp] at hmC ⊢; fperm hmC
    exact hPers1
  have hMemModeV : (LkTwoZoneExtInv cfgModeV.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive AllocMap.empty) ⋆
      lkTypeCheckerMem cfgModeV.tc cfgModeV.st dyn'.head dyn'.numIdx cfgModeV.pool
        cfgModeV.defSafety dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad
        dyn'.d1 dyn'.d2 dyn'.dn cfgModeV.hooks cfgModeV.natMax ⋆
      cell64 cfgModeV.st cfgModeV.rt ⋆ cell64 (cfgModeV.st + 8#64) cfgModeV.pool ⋆
      cell64 (cfgModeV.st + 16#64) cfgModeV.envP ⋆
      lkNameGenMem (cfgModeV.st + 24#64) 1#64 0#64 ⋆
      cs.mem cfgModeV.st ⋆ cell64 (cfgModeV.st + 208#64) (lkTcEnvVerTag cfgModeV.envP
        cfgModeV.envVer) ⋆
      lkEnvLiveMemVerCov H cfgModeV.R_env cfgModeV.envP cfgModeV.envVer cfgModeV.lkenv ⋆
      SfMemSafeHooksMem cfgModeV sfMissCodeSpecEnv ⋆ emp) mModeV := by
    have hDelEq : lkDelStackMem rm [] dsRest dsCapBytes =
        lkDelStackMem rm1 [] dsRest dsCapBytes := by
      unfold lkDelStackMem; simp [rm1, hDelCap0]
    have hCorePart : ((MultiHeapInv sfuWitRt regs1 (AllocMap.empty.insert pSort 32) ⋆
        lkRtMetaMem sfuWitRt rm1 ⋆ lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
        wit1Sort0Obj.atPtr pSort ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers) ⋆
        (SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv ⋆
         lkTypeCheckerMem cfgModeV.tc cfgModeV.st dyn'.head dyn'.numIdx cfgModeV.pool
           cfgModeV.defSafety dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad
           dyn'.d1 dyn'.d2 dyn'.dn cfgModeV.hooks cfgModeV.natMax ⋆
         cell64 cfgModeV.st cfgModeV.rt ⋆ cell64 (cfgModeV.st + 8#64) cfgModeV.pool ⋆
         cell64 (cfgModeV.st + 16#64) cfgModeV.envP ⋆
         lkNameGenMem (cfgModeV.st + 24#64) 1#64 0#64 ⋆
         cs.mem cfgModeV.st ⋆ cell64 (cfgModeV.st + 208#64) (lkTcEnvVerTag cfgModeV.envP
           cfgModeV.envVer) ⋆
         lkEnvLiveMemVerCov H cfgModeV.R_env cfgModeV.envP cfgModeV.envVer cfgModeV.lkenv))
        mModeV := by
      rw [← hDelEq, ← hEnvLift]
      simp only [lkHeapObjsMem, sep_emp] at hsDn ⊢
      unfold lkRtMetaMem lkTypeCheckerMem lkKernelDiagMem
      dsimp only [rm1, cfgModeV, cfgPlain, dyn']
      fperm hsDn
    have h1 := sep_mono hTwoZoneM hCorePart
    have h2 := sep_mono hHooksLift (by fperm h1 :
      (SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv ⋆ _) mModeV)
    rw [sep_emp]; fperm h2
  have hMapPin0 : sfTcCachesMapRc cs pSort = 0 ∧ R_pin pSort = 0 := by
    by_cases h0 : sfTcCachesMapRc cs pSort = 0 ∧ R_pin pSort = 0
    · exact h0
    · exfalso
      have hpos : rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull (fun _ => 0) (fun _ => 0) q) pSort := by
        dsimp only [rcSupp]; omega
      rcases hLive0 pSort hpos with h0' | hsc | ⟨o, ho⟩
      · exact hp0 h0'
      · rw [hpNs] at hsc; cases hsc
      · simp [LkHeapMap.empty] at ho
  have hDiag0 : diagRc dyn' = fun _ => 0 := diagRc_zero dyn' rfl rfl rfl
  have hRcInv : LkRcInv H (fun p =>
      (rcUnit dyn'.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit 1#64 p + diagRc dyn' p) +
        rcFull cfgModeV.R_env (rcUnit pSort) p) := by
    refine ⟨[pSort], by simp,
      fun q => ⟨fun ⟨o, ho⟩ => by rw [(hH_cases q o ho).1]; simp,
        fun hq => by simp at hq; subst hq; exact ⟨_, hHp⟩⟩,
      fun q o hqo => ?_⟩
    rcases hH_cases q o hqo with ⟨hqEq, rfl⟩; rw [hqEq]
    refine Or.inr ⟨?_, by decide, by decide⟩
    have hIn0 : lkInDeg H [pSort] pSort = 0 := by
      simp only [lkInDeg, hHp, wit1Sort0Obj, LkObjPayload.children, List.count_cons, List.count_nil,
        beq_eq_false_iff_ne.mpr hpNe1.symm]; rfl
    have hH1 : rcUnit dyn'.head pSort = 0 := by
      dsimp only [dyn', rcUnit]; rw [hHeadEq, ite_eq_right hpNe1]
    have hU1 : rcUnit 1#64 pSort = 0 := by simp [rcUnit, hpNe1]
    have hRe : cfgModeV.R_env pSort = 0 := by simp [cfgModeV, cfgPlain, rcUnit, hpNe1]
    have hR0 : rcUnit pSort pSort = 1 := by simp [rcUnit]
    dsimp only [rcFull]
    rw [hIn0, hH1, hMapPin0.1, hMapPin0.2, hU1, hDiag0, hRe, hR0]; dsimp only; decide
  have hRlive : ∀ p, rcSupp (fun q =>
      (rcUnit dyn'.head q + sfTcCachesMapRc cs q + R_pin q + rcUnit 1#64 q + diagRc dyn' q) +
        rcFull cfgModeV.R_env (rcUnit pSort) q) p → LkLiveObjAtH H p := fun p hp => by
    by_cases hpp : p = pSort
    · subst hpp; exact Or.inr (Or.inr ⟨_, hHp⟩)
    · by_cases hp1 : p = 1#64
      · subst hp1; exact Or.inr (Or.inl (by decide))
      · have hpos : rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
            rcFull (fun _ => 0) (fun _ => 0) q) p := by
          dsimp only [rcSupp, rcFull, dyn', cfgModeV, cfgPlain] at hp ⊢
          rw [hDiag0, show rcUnit 1#64 p = 0 by simp [rcUnit, hp1],
            show rcUnit pSort p = 0 by simp [rcUnit, hpp]] at hp
          dsimp only at hp ⊢; omega
        rcases hLive0 p hpos with h0 | hsc | ⟨o, ho⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · simp [LkHeapMap.empty] at ho
  have hMdata0 : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
    have hBadTag : ∀ {q tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
        tag ≠ 3 → False := fun {q tag _ _} hc ht3 => by
      rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
      · rcases hH_cases q o ho with ⟨_, rfl⟩; exact ht3 (by simp [wit1Sort0Obj] at ht; omega)
      · simp [LkPersistMap.empty] at hp
    intro p e he
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
    | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide))
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide))
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide))
  have hCsSafe : SfMemSafeCachesWf H R_pin cs := by
    rcases hcsWf with ⟨w1, s1, m1, w2, s2, m2, w3, s3, m3, w4, s4, m4, w5, s5, m5,
      w6, s6, m6, r6, w7, s7, m7, r7⟩
    have hNoEmpty : ∀ {p e}, LiveExprIn LkHeapMap.empty p e → False := fun he => by
      have ⟨_, _, o, ho⟩ := UnivTcCicRuntimeWpBase.liveExprIn_heap_some he
      simp [LkHeapMap.empty] at ho
    refine ⟨w1, s1, fun e he hst => let ⟨_, _, hk, _, _⟩ := m1 e he hst; False.elim (hNoEmpty hk),
      w2, s2, fun e he hst => let ⟨_, _, hk, _, _⟩ := m2 e he hst; False.elim (hNoEmpty hk),
      w3, s3, fun e he hst => let ⟨_, _, hk, _, _⟩ := m3 e he hst; False.elim (hNoEmpty hk),
      w4, s4, fun e he hst => let ⟨_, _, hk, _, _⟩ := m4 e he hst; False.elim (hNoEmpty hk),
      w5, s5, fun e he hst => let ⟨_, _, hk, _, _⟩ := m5 e he hst; False.elim (hNoEmpty hk),
      w6, s6, fun e he hst => let ⟨_, _, ha, _, _⟩ := m6 e he hst; False.elim (hNoEmpty ha),
      fun e he hst => let ⟨_, _, ha, _, _⟩ := m6 e he hst; False.elim (hNoEmpty ha),
      w7, s7, fun e he hst => let ⟨⟨_, ha⟩, _⟩ := m7 e he hst; False.elim (hNoEmpty ha),
      fun e he hst => let ⟨⟨_, ha⟩, _⟩ := m7 e he hst; False.elim (hNoEmpty ha),
      UnivTcCicUnifiedWpBase.sfCachesSlabRcWf_of_bufLive_empty hCsBufNone w6 w7⟩
  have hInvModeV : SfTcMemSafeInvAtMem cfgModeV sfMissCodeSpecEnv H (rcUnit pSort)
      AllocMap.empty emp 0 128 mModeV :=
    sfTcMemSafeInvAt_to_mem_empty ⟨lkExtFramed_empty emp, dyn', cs, R_pin, 1#64, 0#64,
      .anonymous, [], fun q => Or.inl (hCsBufNone q),
      (fun q o hqo => by rcases hH_cases q o hqo with ⟨rfl, _⟩; exact ⟨hp0, hpNs⟩),
      (fun q o hqo c hc => by
        rcases hH_cases q o hqo with ⟨rfl, rfl⟩
        simp only [wit1Sort0Obj, LkObjPayload.children, List.mem_singleton] at hc
        subst hc; exact Or.inr (Or.inl (by decide))),
      hMdata0,
      (fun q o _ _ _ _ _ hqo hpy => by rcases hH_cases q o hqo with ⟨_, rfl⟩; cases hpy),
      (fun q o _ _ _ _ _ hqo hpy => by rcases hH_cases q o hqo with ⟨_, rfl⟩; cases hpy),
      (fun q o hqo objs sc hpy => by
        rcases hH_cases q o hqo with ⟨_, rfl⟩
        injection hpy with h1 h2; subst h1; subst h2
        exact ⟨by simp [wit1Sort0Obj, hscSort], by decide⟩),
      hRcInv, hRlive, hCsSafe, by dsimp only [dyn']; decide, fun _ => ⟨rfl, rfl, rfl⟩,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl,
      (by dsimp only [dyn']; rw [hHeadEq]; exact LiveLctxChainMemSafe.nil),
      Or.inr ⟨[], hLpEq, Or.inl hLpEq⟩, rfl, by decide, hMemModeV⟩
  obtain ⟨mPlain, hInvPlain⟩ := wit_make_plain_inv hInvModeV
  exact ⟨pSort, H, mPlain, mModeV, hLiveSort, hInvPlain, hInvModeV⟩

public section

/-- **Real `8 MiB` Stack (`M = 0, fl = 128`, `0`-hyp, `isForall = false`) Certification Witness
(`sfTcBudgetStepMemSafe_m0_8MiB_zero_hyp_witness`):**
proves with ZERO hypotheses that `SfTcMemSafeCfg` at `M = 0` (`mGe := Or.inl rfl`) enables real
`8 MiB` stack budgets (`stepCost = 1024`, `fl = 128`: `4096 + 26 * 129 * 1024 ≤ 3_670_016` Plain
and `4_194_304 + 26 * 129 * 1024 ≤ 7_864_320` Mode-V) and fires ALL `7` top-level TC entry points
non-vacuously in BOTH `sfMpzBoundLe_budgetApi_plain_7entries` and
`sfMpzBoundLe_budgetApi_7entries` on concrete finite mapped `Mem 64` heaps! -/
theorem sfTcBudgetStepMemSafe_m0_8MiB_zero_hyp_witness :
    let ΓPlain := sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB
      (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
    let ΓModeV := sfBudgetWitSemL2 1024 sfBudgetWitM0ModeVMaxB
      (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
    4096 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ sfBudgetWitM0PlainMaxB ∧
    4_194_304 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ sfBudgetWitM0ModeVMaxB ∧
    sfBudgetWitM0ModeVMaxB ≤ 8 * 1024 * 1024 ∧
    ∃ (pSort : BitVec 64) (H : LkHeapMap) (mPlain mModeV : Mem 64),
      let cfgPlain : SfTcMemSafeCfg :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
          R_env := rcUnit 1#64, lkenv := lkEnvEmpty
          tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Or.inl rfl
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let cfgModeV : SfTcMemSafeCfg := { cfgPlain with hooks := sfuWitHooks }
      let R0 := rcUnit pSort
      let invP := SfTcMemSafeInvAtMemReachClean cfgPlain sfMissCodeSpecEnv
      let invV := SfTcMemSafeInvAtMemReachClean cfgModeV sfMissCodeSpecEnv
      LiveExprIn H pSort (.sort .zero) ∧
      invP H R0 AllocMap.empty emp 0 128 mPlain ∧
      invV H R0 AllocMap.empty emp 0 128 mModeV ∧
      -- Plain mode (`M = 0, fl = 128, maxB = 3_670_016 <= 8 MiB`, ALL 7 TC entry points!):
      ΓPlain "lk_tc_check" t3 t1 (sfuWitTc, pSort, 1#64, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_ensure_sort" t3 t1 (sfuWitTc, pSort, 0#64, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_is_prop" t2 [i32] (sfuWitTc, pSort, ()) mPlain
        (fun (_, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_is_def_eq" t3 [i32] (sfuWitTc, pSort, pSort, ()) mPlain
        (fun (_, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_whnf" t2 t1 (sfuWitTc, pSort, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_infer" t2 t1 (sfuWitTc, pSort, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_ensure_sort_core" t3 t1 (sfuWitTc, pSort, 0#64, ()) mPlain
        (fun (r, ()) m' => ∃ H', MsStep cfgPlain.R_env R0 H H' ∧
          invP H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      -- Mode-V (`M = 0, fl = 128, maxB = 7_864_320 <= 8 MiB`, ALL 7 TC entry points!):
      ΓModeV "lk_tc_check" t3 t1 (sfuWitTc, pSort, 1#64, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓModeV "lk_tc_ensure_sort" t3 t1 (sfuWitTc, pSort, 0#64, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      ΓModeV "lk_tc_is_prop" t2 [i32] (sfuWitTc, pSort, ()) mModeV
        (fun (_, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
      ΓModeV "lk_tc_is_def_eq" t3 [i32] (sfuWitTc, pSort, pSort, ()) mModeV
        (fun (_, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
      ΓModeV "lk_tc_whnf" t2 t1 (sfuWitTc, pSort, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓModeV "lk_tc_infer" t2 t1 (sfuWitTc, pSort, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓModeV "lk_tc_ensure_sort_core" t3 t1 (sfuWitTc, pSort, 0#64, ()) mModeV
        (fun (r, ()) m' => ∃ H', MsStep cfgModeV.R_env R0 H H' ∧
          invV H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  obtain ⟨pSort, H0, mPlain, mModeV, hLiveSort0, hInvPlainMem, hInvModeVMem⟩ := wit_m0_1obj_inv
  let H := lkHeapMaskTwoZone H0
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := liveExprIn_mask_iff.mpr hLiveSort0
  have hLiveLp : LiveLpsIn H 1#64 [] := rfl
  let cfgPlain : SfTcMemSafeCfg :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
      R_env := rcUnit 1#64, lkenv := lkEnvEmpty
      tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inl rfl
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let cfgModeV : SfTcMemSafeCfg := { cfgPlain with hooks := sfuWitHooks }
  let R0 := rcUnit pSort
  have hInvPlain : SfTcMemSafeInvAtMemReachClean cfgPlain sfMissCodeSpecEnv H R0
      AllocMap.empty emp 0 128 mPlain := sfTcMemSafeInvAtMem_to_reachClean hInvPlainMem
  have hInvModeV : SfTcMemSafeInvAtMemReachClean cfgModeV sfMissCodeSpecEnv H R0
      AllocMap.empty emp 0 128 mModeV := sfTcMemSafeInvAtMem_to_reachClean hInvModeVMem
  have hReachSort : RcReachMs cfgPlain.R_env R0 H pSort :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcUnit]; simp)
  have hReachLp : HeapReach H (rcSupp cfgPlain.R_env) 1#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, cfgPlain, rcUnit]; simp)
  have hApiP := sfBudgetWitApi (stepCost := 1024) (minFloor := 4096)
    (maxB := sfBudgetWitM0PlainMaxB) (by decide)
  have hApiV := sfBudgetWitApi (stepCost := 1024) (minFloor := 4_194_304)
    (maxB := sfBudgetWitM0ModeVMaxB) (by decide)
  have hPlain7 := sfMpzBoundLe_budgetApi_plain_7entries hApiP cfgPlain sfMissCodeSpecEnv rfl
    (Env.le_refl _) (fl := 128) (by decide)
  have hModeV7 := sfMpzBoundLe_budgetApi_7entries hApiV cfgModeV sfMissCodeSpecEnv
    (Env.le_refl _) (fun hne => wit_accel_miss cfgModeV hne) (fl := 128) (by decide)
  refine ⟨pSort, H, mPlain, mModeV, hLiveSort, hInvPlain, hInvModeV,
    hPlain7.1 (Nat.le_refl 128) hInvPlain hLiveSort hReachSort hLiveLp hReachLp
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hPlain7.2.1 (Nat.le_refl 128) hInvPlain hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hPlain7.2.2.1 (Nat.le_refl 128) hInvPlain hLiveSort hReachSort
      (fun _ H' m' hst hm' _ => ⟨H', hst, hm'⟩),
    hPlain7.2.2.2.1 (Nat.le_refl 128) hInvPlain hLiveSort hReachSort hLiveSort hReachSort
      (fun _ H' m' hst hm' => ⟨H', hst, hm'⟩),
    hPlain7.2.2.2.2.1 (Nat.le_refl 128) hInvPlain hLiveSort hReachSort
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hPlain7.2.2.2.2.2.1 (Nat.le_refl 128) hInvPlain hLiveSort hReachSort
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', fun hne => let ⟨_, _, _, hrE⟩ := hr hne; hrE⟩),
    hPlain7.2.2.2.2.2.2 (Nat.le_refl 128) hInvPlain hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hModeV7.1 (Nat.le_refl 128) hInvModeV hLiveSort hReachSort hLiveLp hReachLp
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hModeV7.2.1 (Nat.le_refl 128) hInvModeV hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hModeV7.2.2.1 (Nat.le_refl 128) hInvModeV hLiveSort hReachSort
      (fun _ H' m' hst hm' _ => ⟨H', hst, hm'⟩),
    hModeV7.2.2.2.1 (Nat.le_refl 128) hInvModeV hLiveSort hReachSort hLiveSort hReachSort
      (fun _ H' m' hst hm' => ⟨H', hst, hm'⟩),
    hModeV7.2.2.2.2.1 (Nat.le_refl 128) hInvModeV hLiveSort hReachSort
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hModeV7.2.2.2.2.2.1 (Nat.le_refl 128) hInvModeV hLiveSort hReachSort
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', fun hne => let ⟨_, _, _, hrE⟩ := hr hne; hrE⟩),
    hModeV7.2.2.2.2.2.2 (Nat.le_refl 128) hInvModeV hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩)⟩

end

/-! ## 4. Non-Empty `rawBase` + Non-Trivial `extInv` Witness (`M = 0, fl = 128`, `8 MiB`) -/

private def wit2Sort0Obj : LkHeapObj :=
  { hdr := { rc := 2#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)
    cap := 32 }

private theorem wit2Sort0Obj_mem (p : BitVec 64) :
    ∃ mObj, wit2Sort0Obj.atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 :=
    bytes64 [wit2Sort0Obj.hdr.toWord, 1#64] ++
    scalarToBytes i64 (LkExpr.sort .zero).data ++ List.replicate 8 0
  have hsc : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := scalarToBytes_length i64 _
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_2_m0 p wit2Sort0Obj.hdr.toWord 1#64
  have h2 : bytes (p + 16#64) (scalarToBytes i64 (LkExpr.sort .zero).data)
      ((scalarToBytes i64 (LkExpr.sort .zero).data).At (p + 16#64)) := rfl
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_m0 (n1 := 8) (n2 := 8) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_m0 (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [wit2Sort0Obj, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    List.append_assoc]
  fperm s1

private theorem region_split_m0 {p : BitVec 64} {n1 n2 n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hsum : n1 + n2 = n) (hle : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ F) m := by
  have hsp : ∀ m0, region p n m0 →
      (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2) m0 := by
    rintro m0 ⟨bs, hlen, rfl⟩
    have h1 : (bs.take n1).length = n1 := by simp [hlen]; omega
    have h2 : (bs.drop n1).length = n2 := by simp [hlen]; omega
    rw [← List.take_append_drop n1 bs]
    exact at_append_sep_m0 h1 h2 (by omega) rfl ⟨bs.take n1, h1, rfl⟩ ⟨bs.drop n1, h2, rfl⟩
  have h := sep_mono hsp hm
  fperm h

private theorem i32_pair_m0 (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h
  exact h

private theorem array64_4_m0 (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  have e0 : p + 8 = p + 8#64 := rfl
  have e1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [e0, e1, e2] at h; fperm h

private theorem array64_5_m0 (p a b c d e : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d ⋆
      cell64 (p + 32#64) e) ((bytes64 [a, b, c, d, e]).At p) := by
  have h := array64_bytes p [a, b, c, d, e] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
    sep_emp] at h
  have e0 : p + 8 = p + 8#64 := rfl
  have e1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [e0, e1, e2, e3] at h; fperm h

private theorem witTcMem_at_raw (tcRaw : BitVec 64) :
    ∃ mTc, lkTypeCheckerMem tcRaw sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 128#64
      0#32 0#32 0#64 0#64 0#64 0#64 1024#64 mTc ∧ region tcRaw 120 mTc := by
  let bs : List UInt8 :=
    bytes64 [sfuWitSt, 1#64, 0#64, 0#64] ++ bytesOf (t := i32) [0#32, 0#32] ++
    bytes64 [1#64, 0#64, 100#64, 128#64] ++ bytesOf (t := i32) [0#32, 0#32] ++
    bytes64 [0#64, 0#64, 0#64, 0#64, 1024#64]
  have hlen : bs.length = 120 := by
    simp [bs, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  refine ⟨bs.At tcRaw, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_4_m0 tcRaw sfuWitSt 1#64 0#64 0#64
  have h2 := i32_pair_m0 (tcRaw + 32#64) 0#32 0#32
  have h3 := array64_4_m0 (tcRaw + 40#64) 1#64 0#64 100#64 128#64
  have h4 := i32_pair_m0 (tcRaw + 72#64) 0#32 0#32
  have h5 := array64_5_m0 (tcRaw + 80#64) 0#64 0#64 0#64 0#64 1024#64
  have s4 := at_append_sep_m0 (n1 := 8) (n2 := 40)
    (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h4 h5
  have s3 := at_append_sep_m0 (n1 := 32) (n2 := 48)
    (by simp [bytes64_length]) (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h3 s4
  have s2 := at_append_sep_m0 (n1 := 8) (n2 := 80)
    (by simp [bytesOf_length, Ty.bytes, Ty.size])
    (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h2 s3
  have s1 := at_append_sep_m0 (n1 := 32) (n2 := 88)
    (by simp [bytes64_length]) (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) rfl h1 s2
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem; dsimp only [bs]
  have e1 : tcRaw + 8#64 + 8#64 = tcRaw + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : tcRaw + 8#64 + 16#64 = tcRaw + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : tcRaw + 32#64 + 4#64 = tcRaw + 36#64 := by rw [BitVec.add_assoc]; rfl
  have e4 : tcRaw + 40#64 + 8#64 = tcRaw + 48#64 := by rw [BitVec.add_assoc]; rfl
  have e5 : tcRaw + 40#64 + 16#64 = tcRaw + 56#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : tcRaw + 40#64 + 24#64 = tcRaw + 64#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : tcRaw + 72#64 + 4#64 = tcRaw + 76#64 := by rw [BitVec.add_assoc]; rfl
  have e8 : tcRaw + 72#64 + 8#64 = tcRaw + 80#64 := by rw [BitVec.add_assoc]; rfl
  have e9 : tcRaw + 72#64 + 16#64 = tcRaw + 88#64 := by rw [BitVec.add_assoc]; rfl
  have e10 : tcRaw + 72#64 + 24#64 = tcRaw + 96#64 := by rw [BitVec.add_assoc]; rfl
  have e11 : tcRaw + 80#64 + 8#64 = tcRaw + 88#64 := by rw [BitVec.add_assoc]; rfl
  have e12 : tcRaw + 80#64 + 16#64 = tcRaw + 96#64 := by rw [BitVec.add_assoc]; rfl
  have e13 : tcRaw + 80#64 + 24#64 = tcRaw + 104#64 := by rw [BitVec.add_assoc]; rfl
  have e14 : tcRaw + 80#64 + 32#64 = tcRaw + 112#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, e7, e8, e9, e10]; rw [e3, e4, e5, e6, e7, e11, e12, e13, e14] at s1
  simp only [List.append_assoc] at s1 ⊢; fperm s1

private theorem disj_at_range_m0 {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64} {n1 n2 : Nat}
    (hl1 : bs1.length = n1) (hl2 : bs2.length = n2)
    (h1 : a1.toNat + n1 ≤ a2.toNat) (h2 : a2.toNat + n2 < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
  cases hk : ((bs1.At a1).inter (bs2.At a2))[k]? with
  | none => rfl
  | some _ =>
    have hmem : k ∈ (bs1.At a1).inter (bs2.At a2) :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
    rw [inter_eq, mem_inter_iff] at hmem
    obtain ⟨i, hi, hk1⟩ := (mem_At_iff bs1 a1 k).mp hmem.1
    obtain ⟨j, hj, hk2⟩ := (mem_At_iff bs2 a2 k).mp hmem.2
    rw [hl1] at hi; rw [hl2] at hj
    have hk1n : k.toNat = a1.toNat + i := by
      rw [hk1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hk2n : k.toNat = a2.toNat + j := by
      rw [hk2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega

private theorem mheap_add_and_malloc_m0 {regs : List RegionEntry} {live : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {base sz : BitVec 64}
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m)
    (hLenRegs : regs.length < mheapMaxRegions)
    (hNoWrap : base.toNat + 33500 < 2 ^ 64)
    (hPad : initPad base + heapBytes + pageStride ≤ 33500)
    (hDisjRegs : ∀ r ∈ regs, DisjointInterval base 33500 r.base r.cap)
    (hSz : sz.toNat ≤ 2048) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom (regs ++
          [RegionEntry.mk (base + BitVec.ofNat 64 (initPad base)) base 33500 AllocMap.empty])
        regs' ∧
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
        region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  have hMemAdd : c0_mheap_add_region ∈ c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])
  have hMemMal : c0_mheap_malloc ∈ c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_m0 hMemAdd
    (has_c0_mheap_add_region hSat (sfuWitRt, base, 33500#64, ()) m
      (fun (_, ()) m1 => (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap33500]; exact hm, fun _ m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap33500] at h3; omega
          · rw [hcap33500] at h4; omega
          · rw [hcap33500] at hnd; exact hnd (hDisjRegs r hr)
        · rw [hcap33500] at hm1; exact hm1⟩)
  obtain ⟨⟨p, ⟨⟩⟩, m2, regs', hGeom, hp0, hpal, hnone, hm2⟩ := mheap_run_m0 hMemMal
    (has_c0_mheap_malloc hSat (sfuWitRt, sz, ()) m1
      (fun (p, ()) m2 => ∃ regs',
        SameRegionsGeom (regs ++ [rNew]) regs' ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
        (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
          region p (allocCap sz.toNat) ⋆ F) m2) _
      ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
        rcases hres with ⟨_, hoom, _⟩ |
            ⟨regs', cap', hGeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
        · exact False.elim (not_mayOom_small_empty hSz (hoom rNew (by simp)))
        · rw [hcapAc] at hm2; exact ⟨regs', hGeom, hp0, hpal, hnone, hm2⟩⟩)
  exact ⟨p, regs', m2, hGeom, hp0, hpal, hnone, hm2⟩

private theorem wit_m0_envLift (H : LkHeapMap) :
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty =
    lkEnvLiveMemVerCov H (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty := by
  funext m'; apply propext; constructor <;>
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sl, h10, h11, h12, h13, h14, h15, h16⟩, hv, hp⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sl, h10, h11, h12, h13,
      fun ent hmem hst => by
        obtain ⟨_, _, _, _, _, _, hf⟩ := h14 ent hmem hst; simp [LkEnv.find?, lkEnvEmpty] at hf,
      fun _ _ hf => by simp [LkEnv.find?, lkEnvEmpty] at hf, h16⟩, hv, hp⟩

private theorem wit_m0_twoZone_build {tcRaw pSort extBuf : BitVec 64} {regs3 : List RegionEntry}
    {rm : LkRtMeta} {dsRest : List (BitVec 64)} {dsCapBytes : Nat} {mPers mCore1 : Mem 64}
    (hp0 : pSort ≠ 0#64) (hpNs : isTaggedScalar pSort = false) (hpAl : pSort.toNat % 16 = 0)
    (hpNeTc : pSort ≠ tcRaw) (hextNeP : extBuf ≠ pSort) (hextNeTc : extBuf ≠ tcRaw)
    (hdl : rm.delLen = ([] : List (BitVec 64)).length) (hdlc : rm.delLen ≤ rm.delCap)
    (hDelCap0 : rm.delCap = 0) (hDelStk0 : rm.delStack = 0#64) (hDsRestNil : dsRest = [])
    (hDsCap0 : dsCapBytes = 0) (hPers : LkPersistMem LkPersistMap.empty mPers)
    (hm1' : (MultiHeapInv sfuWitRt regs3
        (((AllocMap.empty.insert tcRaw 128).insert pSort 32).insert extBuf 32) ⋆
      lkRtMetaMem sfuWitRt { rm with liveObjs := 1 } ⋆
      lkDelStackMem { rm with liveObjs := 1 } [] dsRest dsCapBytes ⋆
      wit2Sort0Obj.atPtr pSort ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers) mCore1) :
    LkTwoZoneExtInv sfuWitRt (LkHeapMap.empty.insert pSort wit2Sort0Obj) LkPersistMap.empty
      ((AllocMap.empty.insert tcRaw 128).insert extBuf 32) mCore1 := by
  let H : LkHeapMap := LkHeapMap.empty.insert pSort wit2Sort0Obj
  let rm1 : LkRtMeta := { rm with liveObjs := 1 }
  let liveAll : AllocMap :=
    ((AllocMap.empty.insert tcRaw 128).insert pSort 32).insert extBuf 32
  have hHp : H pSort = some wit2Sort0Obj := by simp [H, LkHeapMap.insert]
  have hH_cases : ∀ q o, H q = some o → q = pSort ∧ o = wit2Sort0Obj := fun q o hq => by
    by_cases hqp : q = pSort
    · subst hqp; rw [hHp] at hq; injection hq with e; exact ⟨rfl, e.symm⟩
    · simp [H, LkHeapMap.insert, LkHeapMap.empty, hqp] at hq
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  refine ⟨fun _ => Or.inr rfl, ?_⟩
  refine sep_mono (P := MultiHeapInv sfuWitRt regs3 liveAll ⋆
      lkRtMetaMem sfuWitRt rm1 ⋆ lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
      wit2Sort0Obj.atPtr pSort ⋆ lkHeapObjsMem LkHeapMap.empty [])
    (P' := LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0
      ((AllocMap.empty.insert tcRaw 128).insert extBuf 32) 0) ?_
    (sep_mono_r (Q := Eq mPers) (Q' := LkPersistMem LkPersistMap.empty)
      (fun _ h => h ▸ hPers) (by fperm hm1'))
  intro mC hmC
  refine ⟨regs3, liveAll, rm1, [pSort], dsRest, dsCapBytes,
    by simp, List.nodup_nil, fun _ => Or.inr rfl,
    fun q => ⟨fun ⟨o, ho⟩ => by rw [(hH_cases q o ho).1]; simp,
      fun hq => by simp at hq; subst hq; exact ⟨_, hHp⟩⟩,
    fun _ => by simp [LkHeapMap.empty], hdl, hdlc, Nat.zero_le _, rfl,
    fun _ => ⟨hDelStk0, hDsRestNil, hDsCap0⟩,
    fun h => absurd hDelCap0 (Nat.ne_of_gt h),
    fun q c hqc => by
      by_cases hqe : q = extBuf
      · subst hqe; simp [AllocMap.insert] at hqc; subst hqc; simp [liveAll]
      · by_cases hqt : q = tcRaw
        · subst hqt; simp [AllocMap.insert, hqe] at hqc; subst hqc
          simp [liveAll, AllocMap.insert, hqe, Ne.symm hpNeTc]
        · simp [AllocMap.insert, AllocMap.empty, hqe, hqt] at hqc,
    fun q o hqo => by
      rcases hqo with hq | hq
      · rcases hH_cases q o hq with ⟨rfl, rfl⟩
        exact ⟨hp0, hpNs, hpAl, by decide,
          by simp [liveAll, AllocMap.insert, wit2Sort0Obj, Ne.symm hextNeP],
          ⟨by decide, by decide, by decide, by simp [wit2Sort0Obj, hscSort],
           by simp [wit2Sort0Obj]⟩,
          fun _ _ h => by cases h⟩
      · simp [LkHeapMap.empty] at hq,
    fun q => ⟨fun ⟨c, hc⟩ => by
        by_cases hqe : q = extBuf
        · subst hqe; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨32, by simp [AllocMap.insert]⟩)))
        · by_cases hqp : q = pSort
          · subst hqp; exact Or.inl List.mem_cons_self
          · by_cases hqt : q = tcRaw
            · subst hqt
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨128, by simp [AllocMap.insert, hqe]⟩)))
            · simp [liveAll, AllocMap.insert, AllocMap.empty, hqe, hqp, hqt] at hc,
      fun hq => by
        rcases hq with hm | hm | ⟨hp, _⟩ | ⟨c, hc⟩ | ⟨_, _, _, hq', hmp⟩
        · simp at hm; subst hm
          exact ⟨32, by simp [liveAll, AllocMap.insert, Ne.symm hextNeP]⟩
        · cases hm
        · exact absurd hDelCap0 (Nat.ne_of_gt hp)
        · by_cases hqe : q = extBuf
          · subst hqe; exact ⟨32, by simp [liveAll]⟩
          · by_cases hqt : q = tcRaw
            · subst hqt
              exact ⟨128, by simp [liveAll, AllocMap.insert, hqe, Ne.symm hpNeTc]⟩
            · simp [AllocMap.insert, AllocMap.empty, hqe, hqt] at hc
        · rcases hq' with h1 | h1
          · rcases hH_cases _ _ h1 with ⟨_, rfl⟩; cases hmp
          · simp [LkHeapMap.empty] at h1⟩, ?_⟩
  simp only [lkHeapObjsMem, hHp, sep_emp] at hmC ⊢; fperm hmC

private theorem wit_m0_mdata0 {pSort : BitVec 64} :
    ∀ p e, LiveExprIn (LkHeapMap.empty.insert pSort wit2Sort0Obj) p e →
      lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
  let H : LkHeapMap := LkHeapMap.empty.insert pSort wit2Sort0Obj
  have hH_cases : ∀ q o, H q = some o → q = pSort ∧ o = wit2Sort0Obj := fun q o hq => by
    by_cases hqp : q = pSort
    · subst hqp; simp [H, LkHeapMap.insert] at hq; exact ⟨rfl, hq.symm⟩
    · simp [H, LkHeapMap.insert, LkHeapMap.empty, hqp] at hq
  have hBadTag : ∀ {q tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
      tag ≠ 3 → False := fun {q tag _ _} hc ht3 => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · rcases hH_cases q o ho with ⟨_, rfl⟩; exact ht3 (by simp [wit2Sort0Obj] at ht; omega)
    · simp [LkPersistMap.empty] at hp
  intro p e he
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
  | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide))
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide))
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide))

private theorem wit_m0_csSafe {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (hcsWf : UnivTcCicUnifiedWpBase.SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt
      LkHeapMap.empty R_pin cs) (hBuf0 : ∀ q, cs.bufLive q = none) :
    SfMemSafeCachesWf H R_pin cs := by
  rcases hcsWf with ⟨w1, s1, m1, w2, s2, m2, w3, s3, m3, w4, s4, m4, w5, s5, m5,
    w6, s6, m6, _, w7, s7, m7, _⟩
  have hNoEmpty : ∀ {p e}, LiveExprIn LkHeapMap.empty p e → False := fun he => by
    have ⟨_, _, o, ho⟩ := UnivTcCicRuntimeWpBase.liveExprIn_heap_some he
    simp [LkHeapMap.empty] at ho
  refine ⟨w1, s1, fun e he hst => let ⟨_, _, hk, _, _⟩ := m1 e he hst; False.elim (hNoEmpty hk),
    w2, s2, fun e he hst => let ⟨_, _, hk, _, _⟩ := m2 e he hst; False.elim (hNoEmpty hk),
    w3, s3, fun e he hst => let ⟨_, _, hk, _, _⟩ := m3 e he hst; False.elim (hNoEmpty hk),
    w4, s4, fun e he hst => let ⟨_, _, hk, _, _⟩ := m4 e he hst; False.elim (hNoEmpty hk),
    w5, s5, fun e he hst => let ⟨_, _, hk, _, _⟩ := m5 e he hst; False.elim (hNoEmpty hk),
    w6, s6, fun e he hst => let ⟨_, _, ha, _, _⟩ := m6 e he hst; False.elim (hNoEmpty ha),
    fun e he hst => let ⟨_, _, ha, _, _⟩ := m6 e he hst; False.elim (hNoEmpty ha),
    w7, s7, fun e he hst => let ⟨⟨_, ha⟩, _⟩ := m7 e he hst; False.elim (hNoEmpty ha),
    fun e he hst => let ⟨⟨_, ha⟩, _⟩ := m7 e he hst; False.elim (hNoEmpty ha),
    UnivTcCicUnifiedWpBase.sfCachesSlabRcWf_of_bufLive_empty hBuf0 w6 w7⟩

private theorem wit_m0_rawExt_inv :
    ∃ (tcRaw pSort extBuf : BitVec 64) (H : LkHeapMap) (mRawExt : Mem 64)
      (htc8Ne : tcRaw + 8#64 ≠ 0#64),
      let cfg : SfTcMemSafeCfg :=
        { tc := tcRaw, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
          R_env := rcUnit 1#64, lkenv := lkEnvEmpty
          tc8Ne := htc8Ne, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Or.inl rfl
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let rawBase : AllocMap := AllocMap.empty.insert tcRaw 128
      let extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
        fun H0 R_ext A_ext mExt =>
          R_ext = rcUnit pSort ∧ A_ext = AllocMap.empty.insert extBuf 32 ∧
          LiveExprIn H0 pSort (.sort .zero) ∧
          (region extBuf 32 ⋆ region (tcRaw + 120#64) 8) mExt
      tcRaw ≠ 0#64 ∧ rawBase tcRaw = some 128 ∧
      LiveExprIn H pSort (.sort .zero) ∧
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcUnit pSort) AllocMap.empty emp 0 128
        mRawExt := by
  obtain ⟨budC, oc, _, hInv0⟩ := sfuWit_modeV_inv
  rcases hInv0 with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, hLive0, hcsWf, _, _, _,
    _, _, _, hMem0⟩
  let Rest0 : Mem 64 → Prop :=
    lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
    cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
    SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv
  have hSplit0 : (LkTwoZoneExtInv sfuWitRt LkHeapMap.empty LkPersistMap.empty
      (allocMapUnion cs.bufLive AllocMap.empty) ⋆ Rest0) sfuWitMemModeV := by
    rw [sep_emp] at hMem0; dsimp only [Rest0, sfuWitCfgModeV] at hMem0 ⊢; fperm hMem0
  obtain ⟨mTZ, mRest, hu0, hd0, ⟨_, hmCore0⟩, hmRest⟩ := sep_iff.mp hSplit0
  obtain ⟨mCore, mPers, huP, hdP, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, _, _, _, hdomA,
    _, hdl, hdlc, _, _, hdc0, hdcP, hexLive, _, _, hmCore⟩, hPers⟩ := sep_iff.mp hmCore0
  have hmCoreFull : ((MultiHeapInv sfuWitRt regs live ⋆ lkRtMetaMem sfuWitRt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ (Eq mPers ⋆ Rest0)) sfuWitMemModeV := by
    have h1 := sep_iff.mpr ⟨mCore, mPers, huP, hdP, hmCore, rfl⟩
    have h2 := sep_iff.mpr ⟨mTZ, mRest, hu0, hd0, h1, hmRest⟩
    fperm h2
  have hAddrsNil : addrs = [] := by
    cases addrs with
    | nil => rfl
    | cons a _ =>
      obtain ⟨_, ho⟩ := (hdomA a).mpr List.mem_cons_self; simp [LkHeapMap.empty] at ho
  have hRegsNil : regs = [] ∧ live = AllocMap.empty := by
    obtain ⟨mMH, mOth, huM, hdM, ⟨stM, hstWf, hstRegs, hstLive, hmhMem⟩, _⟩ :=
      sep_iff.mp (by fperm hmCoreFull : (MultiHeapInv sfuWitRt regs live ⋆ _) sfuWitMemModeV)
    have hCell1 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True)
        sfuWitMemModeV := by
      unfold mheapMem at hmhMem
      have h1 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True) mMH :=
        sep_mono_r (fun _ _ => trivial) (by fperm hmhMem)
      obtain ⟨ma, mb, hua, hda, hca, _⟩ := sep_iff.mp h1
      have h2 : ((cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True) ⋆
          fun _ => True) sfuWitMemModeV :=
        sep_iff.mpr ⟨mMH, mOth, huM, hdM, sep_iff.mpr ⟨ma, mb, hua, hda, hca, trivial⟩, trivial⟩
      exact sep_mono_r (fun _ _ => trivial) (by fperm h2)
    have hEqBv : BitVec.ofNat 64 stM.regs.length = 0#64 :=
      Option.some.inj ((loadVal_cell64 hCell1).symm.trans (loadVal_cell64 sfuWitMemModeV_cells.1))
    have hLen0 : stM.regs.length = 0 := by
      have h1 := congrArg BitVec.toNat hEqBv
      have hlt : stM.regs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hstWf.1 (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; exact h1
    have hNil : regs = [] := by rw [← hstRegs]; exact List.eq_nil_of_length_eq_zero hLen0
    exact ⟨hNil, by rw [← hstLive, hNil]; rfl⟩
  rcases hRegsNil with ⟨hRegsEq, hLiveEq⟩
  subst hRegsEq; subst hLiveEq; subst hAddrsNil
  have hDelCap0 : rm.delCap = 0 := by
    have hCellD : (cell64 (sfuWitRt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆ fun _ => True)
        sfuWitMemModeV := by
      have h1 : (lkRtMetaMem sfuWitRt rm ⋆ fun _ => True) sfuWitMemModeV :=
        sep_mono_r (fun _ _ => trivial) (by fperm hmCoreFull)
      unfold lkRtMetaMem at h1; exact sep_mono_r (fun _ _ => trivial) (by fperm h1)
    have hEqBv : BitVec.ofNat 64 rm.delCap = 0#64 :=
      Option.some.inj ((loadVal_cell64 hCellD).symm.trans (loadVal_cell64 sfuWitMemModeV_cells.2))
    by_cases h0 : rm.delCap = 0
    · exact h0
    · exfalso
      have hpos : 0 < rm.delCap := Nat.pos_of_ne_zero h0
      have hlt : rm.delCap < 2 ^ 64 := by
        have := (hdcP hpos).2.2.1; have := (hdcP hpos).2.2.2.1; omega
      have h1 := congrArg BitVec.toNat hEqBv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; exact h0 h1
  obtain ⟨hDelStk0, hDsRestNil, hDsCap0⟩ := hdc0 hDelCap0
  have hBufEmpty : allocMapUnion cs.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; cases hq : allocMapUnion cs.bufLive AllocMap.empty q with
    | none => rfl
    | some c => have := hexLive q c hq; simp [AllocMap.empty] at this
  have hCsBufNone : ∀ q, cs.bufLive q = none := fun q => by
    have h := congrFun hBufEmpty q
    cases hc : cs.bufLive q with
    | none => rfl
    | some c => simp [allocMapUnion, AllocMap.empty, hc] at h
  have hLenModeV : (sfuWitRtBytes ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++
      sfuWitEnvBytes ++ sfuWitHooksBytes).length = 2048 := by
    simp [sfuWitRtBytes, sfuWitStBytes, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes,
      bytes64_length, bytesOf_length, Ty.bytes, Ty.size, mheapMaxRegions]
  let mR1 : Mem 64 := (List.replicate 33500 (0 : UInt8)).At 0x20000#64
  let mR2 : Mem 64 := (List.replicate 33500 (0 : UInt8)).At 0x30000#64
  let mR3 : Mem 64 := (List.replicate 33500 (0 : UInt8)).At 0x40000#64
  have hR1 : region 0x20000#64 33500 mR1 := ⟨List.replicate 33500 0, List.length_replicate, rfl⟩
  have hR2 : region 0x30000#64 33500 mR2 := ⟨List.replicate 33500 0, List.length_replicate, rfl⟩
  have hR3 : region 0x40000#64 33500 mR3 := ⟨List.replicate 33500 0, List.length_replicate, rfl⟩
  have hDisj01 : sfuWitMemModeV.inter mR1 = ∅ :=
    disj_at_range_m0 hLenModeV List.length_replicate (by decide) (by decide)
  have hDisj02 : sfuWitMemModeV.inter mR2 = ∅ :=
    disj_at_range_m0 hLenModeV List.length_replicate (by decide) (by decide)
  have hDisj03 : sfuWitMemModeV.inter mR3 = ∅ :=
    disj_at_range_m0 hLenModeV List.length_replicate (by decide) (by decide)
  have hDisj12 : mR1.inter mR2 = ∅ :=
    disj_at_range_m0 List.length_replicate List.length_replicate (by decide) (by decide)
  have hDisj13 : mR1.inter mR3 = ∅ :=
    disj_at_range_m0 List.length_replicate List.length_replicate (by decide) (by decide)
  have hDisj23 : mR2.inter mR3 = ∅ :=
    disj_at_range_m0 List.length_replicate List.length_replicate (by decide) (by decide)
  have hDisj23' : (mR2.union mR3).inter mR1 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : ((mR2.union mR3).inter mR1)[k]? with
    | none => rfl
    | some _ =>
      have hm := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hm
      rcases hm.1 with h2 | h3
      · have hb : k ∈ mR1.inter mR2 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.2, h2⟩
        rw [hDisj12] at hb; simp at hb
      · have hb : k ∈ mR1.inter mR3 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.2, h3⟩
        rw [hDisj13] at hb; simp at hb
  have hDisj0123 : sfuWitMemModeV.inter (mR1.union (mR2.union mR3)) = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : (sfuWitMemModeV.inter (mR1.union (mR2.union mR3)))[k]? with
    | none => rfl
    | some _ =>
      have hm := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff, union_eq, mem_union_iff] at hm
      rcases hm.2 with h1 | h2 | h3
      · have hb : k ∈ sfuWitMemModeV.inter mR1 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.1, h1⟩
        rw [hDisj01] at hb; simp at hb
      · have hb : k ∈ sfuWitMemModeV.inter mR2 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.1, h2⟩
        rw [hDisj02] at hb; simp at hb
      · have hb : k ∈ sfuWitMemModeV.inter mR3 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.1, h3⟩
        rw [hDisj03] at hb; simp at hb
  let Frame0 : Mem 64 → Prop :=
    lkRtMetaMem sfuWitRt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆ Rest0
  have hR123 : (region 0x20000#64 33500 ⋆
      (region 0x30000#64 33500 ⋆ region 0x40000#64 33500))
      (mR1.union (mR2.union mR3)) := by
    have h23 : (region 0x30000#64 33500 ⋆ region 0x40000#64 33500) (mR2.union mR3) :=
      sep_iff.mpr ⟨mR2, mR3, rfl, hDisj23, hR2, hR3⟩
    have hdisj1_23 : mR1.inter (mR2.union mR3) = ∅ := by
      apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
      cases hk : (mR1.inter (mR2.union mR3))[k]? with
      | none => rfl
      | some _ =>
        have hm := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
        rw [inter_eq, mem_inter_iff] at hm
        have hb : k ∈ (mR2.union mR3).inter mR1 := by
          rw [inter_eq, mem_inter_iff]; exact ⟨hm.2, hm.1⟩
        rw [hDisj23'] at hb; simp at hb
    exact sep_iff.mpr ⟨mR1, mR2.union mR3, rfl, hdisj1_23, hR1, h23⟩
  have hmBig : (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆ region 0x20000#64 33500 ⋆
      (region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆ Frame0))
      (sfuWitMemModeV.union (mR1.union (mR2.union mR3))) := by
    have h1 := sep_iff.mpr ⟨sfuWitMemModeV, mR1.union (mR2.union mR3), rfl, hDisj0123,
      hmCoreFull, hR123⟩
    dsimp only [Frame0]; fperm h1
  -- Allocation 1: `tcRaw` (120 bytes -> cap 128) in `MultiHeapInv`!
  obtain ⟨tcRaw, regs1, m1, hGeom1, htc0, htcAl, _, hm1⟩ :=
    mheap_add_and_malloc_m0 (base := 0x20000#64) (sz := 120#64) hmBig
      (by decide) (by decide) (by unfold initPad heapBytes pageStride; decide)
      (fun _ hr => by cases hr) (by decide)
  have hac120 : allocCap (120#64 : BitVec 64).toNat = 128 := by decide
  rw [hac120] at hm1
  have hDisj1 : ∀ r ∈ regs1, DisjointInterval 0x30000#64 33500 r.base r.cap := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hlen1 : regs1.length = 1 := hGeom1.1
    have hi0 : i = 0 := by omega
    subst hi0
    obtain ⟨_, hb, hc⟩ := hGeom1.2 0 (by simp) hi
    rw [hb, hc]; unfold DisjointInterval; decide
  -- Allocation 2: `pSort` (32 bytes -> cap 32) in `MultiHeapInv`!
  obtain ⟨pSort, regs2, m2, hGeom2, hp0, hpAl, hpNone1, hm2⟩ :=
    mheap_add_and_malloc_m0 (base := 0x30000#64) (sz := 32#64) (by fperm hm1)
      (by rw [hGeom1.1]; decide) (by decide) (by unfold initPad heapBytes pageStride; decide)
      hDisj1 (by decide)
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  rw [hac32] at hm2
  have hpNeTc : pSort ≠ tcRaw := fun h => by
    subst h; simp [AllocMap.insert] at hpNone1
  have hDisj2 : ∀ r ∈ regs2, DisjointInterval 0x40000#64 33500 r.base r.cap := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hlen2 : regs2.length = 2 := by rw [hGeom2.1]; simp [hGeom1.1]
    obtain ⟨_, hb, hc⟩ := hGeom2.2 i (by rw [← hGeom2.1]; exact hi) hi
    let r2 : RegionEntry :=
      RegionEntry.mk (0x30000#64 + BitVec.ofNat 64 (initPad 0x30000#64))
        0x30000#64 33500 AllocMap.empty
    by_cases hi0 : i = 0
    · subst hi0
      have hlen1 : regs1.length = 1 := hGeom1.1
      have hget0 : (regs1 ++ [r2])[0]'(by simp [hlen1]) = regs1[0]'(by omega) :=
        List.getElem_append_left (by omega)
      obtain ⟨_, hb0, hc0⟩ := hGeom1.2 0 (by simp) (by omega)
      rw [hb, hc, hget0, hb0, hc0]; unfold DisjointInterval; decide
    · have hi1 : i = 1 := by omega
      subst hi1
      have hlen1 : regs1.length = 1 := hGeom1.1
      have hget1 : (regs1 ++ [r2])[1]'(by simp [hlen1]) = r2 := by
        rw [List.getElem_append_right (by omega)]; simp [hlen1]
      rw [hb, hc, hget1]; unfold DisjointInterval; decide
  -- Allocation 3: `extBuf` (32 bytes -> cap 32) in `MultiHeapInv`!
  obtain ⟨extBuf, regs3, m3, _, hext0, _, hextNone2, hm3⟩ :=
    mheap_add_and_malloc_m0 (base := 0x40000#64) (sz := 32#64) (by fperm hm2)
      (by rw [hGeom2.1]; simp [hGeom1.1]; decide) (by decide)
      (by unfold initPad heapBytes pageStride; decide) hDisj2 (by decide)
  rw [hac32] at hm3
  have hextNeP : extBuf ≠ pSort := fun h => by subst h; simp [AllocMap.insert] at hextNone2
  have hextNeTc : extBuf ≠ tcRaw := fun h => by
    subst h; simp [AllocMap.insert, Ne.symm hpNeTc] at hextNone2
  have htc8Ne : tcRaw + 8#64 ≠ 0#64 := by
    intro h0; have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at ht; change (tcRaw.toNat + 8) % 2 ^ 64 = 0 at ht; omega
  have hpNs : isTaggedScalar pSort = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change pSort.toNat % 2 = 0; omega
  have hpNe1 : pSort ≠ 1#64 := fun h => by subst h; exact absurd hpNs (by decide)
  -- Populate `tcRaw` (120B `lkTypeCheckerMem` + 8B tail), `pSort` (`wit2Sort0Obj`), `ng` (`1, 0`)!
  have hm3Sp := region_split_m0 (p := tcRaw) (n1 := 120) (n2 := 8) (n := 128) rfl (by decide)
    (by fperm hm3 : (region tcRaw 128 ⋆ _) m3)
  obtain ⟨mTc, hTcAt, hTcReg⟩ := witTcMem_at_raw tcRaw
  obtain ⟨m4, hm4⟩ := region_replace_m0 (by fperm hm3Sp : (region tcRaw 120 ⋆ _) m3)
    mTc hTcAt hTcReg
  obtain ⟨mObj, hObjAt, hObjReg⟩ := wit2Sort0Obj_mem pSort
  obtain ⟨m5, hm5⟩ := region_replace_m0 (by fperm hm4 : (region pSort 32 ⋆ _) m4)
    mObj hObjAt hObjReg
  have hNgMem : lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ((bytes64 [1#64, 0#64]).At
      (sfuWitSt + 24#64)) := array64_2_m0 (sfuWitSt + 24#64) 1#64 0#64
  obtain ⟨m6, hm6⟩ := region_replace_m0
    (by dsimp only [Frame0, Rest0] at hm5; fperm hm5 : (region (sfuWitSt + 24#64) 16 ⋆ _) m5)
    ((bytes64 [1#64, 0#64]).At (sfuWitSt + 24#64)) hNgMem
    ⟨bytes64 [1#64, 0#64], by simp [bytes64_length], rfl⟩
  have hsLo := (store_cell64 1#64 (by
    unfold lkRtMetaMem at hm6; fperm hm6 :
      (cell64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆ _) m6)).2
  let m7 := storeMem m6 i64 (sfuWitRt + 1576#64) 1#64
  -- Strip off the old static `lkTypeCheckerMem sfuWitTc` + `SfUnifiedHooksMem`!
  let H : LkHeapMap := LkHeapMap.empty.insert pSort wit2Sort0Obj
  have hHp : H pSort = some wit2Sort0Obj := by simp [H, LkHeapMap.insert]
  have hH_cases : ∀ q o, H q = some o → q = pSort ∧ o = wit2Sort0Obj := fun q o hq => by
    by_cases hqp : q = pSort
    · subst hqp; rw [hHp] at hq; injection hq with e; exact ⟨rfl, e.symm⟩
    · simp [H, LkHeapMap.insert, LkHeapMap.empty, hqp] at hq
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hp0, hpNs, Or.inl ⟨wit2Sort0Obj, hHp, rfl, rfl, rfl⟩⟩, rfl,
     by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  let cfg : SfTcMemSafeCfg :=
    { tc := tcRaw, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
      R_env := rcUnit 1#64, lkenv := lkEnvEmpty
      tc8Ne := htc8Ne, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inl rfl
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let rawBase : AllocMap := AllocMap.empty.insert tcRaw 128
  let A_ext : AllocMap := AllocMap.empty.insert extBuf 32
  let extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
    fun H0 R_ext A_e mExt =>
      R_ext = rcUnit pSort ∧ A_e = A_ext ∧ LiveExprIn H0 pSort (.sort .zero) ∧
      (region extBuf 32 ⋆ region (tcRaw + 120#64) 8) mExt
  let dyn' : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 1#64, recD := 0#64, maxRecD := 100#64
      fl := 128#64, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
  let rm1 : LkRtMeta := { rm with liveObjs := 1 }
  let liveAll : AllocMap :=
    ((AllocMap.empty.insert tcRaw 128).insert pSort 32).insert extBuf 32
  let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hAbaseEq : allocMapUnion A_base AllocMap.empty =
      (AllocMap.empty.insert tcRaw 128).insert extBuf 32 := by
    funext q; unfold A_base rawBase A_ext allocMapUnion
    by_cases hqe : q = extBuf
    · subst hqe; simp [AllocMap.insert, AllocMap.empty, hextNeTc]
    · by_cases hqt : q = tcRaw
      · subst hqt; simp [AllocMap.insert, Ne.symm hextNeTc]
      · simp [AllocMap.insert, AllocMap.empty, hqe, hqt, hCsBufNone q]
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hEnvLift := wit_m0_envLift H
  have hDelEq : lkDelStackMem rm [] dsRest dsCapBytes =
      lkDelStackMem rm1 [] dsRest dsCapBytes := by
    unfold lkDelStackMem; simp [rm1, hDelCap0]
  have hTwoZoneM : ∀ mCore1,
      (MultiHeapInv sfuWitRt regs3 liveAll ⋆
       lkRtMetaMem sfuWitRt rm1 ⋆ lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
       wit2Sort0Obj.atPtr pSort ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers) mCore1 →
      LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
        (allocMapUnion A_base AllocMap.empty) mCore1 := fun mCore1 hm1' => by
    rw [hAbaseEq]
    exact wit_m0_twoZone_build hp0 hpNs hpAl hpNeTc hextNeP hextNeTc hdl hdlc hDelCap0 hDelStk0
      hDsRestNil hDsCap0 hPers hm1'
  have hSplit7 : ((LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion A_base AllocMap.empty) ⋆
      msTcFixedMem cfg dyn' 1#64 0#64 ⋆ cs.mem cfg.st ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
      (region extBuf 32 ⋆ region (tcRaw + 120#64) 8)) ⋆
      (lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP
        dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
       SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv)) m7 := by
    have hCorePart : ((MultiHeapInv sfuWitRt regs3 liveAll ⋆
        lkRtMetaMem sfuWitRt rm1 ⋆ lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
        wit2Sort0Obj.atPtr pSort ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers) ⋆
        (msTcFixedMem cfg dyn' 1#64 0#64 ⋆ cs.mem cfg.st ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
         (region extBuf 32 ⋆ region (tcRaw + 120#64) 8) ⋆
         (lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
          SfUnifiedHooksMem (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv))) m7 := by
      rw [← hDelEq, ← hEnvLift]
      simp only [lkHeapObjsMem, sep_emp] at hsLo ⊢
      unfold lkRtMetaMem msTcFixedMem
      dsimp only [rm1, cfg, dyn', liveAll]
      fperm hsLo
    have h1 := sep_mono hTwoZoneM hCorePart
    fperm h1
  obtain ⟨mRawExt, _, _, _, hmUseful, _⟩ := sep_iff.mp hSplit7
  obtain ⟨mEnv, mNoEnv, huE, hdE, hmEnv, hmNoEnv⟩ := sep_iff.mp
    (by fperm hmUseful : (lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ _) mRawExt)
  obtain ⟨mExt, mCoreRest, huX, hdX, hmExtP, hmCoreRest⟩ := sep_iff.mp
    (by fperm hmNoEnv : ((region extBuf 32 ⋆ region (tcRaw + 120#64) 8) ⋆ _) mNoEnv)
  have hmRawMem : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion A_base AllocMap.empty) ⋆
      (msTcFixedMem cfg dyn' 1#64 0#64 ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq ∅)) mRawExt := by
    have h1 : (Eq mExt ⋆ (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion A_base AllocMap.empty) ⋆
        (msTcFixedMem cfg dyn' 1#64 0#64 ⋆ cs.mem cfg.st))) mNoEnv :=
      sep_iff.mpr ⟨mExt, mCoreRest, huX, hdX, rfl, hmCoreRest⟩
    have h2 := sep_iff.mpr ⟨mEnv, mNoEnv, huE, hdE, rfl, h1⟩
    have hEqEmp : emp = Eq (∅ : Mem 64) := funext fun m => propext (emp_iff.trans eq_comm)
    have h3 : (Eq ∅ ⋆ (Eq mEnv ⋆ (Eq mExt ⋆ (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion A_base AllocMap.empty) ⋆
        (msTcFixedMem cfg dyn' 1#64 0#64 ⋆ cs.mem cfg.st))))) mRawExt := by
      rw [← hEqEmp, emp_sep]; exact h2
    fperm h3
  have hMapPin0 : sfTcCachesMapRc cs pSort = 0 ∧ R_pin pSort = 0 := by
    by_cases h0 : sfTcCachesMapRc cs pSort = 0 ∧ R_pin pSort = 0
    · exact h0
    · exfalso
      have hpos : rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull (fun _ => 0) (fun _ => 0) q) pSort := by
        dsimp only [rcSupp]; omega
      rcases hLive0 pSort hpos with h0' | hsc | ⟨o, ho⟩
      · exact hp0 h0'
      · rw [hpNs] at hsc; cases hsc
      · simp [LkHeapMap.empty] at ho
  have hDiag0 : diagRc dyn' = fun _ => 0 := diagRc_zero dyn' rfl rfl rfl
  have hRcInv : LkRcInv H (fun p =>
      (UnivTcTotalTermEnv.msLocRc dyn' cs R_pin 1#64 p + rcUnit pSort p) +
        rcFull cfg.R_env (rcUnit pSort) p) := by
    refine ⟨[pSort], by simp,
      fun q => ⟨fun ⟨o, ho⟩ => by rw [(hH_cases q o ho).1]; simp,
        fun hq => by simp at hq; subst hq; exact ⟨_, hHp⟩⟩,
      fun q o hqo => ?_⟩
    rcases hH_cases q o hqo with ⟨hqEq, rfl⟩; rw [hqEq]
    refine Or.inr ⟨?_, by decide, by decide⟩
    have hIn0 : lkInDeg H [pSort] pSort = 0 := by
      simp only [lkInDeg, hHp, wit2Sort0Obj, LkObjPayload.children, List.count_cons, List.count_nil,
        beq_eq_false_iff_ne.mpr hpNe1.symm]; rfl
    have hH1 : rcUnit dyn'.head pSort = 0 := by simp [dyn', rcUnit, hpNe1]
    have hRe : cfg.R_env pSort = 0 := by simp [cfg, rcUnit, hpNe1]
    have hR0 : rcUnit pSort pSort = 1 := by simp [rcUnit]
    dsimp only [UnivTcTotalTermEnv.msLocRc, rcFull]
    rw [hIn0, hH1, hMapPin0.1, hMapPin0.2, hDiag0, hRe, hR0]; dsimp only; decide
  have hRlive : ∀ p, rcSupp (fun q =>
      (UnivTcTotalTermEnv.msLocRc dyn' cs R_pin 1#64 q + rcUnit pSort q) +
        rcFull cfg.R_env (rcUnit pSort) q) p →
      LkLiveObjAtH H p := fun p hp => by
    by_cases hpp : p = pSort
    · subst hpp; exact Or.inr (Or.inr ⟨_, hHp⟩)
    · by_cases hp1 : p = 1#64
      · subst hp1; exact Or.inr (Or.inl (by decide))
      · have hpos : rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
            rcFull (fun _ => 0) (fun _ => 0) q) p := by
          dsimp only [rcSupp, rcFull, UnivTcTotalTermEnv.msLocRc, dyn', cfg] at hp ⊢
          rw [hDiag0, show rcUnit 1#64 p = 0 by simp [rcUnit, hp1],
            show rcUnit pSort p = 0 by simp [rcUnit, hpp]] at hp
          dsimp only at hp ⊢; omega
        rcases hLive0 p hpos with h0 | hsc | ⟨o, ho⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · simp [LkHeapMap.empty] at ho
  have hMdata0 := wit_m0_mdata0 (pSort := pSort)
  have hCsSafe := wit_m0_csSafe (H := H) hcsWf hCsBufNone
  have hmpzB : UnivTcWhnfDeepWpInstBase.LkHeapMpzBoundWf H :=
    fun q o _ _ _ _ _ hqo hpy => by rcases hH_cases q o hqo with ⟨_, rfl⟩; cases hpy
  have hInvEx : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcUnit pSort)
      AllocMap.empty emp 0 128 mRawExt :=
    ⟨∅, mExt, mEnv, H, dyn', cs, R_pin, rcUnit pSort, A_ext, 1#64, 0#64, .anonymous, [],
     emp_iff.mpr rfl, UnivTcTotalTermEnv.allocFramedIn_empty ∅, lkExtFramed_empty (Eq ∅),
     ⟨rfl, rfl, hLiveSort, hmExtP⟩, ⟨hmEnv, trivial, trivial⟩,
     rawBaseFramedIn_insert_tc (rawBaseFramedIn_empty cfg mEnv),
     lkHeapStrictSub_refl hmpzB,
     (fun q => by
       by_cases hqt : q = tcRaw
       · subst hqt; right; simp [A_ext, AllocMap.empty, Ne.symm hextNeTc]
       · left; simp [rawBase, AllocMap.empty, hqt]),
     (fun q => Or.inr (hCsBufNone q)),
     (fun q => Or.inr (hCsBufNone q)),
     (fun _ => Or.inr rfl),
     (fun q o hqo => by rcases hH_cases q o hqo with ⟨rfl, _⟩; exact ⟨hp0, hpNs⟩),
     (fun q o hqo c hc => by
       rcases hH_cases q o hqo with ⟨rfl, rfl⟩
       simp only [wit2Sort0Obj, LkObjPayload.children, List.mem_singleton] at hc
       subst hc; exact Or.inr (Or.inl (by decide))),
     hMdata0,
     (fun q o _ _ _ _ _ hqo hpy => by rcases hH_cases q o hqo with ⟨_, rfl⟩; cases hpy),
     (fun q o _ _ _ _ _ hqo hpy => by rcases hH_cases q o hqo with ⟨_, rfl⟩; cases hpy),
     (fun q o hqo objs sc hpy => by
       rcases hH_cases q o hqo with ⟨_, rfl⟩
       injection hpy with h1 h2; subst h1; subst h2
       exact ⟨by simp [wit2Sort0Obj, hscSort], by decide⟩),
     hRcInv, hRlive, hCsSafe, by dsimp only [dyn']; decide, fun _ => ⟨rfl, rfl, rfl⟩,
     Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, LiveLctxChainMemSafe.nil,
     Or.inr ⟨[], rfl, Or.inl rfl⟩, rfl, by decide, hmRawMem⟩
  exact ⟨tcRaw, pSort, extBuf, H, mRawExt, htc8Ne, htc0, by simp [AllocMap.insert],
    hLiveSort, hInvEx⟩

public section

/-- **Non-Empty `rawBase` (`tcRaw` heap-allocated in `MultiHeapInv`) + Non-Trivial `extInv`
`0`-Hypothesis (`isForall = false`) `8 MiB` Stack Witness (`M = 0, fl = 128`):**
exercises `sfMpzBoundLe_budgetApi_plain_7entries_rawExt` (`cfg.hooks = 0#64`, `0` `hAcc`) with:
- `tcRaw` genuinely allocated via `c0_mheap_malloc` inside `MultiHeapInv` and recorded in non-empty
  `rawBase := AllocMap.empty.insert tcRaw 128`,
- non-trivial framed monotone `extInv` owning extra live heap root `R_ext = rcUnit pSort`, extra
  heap-allocated raw buffer `A_ext = AllocMap.empty.insert extBuf 32`, `LiveExprIn H pSort (.sort
  .zero)`, and `region extBuf 32 ⋆ region (tcRaw + 120#64) 8`,
- ALL `7` top-level TC entry points inside `8 MiB` (`sfBudgetWitM0PlainMaxB = 3_670_016`)! -/
theorem sfTcBudgetStepMemSafe_m0_8MiB_rawExt_zero_hyp_witness :
    let ΓPlain := sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB
      (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
    4096 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ sfBudgetWitM0PlainMaxB ∧
    sfBudgetWitM0PlainMaxB ≤ 8 * 1024 * 1024 ∧
    ∃ (tcRaw pSort extBuf : BitVec 64) (H : LkHeapMap) (mRawExt : Mem 64)
      (htc8Ne : tcRaw + 8#64 ≠ 0#64),
      let cfg : SfTcMemSafeCfg :=
        { tc := tcRaw, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
          R_env := rcUnit 1#64, lkenv := lkEnvEmpty
          tc8Ne := htc8Ne, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Or.inl rfl
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let rawBase : AllocMap := AllocMap.empty.insert tcRaw 128
      let extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
        fun H0 R_ext A_ext mExt =>
          R_ext = rcUnit pSort ∧ A_ext = AllocMap.empty.insert extBuf 32 ∧
          LiveExprIn H0 pSort (.sort .zero) ∧
          (region extBuf 32 ⋆ region (tcRaw + 120#64) 8) mExt
      let R0 := rcUnit pSort
      let invR := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
      tcRaw ≠ 0#64 ∧ rawBase tcRaw = some 128 ∧
      LiveExprIn H pSort (.sort .zero) ∧
      invR H R0 AllocMap.empty emp 0 128 mRawExt ∧
      ΓPlain "lk_tc_check" t3 t1 (tcRaw, pSort, 1#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_ensure_sort" t3 t1 (tcRaw, pSort, 0#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_is_prop" t2 [i32] (tcRaw, pSort, ()) mRawExt
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_is_def_eq" t3 [i32] (tcRaw, pSort, pSort, ()) mRawExt
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_whnf" t2 t1 (tcRaw, pSort, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_infer" t2 t1 (tcRaw, pSort, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_ensure_sort_core" t3 t1 (tcRaw, pSort, 0#64, ()) mRawExt
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invR H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) := by
  refine ⟨by decide, by decide, ?_⟩
  obtain ⟨tcRaw, pSort, extBuf, H0, mRawExt, htc8Ne, htc0, hRawSome, hLive0, hInvEx⟩ :=
    wit_m0_rawExt_inv
  let cfg : SfTcMemSafeCfg :=
    { tc := tcRaw, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := 0#64, defSafety := 0#32, natMax := 1024#64, M := 0
      R_env := rcUnit 1#64, lkenv := lkEnvEmpty
      tc8Ne := htc8Ne, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inl rfl
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let rawBase : AllocMap := AllocMap.empty.insert tcRaw 128
  let extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
    fun H1 R_ext A_ext mExt =>
      R_ext = rcUnit pSort ∧ A_ext = AllocMap.empty.insert extBuf 32 ∧
      LiveExprIn H1 pSort (.sort .zero) ∧
      (region extBuf 32 ⋆ region (tcRaw + 120#64) 8) mExt
  let H := lkHeapMaskTwoZone H0
  let R0 := rcUnit pSort
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := liveExprIn_mask_iff.mpr hLive0
  have hLiveLp : LiveLpsIn H 1#64 [] := rfl
  have hInvClean : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R0 AllocMap.empty emp
      0 128 mRawExt := ⟨H0, hInvEx, rfl⟩
  have hReachSort : RcReachMs cfg.R_env R0 H pSort :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcUnit]; simp)
  have hReachLp : HeapReach H (rcSupp cfg.R_env) 1#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, cfg, rcUnit]; simp)
  have hExtMono : ∀ {Ha Hb Ra Aa ma}, LkHeapLeOn (HeapReach Ha (rcSupp Ra)) Ha Hb →
      extInv Ha Ra Aa ma → extInv Hb Ra Aa ma := by
    rintro Ha Hb Ra Aa ma hle ⟨rfl, rfl, hlive, hmext⟩
    exact ⟨rfl, rfl, liveExprIn_mono_on hle (heapClosed_reach Ha _)
      (TwoZoneReach.root (by simp [rcSupp, rcUnit])) hlive, hmext⟩
  have hExtFramed : ∀ {Ha Ra Aa ma}, extInv Ha Ra Aa ma → LkExtFramed Aa (Eq ma) := by
    rintro Ha Ra Aa ma ⟨_, rfl, _, hmext⟩ q c hqc m' hm'
    subst hm'
    by_cases hqe : q = extBuf
    · subst hqe
      obtain ⟨m1, m2, rfl, _, ⟨bs, hlen, rfl⟩, _⟩ := sep_iff.mp hmext
      rw [union_eq, mem_union_iff]
      exact Or.inl ((mem_At_iff bs _ _).mpr ⟨0, by omega, by simp⟩)
    · simp [AllocMap.insert, AllocMap.empty, hqe] at hqc
  have hApiP := sfBudgetWitApi (stepCost := 1024) (minFloor := 4096)
    (maxB := sfBudgetWitM0PlainMaxB) (by decide)
  have hRaw7 := sfMpzBoundLe_budgetApi_plain_7entries_rawExt hApiP cfg rawBase extInv
    hExtMono hExtFramed sfMissCodeSpecEnv rfl (Env.le_refl _) (fl := 128)
    (by dsimp only [cfg]; decide)
  refine ⟨tcRaw, pSort, extBuf, H, mRawExt, htc8Ne, htc0, hRawSome, hLiveSort, hInvClean,
    hRaw7.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort hLiveLp hReachLp
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hRaw7.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hRaw7.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun _ H' m' hst hm' _ => ⟨H', hst, hm'⟩),
    hRaw7.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort hLiveSort hReachSort
      (fun _ H' m' hst hm' => ⟨H', hst, hm'⟩),
    hRaw7.2.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hRaw7.2.2.2.2.2.1 (Nat.le_refl 128) hInvClean hLiveSort hReachSort
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', fun hne => let ⟨_, _, _, hrE⟩ := hr hne; hrE⟩),
    hRaw7.2.2.2.2.2.2 (Nat.le_refl 128) hInvClean hLiveSort hReachSort (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩)⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on ALL master witnesses!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``sfTcBudgetStepMemSafe_zero_hyp_witness,
      ``sfTcBudgetStepMemSafe_m0_8MiB_zero_hyp_witness,
      ``sfTcBudgetStepMemSafe_m0_8MiB_rawExt_zero_hyp_witness] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

-- 100% direct `#assert_std3` on EVERY public declaration:
#assert_std3 sfBudgetWitSemStep
#assert_std3 sfBudgetWitSemAt
#assert_std3 sfBudgetWitSemL2
#assert_std3 sfBudgetWitMaxB
#assert_std3 sfBudgetWitM0PlainMaxB
#assert_std3 sfBudgetWitM0ModeVMaxB
#assert_std3 sfBudgetWitApi
#assert_std3 sfBudgetWitSemStep_sound
#assert_std3 sfTcBudgetStepMemSafe_zero_hyp_witness
#assert_std3 sfTcBudgetStepMemSafe_m0_8MiB_zero_hyp_witness
#assert_std3 sfTcBudgetStepMemSafe_m0_8MiB_rawExt_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
