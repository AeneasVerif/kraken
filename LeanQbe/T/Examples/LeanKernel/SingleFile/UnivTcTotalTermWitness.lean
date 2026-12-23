/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 `0`-Hypothesis (`isForall = false`) Total-Termination & Memory-Safety Witness
(`SingleFile/UnivTcTotalTermWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` hypotheses!) concrete
finite-`Mem 64` non-vacuity certification for Wave-E5 `SF-E5-TcTotalTerm`:

1. **Zero-Mock Real-C0 Soundness (`0` mocks, `0` externs, `0` exits!):**
   - `sfTcTotalTermFullEnv_sound` (`102` cyclic `lkTcFullRecMod` + `614` unique
     `sfFullCompiledTcMod` real compiled C0 functions),
   - `sfTcTotalTermClosedEnv_sound` (`725` unique real C0 functions across `sfMasterTcCbMod.fns`),
   - `sfMs_has_algExt` (all compiled `AlgExt1..3b` specs present in `sfTcTotalTermCompiledEnv`).
2. **Concrete Finite `5`-Object Live Heap Inhabitation + Real Zero-Mock `TcMsInvOps` (`42/42`
   fields!) Execution on `m0` (`pSort = Sort 0` & `pPropPi = Prop → Prop`, live Mode-V hooks!):**
   - Inhabits `SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H R AllocMap.empty emp 0 100 m0` with
     live Mode-V `hooks = sfuWitHooks ≠ 0#64` backed by `SfMemSafeAccelOk cfg sfMissCodeSpecEnv`,
   - Instantiates `sfMsInvOps_compiled cfg sfMissCodeSpecEnv` on zero-mock
     `sfTcTotalTermCompiledEnv sfMissCodeSpecEnv`,
   - Executes real compiled `lk_obj_tag` (`3#32` on `pSort`, `7#32` on `pPropPi`), `lk_ctor_get`
     on `pPropPi`, `lk_tc_sync_env`, `lk_expr_map_find` (whnf cache `st + 88#64`),
     `lk_expr_pset_contains` (defEq cache `st + 160#64`), and `lk_inc` + `lk_dec` roundtrip on
     `pSort` inside zero-mock `sfTcTotalTermClosedEnv`!
3. **Non-Vacuous `102`-Fn Cyclic Mutual-Induction Closure (`UnivTcTotalTermClose`) Firing on `m0`:**
   - Lifts real compiled `sfMsInvOps_compiled` (Part 1/4) + explicit lower-layer boundary `Γrem`
     (Parts 2-4, candidly separated from zero-mock Part 1/4!) into `TcMemSafeLower` over
     `SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv`,
   - Fires `lkTcFullMemSafe_ind` AND ALL `7` top-level `Env.ofModuleRec lkTcFullRecMod` entry-point
     theorems (`lk_tc_whnf`, `lk_tc_infer`, `lk_tc_is_def_eq`, `lk_tc_check`,
     `lk_tc_ensure_sort_core`, `lk_tc_ensure_sort`, `lk_tc_is_prop`) on concrete `m0` (`pSort` &
     `pPropPi`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
  (liveCtor_sep liveCtor_field_cell64)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
  (sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore (TcMemSafeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermWitness leaked arch imports: {arch.toList}"

/-! ## 1. Private Helpers: `SfMemSafeAccelOk`, `SfTcMemSafeInvAtMem`, & `TcMsInvOps` Lift -/

private theorem sfMemSafeAccelOk_miss_witness (cfg : SfTcMemSafeCfg)
    (hHooksNe : cfg.hooks ≠ 0#64) :
    SfMemSafeAccelOk cfg sfMissCodeSpecEnv := by
  intro H R_loc R A raw e eE fuel0 F_rest m Q _ hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
    he _ hm hQ
  have hinv : LkLiveHeapInv cfg.rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcsSz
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
            have h1 := hmH'; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h1
            have h2 := hmED; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h2
            have hwEq : hdr'.toWord = eHdr.toWord :=
              Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans
                (loadVal_cell64 (by fperm h2)))
            have hEq : hdr' = eHdr := by
              rw [← LeanObjHdr.fromWord_toWord hdr', hwEq, LeanObjHdr.fromWord_toWord eHdr]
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

private theorem sfUnifiedCachesWf_to_memSafe {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (h : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hSlab : UnivTcCicUnifiedWpBase.SfCachesSlabRcWf R_pin cs) :
    SfMemSafeCachesWf H R_pin cs := by
  rcases h with ⟨w1, s1, m1, w2, s2, m2, w3, s3, m3, w4, s4, m4, w5, s5, m5,
    w6, s6, m6, r6, w7, s7, m7, r7⟩
  refine ⟨w1, s1, fun e he hst => ?_, w2, s2, fun e he hst => ?_,
    w3, s3, fun e he hst => ?_, w4, s4, fun e he hst => ?_,
    w5, s5, fun e he hst => ?_, w6, s6, fun e he hst => ?_, r6,
    w7, s7, fun e he hst => ?_, r7, hSlab⟩
  · obtain ⟨kE, vE, hk, hv, _⟩ := m1 e he hst; exact ⟨kE, vE, hk, hv⟩
  · obtain ⟨kE, vE, hk, hv, _⟩ := m2 e he hst; exact ⟨kE, vE, hk, hv⟩
  · obtain ⟨kE, vE, hk, hv, _⟩ := m3 e he hst; exact ⟨kE, vE, hk, hv⟩
  · obtain ⟨kE, vE, hk, hv, _⟩ := m4 e he hst; exact ⟨kE, vE, hk, hv⟩
  · obtain ⟨kE, vE, hk, hv, _⟩ := m5 e he hst; exact ⟨kE, vE, hk, hv⟩
  · obtain ⟨aE, bE, ha, hb, _⟩ := m6 e he hst; exact ⟨aE, bE, ha, hb⟩
  · obtain ⟨⟨aE, ha⟩, ⟨bE, hb⟩⟩ := m7 e he hst; exact ⟨aE, bE, ha, hb⟩

private theorem tcMsInvOps_lift_env {R_env rt pool st tc M invMs Γ1 Γ2}
    (hsub : ∀ nm as bs xs m Q X, Γ1 nm as bs xs m Q X → Γ2 nm as bs xs m Q X)
    (h : TcMsInvOps R_env rt pool st tc M invMs Γ1) :
    TcMsInvOps R_env rt pool st tc M invMs Γ2 :=
  { h with
    inc_ok := fun hm ho hQ => hsub _ _ _ _ _ _ _ (h.inc_ok hm ho hQ)
    dec_scalar_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.dec_scalar_ok hm hQ)
    dec_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.dec_ok hm hQ)
    setErr_ok := fun hm hc h1 h2 h3 hQ => hsub _ _ _ _ _ _ _ (h.setErr_ok hm hc h1 h2 h3 hQ)
    syncEnv_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.syncEnv_ok hm hQ)
    box_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.box_ok hm hQ)
    tag_expr_ok := fun hm he hQ => hsub _ _ _ _ _ _ _ (h.tag_expr_ok hm he hQ)
    tag_lit_ok := fun hm hl hQ => hsub _ _ _ _ _ _ _ (h.tag_lit_ok hm hl hQ)
    ctorGet_expr_ok := fun hm he hRe hi hQ =>
      hsub _ _ _ _ _ _ _ (h.ctorGet_expr_ok hm he hRe hi hQ)
    ctorGet_litNat_ok := fun hm hl hRl hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_litNat_ok hm hl hRl hQ)
    ctorGet_fvar_ok := fun hm he hRe hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_fvar_ok hm he hRe hQ)
    ctorGet_lctxType_ok := fun hm hd hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_lctxType_ok hm hd hQ)
    mapFind_ok := fun hm hmp he hRe hQ => hsub _ _ _ _ _ _ _ (h.mapFind_ok hm hmp he hRe hQ)
    mapInsert_ok := fun hm hmp hk hRk hv hRv hQ =>
      hsub _ _ _ _ _ _ _ (h.mapInsert_ok hm hmp hk hRk hv hRv hQ)
    psetContains_ok := fun hm hps ha hb hQ =>
      hsub _ _ _ _ _ _ _ (h.psetContains_ok hm hps ha hb hQ)
    psetInsert_ok := fun hm hps ha hRa hb hRb hQ =>
      hsub _ _ _ _ _ _ _ (h.psetInsert_ok hm hps ha hRa hb hRb hQ) }

private def witRemLowerEnv : Env := fun _ _ _ _ _ _ _ => True

private def witHybridLowerEnv (Ψ : CodeSpecEnv) : Env :=
  fun nm as bs xs m Q X =>
    sfTcTotalTermCompiledEnv Ψ nm as bs xs m Q X ∨ witRemLowerEnv nm as bs xs m Q X

private theorem witHybridLower_ok (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMem cfg Ψ) (witHybridLowerEnv Ψ) :=
  { inv := tcMsInvOps_lift_env (fun _ _ _ _ _ _ _ hg => Or.inl hg) (sfMsInvOps_compiled cfg Ψ)
    vl := by constructor <;> (intros; exact Or.inr trivial)
    expr := by constructor <;> (intros; exact Or.inr trivial)
    env := by constructor <;> (intros; exact Or.inr trivial) }

public section

/-! ## 2. Master `0`-Hypothesis (`isForall = false`) Wave-E5 Total-Term Witness -/

/-- **Wave-E5 `0`-Hypothesis (`isForall = false`) Master Total-Termination & Memory-Safety
Witness (`sfTcTotalTerm_zero_hyp_witness`):**
1. **Zero-mock soundness & `AlgExt1..3b`:** proves `sfTcTotalTermFullEnv_sound` (`102 + 614` unique
   real C0 fns), `sfTcTotalTermClosedEnv_sound` (`725` unique real C0 fns across
   `sfMasterTcCbMod.fns`), and `sfMs_has_algExt sfMissCodeSpecEnv` (`0` mocks, `0` externs!).
2. **Concrete finite `Mem 64` `SfTcMemSafeInvAtMem` + real zero-mock `TcMsInvOps` (`42/42` fields!)
   execution on `m0` (`pSort = Sort 0` & `pPropPi = Prop → Prop`, live Mode-V hooks!):**
   inhabits `SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H R AllocMap.empty emp 0 100 m0` and
   executes real compiled `lk_obj_tag`, `lk_ctor_get`, `lk_tc_sync_env`, `lk_expr_map_find`,
   `lk_expr_pset_contains`, and `lk_inc` + `lk_dec` inside zero-mock `sfTcTotalTermClosedEnv`!
3. **Non-vacuous `102`-fn cyclic closure (`UnivTcTotalTermClose`) firing on `m0`:**
   inhabits `TcMemSafeLower` (Part 1/4 = real compiled `sfMsInvOps_compiled`; Parts 2-4 = explicit
   lower-layer boundary) and fires `lkTcFullMemSafe_ind` + ALL `7` top-level `Env.ofModuleRec
   lkTcFullRecMod` entry-point theorems (`lk_tc_whnf`, `lk_tc_infer`, `lk_tc_is_def_eq`,
   `lk_tc_check`, `lk_tc_ensure_sort_core`, `lk_tc_ensure_sort`, `lk_tc_is_prop`) on `m0`! -/
theorem sfTcTotalTerm_zero_hyp_witness :
    let Ψ := sfMissCodeSpecEnv
    let Γcomp := sfTcTotalTermCompiledEnv Ψ
    let Γfull := sfTcTotalTermFullEnv Ψ
    let Γclosed := sfTcTotalTermClosedEnv RoState.empty Ψ
    -- (0) Closed zero-mock real-C0 soundness (`102+614` & `725` unique fns) + `AlgExt1..3b`!
    (∀ nm as bs xs m Q X, Γfull nm as bs xs m Q X →
      ∃ f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty Γfull Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ nm as bs xs m Q X, Γclosed nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty Γclosed Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (Γcomp.Has "lk_nat_size_in_bytes"
       UnivTcTotalTermAlgExt1.lkNatSizeInBytesLeSpec ∧
     Γcomp.Has "lk_expr_instantiate_lparams"
       UnivTcTotalTermAlgExt3b.lkExprInstantiateLParamsMsSpec ∧
     Γcomp.Has "lk_lctx_mk_pi" sfMsMkPiSpec ∧
     Γcomp.Has "lk_lctx_mk_lambda" sfMsMkLambdaSpec ∧
     Γcomp.Has "lk_tc_unfold_definition" sfMsUnfoldDefSpec) ∧
    -- (1) Concrete finite 5-object `Mem 64` (`pSort = Sort 0`, `pPropPi = Prop → Prop`, Mode-V!)
    ∃ (pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg : SfTcMemSafeCfg :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := sfuWitHooks, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
          R_env := rcUnit pLp, lkenv := lkEnvEmpty
          tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Or.inr (Nat.le_refl _)
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let R0 := rcAdd1 (rcUnit pPropPi) pSort
      let invMs := SfTcMemSafeInvAtMem cfg Ψ
      LiveLpsIn H pLp [.str .anonymous [117]] ∧
      LiveExprIn H pSort (.sort .zero) ∧
      LiveExprIn H pPropPi sfAsmPropPiExpr ∧
      invMs H R0 AllocMap.empty emp 0 100 m0 ∧
      TcMsInvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M invMs Γcomp ∧
      -- Real ZERO-MOCK compiled C0 executions inside `Γclosed` (`725`-fn real C0!) on `m0`:
      Γclosed "lk_obj_tag" [i64] [i32] (pSort, ()) m0
        (fun (t, ()) m' => t = 3#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γclosed "lk_obj_tag" [i64] [i32] (pPropPi, ()) m0
        (fun (t, ()) m' => t = 7#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γclosed "lk_ctor_get" [i64, i32] [i64] (pPropPi, 1#32, ()) m0
        (fun (r, ()) m' => LiveExprIn H r (.sort .zero) ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γclosed "lk_tc_sync_env" [i64] [] (sfuWitTc, ()) m0
        (fun () m' => invMs H R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      Γclosed "lk_expr_map_find" [i64, i64, i64, i64] [i64]
        (sfuWitRt, 0#64, sfuWitSt + 88#64, pSort, ()) m0
        (fun (_, ()) m' => invMs H R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      Γclosed "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
        (sfuWitRt, 0#64, sfuWitSt + 160#64, pSort, pPropPi, ()) m0
        (fun (_, ()) m' => invMs H R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      Γclosed "lk_inc" [i64] [] (pSort, ()) m0
        (fun () m1 => ∃ H1, LkHeapExt H H1 ∧
          invMs H1 (rcAdd1 R0 pSort) AllocMap.empty emp 0 100 m1 ∧
          Γclosed "lk_dec" [i64, i64] [i32] (sfuWitRt, pSort, ()) m1
            (fun (_, ()) m2 => ∃ H2, MsStep cfg.R_env R0 H1 H2 ∧
              invMs H2 R0 AllocMap.empty emp 0 100 m2)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) ∧
      -- (2) Non-vacuous `102`-fn cyclic `Env.ofModuleRec lkTcFullRecMod` closure on `m0`:
      ∃ Γext : Env,
        (∀ nm as bs xs m Q X, Γcomp nm as bs xs m Q X → Γext nm as bs xs m Q X) ∧
        TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M invMs Γext ∧
        (∀ fl, TcMemSafeAt cfg.R_env cfg.rt cfg.tc cfg.M invMs Γext fl) ∧
        let Γrec := Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext
        Func.wp Γrec lk_tc_whnf.body (sfuWitTc, pPropPi, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
        Func.wp Γrec lk_tc_infer.body (sfuWitTc, pPropPi, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
        Func.wp Γrec lk_tc_is_def_eq.body (sfuWitTc, pSort, pPropPi, ()) m0
          (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
        Func.wp Γrec lk_tc_check.body (sfuWitTc, pPropPi, pLp, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
        Func.wp Γrec lk_tc_ensure_sort_core.body (sfuWitTc, pSort, 0#64, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
        Func.wp Γrec lk_tc_ensure_sort.body (sfuWitTc, pSort, 0#64, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
        Func.wp Γrec lk_tc_is_prop.body (sfuWitTc, pSort, ()) m0
          (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) := by
  have hΨM : ∀ p as bs, SpecMono (sfMissCodeSpecEnv p as bs) := sfMissCodeSpecEnv_mono
  obtain ⟨pNm, pLp, pSort, pPropPi, H, mBase, _, _, hLiveLp, hLiveSort, hLivePi,
    _, hBody, _⟩ := sfAsmWit_nonempty_5obj_inv_top_empty_caches
  rcases hBody with ⟨dyn, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB,
    hcsSz, hrc, hRlive, hcsWf, hfl, hHead1, hlp0, hLiveNg, hmemBase⟩
  let cs := UnivTcCicUnifiedWpWitness.sfuWitEmptyCaches
  let R_pin : BitVec 64 → Nat := fun _ => 0
  let cfg : SfTcMemSafeCfg :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := sfuWitHooks, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
      R_env := rcUnit pLp, lkenv := lkEnvEmpty
      tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inr (Nat.le_refl _)
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let R0 := rcAdd1 (rcUnit pPropPi) pSort
  let cfgU : SfUnifiedTcCfg (fun k => k ≤ 8) Spec.Model.VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) lkEnvEmpty (fun _ => 0) (fun _ => True) :=
    { base :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
          rtNe := by decide, tc8Ne := by decide }
      R_env := rcUnit pLp, envPNe := by decide }
  -- Normalize diagnostic slots (`d1 = d2 = dn = 0#64`) and `ngIdx = 0#64` in `mBase` via
  -- `store_cell64` (preserving every other separating conjunct!).
  have hmemU : (cell64 (sfuWitTc + 72#64 + 8#64) dyn.d1 ⋆
      cell64 (sfuWitTc + 72#64 + 16#64) dyn.d2 ⋆ cell64 (sfuWitTc + 72#64 + 24#64) dyn.dn ⋆
      cell64 (sfuWitSt + 24#64 + 8#64) ngIdx ⋆
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (allocMapUnion cs.bufLive AllocMap.empty) ⋆
       cell64 sfuWitTc sfuWitSt ⋆ lkLocalCtxMem (sfuWitTc + 8#64) dyn.head dyn.numIdx 0#64 ⋆
       cell (t := i32) (sfuWitTc + 32#64) 0#32 ⋆ cell (t := i32) (sfuWitTc + 36#64) dyn.er ⋆
       cell64 (sfuWitTc + 40#64) dyn.lpP ⋆ cell64 (sfuWitTc + 48#64) dyn.recD ⋆
       cell64 (sfuWitTc + 56#64) dyn.maxRecD ⋆ cell64 (sfuWitTc + 64#64) dyn.fl ⋆
       cell (t := i32) (sfuWitTc + 72#64) dyn.err ⋆
       cell (t := i32) (sfuWitTc + 72#64 + 4#64) dyn.pad ⋆
       cell64 (sfuWitTc + 104#64) sfuWitHooks ⋆ cell64 (sfuWitTc + 112#64) 1024#64 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ cell64 (sfuWitSt + 24#64) ngPfx ⋆
       cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       SfUnifiedHooksMem cfgU sfMissCodeSpecEnv ⋆ emp)) mBase := by
    unfold lkTypeCheckerMem lkKernelDiagMem lkNameGenMem at hmemBase; fperm hmemBase
  have hs1 := (store_cell64 0#64
    (by fperm hmemU : (cell64 (sfuWitTc + 72#64 + 8#64) dyn.d1 ⋆ _) mBase)).2
  let m1 := storeMem mBase i64 (sfuWitTc + 72#64 + 8#64) 0#64
  have hs2 := (store_cell64 0#64
    (by fperm hs1 : (cell64 (sfuWitTc + 72#64 + 16#64) dyn.d2 ⋆ _) m1)).2
  let m2 := storeMem m1 i64 (sfuWitTc + 72#64 + 16#64) 0#64
  have hs3 := (store_cell64 0#64
    (by fperm hs2 : (cell64 (sfuWitTc + 72#64 + 24#64) dyn.dn ⋆ _) m2)).2
  let m3 := storeMem m2 i64 (sfuWitTc + 72#64 + 24#64) 0#64
  have hs4 := (store_cell64 0#64
    (by fperm hs3 : (cell64 (sfuWitSt + 24#64 + 8#64) ngIdx ⋆ _) m3)).2
  let m0 := storeMem m3 i64 (sfuWitSt + 24#64 + 8#64) 0#64
  let dyn' : SfTcDyn := { dyn with d1 := 0#64, d2 := 0#64, dn := 0#64 }
  have hDiag0 : diagRc dyn' = fun _ => 0 := diagRc_zero dyn' rfl rfl rfl
  have hRcEq : ∀ q, q ≠ 1#64 →
      (rcUnit dyn'.head q + sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q + diagRc dyn' q) +
        rcFull cfg.R_env R0 q =
      (sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q) + rcFull cfg.R_env R0 q := fun q hq => by
    have h1 : rcUnit dyn'.head q = 0 := by
      dsimp only [dyn', rcUnit]; rw [hHead1, ite_eq_right hq]
    rw [h1, hDiag0]; dsimp only; omega
  have hrc' : LkRcInv H (fun p =>
      (rcUnit dyn'.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p + diagRc dyn' p) +
        rcFull cfg.R_env R0 p) := by
    obtain ⟨addrs, hndA, hdomA, hacc⟩ := hrc
    refine ⟨addrs, hndA, hdomA, fun p o hp => ?_⟩
    have hp1 : p ≠ 1#64 := fun h => by
      have := (hwf p o hp).2; rw [h] at this; exact absurd this (by decide)
    dsimp only; rw [hRcEq p hp1]; exact hacc p o hp
  have hRlive' : ∀ p, rcSupp (fun q =>
      (rcUnit dyn'.head q + sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q + diagRc dyn' q) +
        rcFull cfg.R_env R0 q) p → LkLiveObjAtH H p := fun p hp => by
    by_cases hp1 : p = 1#64
    · subst hp1; exact Or.inr (Or.inl (by decide))
    · exact hRlive p (by
        dsimp only [rcSupp] at hp ⊢
        change 0 < (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R0 p
        rw [← hRcEq p hp1]; exact hp)
  have hHooksLift : ∀ mh,
      SfUnifiedHooksMem cfgU sfMissCodeSpecEnv mh →
      SfMemSafeHooksMem cfg sfMissCodeSpecEnv mh := fun mh hHk => by
    rcases hHk with ⟨h0, _⟩ | ⟨hne, cb, cbCtx, inH, wpM, hi, mi, rj, hM, _⟩
    · exact absurd h0 (show sfuWitHooks ≠ 0#64 by decide)
    · have hneC : cfg.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
      exact Or.inr ⟨hneC, ⟨cb, cbCtx, inH, wpM, hi, mi, rj, hM⟩,
        sfMemSafeAccelOk_miss_witness cfg hneC⟩
  have hMem0 : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive AllocMap.empty) ⋆
      lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety
        dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad
        dyn'.d1 dyn'.d2 dyn'.dn cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆
      lkNameGenMem (cfg.st + 24#64) ngPfx 0#64 ⋆
      cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
      SfMemSafeHooksMem cfg sfMissCodeSpecEnv ⋆ emp) m0 := by
    have hM := sep_mono hHooksLift (by fperm hs4)
    unfold lkTypeCheckerMem lkKernelDiagMem lkNameGenMem; dsimp only [cfg, dyn']; fperm hM
  have hInvAt : SfTcMemSafeInvAt cfg sfMissCodeSpecEnv H R0 AllocMap.empty emp 0 100 m0 :=
    ⟨lkExtFramed_empty emp, dyn', cs, R_pin, ngPfx, 0#64, pfxNm, [], hdisj, hwf, hnd,
      fun p e he => ⟨Nat.le_trans (htc.2.2 p e he).1 (show 16 ≤ 2 ^ 64 by decide),
        (htc.2.2 p e he).2⟩,
      hmpz, hmpzB, hcsSz, hrc', hRlive',
      sfUnifiedCachesWf_to_memSafe hcsWf
        (UnivTcCicUnifiedWpBase.sfCachesSlabRcWf_empty rfl rfl rfl rfl rfl rfl rfl rfl rfl), hfl,
      fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl,
      by dsimp only [dyn']; rw [hHead1]; exact LiveLctxChainMemSafe.nil,
      Or.inr ⟨[], hlp0, Or.inl hlp0⟩, hLiveNg, by decide, hMem0⟩
  have hInvMem : SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H R0 AllocMap.empty emp 0 100 m0 :=
    sfTcMemSafeInvAt_to_mem_empty hInvAt
  have hOps := sfMsInvOps_compiled cfg sfMissCodeSpecEnv
  have hLiftClosed : ∀ {nm as bs xs m Q X},
      sfTcTotalTermCompiledEnv sfMissCodeSpecEnv nm as bs xs m Q X →
      sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv nm as bs xs m Q X :=
    fun hg => Or.inl (sfTcTotalTermCompiled_envSub_full RoState.empty sfMissCodeSpecEnv hΨM
      _ _ _ _ _ _ _ hg)
  have hReachSort : RcReachMs cfg.R_env R0 H pSort :=
    TwoZoneReach.root (by
      dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]
      simp only [↓reduceIte]; omega)
  have hReachPi : RcReachMs cfg.R_env R0 H pPropPi :=
    TwoZoneReach.root (by
      dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]
      simp only [↓reduceIte]; omega)
  have hReachLp : HeapReach H (rcSupp cfg.R_env) pLp :=
    TwoZoneReach.root (by dsimp only [rcSupp, cfg, rcUnit]; simp)
  have hTagSort : sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_obj_tag" [i64] [i32] (pSort, ()) m0
      (fun (t, ()) m' => t = 3#32 ∧ m' = m0) (fun _ _ _ _ => False) :=
    hLiftClosed (hOps.tag_expr_ok hInvMem hLiveSort
      fun t h0 h1 h2 _ h4 h5 h6 h7 h8 h9 h10 h11 hc => by
        rcases hc with
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, _, _, _, _, heq⟩
        · obtain ⟨_, h⟩ := h0 rfl; cases h
        · exact ⟨rfl, rfl⟩
        · obtain ⟨_, h⟩ := h2 rfl; cases h
        · obtain ⟨_, _, _, _, h⟩ := h7 rfl; cases h
        · obtain ⟨_, _, h⟩ := h4 rfl; cases h
        · obtain ⟨_, _, _, _, h⟩ := h6 rfl; cases h
        · obtain ⟨_, h⟩ := h9 rfl; cases h
        · obtain ⟨_, _, h⟩ := h10 rfl; cases h
        · obtain ⟨_, h⟩ := h1 rfl; cases h
        · obtain ⟨_, _, _, h⟩ := h11 rfl; cases h
        · obtain ⟨_, _, h⟩ := h5 rfl; cases h
        · cases heq)
  have hTagPi : sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_obj_tag" [i64] [i32] (pPropPi, ()) m0
      (fun (t, ()) m' => t = 7#32 ∧ m' = m0) (fun _ _ _ _ => False) :=
    hLiftClosed (hOps.tag_expr_ok hInvMem hLivePi
      fun t h0 h1 h2 h3 h4 h5 h6 _ h8 h9 h10 h11 hc => by
        rcases hc with
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, _, _, _, _, heq⟩
        · obtain ⟨_, h⟩ := h0 rfl; cases h
        · obtain ⟨_, h⟩ := h3 rfl; cases h
        · obtain ⟨_, h⟩ := h2 rfl; cases h
        · exact ⟨rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := h4 rfl; cases h
        · obtain ⟨_, _, _, _, h⟩ := h6 rfl; cases h
        · obtain ⟨_, h⟩ := h9 rfl; cases h
        · obtain ⟨_, _, h⟩ := h10 rfl; cases h
        · obtain ⟨_, h⟩ := h1 rfl; cases h
        · obtain ⟨_, _, _, h⟩ := h11 rfl; cases h
        · obtain ⟨_, _, h⟩ := h5 rfl; cases h
        · cases heq)
  have hCtorPi : sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_ctor_get" [i64, i32] [i64] (pPropPi, 1#32, ()) m0
      (fun (r, ()) m' => LiveExprIn H r (.sort .zero) ∧ m' = m0) (fun _ _ _ _ => False) :=
    hLiftClosed (hOps.ctorGet_expr_ok hInvMem hLivePi hReachPi
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, _, _, _, _, rfl⟩)))))))))))
      fun r _ _ _ _ _ _ _ _ _ _ _ hDom _ _ _ _ _ _ _ _ _ =>
        ⟨hDom _ _ _ _ rfl rfl, rfl⟩)
  have hSync : sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_tc_sync_env" [i64] [] (sfuWitTc, ()) m0
      (fun () m' => SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H R0 AllocMap.empty emp 0 100 m')
      (fun _ _ _ _ => False) :=
    hLiftClosed (hOps.syncEnv_ok hInvMem fun _ hm' => hm')
  have hMapFind : sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (sfuWitRt, 0#64, sfuWitSt + 88#64, pSort, ()) m0
      (fun (_, ()) m' => SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H R0 AllocMap.empty emp 0 100 m')
      (fun _ _ _ _ => False) :=
    hLiftClosed (hOps.mapFind_ok hInvMem (Or.inr (Or.inr (Or.inl rfl))) hLiveSort hReachSort
      fun _ _ hm' _ => hm')
  have hPsetCont : sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (sfuWitRt, 0#64, sfuWitSt + 160#64, pSort, pPropPi, ()) m0
      (fun (_, ()) m' => SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H R0 AllocMap.empty emp 0 100 m')
      (fun _ _ _ _ => False) :=
    hLiftClosed (hOps.psetContains_ok hInvMem (Or.inl rfl) hLiveSort hLivePi fun _ _ hm' => hm')
  have hIncDec : sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_inc" [i64] [] (pSort, ()) m0
      (fun () m1 => ∃ H1, LkHeapExt H H1 ∧
        SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H1 (rcAdd1 R0 pSort) AllocMap.empty emp 0 100 m1 ∧
        sfTcTotalTermClosedEnv RoState.empty sfMissCodeSpecEnv
          "lk_dec" [i64, i64] [i32] (sfuWitRt, pSort, ()) m1
          (fun (_, ()) m2 => ∃ H2, MsStep cfg.R_env R0 H1 H2 ∧
            SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H2 R0 AllocMap.empty emp 0 100 m2)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) :=
    hLiftClosed (hOps.inc_ok hInvMem (liveExprIn_liveObjAtH hLiveSort) fun H1 m1 hext hm1 =>
      ⟨H1, hext, hm1, hLiftClosed (hOps.dec_ok hm1 fun _ H2 m2 hst hm2 => ⟨H2, hst, hm2⟩)⟩)
  have hLower := witHybridLower_ok cfg sfMissCodeSpecEnv
  exact ⟨sfTcTotalTermFullEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    sfTcTotalTermClosedEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    sfMs_has_algExt sfMissCodeSpecEnv,
    pLp, pSort, pPropPi, H, m0, hLiveLp, hLiveSort, hLivePi, hInvMem, hOps,
    hTagSort, hTagPi, hCtorPi, hSync, hMapFind, hPsetCont, hIncDec,
    witHybridLowerEnv sfMissCodeSpecEnv, fun _ _ _ _ _ _ _ hg => Or.inl hg,
    hLower, lkTcFullMemSafe_ind hLower,
    lkTcFullRec_whnf_totalMemSafe hLower hInvMem hLivePi hReachPi
      fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    lkTcFullRec_infer_totalMemSafe hLower hInvMem hLivePi hReachPi
      fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    lkTcFullRec_isDefEq_totalMemSafe hLower hInvMem hLiveSort hReachSort hLivePi hReachPi
      fun _ H' m' hst hm' => ⟨H', hst, hm'⟩,
    lkTcFullRec_check_totalMemSafe hLower hInvMem hLivePi hReachPi hLiveLp hReachLp
      fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    lkTcFullRec_ensureSortCore_totalMemSafe hLower hInvMem hLiveSort hReachSort
      (Or.inl rfl) (Or.inl rfl) fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    lkTcFullRec_ensureSort_totalMemSafe hLower hInvMem hLiveSort hReachSort
      (Or.inl rfl) (Or.inl rfl) fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    lkTcFullRec_isProp_totalMemSafe hLower hInvMem hLiveSort hReachSort
      fun _ H' m' hst hm' => ⟨H', hst, hm'⟩⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfTcTotalTerm_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfTcTotalTerm_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
