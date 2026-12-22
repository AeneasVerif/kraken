/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `0`-Hypothesis (`isForall = false`) Reachable-MPZ Witness
(`SingleFile/UnivMpzBoundLeWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` hypotheses!) concrete
finite-`Mem 64` certification for Wave-E6 `SF-E6-MpzBoundLe`:

1. **Zero-Mock Real-C0 Soundness (`0` mocks, `0` externs, `0` exits!):**
   - `sfMpzBoundLeCompiledEnv_sound` (`614` unique real compiled C0 lower fns, including all `40`
     inclusive-MPZ `LkHeapMpzBoundLe` upgrades),
   - `sfMpzBoundLeFullEnv_sound` (`102` cyclic `lkTcFullRecMod` + `614` unique lower fns),
   - `sfMpzBoundLeClosedEnv_sound` (ALL `725` unique real C0 fns across `sfMasterTcCbMod.fns`).
2. **Unconditional ALL `153/153` Fields (`TcMemSafeLower`) & `lkTcFullMemSafe_reach_closed` (`0`
   MPZ boundary hypotheses!):**
   - Concrete finite mapped `Mem 64` live heap `m0` satisfying `SfTcMemSafeInvAtMemReachClean`
     via `sfTcMemSafeInvAtMem_to_reachClean`,
   - ALL `4/4` Parts (`TcMsInvOps`, `TcMsVecLctxOps`, `TcMsExprOps` including `#153/153`
     `reduceNatBinop_checked_ok`, `TcMsEnvOps`) assembled unconditionally in `TcMemSafeLower`,
   - Live concrete executions across ALL `4/4` Parts directly inside `725`-fn `Γclosed` on `m0`,
     including `lk_obj_tag`, `lk_inc` + `lk_dec`, `lk_tc_vec_next_cap`, `lk_lctx_find_decl_fvar`,
     Mode-V `lk_tc_accel_dispatch`, `lk_expr_binder_info`, `lk_expr_get_app_num_args`,
     `lk_nat_succ`, `lk_reduce_nat_binop` (`op = 2#32` & `4#32` checked `#153/153`, `op = 9#32`
     strict, invalid `op = 99#32`), `lk_tc_is_nat_succ`, `lk_list_length`, `lk_env_is_quot_init`.
3. **Unconditional Closed `725`-Fn `Func.wpRoInd` Execution of ALL `7` Top-Level Entry Points:**
   `lk_tc_whnf`, `lk_tc_infer`, `lk_tc_is_def_eq`, `lk_tc_check`, `lk_tc_ensure_sort_core`,
   `lk_tc_ensure_sort`, and `lk_tc_is_prop` fired directly on `m0` with ZERO boundary hypotheses!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp (lkWhnfCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (cGet cCall1 mRd32 cDec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
  (liveCtor_sep liveCtor_field_cell64)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcSupp rcFull heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv (msLocRc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore (TcMemSafeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeTop
open scoped LeanQbe.T.FC

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeWitness leaked arch imports: {arch.toList}"
end

private theorem sfMemSafeAccelReachErrZeroOk_miss_witness (cfg : SfTcMemSafeCfg)
    (hHooksNe : cfg.hooks ≠ 0#64) :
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

private theorem msReachClean_remScalar {cfg Ψ H R x A F d k m}
    (hx : isTaggedScalar x = true)
    (hm : SfTcMemSafeInvAtMemReachClean cfg Ψ H (rcAdd1 R x) A F d k m) :
    SfTcMemSafeInvAtMemReachClean cfg Ψ H R A F d k m := by
  rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, ⟨addrs, hndA, hdomA, hacc⟩, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩, rfl⟩
  have hrc' : LkRcInv H_real
      (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) := by
    refine ⟨addrs, hndA, hdomA, fun p o hp => ?_⟩
    have hne : p ≠ x := fun h => by
      have hwx := (hwf x o (h ▸ hp)).2; rw [hx] at hwx; cases hwx
    simpa [rcFull, rcAdd1, hne] using hacc p o hp
  have hSub' : LkHeapStrictSub H0 H_real
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) :=
    ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun q o hr hqR =>
      hSub.2.2.2 q o (heapReach_mono_root (fun y hy => by
        unfold rcSupp rcFull at hy ⊢; unfold rcAdd1
        by_cases hyx : y = x <;> simp only [hyx, ↓reduceIte] <;> omega) q hr) hqR⟩
  have hLive' : ∀ q,
      rcSupp (fun y => (msLocRc dyn cs R_pin ngPfx y + R_ext y) + rcFull cfg.R_env R y) q →
      LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by
      unfold rcSupp rcFull at hq ⊢; unfold rcAdd1
      by_cases hqx : q = x <;> simp only [hqx, ↓reduceIte] <;> omega)
  exact ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub', hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc', hLive', hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmem⟩, rfl⟩

public section

/-- **Wave-E6 `0`-Hypothesis (`isForall = false`) Master Reachable-MPZ Witness
(`sfMpzBoundLe_zero_hyp_witness`):**
Unconditionally certifies on a concrete finite mapped `Mem 64` live heap `m0` with **ZERO
hypotheses (`0` MPZ boundary hypotheses, `0` mocks, `0` externs, `0` exits!)**:

1. **Zero-Mock Real-C0 Soundness:** `sfMpzBoundLeCompiledEnv_sound` (`614` lower fns, `40`
   inclusive-MPZ upgrades), `sfMpzBoundLeFullEnv_sound` (`102 + 614` fns), and
   `sfMpzBoundLeClosedEnv_sound` (ALL `725` unique real C0 fns across `sfMasterTcCbMod.fns`).
2. **Unconditional ALL `153/153` Fields (`TcMemSafeLower`) & `lkTcFullMemSafe_reach_closed`:**
   over `SfTcMemSafeInvAtMemReachClean cfg Ψ` directly inside `sfMpzBoundLeCompiledEnv Ψ`.
3. **Live Concrete Executions Across ALL `4/4` Parts Inside `725`-Fn `Γclosed` on `m0`:**
   `lk_obj_tag`, `lk_inc` + `lk_dec`, `lk_tc_vec_next_cap`, `lk_lctx_find_decl_fvar`,
   Mode-V `lk_tc_accel_dispatch`, `lk_expr_binder_info`, `lk_expr_get_app_num_args`,
   `lk_nat_succ`, `#153/153` `lk_reduce_nat_binop` checked (`op = 2#32` and `4#32`, ZERO boundary
   hyps!), strict (`op = 9#32`), invalid (`op = 99#32`), `lk_tc_is_nat_succ`, `lk_list_length`,
   and `lk_env_is_quot_init`.
4. **Unconditional Closed `725`-Fn `Func.wpRoInd` Execution of ALL `7` Top-Level Entry Points:**
   `lk_tc_whnf`, `lk_tc_infer`, `lk_tc_is_def_eq`, `lk_tc_check`, `lk_tc_ensure_sort_core`,
   `lk_tc_ensure_sort`, and `lk_tc_is_prop` fired directly on `m0`! -/
theorem sfMpzBoundLe_zero_hyp_witness :
    let Ψ := sfMissCodeSpecEnv
    let Γcomp := sfMpzBoundLeCompiledEnv Ψ
    let Γfull := sfMpzBoundLeFullEnv Ψ
    let Γclosed := sfMpzBoundLeClosedEnv RoState.empty Ψ
    -- (0) Closed zero-mock real-C0 soundness (`614`, `102+614`, and ALL `725` unique fns!)
    (∀ nm as bs xs m Q X, Γcomp nm as bs xs m Q X →
      ∃ f ∈ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty Γcomp Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ nm as bs xs m Q X, Γfull nm as bs xs m Q X →
      ∃ f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty Γfull Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ nm as bs xs m Q X, Γclosed nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty Γclosed Ψ f.body (has ▸ xs) m
            (fun r m' => Q (hrs ▸ r) m') X) ∧
    -- (1) Concrete finite mapped `Mem 64` live heap `m0`, ALL `153/153` fields & `7` entry points!
    ∃ (pLp pSort pPropPi : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg : SfTcMemSafeCfg :=
        { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
          envVer := 0#64, hooks := sfuWitHooks, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
          R_env := rcUnit pLp, lkenv := lkEnvEmpty
          tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
          mGe := Or.inr (Nat.le_refl _)
          recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
      let R0 := rcAdd1 (rcUnit pPropPi) pSort
      let invMs := SfTcMemSafeInvAtMemReachClean cfg Ψ
      LiveLpsIn H pLp [.str .anonymous [117]] ∧
      LiveExprIn H pSort (.sort .zero) ∧
      LiveExprIn H pPropPi sfAsmPropPiExpr ∧
      invMs H R0 AllocMap.empty emp 0 100 m0 ∧
      -- Unconditional ALL `153/153` fields + `lkTcFullMemSafe_ind` (ZERO boundary hypotheses!):
      TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M invMs Γcomp ∧
      (∀ fl, TcMemSafeAt cfg.R_env cfg.rt cfg.tc cfg.M invMs Γcomp fl) ∧
      -- Concrete live executions across ALL 4/4 Parts inside `725`-fn `Γclosed` on `m0`:
      Γclosed "lk_obj_tag" [i64] [i32] (pSort, ()) m0
        (fun (t, ()) m' => t = 3#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γclosed "lk_inc" [i64] [] (pSort, ()) m0
        (fun () m1 => ∃ H1, LkHeapExt H H1 ∧
          invMs H1 (rcAdd1 R0 pSort) AllocMap.empty emp 0 100 m1 ∧
          Γclosed "lk_dec" [i64, i64] [i32] (sfuWitRt, pSort, ()) m1
            (fun (_, ()) m2 => ∃ H2, MsStep cfg.R_env R0 H1 H2 ∧
              invMs H2 R0 AllocMap.empty emp 0 100 m2)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_tc_vec_next_cap" [i64, i64] [i64] (4#64, 8#64, ()) m0
        (fun (nc, ()) m' => (nc ≠ 0#64 → 8 ≤ nc.toNat ∧ nc.toNat ≤ 0x01000000) ∧ m' = m0)
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_lctx_find_decl_fvar" [i64, i64] [i64] (sfuWitTc + 8#64, pSort, ()) m0
        (fun (dp, ()) m' => (dp ≠ 0#64 → ∃ fid, LiveLctxEntryMemSafe H dp fid) ∧
          invMs H R0 AllocMap.empty emp 0 100 m')
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_tc_accel_dispatch" [i64, i64] [i64] (sfuWitTc, pPropPi, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m')
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_expr_binder_info" [i64] [i32] (pPropPi, ()) m0
        (fun (_, ()) m' => invMs H R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      Γclosed "lk_expr_get_app_num_args" [i64] [i64] (pPropPi, ()) m0
        (fun (n, ()) m' => n.toNat = 0 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γclosed "lk_nat_succ" [i64, i64, i64] [i64] (sfuWitRt, 0#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          ((invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ n', LiveNatIn H' r n')) ∨
           (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
             (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m1 P,
               Γcomp ex.name ex.as ex.rs x m1 P (fun _ _ _ _ => False) →
               Γ' ex.name ex.as ex.rs x m1 P (fun _ _ _ _ => False)) →
             (∀ ec H'' m'', MsStep cfg.R_env R0 H' H'' →
               invMs H'' R0 AllocMap.empty emp 0 100 m'' → cont ec m'') →
             cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (r, ()) (fun nb =>
               cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (sfuWitTc, nb, ()) (fun okS m2 =>
                 if okS = 0#32 then
                   mRd32 (sfuWitTc + 72#64) (fun ec => cDec Γ' sfuWitRt r (cont ec)) m2
                 else onOk okS m2)) m')))
        (fun _ _ _ _ => False) ∧
      -- `#153/153` `reduceNatBinop_checked_ok` on BOTH `op = 2#32` (add) AND `op = 4#32` (mul):
      Γclosed "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 2#32, 3#64, 5#64, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          ((invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
           (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
             (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m1 P,
               Γcomp ex.name ex.as ex.rs x m1 P (fun _ _ _ _ => False) →
               Γ' ex.name ex.as ex.rs x m1 P (fun _ _ _ _ => False)) →
             (∀ ec H'' m'', MsStep cfg.R_env R0 H' H'' →
               invMs H'' R0 AllocMap.empty emp 0 100 m'' → cont ec m'') →
             cGet Γ' r 0#32 (fun lit => cGet Γ' lit 0#32 (fun rnat =>
               cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
                 cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (sfuWitTc, nb, ()) (fun okS m4 =>
                   if okS = 0#32 then
                     mRd32 (sfuWitTc + 72#64) (fun ec => cDec Γ' sfuWitRt r (cont ec)) m4
                   else onOk okS m4)))) m')))
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 4#32, 3#64, 5#64, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          ((invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
           (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
             (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m1 P,
               Γcomp ex.name ex.as ex.rs x m1 P (fun _ _ _ _ => False) →
               Γ' ex.name ex.as ex.rs x m1 P (fun _ _ _ _ => False)) →
             (∀ ec H'' m'', MsStep cfg.R_env R0 H' H'' →
               invMs H'' R0 AllocMap.empty emp 0 100 m'' → cont ec m'') →
             cGet Γ' r 0#32 (fun lit => cGet Γ' lit 0#32 (fun rnat =>
               cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
                 cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (sfuWitTc, nb, ()) (fun okS m4 =>
                   if okS = 0#32 then
                     mRd32 (sfuWitTc + 72#64) (fun ec => cDec Γ' sfuWitRt r (cont ec)) m4
                   else onOk okS m4)))) m')))
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 9#32, 3#64, 3#64, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE))
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 99#32, 3#64, 5#64, ()) m0
        (fun (r, ()) m' => r = 0#64 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γclosed "lk_tc_is_nat_succ" [i64, i64] [i64] (sfuWitTc, pSort, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE))
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_list_length" [i64] [i64] (pLp, ()) m0
        (fun (_, ()) m' => m' = m0) (fun _ _ _ _ => False) ∧
      Γclosed "lk_env_is_quot_init" [i64] [i32] (sfuWitEnvP, ()) m0
        (fun (_, ()) m' => m' = m0) (fun _ _ _ _ => False) ∧
      -- (2) UNCONDITIONAL ALL `7` top-level `Func.wpRoInd` entry points directly inside `725`-fn
      --     `Γclosed` on `m0` (ZERO boundary hypotheses!):
      Func.wpRoInd RoState.empty Γclosed Ψ lk_tc_whnf.body (sfuWitTc, pPropPi, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γclosed Ψ lk_tc_infer.body (sfuWitTc, pPropPi, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γclosed Ψ lk_tc_is_def_eq.body (sfuWitTc, pSort, pPropPi, ()) m0
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γclosed Ψ lk_tc_check.body (sfuWitTc, pPropPi, pLp, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γclosed Ψ lk_tc_ensure_sort_core.body
        (sfuWitTc, pSort, 0#64, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γclosed Ψ lk_tc_ensure_sort.body (sfuWitTc, pSort, 0#64, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γclosed Ψ lk_tc_is_prop.body (sfuWitTc, pSort, ()) m0
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) := by
  have hΨM : ∀ p as bs, SpecMono (sfMissCodeSpecEnv p as bs) := sfMissCodeSpecEnv_mono
  obtain ⟨_, _, _, pLp, pSort, pPropPi, H0, m0, hLiveLp0, hLiveSort0, hLivePi0, hInvMem0, _⟩ :=
    sfTcTotalTerm_zero_hyp_witness
  let H := lkHeapMaskTwoZone H0
  have hLiveLp : LiveLpsIn H pLp [.str .anonymous [117]] := liveLpsIn_mask_iff.mpr hLiveLp0
  have hLiveSort : LiveExprIn H pSort (.sort .zero) := liveExprIn_mask_iff.mpr hLiveSort0
  have hLivePi : LiveExprIn H pPropPi sfAsmPropPiExpr := liveExprIn_mask_iff.mpr hLivePi0
  let cfg : SfTcMemSafeCfg :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := sfuWitHooks, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
      R_env := rcUnit pLp, lkenv := lkEnvEmpty
      tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inr (Nat.le_refl _)
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let R0 := rcAdd1 (rcUnit pPropPi) pSort
  have hInvClean : SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H R0
      AllocMap.empty emp 0 100 m0 := sfTcMemSafeInvAtMem_to_reachClean hInvMem0
  have hLift : ∀ {nm as bs xs m Q X},
      sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv nm as bs xs m Q X →
      sfMpzBoundLeClosedEnv RoState.empty sfMissCodeSpecEnv nm as bs xs m Q X :=
    fun hg => Or.inl (sfMpzBoundLeCompiled_envSub_full RoState.empty sfMissCodeSpecEnv hΨM
      _ _ _ _ _ _ _ hg)
  have hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg sfMissCodeSpecEnv :=
    fun hne => sfMemSafeAccelReachErrZeroOk_miss_witness cfg hne
  have hLower := sfMpzBoundLe_lowerOps_compiled cfg sfMissCodeSpecEnv hAcc
  have hReachSort : RcReachMs cfg.R_env R0 H pSort :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]; simp; omega)
  have hReachPi : RcReachMs cfg.R_env R0 H pPropPi :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]; simp; omega)
  have hReachLp : HeapReach H (rcSupp cfg.R_env) pLp :=
    TwoZoneReach.root (by dsimp only [rcSupp, cfg, rcUnit]; simp)
  have hSc0 : LiveNatIn H 1#64 0 := Or.inl (Or.inl ⟨by decide, by decide⟩)
  have hSc1 : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by decide, by decide⟩)
  have hSc2 : LiveNatIn H 5#64 2 := Or.inl (Or.inl ⟨by decide, by decide⟩)
  have hInv12 : SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H
      (rcAdd1 (rcAdd1 R0 3#64) 5#64) AllocMap.empty emp 0 100 m0 :=
    hLower.inv.inv_rcAdd1_scalar (by decide) (hLower.inv.inv_rcAdd1_scalar (by decide) hInvClean)
  have hInv11 : SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H (rcAdd1 R0 3#64)
      AllocMap.empty emp 0 100 m0 := hLower.inv.inv_rcAdd1_scalar (by decide) hInvClean
  have hInv0 : SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H (rcAdd1 R0 1#64)
      AllocMap.empty emp 0 100 m0 := hLower.inv.inv_rcAdd1_scalar (by decide) hInvClean
  have hRSc0 : RcReachMs cfg.R_env (rcAdd1 R0 1#64) H 1#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  have hRSc1_12 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R0 3#64) 5#64) H 3#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  have hRSc2_12 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R0 3#64) 5#64) H 5#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  have hRSc1_11 : RcReachMs cfg.R_env (rcAdd1 R0 3#64) H 3#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  have hDrop1 : ∀ {x : BitVec 64} {H' r m'}, isTaggedScalar x = true →
      SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H'
        (if r = 0#64 then rcAdd1 R0 x else rcAdd1 (rcAdd1 R0 x) r) AllocMap.empty emp 0 100 m' →
      SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H'
        (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' := by
    intro x H' r m' hx hm'
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hm' ⊢; exact msReachClean_remScalar hx hm'
    · rw [ite_eq_right hr0] at hm' ⊢
      have heq : rcAdd1 (rcAdd1 R0 x) r = rcAdd1 (rcAdd1 R0 r) x := by
        funext q; unfold rcAdd1; by_cases h1 : q = x <;> by_cases h2 : q = r <;>
          simp [h1, h2] <;> omega
      exact msReachClean_remScalar hx (heq ▸ hm')
  have hDrop12 : ∀ {H' r m'},
      SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H'
        (if r = 0#64 then rcAdd1 (rcAdd1 R0 3#64) 5#64
         else rcAdd1 (rcAdd1 (rcAdd1 R0 3#64) 5#64) r) AllocMap.empty emp 0 100 m' →
      SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H'
        (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' := by
    intro H' r m' hm'
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hm' ⊢
      exact msReachClean_remScalar (by decide) (msReachClean_remScalar (by decide) hm')
    · rw [ite_eq_right hr0] at hm' ⊢
      have heq : rcAdd1 (rcAdd1 (rcAdd1 R0 3#64) 5#64) r =
          rcAdd1 (rcAdd1 (rcAdd1 R0 r) 3#64) 5#64 := by
        funext q; unfold rcAdd1
        by_cases h1 : q = 3#64 <;> by_cases h2 : q = 5#64 <;> by_cases h3 : q = r <;>
          simp [h1, h2, h3] <;> omega
      exact msReachClean_remScalar (by decide) (msReachClean_remScalar (by decide) (heq ▸ hm'))
  have hEnvPtr : ∃ R4, (cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ R4) m0 := by
    rcases hInvMem0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hmem⟩
    exact ⟨_, by fperm hmem⟩
  have hLeAdd1 : ∀ (R : BitVec 64 → Nat) x q, R q ≤ rcAdd1 R x q := fun R x q => by
    unfold rcAdd1; split <;> omega
  have hLe12 : ∀ q, R0 q ≤ rcAdd1 (rcAdd1 R0 3#64) 5#64 q := fun q =>
    Nat.le_trans (hLeAdd1 R0 3#64 q) (hLeAdd1 _ 5#64 q)
  have hTagSort : sfMpzBoundLeClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_obj_tag" [i64] [i32] (pSort, ()) m0
      (fun (t, ()) m' => t = 3#32 ∧ m' = m0) (fun _ _ _ _ => False) :=
    hLift (hLower.inv.tag_expr_ok hInvClean hLiveSort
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
  have hIncDec : sfMpzBoundLeClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_inc" [i64] [] (pSort, ()) m0
      (fun () m1 => ∃ H1, LkHeapExt H H1 ∧
        SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H1 (rcAdd1 R0 pSort)
          AllocMap.empty emp 0 100 m1 ∧
        sfMpzBoundLeClosedEnv RoState.empty sfMissCodeSpecEnv
          "lk_dec" [i64, i64] [i32] (sfuWitRt, pSort, ()) m1
          (fun (_, ()) m2 => ∃ H2, MsStep cfg.R_env R0 H1 H2 ∧
            SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H2 R0
              AllocMap.empty emp 0 100 m2)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) :=
    hLift (hLower.inv.inc_ok hInvClean (liveExprIn_liveObjAtH hLiveSort) fun H1 m1 hext hm1 =>
      ⟨H1, hext, hm1, hLift (hLower.inv.dec_ok hm1 fun _ H2 m2 hst hm2 => ⟨H2, hst, hm2⟩)⟩)
  have hChecked : ∀ op : BitVec 32, (op = 2#32 ∨ op = 4#32) →
      sfMpzBoundLeClosedEnv RoState.empty sfMissCodeSpecEnv
        "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, op, 3#64, 5#64, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          ((SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H'
              (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
           (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
             (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m1 P,
               sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv ex.name ex.as ex.rs x m1 P
                 (fun _ _ _ _ => False) →
               Γ' ex.name ex.as ex.rs x m1 P (fun _ _ _ _ => False)) →
             (∀ ec H'' m'', MsStep cfg.R_env R0 H' H'' →
               SfTcMemSafeInvAtMemReachClean cfg sfMissCodeSpecEnv H'' R0
                 AllocMap.empty emp 0 100 m'' → cont ec m'') →
             cGet Γ' r 0#32 (fun lit => cGet Γ' lit 0#32 (fun rnat =>
               cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
                 cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (sfuWitTc, nb, ()) (fun okS m4 =>
                   if okS = 0#32 then
                     mRd32 (sfuWitTc + 72#64) (fun ec => cDec Γ' sfuWitRt r (cont ec)) m4
                   else onOk okS m4)))) m')))
        (fun _ _ _ _ => False) := fun op hop =>
    hLift (hLower.expr.reduceNatBinop_checked_ok hInv12 hSc1 hRSc1_12 hSc2 hRSc2_12 hop
      fun r H' m' hst hbr =>
        ⟨H', msStep_weaken hLe12 hst,
          hbr.imp
            (fun ⟨hm', hr⟩ => ⟨hDrop12 hm', hr⟩)
            (fun ⟨hr0, hOv⟩ => ⟨hr0, fun hΓ' hCont =>
              hOv hΓ' fun ec H'' m'' hst'' hm'' =>
                hCont ec H'' m'' (msStep_weaken hLe12 hst'')
                  (msReachClean_remScalar (by decide) (msReachClean_remScalar (by decide) hm''))⟩)⟩)
  refine ⟨sfMpzBoundLeCompiledEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    sfMpzBoundLeFullEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    sfMpzBoundLeClosedEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    pLp, pSort, pPropPi, H, m0, hLiveLp, hLiveSort, hLivePi, hInvClean,
    hLower, lkTcFullMemSafe_reach_closed cfg sfMissCodeSpecEnv hAcc,
    hTagSort, hIncDec,
    hLift (hLower.vl.vecNextCap_ok (cap := 4#64) (want := 8#64) hInvClean
      fun nc hnc => ⟨fun h0 => by have ⟨h1, h2⟩ := hnc h0; exact ⟨by simpa using h1, h2⟩, rfl⟩),
    hLift (hLower.vl.lctxFindDeclFvar_ok hInvClean hLiveSort fun dp _ hm' hdp => ⟨hdp, hm'⟩),
    hLift (hLower.expr.accelDispatch_ok hInvClean hLivePi hReachPi
      fun r H' m' hst hm' _ => ⟨H', hst, hm'⟩),
    hLift (hLower.expr.binderInfo_ok hInvClean hLivePi
      (Or.inr ⟨_, _, _, _, rfl⟩) fun _ _ hm' => hm'),
    hLift (hLower.expr.getAppNumArgs_ok hInvClean hLivePi
      fun n hn _ _ _ => ⟨by simpa [sfAsmPropPiExpr, lkExprAppNumArgs] using hn, rfl⟩),
    hLift (hLower.expr.natSucc_ok hInv0 hSc0 hRSc0 fun r H' m' hst hbr =>
      ⟨H', msStep_weaken (hLeAdd1 R0 1#64) hst,
        hbr.imp
          (fun ⟨hm', hr⟩ => ⟨hDrop1 (by decide) hm', hr⟩)
          (fun ⟨hr0, hOv⟩ => ⟨hr0, fun hΓ' hCont =>
            hOv hΓ' fun ec H'' m'' hst'' hm'' =>
              hCont ec H'' m'' (msStep_weaken (hLeAdd1 R0 1#64) hst'')
                (msReachClean_remScalar (by decide) hm'')⟩)⟩),
    hChecked 2#32 (Or.inl rfl),
    hChecked 4#32 (Or.inr rfl),
    hLift (hLower.expr.reduceNatBinop_strict_ok (op := 9#32) hInv11 hSc1 hRSc1_11
      hSc1 hRSc1_11 (by intro h; rcases h with h | h | h | h <;> cases h) fun r H' m' hst hm' hr =>
      ⟨H', msStep_weaken (hLeAdd1 R0 3#64) hst,
        hDrop1 (by decide) hm', fun hr0 => let ⟨rE, hrE, _⟩ := hr hr0; ⟨rE, hrE⟩⟩),
    hLift (Or.inl (Or.inr ⟨rfl, rfl, rfl,
      ⟨(by intro h
           rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h),
       ⟨rfl, rfl⟩⟩⟩)),
    hLift (hLower.expr.isNatSucc_ok hInvClean hLiveSort hReachSort fun r H' m' hst hm' hr =>
      ⟨H', hst, hm', hr⟩),
    hLift (hLower.env.listLength_lps_ok hInvClean hLiveLp fun _ => rfl),
    hLift (hLower.env.isQuotInit_ok hInvClean hEnvPtr fun _ => rfl),
    sfMpzBoundLe_whnf_closed_wpRoInd hAcc hInvClean hLivePi hReachPi
      fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    sfMpzBoundLe_infer_closed_wpRoInd hAcc hInvClean hLivePi hReachPi
      fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    sfMpzBoundLe_isDefEq_closed_wpRoInd hAcc hInvClean hLiveSort hReachSort hLivePi hReachPi
      fun _ H' m' hst hm' => ⟨H', hst, hm'⟩,
    sfMpzBoundLe_check_closed_wpRoInd hAcc hInvClean hLivePi hReachPi hLiveLp hReachLp
      fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    sfMpzBoundLe_ensureSortCore_closed_wpRoInd hAcc hInvClean hLiveSort hReachSort
      (Or.inl rfl) (Or.inl rfl) fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    sfMpzBoundLe_ensureSort_closed_wpRoInd hAcc hInvClean hLiveSort hReachSort
      (Or.inl rfl) (Or.inl rfl) fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩,
    sfMpzBoundLe_isProp_closed_wpRoInd hAcc hInvClean hLiveSort hReachSort
      fun _ H' m' hst hm' => ⟨H', hst, hm'⟩⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfMpzBoundLe_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfMpzBoundLe_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeWitness
