/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `0`-Hypothesis (`isForall = false`) Lower-Layer & Obstruction Witness
(`SingleFile/UnivTcMemSafeLowerWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` hypotheses!) concrete
finite-`Mem 64` certification for Wave-E6 `SF-E6-TcMemSafeLower`:

1. **Zero-Mock Real-C0 Soundness (`0` mocks, `0` externs, `0` exits!):**
   - `sfTcMemSafeCompiledEnv_sound` (`614` unique real compiled C0 lower fns, including the new
     1-row sound `lkReduceNatBinopInvalidOpSpec` extension closing Gap 1 for all `op : BitVec 32`),
   - `sfTcMemSafeFullEnv_sound` (`102` cyclic `lkTcFullRecMod` + `614` unique lower fns),
   - `sfTcMemSafeClosedEnv_sound` (ALL `725` unique real C0 fns across `sfMasterTcCbMod.fns`).
2. **Concrete Finite `Mem 64` Execution Across ALL 4/4 Parts (`152/153` Unconditional + Strict
   `#153`) Directly Inside Zero-Mock `725`-Fn `sfTcMemSafeClosedEnv` (`0` mocks, `0` boundary hyps,
   `0` `witRemLowerEnv`!):**
   - **Part 1 (`TcMsInvOps`, `41/41` over `sfTcTotalTermCompiledEnv`):** `lk_obj_tag` (`pSort`
     returning `3#32` with `m' = m0`), and `lk_inc` + `lk_dec` roundtrip on `pSort` (`LkHeapExt` +
     `MsStep` preserving `invMs`).
   - **Part 2 (`TcMsVecLctxOps`, `15/15` over `sfTcTotalTermCompiledEnv`):** `lk_tc_vec_next_cap`
     (`4#64, 8#64`, `nc ≠ 0#64 → 8 ≤ nc.toNat ≤ 0x01000000`, `m' = m0`), `lk_lctx_find_decl_fvar`
     (`pSort`, `dp ≠ 0#64 → ∃ fid, LiveLctxEntryMemSafe H dp fid` preserving `invMs`).
   - **Part 3 (`TcMsExprOps`, `55/56` unconditional + strict `#56`):** live Mode-V
     `lk_tc_accel_dispatch` (`pPropPi`, `MsStep` + `invMs`), `lk_expr_binder_info` (`pPropPi`,
     preserving `invMs`), `lk_expr_get_app_num_args` (`pPropPi`, `n.toNat = 0 ∧ m' = m0`),
     `lk_nat_succ` (`1#64`, `MsStep` + `invMs` + exact `r = 3#64 ∧ LiveNatIn H' r 1`), and
     `lk_reduce_nat_binop` (`op = 2#32` on `3#64, 5#64`: `MsStep` + `invMs` +
     `r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n))`; `op = 9#32` on `3#64, 3#64`:
     `MsStep` + `invMs` + `r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE`; AND invalid opcode
     `op = 99#32`: `r = 0#64 ∧ m' = m0` exercising Gap 1's sound 1-row extension!).
   - **Part 4 (`TcMsEnvOps`, `41/41` over `sfTcTotalTermCompiledEnv`):** `lk_list_length` (`pLp`,
     `m' = m0`) and `lk_env_is_quot_init` (`sfuWitEnvP`, `m' = m0`).
3. **Full `4/4`-Part `TcMemSafeLower` + `7`-Entry-Point `lkTcFullRecMod` Closure Inside `725`-Fn
   `sfTcMemSafeClosedEnv` (ZERO `witRemLowerEnv`!):** parameterized ONLY by the single exact
   `limbLenNat = lkMaxMpzLimbs` boundary `SfReduceNatBinopMaxLimbOk`, firing
   `lkTcFullMemSafe_closed_of_boundary` + ALL `7` top-level `Func.wp Γclosed` entry points
   (`whnf`, `infer`, `isDefEq`, `check`, `ensureSortCore`, `ensureSort`, `isProp`) on `m0` via
   `wp_env_mono (sfTcMemSafeRec_envSub_closed ...)`!
4. **Concrete `0`-Hyp Boundary Obstruction Witness (`limbLenNat = lkMaxMpzLimbs`):**
   instantiates BOTH `lkWorklistDropOomSafe_lit_mpz_false` (Path A: `lk_expr_mk_lit` OOM) AND
   `lkWorklistDropOomSafe_expr_lit_mpz_false` (Path B: `cDec rt r`) on concrete addresses
   `0x2000#64`, `0x2040#64`, `0x2080#64` with `limbs := List.replicate lkMaxMpzLimbs 1#64`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerWitness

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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp (lkWhnfCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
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
  (LkRcInv rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (LkHeapMpzBoundWf allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
  (sfFullCompiledTcMod sfFullCompiledTcEnv_algNatRec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat (lkAlg_natSucc_alg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase (sfMasterTcCbMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore (TcMemSafeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase (msMem_algRc_add1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3a
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3c
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
open scoped LeanQbe.T.FC

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for bad in [`Kraken.X64, `LeanQbe.T.Amd64, `Kraken.AArch64, `LeanQbe.T.Arm64] do
    if env.header.moduleNames.contains bad then
      throwError "UnivTcMemSafeLowerWitness must remain arch-free; found {bad}"
end

private theorem sfMemSafeAccelErrZeroOk_miss_witness (cfg : SfTcMemSafeCfg)
    (hHooksNe : cfg.hooks ≠ 0#64) :
    SfMemSafeAccelErrZeroOk cfg sfMissCodeSpecEnv := by
  intro H R_loc R A raw e eE fuel0 F_rest m Q _ hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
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
      hwf hnd hmd hmpz hmpzB hcsSz (by simpa using hrc) (by simpa using hLive)
      (fun h => absurd rfl h) (by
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

private theorem wit_obstruction_concrete :
    let r : BitVec 64 := 0x2000#64
    let lit : BitVec 64 := 0x2040#64
    let rnat : BitVec 64 := 0x2080#64
    let eo_nat : LkHeapObj :=
      { hdr := { rc := 1#32, csSz := 24#16, other := 0#8, tag := 249#8 }
        cap := 32
        pay := .mpz (BitVec.ofNat 32 lkMaxMpzLimbs) (BitVec.ofNat 32 lkMaxMpzLimbs)
          0x4000#64 (List.replicate lkMaxMpzLimbs 1#64) (lkMaxMpzLimbs * 8) }
    let eo_lit : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 0, cap := 16, pay := .ctor [rnat] [] }
    let eo_r : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := 24, pay := .ctor [lit] (scalarToBytes i64 0#64) }
    let H : LkHeapMap := ((LkHeapMap.empty.insert rnat eo_nat).insert lit eo_lit).insert r eo_r
    (∀ k, ¬ LkWorklistDropOomSafe LkPersistMap.empty LkHeapMpzBoundWf k lit eo_lit
      (H.erase lit) [] LkHeapMap.empty) ∧
    (∀ k, ¬ LkWorklistDropOomSafe LkPersistMap.empty LkHeapMpzBoundWf k r eo_r
      (H.erase r) [] LkHeapMap.empty) := by
  intro r lit rnat eo_nat eo_lit eo_r H
  have hHnat : H rnat = some eo_nat := by
    simp [H, r, lit, rnat, LkHeapMap.insert]
  have hHlit : H lit = some eo_lit := by
    simp [H, r, lit, rnat, LkHeapMap.insert]
  have hlen : (List.replicate lkMaxMpzLimbs 1#64).length = lkMaxMpzLimbs := List.length_replicate
  refine ⟨fun k => lkWorklistDropOomSafe_lit_mpz_false (by decide) (by decide) (by decide)
      rfl hHnat rfl rfl hlen,
    fun k => lkWorklistDropOomSafe_expr_lit_mpz_false (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl hHlit rfl hHnat rfl hlen⟩

public section

/-- **Wave-E6 `0`-Hypothesis (`isForall = false`) Master Lower-Layer & Obstruction Witness
(`sfTcMemSafeLower_zero_hyp_witness`):**
1. **Zero-Mock Real-C0 Soundness (`0` mocks, `0` externs, `0` exits!):**
   `sfTcMemSafeCompiledEnv_sound` (`614` fns), `sfTcMemSafeFullEnv_sound` (`102 + 614` fns),
   and `sfTcMemSafeClosedEnv_sound` (ALL `725` unique real C0 fns across `sfMasterTcCbMod.fns`).
2. **Concrete Finite Mapped `Mem 64` Live Execution Across ALL `4/4` Parts (`152/153`
   Unconditional + Strict `#153`) inside Zero-Mock `725`-Fn `sfTcMemSafeClosedEnv` (`0` mocks,
   `0` boundary hyps, `0` `witRemLowerEnv`!):**
   - Part 1 (`TcMsInvOps`, `41/41`), Part 2 (`TcMsVecLctxOps`, `15/15`), Part 4 (`TcMsEnvOps`,
     `41/41`) over `sfTcTotalTermCompiledEnv Ψ`, AND live `Γclosed` executions on `m0`:
     `lk_obj_tag` (`pSort`, returning `3#32` with `m' = m0`), `lk_inc` + `lk_dec` roundtrip on
     `pSort` (`LkHeapExt` + `MsStep` preserving `invMs`), `lk_tc_vec_next_cap` (`4#64, 8#64`),
     `lk_lctx_find_decl_fvar` (`pSort`), Mode-V `lk_tc_accel_dispatch` (`pPropPi`),
     `lk_expr_binder_info` (`pPropPi`), `lk_expr_get_app_num_args` (`pPropPi`, `n.toNat = 0`),
     `lk_nat_succ` (`1#64`, `MsStep` + `invMs` + exact `r = 3#64 ∧ LiveNatIn H' r 1`),
     `lk_reduce_nat_binop` (`op = 2#32` on `3#64, 5#64`: `MsStep` + `invMs` + existential
     `.lit (.natVal n)`; `op = 9#32` on `3#64, 3#64`: `MsStep` + `invMs` + existential `LiveExprIn`;
     invalid opcode `99#32`: `r = 0#64 ∧ m' = m0`), `lk_list_length` (`pLp`, `m' = m0`), and
     `lk_env_is_quot_init` (`sfuWitEnvP`, `m' = m0`).
3. **Full `TcMemSafeLower` + `7`-Entry-Point `lkTcFullRecMod` Closure inside `725`-Fn `Γclosed`
   (ZERO `witRemLowerEnv`!):** parameterized ONLY by the single exact `limbLenNat = lkMaxMpzLimbs`
   edge `SfReduceNatBinopMaxLimbOk`, firing `lkTcFullMemSafe_closed_of_boundary` + ALL `7` top-level
   `Func.wp Γclosed` entry points (`whnf`, `infer`, `isDefEq`, `check`, `ensureSortCore`,
   `ensureSort`, `isProp`) on `m0` via `wp_env_mono (sfTcMemSafeRec_envSub_closed ...)`!
4. **Concrete `0`-Hyp Obstruction Witness:** proves BOTH `lk_expr_mk_lit` OOM (`lit → rnat`) AND
   post-check `cDec rt r` (`r → lit → rnat`) cannot preserve global `LkHeapMpzBoundWf` under
   `LkWorklistDropOomSafe` at `limbLenNat = lkMaxMpzLimbs`! -/
theorem sfTcMemSafeLower_zero_hyp_witness :
    let Ψ := sfMissCodeSpecEnv
    let Γcomp := sfTcMemSafeCompiledEnv Ψ
    let Γfull := sfTcMemSafeFullEnv Ψ
    let Γclosed := sfTcMemSafeClosedEnv RoState.empty Ψ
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
          Func.wpRoInd RoState.empty Γclosed Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    -- (1) Concrete finite mapped `Mem 64` live heap `m0` + ALL 4/4 Parts firing in `Γclosed`!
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
      -- Unconditional Parts 1, 2, 4 (`41 + 15 + 41 = 97/97` fields!) over
      -- `sfTcTotalTermCompiledEnv Ψ`:
      TcMsInvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M invMs (sfTcTotalTermCompiledEnv Ψ) ∧
      TcMsVecLctxOps cfg.R_env cfg.rt cfg.st cfg.tc invMs (sfTcTotalTermCompiledEnv Ψ) ∧
      TcMsEnvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc invMs (sfTcTotalTermCompiledEnv Ψ) ∧
      -- Real ZERO-MOCK compiled C0 executions across Parts 1–4 inside `725`-fn `Γclosed` on `m0`:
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
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          r = 3#64 ∧ LiveNatIn H' r 1)
        (fun _ _ _ _ => False) ∧
      Γclosed "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 2#32, 3#64, 5#64, ()) m0
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
          invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
          (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n))))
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
      Γclosed "lk_list_length" [i64] [i64] (pLp, ()) m0
        (fun (_, ()) m' => m' = m0) (fun _ _ _ _ => False) ∧
      Γclosed "lk_env_is_quot_init" [i64] [i32] (sfuWitEnvP, ()) m0
        (fun (_, ()) m' => m' = m0) (fun _ _ _ _ => False) ∧
      -- (2) Full 4/4-Part `TcMemSafeLower` + ALL 7 `lkTcFullRecMod` entry points lifted directly
      --     into `725`-fn `Γclosed` via `wp_env_mono (sfTcMemSafeRec_envSub_closed ...)` (ZERO
      --     `witRemLowerEnv`!), parameterized ONLY by single `limbLenNat = lkMaxMpzLimbs` edge:
      (SfReduceNatBinopMaxLimbOk cfg Ψ Γcomp →
        TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M invMs Γcomp ∧
        (∀ fl, TcMemSafeAt cfg.R_env cfg.rt cfg.tc cfg.M invMs Γcomp fl) ∧
        Func.wp Γclosed lk_tc_whnf.body (sfuWitTc, pPropPi, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
        Func.wp Γclosed lk_tc_infer.body (sfuWitTc, pPropPi, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
        Func.wp Γclosed lk_tc_is_def_eq.body (sfuWitTc, pSort, pPropPi, ()) m0
          (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False) ∧
        Func.wp Γclosed lk_tc_check.body (sfuWitTc, pPropPi, pLp, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
        Func.wp Γclosed lk_tc_ensure_sort_core.body (sfuWitTc, pSort, 0#64, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
        Func.wp Γclosed lk_tc_ensure_sort.body (sfuWitTc, pSort, 0#64, ()) m0
          (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' ∧
            (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
        Func.wp Γclosed lk_tc_is_prop.body (sfuWitTc, pSort, ()) m0
          (fun (_, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
            invMs H' R0 AllocMap.empty emp 0 100 m') (fun _ _ _ _ => False)) ∧
      -- (3) Concrete 0-hyp obstruction witness for the single isolated `limbLenNat = lkMaxMpzLimbs`
      --     boundary (`lk_expr_mk_lit` OOM Path A + `cDec rt r` Path B)!
      let r : BitVec 64 := 0x2000#64
      let lit : BitVec 64 := 0x2040#64
      let rnat : BitVec 64 := 0x2080#64
      let eo_nat : LkHeapObj :=
        { hdr := { rc := 1#32, csSz := 24#16, other := 0#8, tag := 249#8 }
          cap := 32
          pay := .mpz (BitVec.ofNat 32 lkMaxMpzLimbs) (BitVec.ofNat 32 lkMaxMpzLimbs)
            0x4000#64 (List.replicate lkMaxMpzLimbs 1#64) (lkMaxMpzLimbs * 8) }
      let eo_lit : LkHeapObj :=
        { hdr := lkMkCtorHdr 0 1 0, cap := 16, pay := .ctor [rnat] [] }
      let eo_r : LkHeapObj :=
        { hdr := lkMkCtorHdr 9 1 8, cap := 24, pay := .ctor [lit] (scalarToBytes i64 0#64) }
      let Ho : LkHeapMap := ((LkHeapMap.empty.insert rnat eo_nat).insert lit eo_lit).insert r eo_r
      (∀ k, ¬ LkWorklistDropOomSafe LkPersistMap.empty LkHeapMpzBoundWf k lit eo_lit
        (Ho.erase lit) [] LkHeapMap.empty) ∧
      (∀ k, ¬ LkWorklistDropOomSafe LkPersistMap.empty LkHeapMpzBoundWf k r eo_r
        (Ho.erase r) [] LkHeapMap.empty) := by
  have hΨM : ∀ p as bs, SpecMono (sfMissCodeSpecEnv p as bs) := sfMissCodeSpecEnv_mono
  obtain ⟨_, _, _, pLp, pSort, pPropPi, H, m0, hLiveLp, hLiveSort, hLivePi, hInvMem, _⟩ :=
    sfTcTotalTerm_zero_hyp_witness
  let cfg : SfTcMemSafeCfg :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, hooks := sfuWitHooks, defSafety := 0#32, natMax := 1024#64, M := 2 ^ 64
      R_env := rcUnit pLp, lkenv := lkEnvEmpty
      tc8Ne := by decide, rtNe := by decide, envPNe := by decide, natMaxLt := by decide
      mGe := Or.inr (Nat.le_refl _)
      recArityLt := fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h }
  let R0 := rcAdd1 (rcUnit pPropPi) pSort
  have hLift : ∀ {nm as bs xs m Q X},
      sfTcMemSafeCompiledEnv sfMissCodeSpecEnv nm as bs xs m Q X →
      sfTcMemSafeClosedEnv RoState.empty sfMissCodeSpecEnv nm as bs xs m Q X :=
    fun hg => Or.inl (sfTcMemSafeCompiled_envSub_full RoState.empty sfMissCodeSpecEnv hΨM
      _ _ _ _ _ _ _ hg)
  have hLiftBase : ∀ {nm as bs xs m Q X},
      sfTcTotalTermCompiledEnv sfMissCodeSpecEnv nm as bs xs m Q X →
      sfTcMemSafeClosedEnv RoState.empty sfMissCodeSpecEnv nm as bs xs m Q X :=
    fun hg => hLift (Or.inl hg)
  have hAcc : cfg.hooks ≠ 0#64 → SfMemSafeAccelErrZeroOk cfg sfMissCodeSpecEnv :=
    fun hne => sfMemSafeAccelErrZeroOk_miss_witness cfg hne
  have hReachSort : RcReachMs cfg.R_env R0 H pSort :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]; simp; omega)
  have hReachPi : RcReachMs cfg.R_env R0 H pPropPi :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, R0, rcAdd1, rcUnit]; simp; omega)
  have hReachLp : HeapReach H (rcSupp cfg.R_env) pLp :=
    TwoZoneReach.root (by dsimp only [rcSupp, cfg, rcUnit]; simp)
  have hSc0 : LiveNatIn H 1#64 0 := Or.inl (Or.inl ⟨by decide, by decide⟩)
  have hSc1 : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by decide, by decide⟩)
  have hSc2 : LiveNatIn H 5#64 2 := Or.inl (Or.inl ⟨by decide, by decide⟩)
  have hRemSc : ∀ {H' R' x m'}, isTaggedScalar x = true →
      SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H' (rcAdd1 R' x) AllocMap.empty emp 0 100 m' →
      SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H' R' AllocMap.empty emp 0 100 m' := by
    intro H' R' x m' hx hm'
    rcases hm' with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf,
      hnd, hmd, hmpz, hmpzB, hcsSz, ⟨addrs, hndA, hdomA, hacc⟩, hLive, hcsWf, hfl, herr0,
      hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩
    refine ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd,
      hmpz, hmpzB, hcsSz, ⟨addrs, hndA, hdomA, fun p o hp => ?_⟩, fun p hp => ?_,
      hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩
    · have hne : p ≠ x := fun h => by
        have hwx := (hwf x o (h ▸ hp)).2; rw [hx] at hwx; cases hwx
      simpa [rcFull, rcAdd1, hne] using hacc p o hp
    · exact hLive p (by
        dsimp only [rcSupp, rcFull, rcAdd1] at hp ⊢
        by_cases hpx : p = x <;> simp only [hpx, ↓reduceIte] <;> omega)
  have hInvOps := sfMsInvOps_compiled cfg sfMissCodeSpecEnv
  have hVlOps := sfMsVecLctxOps_compiled cfg sfMissCodeSpecEnv
  have hEnvOps := sfMsEnvOps_compiled cfg sfMissCodeSpecEnv
  have hInv12 : SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H (rcAdd1 (rcAdd1 R0 3#64) 5#64)
      AllocMap.empty emp 0 100 m0 :=
    hInvOps.inv_rcAdd1_scalar (by decide) (hInvOps.inv_rcAdd1_scalar (by decide) hInvMem)
  have hInv11 : SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H (rcAdd1 R0 3#64)
      AllocMap.empty emp 0 100 m0 := hInvOps.inv_rcAdd1_scalar (by decide) hInvMem
  have hRSc1_12 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R0 3#64) 5#64) H 3#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  have hRSc2_12 : RcReachMs cfg.R_env (rcAdd1 (rcAdd1 R0 3#64) 5#64) H 5#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  have hRSc1_11 : RcReachMs cfg.R_env (rcAdd1 R0 3#64) H 3#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  have hDrop12 : ∀ {H' r m'},
      SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H'
        (if r = 0#64 then rcAdd1 (rcAdd1 R0 3#64) 5#64
         else rcAdd1 (rcAdd1 (rcAdd1 R0 3#64) 5#64) r)
        AllocMap.empty emp 0 100 m' →
      SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H'
        (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' := by
    intro H' r m' hm'
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hm' ⊢; exact hRemSc (by decide) (hRemSc (by decide) hm')
    · rw [ite_eq_right hr0] at hm' ⊢
      have heq : rcAdd1 (rcAdd1 (rcAdd1 R0 3#64) 5#64) r =
          rcAdd1 (rcAdd1 (rcAdd1 R0 r) 3#64) 5#64 := by
        funext q; unfold rcAdd1
        by_cases h1 : q = 3#64 <;> by_cases h2 : q = 5#64 <;> by_cases h3 : q = r <;>
          simp [h1, h2, h3] <;> omega
      exact hRemSc (by decide) (hRemSc (by decide) (heq ▸ hm'))
  have hDrop11 : ∀ {H' r m'},
      SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H'
        (if r = 0#64 then rcAdd1 R0 3#64 else rcAdd1 (rcAdd1 R0 3#64) r)
        AllocMap.empty emp 0 100 m' →
      SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H'
        (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 100 m' := by
    intro H' r m' hm'
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hm' ⊢; exact hRemSc (by decide) hm'
    · rw [ite_eq_right hr0] at hm' ⊢
      have heq : rcAdd1 (rcAdd1 R0 3#64) r = rcAdd1 (rcAdd1 R0 r) 3#64 := by
        funext q; unfold rcAdd1; by_cases h1 : q = 3#64 <;> by_cases h2 : q = r <;> simp [h1, h2]
          <;> omega
      exact hRemSc (by decide) (heq ▸ hm')
  have hEnvPtr : ∃ R4, (cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ R4) m0 := by
    rcases hInvMem with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hmem⟩
    exact ⟨_, by fperm hmem⟩
  have hLeAdd1 : ∀ (R : BitVec 64 → Nat) x q, R q ≤ rcAdd1 R x q := fun R x q => by
    unfold rcAdd1; split <;> omega
  have hTagSort : sfTcMemSafeClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_obj_tag" [i64] [i32] (pSort, ()) m0
      (fun (t, ()) m' => t = 3#32 ∧ m' = m0) (fun _ _ _ _ => False) :=
    hLiftBase (hInvOps.tag_expr_ok hInvMem hLiveSort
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
  have hIncDec : sfTcMemSafeClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_inc" [i64] [] (pSort, ()) m0
      (fun () m1 => ∃ H1, LkHeapExt H H1 ∧
        SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H1 (rcAdd1 R0 pSort)
          AllocMap.empty emp 0 100 m1 ∧
        sfTcMemSafeClosedEnv RoState.empty sfMissCodeSpecEnv
          "lk_dec" [i64, i64] [i32] (sfuWitRt, pSort, ()) m1
          (fun (_, ()) m2 => ∃ H2, MsStep cfg.R_env R0 H1 H2 ∧
            SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H2 R0 AllocMap.empty emp 0 100 m2)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) :=
    hLiftBase (hInvOps.inc_ok hInvMem (liveExprIn_liveObjAtH hLiveSort) fun H1 m1 hext hm1 =>
      ⟨H1, hext, hm1, hLiftBase (hInvOps.dec_ok hm1 fun _ H2 m2 hst hm2 => ⟨H2, hst, hm2⟩)⟩)
  have hNatSuccTight : sfTcMemSafeClosedEnv RoState.empty sfMissCodeSpecEnv
      "lk_nat_succ" [i64, i64, i64] [i64] (sfuWitRt, 0#64, 1#64, ()) m0
      (fun (r, ()) m' => ∃ H', MsStep cfg.R_env R0 H H' ∧
        SfTcMemSafeInvAtMem cfg sfMissCodeSpecEnv H' (if r = 0#64 then R0 else rcAdd1 R0 r)
          AllocMap.empty emp 0 100 m' ∧
        r = 3#64 ∧ LiveNatIn H' r 1)
      (fun _ _ _ _ => False) := by
    apply hLiftBase
    apply sfMs_lift_full (sfFullCompiledTcEnv_algNatRec sfMissCodeSpecEnv).1
    refine msMem_algRc_add1 hInvMem fun _ _ _ _ hSt _ hmTZ hRep => ?_
    refine lkAlg_natSucc_alg
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1,
       hSt.2.2.2.2.2.1, hSt.2.2.2.2.2.2.1, hSt.2.2.2.2.2.2.2⟩ hSc0 hmTZ
      fun p H' m' hle _ hStIf hm' hp hSmall => ?_
    have hLimNe : LeanQbe.T.LeanLCNF.Runtime.Ref.limbLenNat (0 + 1) ≠ lkMaxMpzLimbs := by decide
    have hAlg' := hStIf hLimNe
    obtain ⟨hst, hm'⟩ := hRep p H' m' hle.to_on
      ⟨hAlg'.1, hAlg'.2.1, hAlg'.2.2.1, hAlg'.2.2.2.1, hAlg'.2.2.2.2.1,
       hAlg'.2.2.2.2.2.1, hAlg'.2.2.2.2.2.2.1, hAlg'.2.2.2.2.2.2.2⟩ hm'
    have hp3 : p = 3#64 := hSmall (by decide)
    exact ⟨H', hst, hm', hp3, (hp (by rw [hp3]; decide)).1⟩
  have hLiftRec := sfTcMemSafeRec_envSub_closed RoState.empty sfMissCodeSpecEnv
  refine ⟨sfTcMemSafeCompiledEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    sfTcMemSafeFullEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    sfTcMemSafeClosedEnv_sound RoState.empty sfMissCodeSpecEnv hΨM,
    pLp, pSort, pPropPi, H, m0, hLiveLp, hLiveSort, hLivePi, hInvMem,
    hInvOps, hVlOps, hEnvOps,
    hTagSort, hIncDec,
    hLiftBase (hVlOps.vecNextCap_ok (cap := 4#64) (want := 8#64) hInvMem
      fun nc hnc => ⟨fun h0 => by have ⟨h1, h2⟩ := hnc h0; exact ⟨by simpa using h1, h2⟩, rfl⟩),
    hLiftBase (hVlOps.lctxFindDeclFvar_ok hInvMem hLiveSort fun dp _ hm' hdp => ⟨hdp, hm'⟩),
    hLiftBase (msMem_accelDispatch_ok ⟨hInvMem, hAcc⟩ hLivePi hReachPi
      fun r H' m' hst hm' _ => ⟨H', hst, hm'.1⟩),
    hLiftBase (msMem_binderInfo_ok hInvMem hLivePi
      (Or.inr ⟨_, _, _, _, rfl⟩) fun _ _ hm' => hm'),
    hLiftBase (msMem_getAppNumArgs_ok hInvMem hLivePi
      fun n hn _ _ _ => ⟨by simpa [sfAsmPropPiExpr, lkExprAppNumArgs] using hn, rfl⟩),
    hNatSuccTight,
    hLift (msMem_reduceNatBinop_strict_all_ok (op := 2#32) hInv12 hSc1 hRSc1_12
      hSc2 hRSc2_12 (by intro _; decide) fun r H' m' hst hm' hr =>
      ⟨H', msStep_weaken
        (fun q => Nat.le_trans (hLeAdd1 R0 3#64 q) (hLeAdd1 _ 5#64 q))
        hst, hDrop12 hm', fun hr0 =>
          let ⟨rE, hrE, hNat⟩ := hr hr0; let ⟨n, hEq⟩ := hNat (Or.inl rfl); ⟨n, hEq ▸ hrE⟩⟩),
    hLift (msMem_reduceNatBinop_strict_all_ok (op := 9#32) hInv11 hSc1 hRSc1_11
      hSc1 hRSc1_11 (by intro h; rcases h with h | h | h | h <;> cases h) fun r H' m' hst hm' hr =>
      ⟨H', msStep_weaken (fun q => hLeAdd1 R0 3#64 q) hst,
        hDrop11 hm', fun hr0 => let ⟨rE, hrE, _⟩ := hr hr0; ⟨rE, hrE⟩⟩),
    hLift (Or.inr ⟨rfl, rfl, rfl,
      ⟨(by intro h
           rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h),
       ⟨rfl, rfl⟩⟩⟩),
    hLiftBase (hEnvOps.listLength_lps_ok hInvMem hLiveLp fun _ => rfl),
    hLiftBase (hEnvOps.isQuotInit_ok hInvMem hEnvPtr fun _ => rfl),
    fun hMaxLimb =>
      let hLower := sfTcMemSafeLower_compiled_of_boundary cfg sfMissCodeSpecEnv hAcc hMaxLimb
      ⟨hLower, lkTcFullMemSafe_closed_of_boundary cfg sfMissCodeSpecEnv hAcc hMaxLimb,
        wp_env_mono hLiftRec _ m0 (lkTcFullRec_whnf_totalMemSafe hLower hInvMem hLivePi hReachPi
          fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩),
        wp_env_mono hLiftRec _ m0 (lkTcFullRec_infer_totalMemSafe hLower hInvMem hLivePi hReachPi
          fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩),
        wp_env_mono hLiftRec _ m0 (lkTcFullRec_isDefEq_totalMemSafe hLower hInvMem hLiveSort
          hReachSort hLivePi hReachPi fun _ H' m' hst hm' => ⟨H', hst, hm'⟩),
        wp_env_mono hLiftRec _ m0 (lkTcFullRec_check_totalMemSafe hLower hInvMem hLivePi hReachPi
          hLiveLp hReachLp fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩),
        wp_env_mono hLiftRec _ m0 (lkTcFullRec_ensureSortCore_totalMemSafe hLower hInvMem hLiveSort
          hReachSort (Or.inl rfl) (Or.inl rfl) fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩),
        wp_env_mono hLiftRec _ m0 (lkTcFullRec_ensureSort_totalMemSafe hLower hInvMem hLiveSort
          hReachSort (Or.inl rfl) (Or.inl rfl) fun r H' m' hst hm' hres => ⟨H', hst, hm', hres⟩),
        wp_env_mono hLiftRec _ m0 (lkTcFullRec_isProp_totalMemSafe hLower hInvMem hLiveSort
          hReachSort fun _ H' m' hst hm' => ⟨H', hst, hm'⟩)⟩,
    wit_obstruction_concrete⟩

end

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfTcMemSafeLower_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfTcMemSafeLower_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerWitness
