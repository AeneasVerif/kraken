/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Part 3a (`SingleFile/UnivTcMemSafeLowerPart3a`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) discharge of the first `24`
fields of Part 3/4 (`TcMsExprOps`) inside closed zero-mock `sfTcTotalTermCompiledEnv Ψ`:
- `SfMemSafeAccelErrZeroOk` & `SfTcMemSafeInvAtMemClosed` (`accelDispatch_ok` for both Plain
  `hooks = 0#64` AND Mode-V `hooks ≠ 0#64`!)
- Expr queries (`hasLooseBvars`, `hasFvar`, `binderInfo`, `exprEqv`, `getAppFn`, `getAppNumArgs`)
- Level ops (`normZero`, `levelEquiv`, `levelListEquiv`, `checkLevel`, `levelMkSucc`, `levelMkIMax`)
- Expr/Lit ctors (`exprMkSort`, `exprMkApp`, `exprMkConst`, `exprMkBVar`, `exprMkLam`,
  `exprMkProj`, `litMkNat`, `exprMkLit`, `litType`, `litEq`, `mkDontCare`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3a

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2 (lkMkStringHdr)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge (lkNatBeqSpec)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors (lkStringEqSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers (lkLitTypeBytes lkFreshAsciiStrObj)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprAppNumArgs lkAppSpineMem lkLitEqSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upCell64_det)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  (LkExprEmptyMData lkLiveHeapInv_extract_expr_data lkHeapObjsMem_to_levelMemAt
    lkHeapObjsMem_to_literalMemAt lkHeapObjsMem_to_natPairCompat)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
  (lkAlgRc_lit_mk_nat lkAlgRc_expr_mk_lit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcMemSafeLowerPart3a leaked arch imports: {arch.toList}"

public section

/-! ## 1. Mode-V Error-Zero Accelerator Obligation & Closed Memory-Backed Invariant -/

/-- Exact Mode-V pure memory-safety accelerator obligation for `lkTcAccelDispatchSpec Ψ`: identical
to `SfMemSafeAccelOk cfg Ψ` plus the standard C0 Mode-V contract `werr ≠ 0#32 → r = 0#64` (satisfied
by `sfMissCodeSpecEnv`, `SfUnifiedModeVAccelSound`, and all compiled Mode-V callbacks!). -/
@[expose] def SfMemSafeAccelErrZeroOk (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (H : LkHeapMap) (R_loc R : BitVec 64 → Nat) (A : AllocMap) (raw e : BitVec 64)
    (eE : LkExpr) (fuel0 : BitVec 64) (F_rest : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    LkExtFramed A (region raw 96 ⋆ F_rest) →
    LkHeapWf H → LkHeapNoDanglingH H →
    (∀ p e0, LiveExprIn H p e0 → lkMDataDepth e0 ≤ cfg.M ∧ LkExprEmptyMData e0) →
    LkHeapMpzWf H → LkHeapMpzBoundWf H →
    (∀ p o, H p = some o → LkObjCsSzWf o) →
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) →
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) →
    LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty A ⋆
     lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32 1#32 1#32
       cfg.envP cfg.envVer ⋆
     (fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
       lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆
     F_rest) m →
    (∀ r H' m' fuelNew werr e' wcE wcC wcL dcE dcC dcL cenv' cver' uc' pi' cpi',
      LkHeapLeOn (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H' →
      fuelNew.toNat ≤ fuel0.toNat →
      (werr ≠ 0#32 → r = 0#64) →
      LkHeapWf H' → LkHeapNoDanglingH H' →
      (∀ p e0, LiveExprIn H' p e0 → lkMDataDepth e0 ≤ cfg.M ∧ LkExprEmptyMData e0) →
      LkHeapMpzWf H' → LkHeapMpzBoundWf H' →
      (∀ p o, H' p = some o → LkObjCsSzWf o) →
      LkRcInv H' (fun p => R_loc p + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) →
      (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env
        (if r = 0#64 then R else rcAdd1 R r) q) p → LkLiveObjAtH H' p) →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty A ⋆
       lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL fuelNew werr uc' pi' cpi' cenv' cver' ⋆
       (fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
         lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆
       F_rest) m' →
      Q (r, ()) m') →
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.rt, raw, cfg.hooks, e, 1#32, ()) m Q
      (fun _ _ _ _ => False)

/-- Closed memory-backed pure memory-safety invariant supporting BOTH Plain mode (`hooks = 0#64`,
equivalent to raw `SfTcMemSafeInvAtMem`) AND live Mode-V callbacks (`hooks ≠ 0#64`). -/
@[expose] def SfTcMemSafeInvAtMemClosed (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  SfTcMemSafeInvAtMem cfg Ψ H R A F d k m ∧ (cfg.hooks ≠ 0#64 → SfMemSafeAccelErrZeroOk cfg Ψ)

/-- Plain-mode equivalence: when `cfg.hooks = 0#64`, `SfTcMemSafeInvAtMemClosed` is identical to
raw `SfTcMemSafeInvAtMem`! -/
theorem sfTcMemSafeInvAtMemClosed_of_plain {cfg Ψ H R A F d k m} (hp : cfg.hooks = 0#64)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) :
    SfTcMemSafeInvAtMemClosed cfg Ψ H R A F d k m :=
  ⟨hm, fun h => absurd hp h⟩

/-! ## 2. `accelDispatch_ok` (Plain + Mode-V!) -/

/-- Part 3 (`accelDispatch_ok`, Plain mode `cfg.hooks = 0#64`): raw `SfTcMemSafeInvAtMem`! -/
theorem msMem_accelDispatch_plain_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hp : cfg.hooks = 0#64) (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (_he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64]
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel
  dsimp only [lkTcAccelDispatchSpec]
  have hHk : ∃ Rh0, (cell64 (cfg.tc + 104#64) cfg.hooks ⋆ Rh0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨Rh0, hRh0⟩ := hHk
  refine ⟨cfg.hooks, Rh0, hRh0, ?_⟩
  rw [ite_eq_left hp]
  exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm) (fun h => absurd rfl h)

/-- Part 3 (`accelDispatch_ok`, Unified Plain + Live Mode-V): real compiled
`lk_tc_accel_dispatch` directly inside closed `sfTcTotalTermCompiledEnv Ψ`! -/
theorem msMem_accelDispatch_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hmC : SfTcMemSafeInvAtMemClosed cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemClosed cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64]
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hm, hAccOk⟩ := hmC
  by_cases hp : cfg.hooks = 0#64
  · exact msMem_accelDispatch_plain_ok hp hm he hRe fun r H' m' hst hm' hres =>
      hQ r H' m' hst ⟨hm', hAccOk⟩ hres
  · apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel
    dsimp only [lkTcAccelDispatchSpec]
    have hinv := msMem_to_liveHeapInv hm
    rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
    have hHkCell : ∃ Rh0, (cell64 (cfg.tc + 104#64) cfg.hooks ⋆ Rh0) m := by
      unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
    obtain ⟨Rh0, hRh0⟩ := hHkCell
    refine ⟨cfg.hooks, Rh0, hRh0, ?_⟩; rw [ite_eq_right hp]
    -- Unpack `SfMemSafeHooksMem cfg Ψ` from `hmem`!
    let FnoHk : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
        dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
      lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Eq mF
    obtain ⟨mHk, mNoHk, huHk, hdHk, hHkMem, hmNoHk⟩ := sep_iff.mp
      (by dsimp only [FnoHk]; fperm hmem : (SfMemSafeHooksMem cfg Ψ ⋆ FnoHk) m)
    rcases hHkMem with ⟨h0, _⟩ | ⟨_, ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, hAk⟩, hOldOk⟩
    · exact absurd h0 hp
    · have hmAk : (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ FnoHk) m :=
        sep_iff.mpr ⟨mHk, mNoHk, huHk, hdHk, hAk, hmNoHk⟩
      have hRet0 : ∀ (rj' : BitVec 64) (m' : Mem 64),
          (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rj' ⋆ FnoHk) m' →
          Q (0#64, ()) m' := fun rj' m' hm' => by
        have hS := sep_mono (P := lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rj')
          (P' := SfMemSafeHooksMem cfg Ψ)
          (fun _ hx => Or.inr ⟨hp, ⟨cb, cbCtx, inHook, wpMode, hits, misses, rj', hx⟩, hOldOk⟩) hm'
        exact hQ 0#64 H m' (msStep_refl _ _ _)
          ⟨⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd,
            hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
            hngIdx, by dsimp only [FnoHk] at hS; fperm hS⟩, hAccOk⟩ (fun h => absurd rfl h)
      refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, FnoHk, hmAk, ?_⟩
      by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
      · rw [ite_eq_left hdis]; exact hRet0 rej m hmAk
      · rw [ite_eq_right hdis]
        have heNe : e ≠ 0#64 := liveExprIn_ne_zero he
        obtain ⟨eHdr, hnsE, hDataAt⟩ :
            ∃ eHdr : LeanObjHdr, isTaggedScalar e = false ∧ lkExprObjDataAt e eHdr eE.data m := by
          obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data hinv he
          have hns : isTaggedScalar e = false := by
            cases eE with
            | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.2.1
            | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.2.1
            | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
              rcases he with ⟨_, _, _, hc, _⟩; exact hc.2.1
            | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.2.1
          exact ⟨hdr, hns, ⟨R0, hda⟩⟩
        rw [ite_eq_right (by intro h; rcases h with h | h; exact heNe h; rw [hnsE] at h; cases h)]
        obtain ⟨Re, hReHdr⟩ : ∃ Re, (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m := by
          obtain ⟨R0, h0⟩ := hDataAt; exact ⟨_, by fperm h0⟩
        refine ⟨eHdr, Re, hReHdr, ?_⟩
        by_cases htag5 : eHdr.tag ≠ 5#8
        · rw [ite_eq_left htag5]; exact fun m' hm' => hRet0 (rej + 1#64) m' hm'
        · rw [ite_eq_right htag5]
          refine ⟨eE.data, hDataAt, ?_⟩
          by_cases hgnd : lkDataIsGround eE.data = false
          · rw [ite_eq_left hgnd]; exact fun m' hm' => hRet0 (rej + 1#64) m' hm'
          · rw [ite_eq_right hgnd]
            refine ⟨cfg.st, cfg.rt, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
            -- Allocate 96-byte `LkWhnfCtx` buffer `raw` via `lkTwoZoneExt_malloc_buf`!
            let Fmal : Mem 64 → Prop :=
              lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                cfg.hooks cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
              cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
              lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Eq mF
            have hmMal : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
                Fmal) m := by dsimp only [FnoHk] at hmAk; dsimp only [Fmal]; fperm hmAk
            refine lkTwoZoneExt_malloc_buf hmMal fun raw m1 hres => ?_
            rcases hres with ⟨rfl, hm1⟩ |
                ⟨capRaw, hraw0, _, h96le, _, _, _, hfitRaw, hrawExtNone, _, hm1⟩
            · rw [ite_eq_left rfl]
              have hm1Inv : SfTcMemSafeInvAt cfg Ψ H R A (Eq mF) d k m1 := by
                have hS := sep_mono
                  (P := lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej)
                  (P' := SfMemSafeHooksMem cfg Ψ)
                  (fun _ hx => Or.inr
                    ⟨hp, ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, hx⟩, hOldOk⟩)
                  (by dsimp only [Fmal] at hm1; fperm hm1)
                exact ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd, hmpz,
                  hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
                  hngIdx, by fperm hS⟩
              exact ms_setErr_spec hm1Inv (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun H2 m2 hext2 hm2 => hQ 0#64 H2 m2 (msStep_of_heapExt hext2)
                  ⟨⟨mF, hmF, hAF, hm2⟩, hAccOk⟩ (fun h => absurd rfl h)
            · rw [ite_eq_right hraw0]
              have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
              have hspRaw := region_split_r (p := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                (by omega) (by omega)
                (by fperm hm1 : (region raw capRaw ⋆
                  (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
                    ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆ Fmal)) m1)
              -- Extract `envVer` cell from `lkEnvLiveMemVerCov`!
              let FrEnv : Mem 64 → Prop :=
                region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
                LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
                  ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                  cfg.hooks cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
                cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Eq mF
              have hEsep : (lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
                  FrEnv) m1 := by dsimp only [Fmal] at hspRaw; dsimp only [FrEnv]; fperm hspRaw
              obtain ⟨mE, mRE, huE, hdE, ⟨⟨henvNe, eE', cE, lE, tE, ver, uE, qi, tl, sl,
                hqi, htl, hsl, hcne, h1E, h2E, hmE⟩, hUpVer, hPowE⟩, hmRE⟩ := sep_iff.mp hEsep
              have hveq : ver = cfg.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
              have hE' : (cell64 (cfg.envP + 40#64) cfg.envVer ⋆
                  (lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆
                   cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) uE ⋆
                   (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) mE := by fperm hmE
              have hComb := sep_iff.mpr ⟨mE, mRE, huE, hdE, hE', hmRE⟩
              let R1 : Mem 64 → Prop :=
                lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
                cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
                cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ cell64 (cfg.tc + 40#64) dyn.lpP ⋆
                cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
                lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
                cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆
                cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) uE ⋆
                (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl) ⋆
                region (raw + 96#64) (capRaw - 96) ⋆
                LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
                  ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Eq mF
              refine ⟨cfg.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
              refine ⟨cfg.envVer, by
                dsimp only [FrEnv, R1] at hComb ⊢; unfold lkTypeCheckerMem at hComb; fperm hComb,
                fun m2 hm2 => ?_⟩
              let F_rest : Mem 64 → Prop :=
                region (raw + 96#64) (capRaw - 96) ⋆
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                  cfg.hooks cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
                cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Eq mF
              have hm2Acc : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
                    ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                  lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl 0#32 0#32 1#32 1#32
                    cfg.envP cfg.envVer ⋆
                  (fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
                    lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆
                  F_rest) m2 := by
                have hEnvBack := sep_mono
                  (P := cell64 (cfg.envP + 40#64) cfg.envVer ⋆
                    (lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆
                     cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) uE ⋆
                     (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl)))
                  (P' := lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv)
                  (fun mx hx => ⟨⟨henvNe, eE', cE, lE, tE, cfg.envVer, uE, qi, tl, sl,
                    hqi, htl, hsl, hcne, h1E, h2E, by fperm hx⟩, ⟨_, hx⟩,
                    fun cap0 Rc0 hcap0 hc0 => by
                      have hcapE : cap0 = cE := by
                        unfold lkEnvStructMem at hx
                        exact Option.some.inj ((loadVal_cell64 hcap0).symm.trans
                          (loadVal_cell64 (by fperm hx)))
                      subst hcapE
                      exact hPowE cap0 _ (by unfold lkEnvStructMem at hmE; fperm hmE) hc0⟩)
                  (by dsimp only [R1] at hm2; fperm hm2)
                have hHkEx := sep_mono
                  (P := lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej)
                  (P' := fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
                    lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0)
                  (fun _ hx => ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, hx⟩)
                  (by fperm hEnvBack)
                dsimp only [F_rest]; unfold lkTypeCheckerMem; fperm hHkEx
              have hExtFrRaw : LkExtFramed ((allocMapUnion cs.bufLive A).insert raw capRaw)
                  (region raw 96 ⋆ F_rest) := fun q c hq m0 hm0 => by
                by_cases hqr : q = raw
                · subst hqr
                  exact sep_mem_of_left (by fperm hm0 : (region q 96 ⋆ _) m0)
                    (fun _ hr => mem_dom_of_region_pos (by decide) hr)
                · rw [AllocMap.insert_ne _ hqr] at hq
                  unfold allocMapUnion at hq
                  cases hcb : cs.bufLive q with
                  | some c1 =>
                    rw [hcb] at hq; cases hq
                    exact sep_mem_of_left
                      (by dsimp only [F_rest] at hm0; fperm hm0 : (cs.mem cfg.st ⋆ _) m0)
                      (sfMemSafeCachesWf_extFramed hcsWf q c hcb)
                  | none =>
                    rw [hcb] at hq
                    exact sep_mem_of_left
                      (by dsimp only [F_rest] at hm0; fperm hm0 : (Eq mF ⋆ _) m0)
                      (hFr q c hq)
              refine hAccOk hp H (msLocRc dyn cs R_pin ngPfx) R
                ((allocMapUnion cs.bufLive A).insert raw capRaw) raw e eE dyn.fl F_rest m2 _
                hExtFrRaw hwf hnd hmd hmpz hmpzB hcsSz hrc hLive he hRe hm2Acc
                fun r H' m3 fuelNew werr e' wcE wcC wcL dcE dcC dcL cenv' cver' uc' pi' cpi'
                  hle' hflNew hWerr0 hwf' hnd' hmd' hmpz' hmpzB' hcsSz' hrc' hLive' hRes' hm3 => ?_
              let R3 : Mem 64 → Prop :=
                LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
                  ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                (fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
                  lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆
                region (raw + 96#64) (capRaw - 96) ⋆
                cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
                cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
                cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ cell64 (cfg.tc + 40#64) dyn.lpP ⋆
                cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
                lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
                cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
                cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Eq mF
              refine ⟨dyn.fl, fuelNew, werr, e', wcE, wcC, wcL, dcE, dcC, dcL, cenv', cver', uc',
                pi', cpi', R3,
                by dsimp only [F_rest, R3] at hm3 ⊢; unfold lkTypeCheckerMem at hm3; fperm hm3,
                fun m4 hm4 => ?_⟩
              let dyn' : SfTcDyn := { dyn with fl := fuelNew }
              have hEraseEq : ((allocMapUnion cs.bufLive A).insert raw capRaw).erase raw =
                  allocMapUnion cs.bufLive A := by
                funext q; by_cases hq : q = raw
                · subst hq; simp [AllocMap.erase, hrawExtNone]
                · simp [AllocMap.erase, AllocMap.insert, hq]
              have hm4Mrg : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
                    ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                  region raw capRaw ⋆ msRestMem cfg Ψ H dyn' cs ngPfx ngIdx (Eq mF)) m4 := by
                have hHk4 := sep_mono
                  (P := fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
                    lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0)
                  (P' := SfMemSafeHooksMem cfg Ψ)
                  (fun _ hx => Or.inr ⟨hp, hx, hOldOk⟩)
                  (by dsimp only [R3] at hm4; fperm hm4)
                have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
                    (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
                      ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                     msRestMem cfg Ψ H dyn' cs ngPfx ngIdx (Eq mF))) m4 := by
                  unfold msRestMem lkTypeCheckerMem; fperm hHk4
                rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                  (by omega) (by omega)] at hsp4; fperm hsp4
              have hExtFrAfter : LkExtFramed (allocMapUnion cs.bufLive A)
                  (msRestMem cfg Ψ H dyn' cs ngPfx ngIdx (Eq mF)) :=
                ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn') (ngPfx := ngPfx)
                  (ngIdx := ngIdx) hFr hcsWf
              refine lkTwoZoneExt_free_buf hraw0 (by omega) (AllocMap.insert_self _ _ _)
                (hEraseEq.symm ▸ hExtFrAfter) hm4Mrg fun m5 hm5 => ?_
              rw [hEraseEq] at hm5
              have hSt' : LkAlgRcState cfg.M H'
                  (fun p => msLocRc dyn' cs R_pin ngPfx p +
                    rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) :=
                ⟨hwf', hnd', ⟨hmpzB', hnd', hmd'⟩, hmpz', hmpzB', hcsSz', hrc', hLive'⟩
              have hm5Inv : SfTcMemSafeInvAt cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r)
                  A (Eq mF) d k m5 :=
                ms_repack_algRc (dyn := dyn') hFr hdisj hnd hLive hcsWf (Nat.le_trans hflNew hfl)
                  herr0 hlen hch hlp hng hngIdx hle' hSt' hm5
              by_cases hw0 : werr ≠ 0#32
              · rw [ite_eq_left hw0]
                have hr0 : r = 0#64 := hWerr0 hw0
                rw [ite_eq_right (by rw [hr0]; decide)]
                rw [ite_eq_left hr0] at hm5Inv
                have hEcNe : lkWhnfErrToTcErr werr ≠ 0#32 := by
                  unfold lkWhnfErrToTcErr; split; decide; split <;> decide
                refine ms_setErr_spec hm5Inv hEcNe (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun H6 m6 hext6 hm6 => ?_
                have hms05 := ms_msStep_of_totLeOn hle'
                have hfp0 : LiveFootprint H (HeapReach H (rcSupp (rcFull cfg.R_env R))) :=
                  liveFootprint_reach hnd (fun q hq =>
                    hLive q (by simp only [rcSupp] at hq ⊢; omega))
                exact hQ 0#64 H6 m6
                  (hms05.trans (hext6.1.to_on.anti (heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hms05
                    (fun _ h => TwoZoneReach.root h))))
                  ⟨⟨mF, hmF, hAF, by rw [ite_eq_left rfl]; exact hm6⟩, hAccOk⟩
                  (fun h => absurd rfl h)
              · rw [ite_eq_right hw0]
                exact hQ r H' m5 (ms_msStep_of_totLeOn hle') ⟨⟨mF, hmF, hAF, hm5Inv⟩, hAccOk⟩ hRes'

/-! ## 3. Read-Only Expr & Level Query Discharges -/

theorem msMem_hasLooseBvars_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_has_loose_bvars" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.hasLooseBvars_has
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data (msMem_to_liveHeapInv hm) he
  exact ⟨hdr, eE.data, R0, hda, hQ _ m hm⟩

theorem msMem_hasFvar_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_has_fvar" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.hasFvar_has
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data (msMem_to_liveHeapInv hm) he
  exact ⟨hdr, eE.data, R0, hda, hQ _ m hm⟩

theorem msMem_binderInfo_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hbi : (∃ nm dom b bi, eE = .lam nm dom b bi) ∨ (∃ nm dom b bi, eE = .forallE nm dom b bi))
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_binder_info" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.exprBinderInfo_has
  have hinv := msMem_to_liveHeapInv hm
  have hbiCell : ∀ u : BitVec 8,
      bytes (e + 40#64) [u.toNat.toUInt8] = cell (t := i8) (e + 40#64) u := by
    intro u; have hall : ∀ b : BitVec 8, scalarToBytes i8 b = [b.toNat.toUInt8] := by decide
    rw [← hall u]; rfl
  rcases hbi with ⟨nm, dom, b, bi, rfl⟩ | ⟨nm, dom, b, bi, rfl⟩
  · rcases he with ⟨nmp, dp, bp, hc, _, _, _⟩
    obtain ⟨hdr, F1, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    have h32 : e + BitVec.ofNat 64 (8 + [nmp, dp, bp].length * 8) = e + 32#64 := rfl
    rw [h32] at hmC
    have hsp := bytes_append_split (e + 32#64) (scalarToBytes i64 (LkExpr.lam nm dom b bi).data)
      [bi.toU8.toNat.toUInt8] 8 (by rw [scalarToBytes_length]; rfl)
      (by simp [List.length_append, scalarToBytes_length, show i64.bytes = 8 from rfl])
    rw [hsp, show e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 by rw [BitVec.add_assoc]; rfl,
      hbiCell bi.toU8] at hmC
    have htag6 : hdr.tag = 6#8 := BitVec.eq_of_toNat_eq htag
    refine ⟨hc.2.1, hdr, array64 (e + 8#64) [nmp, dp, bp] ⋆
      bytes (e + 32#64) (scalarToBytes i64 (LkExpr.lam nm dom b bi).data) ⋆ F1, ?_⟩
    rw [ite_eq_left (Or.inl htag6)]
    exact ⟨bi.toU8, by fperm hmC, hQ _ m hm⟩
  · rcases he with ⟨nmp, dp, bp, hc, _, _, _⟩
    obtain ⟨hdr, F1, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    have h32 : e + BitVec.ofNat 64 (8 + [nmp, dp, bp].length * 8) = e + 32#64 := rfl
    rw [h32] at hmC
    have hsp := bytes_append_split (e + 32#64) (scalarToBytes i64 (LkExpr.forallE nm dom b bi).data)
      [bi.toU8.toNat.toUInt8] 8 (by rw [scalarToBytes_length]; rfl)
      (by simp [List.length_append, scalarToBytes_length, show i64.bytes = 8 from rfl])
    rw [hsp, show e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 by rw [BitVec.add_assoc]; rfl,
      hbiCell bi.toU8] at hmC
    have htag7 : hdr.tag = 7#8 := BitVec.eq_of_toNat_eq htag
    refine ⟨hc.2.1, hdr, array64 (e + 8#64) [nmp, dp, bp] ⋆
      bytes (e + 32#64) (scalarToBytes i64 (LkExpr.forallE nm dom b bi).data) ⋆ F1, ?_⟩
    rw [ite_eq_left (Or.inr htag7)]
    exact ⟨bi.toU8, by fperm hmC, hQ _ m hm⟩

theorem msMem_exprEqv_ok {cfg Ψ H R A F d k a aE b bE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_eqv" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hExprEqvHeap
  have hwf := msMem_to_heapWf hm
  obtain ⟨mF, hmF, hAF, hm0⟩ := hm
  obtain ⟨regs, live, addrs, mR, F0, hndA, hdomA, hpayWf, htcA, hmMH, hmR, hRep⟩ :=
    ms_split_multiHeap hm0
  exact ⟨cfg.M, H, addrs, F0, aE, bE, regs, live, mR, hndA, hdomA, hwf,
    hpayWf, htcA, hmMH, hmR, ha, hb, fun res regs' m' _ hm' _ =>
      hQ res m' ⟨mF, hmF, hAF, hRep regs' m' hm'⟩⟩

private theorem liveExpr_appSpine_mem {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H) :
    ∀ {e : BitVec 64} {eE : LkExpr} {R_env R : BitVec 64 → Nat},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      ∃ (hd : BitVec 64) (addrs : List (BitVec 64)),
        addrs.length = lkExprAppNumArgs eE ∧ addrs.Nodup ∧ (∀ q ∈ addrs, q ≠ 0#64) ∧
        (∀ q ∈ addrs, ∃ qE, LiveExprIn H q qE ∧ lkExprAppNumArgs qE ≤ lkExprAppNumArgs eE ∧
          0 < lkExprAppNumArgs qE) ∧
        lkAppSpineMem m e hd (lkExprAppNumArgs eE) ∧
        RcReachMs R_env R H hd ∧ LiveExprIn H hd (lkExprGetAppFn eE) := by
  intro e eE R_env R he hRe
  induction eE generalizing e with
  | app fE aE ihf _ =>
    obtain ⟨fp, ap, hc, hf, ha⟩ := he
    have he0 : LiveExprIn H e (.app fE aE) := ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨hd, addrs, hlen, hnd, hne0, hlt, hsp, hRhd, hhd⟩ :=
      ihf hf (rcReachMs_child_ctor hRe hc (by simp))
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil] at hmC
    have heNotMem : e ∉ addrs := fun hm => by
      obtain ⟨qE, hqE, hleQ, _⟩ := hlt e hm
      have hEq : qE = .app fE aE := liveExprIn_func hwf hqE he0
      rw [hEq, lkExprAppNumArgs] at hleQ; omega
    refine ⟨hd, e :: addrs, by simp [lkExprAppNumArgs, hlen], List.nodup_cons.mpr ⟨heNotMem, hnd⟩,
      fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hc.1) (hne0 q),
      fun q hq => (List.mem_cons.mp hq).elim
        (fun h => h ▸ ⟨.app fE aE, he0, Nat.le_refl _, by simp [lkExprAppNumArgs]⟩)
        (fun htl => let ⟨qE, hqE, hleQ, hposQ⟩ := hlt q htl
                    ⟨qE, hqE, by simp only [lkExprAppNumArgs]; omega, hposQ⟩),
      ⟨hc.2.1, hdr, fp, _, BitVec.eq_of_toNat_eq htag, by fperm hmC, hsp⟩, hRhd, hhd⟩
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    have ⟨_, hc, _⟩ := he
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    exact ⟨e, [], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨rfl, hc.2.1, hdr, _,
        (fun h => by have := congrArg BitVec.toNat h; rw [htag] at this; cases this),
        by fperm hmC⟩, hRe, he⟩
  | const _ _ | mdata _ _ =>
    have ⟨_, _, hc, _⟩ := he
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    exact ⟨e, [], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨rfl, hc.2.1, hdr, _,
        (fun h => by have := congrArg BitVec.toNat h; rw [htag] at this; cases this),
        by fperm hmC⟩, hRe, he⟩
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    have ⟨_, _, _, hc, _⟩ := he
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    exact ⟨e, [], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨rfl, hc.2.1, hdr, _,
        (fun h => by have := congrArg BitVec.toNat h; rw [htag] at this; cases this),
        by fperm hmC⟩, hRe, he⟩
  | letE _ _ _ _ _ =>
    have ⟨_, _, _, _, hc, _⟩ := he
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    exact ⟨e, [], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨rfl, hc.2.1, hdr, _,
        (fun h => by have := congrArg BitVec.toNat h; rw [htag] at this; cases this),
        by fperm hmC⟩, hRe, he⟩

theorem msMem_getAppFn_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ f, RcReachMs cfg.R_env R H f → LiveExprIn H f (lkExprGetAppFn eE) → Q (f, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_get_app_fn" [i64] [i64] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.getAppFn_has
  obtain ⟨hd, _, _, _, _, _, hsp, hRhd, hhd⟩ :=
    liveExpr_appSpine_mem (msMem_to_liveHeapInv hm) (msMem_to_heapWf hm) he hRe
  exact ⟨hd, lkExprAppNumArgs eE, hsp, hQ hd hRhd hhd⟩

theorem msMem_getAppNumArgs_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ n, n.toNat = lkExprAppNumArgs eE →
      (n = 1#64 → ∃ f a, eE = .app f a) →
      (n = 2#64 → ∃ f a1 a2, eE = .app (.app f a1) a2) →
      (n ≠ 0#64 ↔ ∃ f a, eE = .app f a) → Q (n, ()) m) :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_get_app_num_args" [i64] [i64] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.exprGetAppNumArgs_has
  have hReDummy : RcReachMs cfg.R_env (rcAdd1 R e) H e := rcReachMs_self_add1 cfg.R_env R H e
  obtain ⟨hd, addrs, hlen, hnd, hne0, _, hsp, _, _⟩ :=
    liveExpr_appSpine_mem (msMem_to_liveHeapInv hm) (msMem_to_heapWf hm) he hReDummy
  have hlt64 : lkExprAppNumArgs eE < 2 ^ 64 := by
    have hnd0 : (0#64 :: addrs).Nodup := List.nodup_cons.mpr ⟨fun hm => hne0 0#64 hm rfl, hnd⟩
    have hle := bv64_nodup_len_le hnd0
    simp only [List.length_cons, hlen] at hle; omega
  refine ⟨hd, lkExprAppNumArgs eE, hsp, hQ (BitVec.ofNat 64 (lkExprAppNumArgs eE)) ?_ ?_ ?_ ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  · intro h1
    have htn : lkExprAppNumArgs eE = 1 := by
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this; exact this
    cases eE with
    | app f a => exact ⟨f, a, rfl⟩
    | _ => simp [lkExprAppNumArgs] at htn
  · intro h2
    have htn : lkExprAppNumArgs eE = 2 := by
      have := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this; exact this
    cases eE with
    | app f a2 =>
      cases f with
      | app f0 a1 => exact ⟨f0, a1, a2, rfl⟩
      | _ => simp [lkExprAppNumArgs] at htn
    | _ => simp [lkExprAppNumArgs] at htn
  · constructor
    · intro hne
      cases eE with
      | app f a => exact ⟨f, a, rfl⟩
      | _ => simp [lkExprAppNumArgs] at hne
    · rintro ⟨f, a, rfl⟩ h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this
      simp [lkExprAppNumArgs] at this

/-! ## 4. Level Ops (`normZero`, `levelEquiv`, `levelListEquiv`, `checkLevel`, `mkSucc`,
`mkIMax`) -/

theorem msMem_normZero_ok {cfg Ψ H R A F d k u uE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hu : LiveLevelIn H u uE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_level_normalizes_to_zero" [i64, i64] [i32]
      (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.normZero_has
  obtain ⟨mF, hmF, hAF, hm0⟩ := hm
  obtain ⟨regs, live, addrs, mR, F0, _, hdom, hpayWf, _, hmMH, hmR, hRep⟩ := ms_split_multiHeap hm0
  exact ⟨LiveNatIn H, uE, regs, live, mR, hmMH,
    lkHeapObjsMem_to_levelMemAt hdom hpayWf hmR hu,
    fun res regs' m' _ hm' _ => hQ res m' ⟨mF, hmF, hAF, hRep regs' m' hm'⟩⟩

private theorem msMem_levelEquiv_spec {cfg Ψ H R A F d k a aE b bE m} {Q : Post [i32]} {X : XPost}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (ha : LiveLevelIn H a aE) (hb : LiveLevelIn H b bE)
    (hQ : ∀ r H' m', LkHeapExt H H' → SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    lkLevelIsEquivalentTwoZoneSpec (cfg.rt, cfg.pool, a, b, ()) m Q X := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hFr hcsWf
  have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
  have hAlg0 : LkAlgLevelHeapInv H
      (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) :=
    ⟨hwf, hnd, hmpz, hmpzB, hcsSz, hrc, hLive⟩
  refine lkLevelIsEquivalent_twoZone_sound hAlg0 hExtFr ha hb hmU
    fun res H' m' hext' hAlg' hs' hm' _ _ => ?_
  obtain ⟨hwf', hnd', hmpz', hmpzB', hcsSz', hrc', hLive'⟩ := hAlg'
  have htc' : LkHeapTcWf cfg.M H' :=
    ⟨hmpzB', hnd', fun p e he =>
      (lkTempState_liveExpr_back hs' he).elim (hmd p e)
        fun ⟨_, hfv⟩ => by rw [hfv]; exact ⟨Nat.zero_le _, trivial⟩⟩
  have hSt' : LkAlgRcState cfg.M H'
      (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) :=
    ⟨hwf', hnd', htc', hmpz', hmpzB', hcsSz', hrc', hLive'⟩
  exact hQ res H' m' hext'
    ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
      hext'.1.to_on hSt' hm'⟩

theorem msMem_levelEquiv_ok {cfg Ψ H R A F d k a aE b bE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (ha : LiveLevelIn H a aE) (hb : LiveLevelIn H b bE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) :=
  sfMs_lift_full (sfFullCompiledTcEnv_algLevel Ψ).1 _ _ _ _
    (msMem_levelEquiv_spec hm ha hb fun r H' m' hext' hm' =>
      hQ r H' m' (msStep_of_heapExt hext') hm')

private theorem msMem_levelListEquivLoop_ok {cfg Ψ R A F d k} :
    ∀ (aL bL : List LkLevel) {H a b m} {Q : Post [i32]},
      SfTcMemSafeInvAtMem cfg Ψ H R A F d k m →
      LiveLevelsIn H a aL → LiveLevelsIn H b bL →
      (∀ r H' m', LkHeapExt H H' → SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m' → Q (r, ()) m') →
      lkTcLevelListEquivLoop sfAlgLevelLevEqvSpec cfg.tc cfg.rt cfg.pool
        (Nat.min aL.length bL.length) a b Q m
  | [], _, H, a, b, m, Q, hm, ha, _, hQ => by
    rw [ha]; exact ⟨Or.inl (by decide), hQ _ H m (LkHeapExt.refl H) hm⟩
  | _ :: _, [], H, a, b, m, Q, hm, _, hb, hQ => by
    rw [hb]; exact ⟨Or.inr (by decide), hQ _ H m (LkHeapExt.refl H) hm⟩
  | u :: aR, v :: bR, H, a, b, m, Q, hm, ha, hb, hQ => by
    have hinv := msMem_to_liveHeapInv hm
    rcases ha with ⟨haP, taP, hcA, hu, hta⟩
    rcases hb with ⟨hbP, tbP, hcB, hv, htb⟩
    obtain ⟨_, _, _, _, _, hmA⟩ := liveCtor_sep hinv hcA
    obtain ⟨_, _, _, _, _, hmB⟩ := liveCtor_sep hinv hcB
    rw [array64_cons, array64_cons, array64_nil,
      show a + 8#64 + 8 = a + 16#64 by rw [BitVec.add_assoc]; rfl] at hmA
    rw [array64_cons, array64_cons, array64_nil,
      show b + 8#64 + 8 = b + 16#64 by rw [BitVec.add_assoc]; rfl] at hmB
    have haEven : (a &&& 1#64) = 0#64 := by
      have h := hcA.2.1; unfold isTaggedScalar at h; simpa using h
    have hbEven : (b &&& 1#64) = 0#64 := by
      have h := hcB.2.1; unfold isTaggedScalar at h; simpa using h
    have hminS : Nat.min (u :: aR).length (v :: bR).length = Nat.min aR.length bR.length + 1 := by
      simp only [List.length_cons, Nat.min_def]; split <;> split <;> omega
    rw [hminS]; dsimp only [lkTcLevelListEquivLoop, lkCps]
    refine ⟨haEven, hbEven, haP, _, by fperm hmA, hbP, _, by fperm hmB, Or.inr <|
      msMem_levelEquiv_spec hm hu hv fun eq H1 m1 he1 hm1 => ?_⟩
    by_cases heq2 : eq = 2#32
    · rw [ite_eq_left heq2]
      obtain ⟨mF, hmF, hAF, hmAt⟩ := hm1
      exact ms_setErr_spec hmAt (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun H2 m2 he2 hm2 => hQ 2#32 H2 m2 (LkHeapExt.trans he1 he2) ⟨mF, hmF, hAF, hm2⟩
    · rw [ite_eq_right heq2]
      by_cases heq0 : eq = 0#32
      · rw [ite_eq_left heq0]; exact hQ 0#32 H1 m1 he1 hm1
      · rw [ite_eq_right heq0]
        have hinv1 := msMem_to_liveHeapInv hm1
        have hcA1 := lkTwoZoneCtor_monoOn he1.1.to_lkHeapMonoOn trivial hcA
        have hcB1 := lkTwoZoneCtor_monoOn he1.1.to_lkHeapMonoOn trivial hcB
        obtain ⟨_, _, _, _, _, hmA1⟩ := liveCtor_sep hinv1 hcA1
        obtain ⟨_, _, _, _, _, hmB1⟩ := liveCtor_sep hinv1 hcB1
        rw [array64_cons, array64_cons, array64_nil,
          show a + 8#64 + 8 = a + 16#64 by rw [BitVec.add_assoc]; rfl] at hmA1
        rw [array64_cons, array64_cons, array64_nil,
          show b + 8#64 + 8 = b + 16#64 by rw [BitVec.add_assoc]; rfl] at hmB1
        refine ⟨taP, _, by fperm hmA1, tbP, _, by fperm hmB1,
          msMem_levelListEquivLoop_ok aR bR hm1
            (liveLevelsIn_mono_on he1.1.to_on (fun _ _ _ _ => trivial) trivial hta)
            (liveLevelsIn_mono_on he1.1.to_on (fun _ _ _ _ => trivial) trivial htb)
            fun r H2 m2 he2 hm2 => hQ r H2 m2 (LkHeapExt.trans he1 he2) hm2⟩

theorem msMem_levelListEquiv_ok {cfg Ψ H R A F d k a aL b bL m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (ha : LiveLevelsIn H a aL) (hb : LiveLevelsIn H b bL)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_level_list_equiv" [i64, i64, i64] [i32]
      (cfg.tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algLevel Ψ).2
  have hPtrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs0⟩ := hPtrs
  exact ⟨cfg.st, cfg.rt, cfg.pool, Nat.min aL.length bL.length, R0, hptrs0,
    msMem_levelListEquivLoop_ok aL bL hm ha hb fun r H' m' he' hm' =>
      hQ r H' m' (msStep_of_heapExt he') hm'⟩

theorem msMem_checkLevel_ok {cfg Ψ H R A F d k u uE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_check_level" [i64, i64] [i32]
      (cfg.tc, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hChkLvl
  dsimp only [lkTcCheckLevelSpec, lkCps]
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hmOrig : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m :=
    ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd, hmpz,
      hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩
  refine ⟨dyn.lpP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hlp0 : dyn.lpP = 0#64
  · rw [ite_eq_left hlp0]; exact hQ 1#32 H m (LkHeapExt.refl H) hmOrig
  · rw [ite_eq_right hlp0]
    rcases hlp with h0 | ⟨lps, hlps, hlpR⟩
    · exact absurd h0 hlp0
    · refine ⟨cfg.st, cfg.rt, cfg.pool, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
      dsimp only [lkLevelCheckStructuralLiveSpec]
      have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
        (ngIdx := ngIdx) hFr hcsWf
      have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
      refine ⟨cfg.rtNe, H, uE, lps, allocMapUnion cs.bufLive A,
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF), hmpzB, hcsSz, hu, hlps, hExtFr, hmU,
        fun undef m1 _ hUndef hm1 => ?_⟩
      have hm1At : SfTcMemSafeInvAt cfg Ψ H R A (Eq mF) d k m1 :=
        ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz,
          hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, Or.inr ⟨lps, hlps, hlpR⟩,
          hng, hngIdx, by unfold msRestMem at hm1; fperm hm1⟩
      by_cases hu0 : undef = 0#64
      · rw [ite_eq_left hu0]; exact hQ 1#32 H m1 (LkHeapExt.refl H) ⟨mF, hmF, hAF, hm1At⟩
      · rw [ite_eq_right hu0]
        by_cases hu2 : undef = 2#64
        · rw [ite_eq_left hu2]
          exact ms_setErr_spec hm1At (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 he2 ⟨mF, hmF, hAF, hm2⟩
        · rw [ite_eq_right hu2]
          by_cases hu4 : undef = 4#64
          · rw [ite_eq_left hu4]
            exact ms_setErr_spec hm1At (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 he2 ⟨mF, hmF, hAF, hm2⟩
          · rw [ite_eq_right hu4]
            by_cases hu6 : undef = 6#64
            · rw [ite_eq_left hu6]
              exact ms_setErr_spec hm1At (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 he2 ⟨mF, hmF, hAF, hm2⟩
            · rw [ite_eq_right hu6]
              have huLive : LkLiveObjAtH H undef := by
                rcases hUndef hu0 with h | h | h | hsc | hL
                · exact absurd h hu2
                · exact absurd h hu4
                · exact absurd h hu6
                · exact Or.inr (Or.inl hsc)
                · exact hL
              exact ms_setErr_spec hm1At (by decide) (Or.inl rfl) (Or.inl rfl) huLive
                fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 he2 ⟨mF, hmF, hAF, hm2⟩

theorem msMem_levelMkSucc_ok {cfg Ψ H R A F d k u uE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R u) A F d k m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ u', LiveLevelIn H' r u' ∧ u'.DepthBounded) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_level_mk_succ" [i64, i64] [i64] (cfg.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLvlMkSuccExt
  refine msMem_algRc_consume (R := R) (rc_le_add1 R u) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  refine lkAlgRc_level_mk_succ hFr (ms_rcAdd1_eq R_loc cfg.R_env R u ▸ hSt) hu hdb hmTZ
    fun r H' m' hle hSt' hm' hres => ?_
  obtain ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
  exact hQ r H' m' hst hm' fun hr0 => let ⟨_, hL, hdb'⟩ := hres hr0; ⟨.succ uE, hL, hdb'⟩

theorem msMem_levelMkIMax_ok {cfg Ψ H R A F d k u uE v vE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hu : LiveLevelIn H u uE) (hdbU : uE.DepthBounded)
    (hv : LiveLevelIn H v vE) (hdbV : vE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ w, LiveLevelIn H' r w ∧ w.DepthBounded) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, u, v, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkIMax
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  exact ⟨cfg.M, H, fun p => R_loc p + rcFull cfg.R_env R p, ext, F_rest, uE, vE, hFr, hSt, hu, hv,
    hdbU, hdbV, hmTZ, fun r H' m' hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle.to_on hSt' hm'
      hQ r H' m' hst hm' fun hr0 => let ⟨hL, hdb'⟩ := hres hr0; ⟨LkLevel.mkIMax uE vE, hL, hdb'⟩⟩

/-! ## 5. Expr & Lit Constructor Discharges (`11` Ops) -/

theorem msMem_exprMkSort_ok {cfg Ψ H R A F d k u uE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R u) A F d k m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_mk_sort" [i64, i64] [i64] (cfg.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hMkSortExt
  refine msMem_algRc_consume (R := R) (rc_le_add1 R u) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  refine lkAlgRc_expr_mk_sort hFr (ms_rcAdd1_eq R_loc cfg.R_env R u ▸ hSt) hu hdb hmTZ
    fun r H' m' hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨.sort uE, (hres hr0).2⟩

theorem msMem_exprMkApp_ok {cfg Ψ H R A F d k f fE a aE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 (rcAdd1 R f) a) A F d k m)
    (hf : LiveExprIn H f fE) (ha : LiveExprIn H a aE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_mk_app" [i64, i64, i64] [i64] (cfg.rt, f, a, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_has_exprMkApp Ψ
  refine msMem_algRc_consume (R := R) (fun p => by unfold rcAdd1; omega) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 R f) a) p) =
      rcAdd1 (rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) f) a := by
    funext p; simp only [rcAdd1, rcFull]; omega
  refine lkAlgRc_expr_mk_app hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _)
    (hEq ▸ hSt) hf ha hmTZ fun r H' m' _ hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨.app fE aE, (hres hr0).2⟩

theorem msMem_exprMkConst_ok {cfg Ψ H R A F d k nm nmN us usL m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 (rcAdd1 R nm) us) A F d k m)
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H us usL) (hdb : ∀ u ∈ usL, u.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_mk_const" [i64, i64, i64] [i64] (cfg.rt, nm, us, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_has_exprMkConst Ψ
  refine msMem_algRc_consume (R := R) (fun p => by unfold rcAdd1; omega) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 R nm) us) p) =
      rcAdd1 (rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) nm) us := by
    funext p; simp only [rcAdd1, rcFull]; omega
  refine lkAlgRc_expr_mk_const hFr (hEq ▸ hSt) hnm hus hdb hmTZ
    fun r H' m' hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨.const nmN usL, (hres hr0).2⟩

theorem msMem_exprMkBVar_ok {cfg Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R n) A F d k m) (hn : LiveNatIn H n nV)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_mk_bvar" [i64, i64] [i64] (cfg.rt, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkBVar
  refine msMem_algRc_consume (R := R) (rc_le_add1 R n) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  by_cases hsc : isTaggedScalar n = false
  · dsimp only [lkExprMkBVarExtSpec]; rw [ite_eq_left hsc]
    refine lkAlgRc_dec hFr (ms_rcAdd1_eq R_loc cfg.R_env R n ▸ hSt) hmTZ fun _ H' m' hle hSt' hm' =>
      let ⟨hst, hm'⟩ := hRep 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt') hm'
      hQ 0#64 H' m' hst hm' (fun h => absurd rfl h)
  · have hscT : isTaggedScalar n = true := by
      cases hsc0 : isTaggedScalar n with
      | false => exact absurd hsc0 hsc
      | true => rfl
    have hStBase : LkAlgRcState cfg.M H (fun p => R_loc p + rcFull cfg.R_env R p) := by
      rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, hrc, hLive⟩
      exact ⟨hwf, hnd, htc, hmpz, hmpzB, hcs,
        lkRcInv_weaken_R (fun p => by simp only [rcFull, rcAdd1]; omega) hrc,
        fun p hp => hLive p (by simp only [rcSupp, rcFull, rcAdd1] at hp ⊢; omega)⟩
    refine lkAlgRc_expr_mk_bvar hStBase hn hscT hmTZ fun r H' m' hPin hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hPin.1.to_on hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨.bvar nV, hres hr0⟩

theorem msMem_exprMkLam_ok {cfg Ψ H R A F d k nm nmN dom domE body bodyE bi m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 (rcAdd1 (rcAdd1 R nm) dom) body) A F d k m)
    (hnm : LiveNameIn H nm nmN) (hdom : LiveExprIn H dom domE) (hbody : LiveExprIn H body bodyE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_mk_lam" [i64, i64, i64, i64, i32] [i64]
      (cfg.rt, nm, dom, body, bi, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkLam
  refine msMem_algRc_consume (R := R) (fun p => by unfold rcAdd1; omega) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R nm) dom) body) p) =
      rcAdd1 (rcAdd1 (rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) nm) dom) body := by
    funext p; simp only [rcAdd1, rcFull]; omega
  let biVal : LkBinderInfo := match (bi &&& 3#32).toNat with
    | 0 => .default | 1 => .implicit | 2 => .strictImplicit | _ => .instImplicit
  have hbiMask : (bi &&& 3#32).setWidth 8 = (biVal.toU8.setWidth 32 &&& 3#32).setWidth 8 := by
    have hlt4 : (bi &&& 3#32).toNat < 4 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    apply BitVec.eq_of_toNat_eq; dsimp only [biVal]
    generalize hk : (bi &&& 3#32).toNat = k at hlt4 ⊢
    match k with
    | 0 => rw [BitVec.toNat_setWidth, hk]; decide
    | 1 => rw [BitVec.toNat_setWidth, hk]; decide
    | 2 => rw [BitVec.toNat_setWidth, hk]; decide
    | 3 => rw [BitVec.toNat_setWidth, hk]; decide
    | _ + 4 => omega
  have hSpec := lkAlgRc_expr_mk_binder false (biE := biVal) (X := fun _ _ _ _ => False) hFr
    lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _) (hEq ▸ hSt) hnm hdom hbody hmTZ
    fun r H' m' _ hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨.lam nmN domE bodyE biVal, (hres hr0).2⟩
  -- `lkExprMkBinderExtSpec` depends on `bi` ONLY through `(bi &&& 3#32).setWidth 8`!
  rcases hSpec with ⟨tH, bH, td, bd, regs, live, rm, R0, hT, hB, hm0, hOom, hSucc⟩
  exact ⟨tH, bH, td, bd, regs, live, rm, R0, hT, hB, hm0, hOom, fun p m' hp => by
    rcases hp with ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, hm'⟩
    rw [hbiMask] at hm'
    exact hSucc p m' ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, hm'⟩⟩

theorem msMem_exprMkProj_ok {cfg Ψ H R A F d k sn snN idx idxN pe peE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) pe) A F d k m)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN) (hpe : LiveExprIn H pe peE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_mk_proj" [i64, i64, i64, i64] [i64]
      (cfg.rt, sn, idx, pe, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkProj
  refine msMem_algRc_consume (R := R) (fun p => by unfold rcAdd1; omega) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) pe) p) =
      rcAdd1 (rcAdd1 (rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) sn) idx) pe := by
    funext p; simp only [rcAdd1, rcFull]; omega
  refine lkAlgRc_expr_mk_proj hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _)
    (hEq ▸ hSt) hsn hidx hpe hmTZ fun r H' m' _ hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨.proj snN idxN peE, (hres hr0).2⟩

theorem msMem_litMkNat_ok {cfg Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R n) A F d k m) (hn : LiveNatIn H n nV)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ l, LiveLitIn H' r l) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lit_mk_nat" [i64, i64] [i64] (cfg.rt, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_has_litMkNat Ψ
  refine msMem_algRc_consume (R := R) (rc_le_add1 R n) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  refine lkAlgRc_lit_mk_nat hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _)
    (ms_rcAdd1_eq R_loc cfg.R_env R n ▸ hSt) hn hmTZ fun r H' m' _ hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨.natVal nV, (hres hr0).2⟩

theorem msMem_exprMkLit_ok {cfg Ψ H R A F d k l lit m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R l) A F d k m) (hl : LiveLitIn H l lit)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_mk_lit" [i64, i64] [i64] (cfg.rt, l, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_has_exprMkLit Ψ
  refine msMem_algRc_consume (R := R) (rc_le_add1 R l) hm
    fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  refine lkAlgRc_expr_mk_lit hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _)
    (ms_rcAdd1_eq R_loc cfg.R_env R l ▸ hSt) hl hmTZ fun r H' m' _ hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨.lit lit, (hres hr0).2⟩

theorem msMem_litType_ok {cfg Ψ H R A F d k l lit m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (hl : LiveLitIn H l lit)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lit_type" [i64, i64] [i64] (cfg.rt, l, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hLitTy
  dsimp only [lkLitTypeLiveSpec, lkCps]
  have hinv := msMem_to_liveHeapInv hm
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  have hFr0 : LkFreshRcOk H H [] := lkFreshRcOk_init hmTZ
  have hRepFresh : ∀ (roots : List (BitVec 64)) (r : BitVec 64) {H' : LkHeapMap} {m' : Mem 64},
      LkFreshRcOk H H' roots →
      (∀ p, (if r = 0#64 then (fun q => R_loc q + rcFull cfg.R_env R q)
             else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r) p =
            (R_loc p + rcFull cfg.R_env R p) + roots.count p) →
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F_rest) m' →
      MsStep cfg.R_env R H H' ∧
        SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' := by
    intro roots r H' m' hFrOk hEqR hm'
    have hle := lkFreshRcOk_to_heapLe hFrOk
    obtain ⟨hwf', hnd', hmpz', hmpzB', hrc', hLive'⟩ :=
      lkFreshRcOk_to_lkRcAcc hSt.1 hSt.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.1
        hSt.2.2.2.2.2.2.2 hFrOk
    have hEqFn : (fun p => (R_loc p + rcFull cfg.R_env R p) + roots.count p) =
        (if r = 0#64 then (fun q => R_loc q + rcFull cfg.R_env R q)
         else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r) := (funext hEqR).symm
    have hSt' : LkAlgRcState cfg.M H'
        (if r = 0#64 then (fun q => R_loc q + rcFull cfg.R_env R q)
         else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r) :=
      ⟨hwf', hnd', lkFreshRcOk_to_heapTcWf hSt.2.2.1 hFrOk, hmpz', hmpzB',
        lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFrOk, hEqFn ▸ hrc', hEqFn ▸ hLive'⟩
    exact hRep r H' m' hle.to_on hSt' hm'
  have mkPost : ∀ (tag : BitVec 32),
      ((∃ n, lit = .natVal n ∧ tag = 0#32) ∨ (∃ sbs, lit = .strVal sbs ∧ tag = 1#32)) →
      let bs := lkLitTypeBytes tag; let total := 32 + (bs.length + 1)
      ∃ (regs0 : List RegionEntry) (live0 : AllocMap) (rm0 : LkRtMeta) (R0 : Mem 64 → Prop),
        (MultiHeapInv cfg.rt regs0 live0 ⋆ lkRtMetaMem cfg.rt rm0 ⋆ R0) m ∧
        (∀ m1, MultiMayOom regs0 total →
          (MultiHeapInv cfg.rt regs0 live0 ⋆ lkRtMetaMem cfg.rt rm0 ⋆ R0) m1 → Q (0#64, ()) m1) ∧
        (∀ s regs1 capS m2, SameRegionsGeom regs0 regs1 → s ≠ 0#64 → s.toNat % 16 = 0 →
          isTaggedScalar s = false → total ≤ capS → capS = allocCap total → 16 ≤ capS →
          capS % 16 = 0 → s.toNat + capS < 2 ^ 64 → live0 s = none →
          (MultiHeapInv cfg.rt regs1 (live0.insert s capS) ⋆
           lkRtMetaMem cfg.rt { rm0 with liveObjs := (BitVec.ofNat 64 rm0.liveObjs + 1#64).toNat } ⋆
           LkHeapObj.atPtr s (lkFreshAsciiStrObj bs capS) ⋆ R0) m2 →
          lkCps lkNameMkStrExtSpec (cfg.rt, 1#64, s, ()) (fun (nm, ()) m3 =>
            if nm = 0#64 then Q (0#64, ()) m3
            else lkCps lkExprMkConstExtSpec (cfg.rt, nm, 1#64, ()) Q m3) m2) := by
    intro tag hlt; dsimp only
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_,
      fun s regs1 capS m2 hgeom hsNe hsAl hsNs hleCap _ _ _ hfit hnone hm2 => ?_⟩
    · obtain ⟨hst, hm'⟩ := hRepFresh [] 0#64 hFr0 (fun _ => by simp)
        (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      exact hQ 0#64 H m1 hst hm' (fun h => absurd rfl h)
    · let bs := lkLitTypeBytes tag
      let strObj := lkFreshAsciiStrObj bs capS
      have hpayWf : strObj.pay.Wf strObj.hdr capS := by
        dsimp only [strObj, lkFreshAsciiStrObj, LkObjPayload.Wf, lkMkStringHdr]
        exact ⟨rfl, Nat.succ_pos _, Nat.le_refl _, by simp, hleCap, by omega⟩
      have hm2' : (MultiHeapInv cfg.rt regs1 (live.insert s capS) ⋆
          lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr s strObj.hdr ⋆ strObj.pay.atPtr s capS ⋆ R0) m2 := by
        dsimp only [strObj, LkHeapObj.atPtr] at hm2 ⊢; fperm hm2
      obtain ⟨hHs, hm2Ext⟩ := hIns s capS regs1 m2 strObj.hdr strObj.pay hgeom hsNe hsAl hsNs
        (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide) hnone hpayWf rfl hm2'
      have hFrS : LkFreshRcOk H (H.insert s strObj) [s] :=
        lkFreshRcOk_alloc (eo := strObj)
          (by simpa [strObj, lkFreshAsciiStrObj, LkObjPayload.children] using hFr0)
          hHs hsNe hsNs rfl (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide)
          (fun _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      have hStrLive : LiveStrIn (H.insert s strObj) s bs :=
        ⟨hsNe, hsNs, by rcases hlt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide,
          Or.inl ⟨strObj, bs.length + 1, bs.length + 1, bs.length,
            by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
      have hFrS' : LkFreshRcOk H (H.insert s strObj) [1#64, s] :=
        lkFreshRcOk_add_scalar (Or.inr (by decide)) hFrS
      refine lkFresh_nameMkStr_step hFr hFrS' (pre := .anonymous) rfl hStrLive hm2Ext
        fun nm H1 m3 hres1 => ?_; dsimp only
      rcases hres1 with ⟨rfl, hFr1, hm3⟩ | ⟨hnm0, _, hFr1, hNm1, hm3⟩
      · rw [ite_eq_left rfl]
        obtain ⟨hst, hm'⟩ := hRepFresh [] 0#64 hFr1 (fun _ => by simp) hm3
        exact hQ 0#64 H1 m3 hst hm' (fun h => absurd rfl h)
      · rw [ite_eq_right hnm0]
        have hFr1' : LkFreshRcOk H H1 [nm, 1#64] := by
          rcases lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) hFr1 with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
            (fun r hr => h9 r (by
              rcases List.mem_cons.mp hr with rfl | hr
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hr with rfl | h
                · exact List.mem_cons_self
                · cases h)),
            addrs, hnd, hdom, fun q o hq h0 => ?_⟩
          simpa [List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            hrc q o hq h0
        refine lkFresh_exprMkConst_step hFr (lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFr1) hFr1'
          hNm1 (us := []) rfl (fun _ h => nomatch h) hm3 fun ty H2 m4 hres2 => ?_
        rcases hres2 with ⟨rfl, hFr2, hm4⟩ | ⟨hty0, _, hFr2, hTy2, _, hm4⟩
        · obtain ⟨hst, hm'⟩ := hRepFresh [] 0#64 hFr2 (fun _ => by simp) hm4
          exact hQ 0#64 H2 m4 hst hm' (fun h => absurd rfl h)
        · obtain ⟨hst, hm'⟩ := hRepFresh [ty] ty hFr2 (fun p => by
            rw [ite_eq_right hty0]; unfold rcAdd1; by_cases hp : p = ty
            · subst hp; simp
            · simp [hp, Ne.symm hp]) hm4
          exact hQ ty H2 m4 hst hm' fun _ => ⟨.const (.str .anonymous bs) [], hTy2⟩
  dsimp only [lkObjTagSpec]
  cases lit with
  | natVal n =>
    rcases hl with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    have htag0 : hdr.tag.setWidth 32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
    exact ⟨hdr, _, by fperm hmC, mkPost _ (Or.inl ⟨n, rfl, htag0⟩)⟩
  | strVal sbs =>
    rcases hl with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    have htag1 : hdr.tag.setWidth 32 = 1#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
    exact ⟨hdr, _, by fperm hmC, mkPost _ (Or.inr ⟨sbs, rfl, htag1⟩)⟩

theorem msMem_litEq_ok {cfg Ψ H R A F d k a lA b lB m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (ha : LiveLitIn H a lA) (hb : LiveLitIn H b lB)
    (hQ : ∀ r m', SfTcMemSafeInvAtMem cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lit_eq" [i64, i64, i64] [i32]
      (cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.litEq_has
  dsimp only [lkLitEqSpec]
  by_cases heq : a = b
  · rw [ite_eq_left heq]; exact hQ 1#32 m hm
  · rw [ite_eq_right heq]
    have hwf := msMem_to_heapWf hm; have hmpzB := msMem_to_mpzBound hm
    obtain ⟨mF, hmF, hAF, hm0⟩ := hm
    obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hpayWf, _, hmMH, hmR, _⟩ := ms_split_multiHeap hm0
    have hObjsM : (lkHeapObjsMem H addrs ⋆ (F0 ⋆ MultiHeapInv cfg.rt regs live)) m := by
      have h1 := sep_mono_r (fun _ h => h ▸ hmR) hmMH; fperm h1
    have hLit1 := lkHeapObjsMem_to_literalMemAt hdom hpayWf hObjsM ha
    have hLit2 := lkHeapObjsMem_to_literalMemAt hdom hpayWf hObjsM hb
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwf hpayWf hmpzB hObjsM
    have hmBack : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m := ⟨mF, hmF, hAF, hm0⟩
    cases lA <;> cases lB
    · rename_i n1 n2
      rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, hn1⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, hn2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_left ht1]
      dsimp only [lkNatBeqSpec]
      obtain ⟨Rnp, hRnp⟩ := hNC.1 np1 np2 n1 n2 hn1 hn2
      exact ⟨n1, n2, Rnp, hRnp, by by_cases hne : n1 = n2 <;> simp [hne, hQ _ m hmBack]⟩
    · rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]; exact hQ 0#32 m hmBack
    · rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]; exact hQ 0#32 m hmBack
    · rename_i s1 s2
      rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, hs1⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, hs2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_right (by rw [ht1]; decide)]
      dsimp only [lkStringEqSpec]
      by_cases hsp : sp1 = sp2
      · rw [ite_eq_left hsp]; exact hQ 1#32 m hmBack
      · rw [ite_eq_right hsp]
        exact ⟨s1, s2, hs1, hs2, hQ _ m hmBack⟩

theorem msMem_mkDontCare_ok {cfg Ψ H R A F d k m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_mk_dont_care" [i64] [i64] (cfg.rt, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkDontCare
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  refine lkAlgRc_tc_mk_dont_care hFr hSt hmTZ fun r H' m' hle hSt' hm' hres =>
    let ⟨hst, hm'⟩ := hRep r H' m' hle.to_on hSt' hm'
    hQ r H' m' hst hm' fun hr0 => ⟨_, (hres hr0).1⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 SfMemSafeAccelErrZeroOk
#assert_std3 SfTcMemSafeInvAtMemClosed
#assert_std3 sfTcMemSafeInvAtMemClosed_of_plain
#assert_std3 msMem_accelDispatch_plain_ok
#assert_std3 msMem_accelDispatch_ok
#assert_std3 msMem_hasLooseBvars_ok
#assert_std3 msMem_hasFvar_ok
#assert_std3 msMem_binderInfo_ok
#assert_std3 msMem_exprEqv_ok
#assert_std3 msMem_getAppFn_ok
#assert_std3 msMem_getAppNumArgs_ok
#assert_std3 msMem_normZero_ok
#assert_std3 msMem_levelEquiv_ok
#assert_std3 msMem_levelListEquiv_ok
#assert_std3 msMem_checkLevel_ok
#assert_std3 msMem_levelMkSucc_ok
#assert_std3 msMem_levelMkIMax_ok
#assert_std3 msMem_exprMkSort_ok
#assert_std3 msMem_exprMkApp_ok
#assert_std3 msMem_exprMkConst_ok
#assert_std3 msMem_exprMkBVar_ok
#assert_std3 msMem_exprMkLam_ok
#assert_std3 msMem_exprMkProj_ok
#assert_std3 msMem_litMkNat_ok
#assert_std3 msMem_exprMkLit_ok
#assert_std3 msMem_litType_ok
#assert_std3 msMem_litEq_ok
#assert_std3 msMem_mkDontCare_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3a
