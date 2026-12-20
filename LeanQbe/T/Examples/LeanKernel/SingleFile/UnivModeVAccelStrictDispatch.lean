/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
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
# Wave-E6 Strict Self-Closed Mode-V `lk_tc_accel_dispatch`
(`SingleFile/UnivModeVAccelStrictDispatch`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) self-closed Mode-V
(`cfg.base.hooks ≠ 0#64` AND Plain `cfg.base.hooks = 0#64`) discharge of real compiled
`lk_tc_accel_dispatch`:

1. **`sfStrict_accel_modeV_selfClosed_spec`**: discharges `lkTcAccelDispatchSpec Ψ` directly on
   `SfStrictTcInvHAt`, preserving **FULL `SfStrictTcInvHAt`** (`lkNameGenMem (st+24) ngPfx ngIdx`
   + `LiveNameIn H' ngPfx pfxNm` + `Fr.headPin` intact, **ZERO downgrade to `SfUnifiedTcInvAt`**!).
2. **`sfStrict_accel_modeV_selfClosed_full_sound`** & **`sfStrict_accel_modeV_selfClosed_sound`**:
   real compiled `lk_tc_accel_dispatch` directly inside `sfFullCompiledTcEnv Ψ` AND closed `725`-fn
   **`sfMasterTcCbClosedEnv ro Ψ`** (`0` mocks, `0` `Env.override`) returning FULL
   **`SfStrictTcInvHAt`**!
3. **`sfStrict_accel_modeV_selfClosed_invH_sound`**: existential-`R` **`SfStrictTcInvH`** companion
   directly inside closed `725`-fn **`sfMasterTcCbClosedEnv ro Ψ`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictDispatch

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upCell64_det)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec (lkAccelHooksMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag SpecMono region_split_r)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp (lkTcAccelDispatchSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (denVOfHC)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState (liveExpr_ptr_props)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcFull rcSupp liveFootprint_reach heapReach_of_heapLeOn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion lkExtFramed_union)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (SfAssemblyFrame sfAssemblyCore_compiledCalleeEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
  (sfFullCompiledTcEnv sfAssemblyCore_lift_full)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
  (sfMasterTcCbClosedEnv sfMasterBotRemEnv sfFullCompiledTcEnv_sub_master)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic (sfStrict_setErr_ext_spec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVAccelStrictDispatch leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)

private theorem headPin_eq_dyn {tc st head numIdx pool defSafety er lpP recD maxRecD fl err pad
    d1 d2 dn hooks natMax} {headPin : Option (BitVec 64)} {Rrest : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkTypeCheckerMem tc st head numIdx pool defSafety er lpP recD maxRecD fl err pad
      d1 d2 dn hooks natMax ⋆ Rrest) m)
    (hp : ∀ h, headPin = some h → ∃ R0, (cell64 (tc + 8#64) h ⋆ R0) m) :
    ∀ h, headPin = some h → h = head := by
  intro h hh
  obtain ⟨R0, hR0⟩ := hp h hh
  unfold lkTypeCheckerMem lkLocalCtxMem at hm
  exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 (by fperm hm)))

private theorem headPin_from_eq {tc st head numIdx pool defSafety er lpP recD maxRecD fl err pad
    d1 d2 dn hooks natMax} {headPin : Option (BitVec 64)} {Rrest : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkTypeCheckerMem tc st head numIdx pool defSafety er lpP recD maxRecD fl err pad
      d1 d2 dn hooks natMax ⋆ Rrest) m)
    (hEq : ∀ h, headPin = some h → h = head) :
    ∀ h, headPin = some h → ∃ R0, (cell64 (tc + 8#64) h ⋆ R0) m := by
  intro h hh
  rw [hEq h hh]
  unfold lkTypeCheckerMem lkLocalCtxMem at hm
  exact ⟨_, by fperm hm⟩

public section

/-! ## 1. Self-Closed `lkTcAccelDispatchSpec` on `SfStrictTcInvHAt` (Plain + Live Mode-V!) -/

/-- **Self-Closed Mode-V Accel Spec (`sfStrict_accel_modeV_selfClosed_spec`):**
discharges real compiled `lkTcAccelDispatchSpec Ψ` for BOTH Plain (`cfg.base.hooks = 0#64`) AND
Live Mode-V (`cfg.base.hooks ≠ 0#64`) callbacks satisfying `SfStrictModeVAccelSound cfg Ψ`,
returning **FULL `SfStrictTcInvHAt`** (`lkNameGenMem (st+24)` + `LiveNameIn H' ngPfx pfxNm` +
`Fr.headPin` intact, ZERO downgrade to `SfUnifiedTcInvAt`!)! -/
theorem sfStrict_accel_modeV_selfClosed_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k e e' Aty m}
    {Q : Post t1} (hv : okV lps) (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') :
    lkTcAccelDispatchSpec Ψ (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  have hm0 := hm
  obtain ⟨eE, he, hlcE, hcohE, htrE⟩ := hd
  have hdOrig : denVOfHC InBound bud env oc lkenv lps v H Δ e e' := ⟨eE, he, hlcE, hcohE, htrE⟩
  rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head :=
    headPin_eq_dyn (by fperm hmem) hp
  dsimp only [lkTcAccelDispatchSpec]
  refine ⟨cfg.base.hooks, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hh0 : cfg.base.hooks = 0#64
  · rw [ite_eq_left hh0]
    exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
      fun h => absurd rfl h
  · rw [ite_eq_right hh0]
    have hHsep : (SfUnifiedHooksMem cfg Ψ ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
         lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
         Fr.tcFr.mem)) m := by fperm hmem
    obtain ⟨mH, mR, huH, hdH, hH, hmR⟩ := sep_iff.mp hHsep
    rcases hH with ⟨h0, _⟩ | ⟨_, cb, cbCtx, inHook, wpMode, hits, misses, rej, hHmem, hUSound⟩
    · exact absurd h0 hh0
    have hmHook : (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
         lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
         Fr.tcFr.mem)) m :=
      sep_iff.mpr ⟨mH, mR, huH, hdH, hHmem, hmR⟩
    have mkRej : ∀ m',
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
         lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
         Fr.tcFr.mem)) m' →
        Q (0#64, ()) m' := fun m' hm' =>
      hQ 0#64 H m' (LkHeapLeOn.refl _ H)
        (by rw [ite_eq_left rfl]
            have h1 := sep_mono (P' := SfUnifiedHooksMem cfg Ψ) (fun _ hx =>
              Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej + 1#64, hx, hUSound⟩) hm'
            exact ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcs, hfl, hcompat,
              hndV, hch, hlp, hrlp, hng, by fperm h1⟩,
              headPin_from_eq (by fperm h1) hHeadEq⟩)
        fun h => absurd rfl h
    refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, _, hmHook, ?_⟩
    by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
    · rw [ite_eq_left hdis]
      exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
        fun h => absurd rfl h
    · rw [ite_eq_right hdis]
      have hcb0 : cb ≠ 0#64 := fun h => hdis (Or.inl h)
      have hwp0 : wpMode ≠ 0#32 := fun h => hdis (Or.inr (Or.inl h))
      have hin0 : inHook = 0#32 := Decidable.of_not_not fun h => hdis (Or.inr (Or.inr h))
      have heP := liveExpr_ptr_props he
      rw [ite_eq_right (fun h => h.elim heP.1 fun hs => by rw [heP.2.1] at hs; cases hs)]
      obtain ⟨eHdr, eData, Re, hmED, _⟩ :=
        liveExprIn_to_exprHash hinv he (Q := fun _ _ => True) (X := fun _ _ _ _ => False) trivial
      refine ⟨eHdr, _, by fperm hmED, ?_⟩
      by_cases htag5 : eHdr.tag ≠ 5#8
      · rw [ite_eq_left htag5]; exact mkRej
      · rw [ite_eq_right htag5]
        refine ⟨eData, ⟨Re, hmED⟩, ?_⟩
        by_cases hgr : lkDataIsGround eData = false
        · rw [ite_eq_left hgr]; exact mkRej
        · rw [ite_eq_right hgr]
          refine ⟨cfg.base.st, cfg.base.rt, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
          let Fmal : Mem 64 → Prop :=
            lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
              cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
              dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
            cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
            cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
            lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
            cs.mem cfg.base.st ⋆
            cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
            lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Fr.tcFr.mem
          refine lkTwoZoneExt_malloc_buf (by dsimp only [Fmal]; fperm hmHook :
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
               (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ Fmal) m) fun raw m1 hres => ?_
          dsimp only
          rcases hres with ⟨rfl, hm1⟩ |
            ⟨capRaw, hrawNe, _, h96le, _, _, _, _, hrawExtNone, _, hm1⟩
          · rw [ite_eq_left rfl]
            have hH' := sep_mono (P' := SfUnifiedHooksMem cfg Ψ) (fun _ hx =>
              Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej, hx, hUSound⟩)
              (by dsimp only [Fmal] at hm1; fperm hm1 :
                (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ _) m1)
            have hm1Inv : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m1 :=
              ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcs, hfl, hcompat,
                hndV, hch, hlp, hrlp, hng, by fperm hH'⟩,
               headPin_from_eq (by fperm hH') hHeadEq⟩
            exact sfStrict_setErr_ext_spec (Q := fun () m => Q (0#64, ()) m) hm1Inv (Or.inl rfl)
              (Or.inl rfl) (Or.inl rfl) fun H' m2 hext hm2 =>
                hQ 0#64 H' m2 hext.1.to_on (by rw [ite_eq_left rfl]; exact hm2)
                  fun h => absurd rfl h
          · rw [ite_eq_right hrawNe]
            have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
            have hspRaw := region_split_r (p := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
              (by omega) (by omega)
              (by fperm hm1 :
                (region raw capRaw ⋆
                 (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                   ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ Fmal)) m1)
            let FrEnv : Mem 64 → Prop :=
              region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
              LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
              lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
                cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
                dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
              cs.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Fr.tcFr.mem
            have hEsep :
                (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                 FrEnv) m1 := by
              dsimp only [Fmal] at hspRaw; dsimp only [FrEnv]; fperm hspRaw
            obtain ⟨mE, mRE, huE, hdE, ⟨⟨henvNe, eE', cE, lE, tE, ver, uE, qi, tl, sl,
              hqi, htl, hsl, hcne, h1E, h2E, hmE⟩, hUpVer, hPowE⟩, hmRE⟩ := sep_iff.mp hEsep
            have hveq : ver = cfg.base.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
            have hE' : (cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆
                (lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
                 cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
                 (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) mE := by fperm hmE
            have hComb := sep_iff.mpr ⟨mE, mRE, huE, hdE, hE', hmRE⟩
            let R1 : Mem 64 → Prop :=
              lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
              cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
              cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
              cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
              cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
              lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
              cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
              cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
              cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
              (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl) ⋆
              region (raw + 96#64) (capRaw - 96) ⋆
              LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
              lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Fr.tcFr.mem
            refine ⟨cfg.base.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
            refine ⟨cfg.base.envVer, by
              dsimp only [FrEnv, R1] at hComb ⊢; unfold lkTypeCheckerMem at hComb; fperm hComb,
              fun m2 hm2 => ?_⟩
            have hm2Core : SfStrictModeVCoreInv cfg fvSt H R Fr.tcFr.allocs Fr.headPin
                ngPfx ngIdx pfxNm Δ lps k raw capRaw
                (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                 TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64
                   0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
                 region (raw + 96#64) (capRaw - 96) ⋆ Fr.tcFr.mem) m2 := by
              have h2 : ((cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆
                  (lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
                   cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
                   (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) ⋆
                  (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64
                     0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
                   region (raw + 96#64) (capRaw - 96) ⋆
                   LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                     ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
                   lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
                     cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
                     dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
                   cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
                   cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
                   lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
                   cs.mem cfg.base.st ⋆
                   cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
                   lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                   Fr.tcFr.mem)) m2 := by
                dsimp only [R1] at hm2; unfold lkTypeCheckerMem; fperm hm2
              have hEnvBack := sep_mono
                (P' := lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv)
                (fun mx hx => ⟨⟨henvNe, eE', cE, lE, tE, cfg.base.envVer, uE, qi, tl, sl,
                  hqi, htl, hsl, hcne, h1E, h2E, by fperm hx⟩, ⟨_, hx⟩,
                  fun cap0 Rc0 hcap0 hc0 => by
                    have hcapE : cap0 = cE := by
                      unfold lkEnvStructMem at hx
                      exact Option.some.inj ((loadVal_cell64 hcap0).symm.trans
                        (loadVal_cell64 (by fperm hx)))
                    subst hcapE
                    exact hPowE cap0 _ (by unfold lkEnvStructMem at hmE; fperm hmE) hc0⟩) h2
              exact ⟨dyn, cs, R_pin, hrawExtNone, hdisjA, hSt, hcs, hfl, hcompat, hndV, hch, hlp,
                hrlp, hng, hHeadEq, by fperm hEnvBack⟩
            refine hModeV fvSt H R Fr.tcFr.allocs Fr.headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty
              cb cbCtx inHook wpMode hits misses rej dyn.fl capRaw Fr.tcFr.mem m2 _ hv hFr hdOrig
              heT hcb0 hwp0 hin0 hrawNe h96le hfl hm2Core
              fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
                fuelN cenv' cver' m3 hle' hflN hErrR hOkR
                ⟨dyn', cs', R_pin', hrawNone', hdisj', hSt', hcs', _, hcompat', hndV', hch',
                 hlp', hrlp', hng', hpin', hm3⟩ => ?_
            let R3 : Mem 64 → Prop :=
              LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                ((allocMapUnion cs'.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
              cell64 cfg.base.tc cfg.base.st ⋆
              lkLocalCtxMem (cfg.base.tc + 8#64) dyn'.head dyn'.numIdx cfg.base.pool ⋆
              cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
              cell (t := i32) (cfg.base.tc + 36#64) dyn'.er ⋆
              cell64 (cfg.base.tc + 40#64) dyn'.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn'.recD ⋆
              cell64 (cfg.base.tc + 56#64) dyn'.maxRecD ⋆
              lkKernelDiagMem (cfg.base.tc + 72#64) dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn ⋆
              cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
              cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
              cs'.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
              lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
              region (raw + 96#64) (capRaw - 96) ⋆ Fr.tcFr.mem
            refine ⟨dyn'.fl, fuelN, werr, ew', wcE, wcC, wcL, dcE, dcC, dcL, cenv', cver', uc',
              pi', cpi', R3, by unfold lkTypeCheckerMem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
            let FrM4 : Mem 64 → Prop :=
              lkTypeCheckerMem cfg.base.tc cfg.base.st dyn'.head dyn'.numIdx cfg.base.pool
                cfg.base.defSafety dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD fuelN dyn'.err dyn'.pad
                dyn'.d1 dyn'.d2 dyn'.dn cfg.base.hooks cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
              lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
              (cs'.mem cfg.base.st ⋆ Fr.tcFr.mem)
            have hm4Mrg :
                (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                   ((allocMapUnion cs'.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
                 region raw capRaw ⋆ FrM4) m4 := by
              have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
                  (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                    ((allocMapUnion cs'.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ FrM4)) m4 := by
                dsimp only [FrM4, R3] at hm4 ⊢; unfold lkTypeCheckerMem; fperm hm4
              rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                (by omega) (by omega)] at hsp4; fperm hsp4
            have hEraseEq : ((allocMapUnion cs'.bufLive Fr.tcFr.allocs).insert raw capRaw).erase raw
                = allocMapUnion cs'.bufLive Fr.tcFr.allocs := by
              funext q; by_cases hq : q = raw
              · subst hq; simp [AllocMap.erase, hrawNone']
              · simp [AllocMap.erase, AllocMap.insert, hq]
            refine lkTwoZoneExt_free_buf hrawNe (by omega) (AllocMap.insert_self _ _ _)
              (by rw [hEraseEq]
                  exact lkExtFramed_sep_right (lkExtFramed_union (sfUnifiedCachesWf_extFramed hcs')
                    hFr))
              hm4Mrg fun m5 hm5 => ?_
            rw [hEraseEq] at hm5
            have hH5 := sep_mono (P' := SfUnifiedHooksMem cfg Ψ) (fun _ hx =>
              Or.inr ⟨hh0, cb', cbCtx', ih', wm', hi', mi', rj', hx, hUSound⟩)
              (by dsimp only [FrM4] at hm5; fperm hm5 :
                (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ _) m5)
            have hm5Inv : SfStrictTcInvHAt cfg Ψ fvSt H'
                (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) Fr Δ lps k m5 :=
              ⟨⟨hFr, { dyn' with fl := fuelN }, cs', R_pin', ngPfx, ngIdx, pfxNm, hdisj', hSt',
                hcs', hflN, hcompat', hndV', hch', hlp', hrlp', hng', by fperm hH5⟩,
               headPin_from_eq (by fperm hH5) hpin'⟩
            dsimp only; by_cases hw0 : werr ≠ 0#32
            · rw [ite_eq_left hw0, ite_eq_right (by rw [hErrR hw0]; decide)]
              have hcondF : ¬ (werr = 0#32 ∧ r ≠ 0#64) := fun hc => hw0 hc.1
              rw [ite_eq_right hcondF] at hm5Inv
              have hfpRc : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) :=
                liveFootprint_reach hSt.2.1 fun q hq =>
                  hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
              exact sfStrict_setErr_ext_spec (Q := fun () m => Q (0#64, ()) m) hm5Inv (Or.inl rfl)
                (Or.inl rfl) (Or.inl rfl) fun H6 m6 he6 hm6 =>
                  hQ 0#64 H6 m6 (hle'.trans (he6.1.to_on.anti (heapReach_of_heapLeOn hfpRc hle'
                    fun _ hp0 => TwoZoneReach.root hp0)))
                    (by rw [ite_eq_left rfl]; exact hm6) fun h => absurd rfl h
            · rw [ite_eq_right hw0]
              have hwEq : werr = 0#32 := Decidable.of_not_not hw0
              have hRmatch : (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) =
                  (if r = 0#64 then R else rcAdd1 R r) := by
                by_cases hr0 : r = 0#64
                · rw [ite_eq_left hr0, ite_eq_right (by simp [hr0])]
                · rw [ite_eq_right hr0, ite_eq_left ⟨hwEq, hr0⟩]
              rw [hRmatch] at hm5Inv
              exact hQ r H' m5 hle' hm5Inv fun hr0 => hOkR hwEq hr0

/-! ## 2. Self-Closed Mode-V `lk_tc_accel_dispatch` in Closed `725`-Fn `sfMasterTcCbClosedEnv` -/

/-- **Self-Closed Mode-V Accel in `sfFullCompiledTcEnv Ψ` (`SfStrictTcInvHAt → SfStrictTcInvHAt`):**
executes real compiled `lk_tc_accel_dispatch` (Plain `hooks = 0#64` AND Live Mode-V
`hooks ≠ 0#64`) directly inside `sfFullCompiledTcEnv Ψ`, returning FULL `SfStrictTcInvHAt`
(`lkNameGenMem (st+24)` + `Fr.headPin` intact, `0` mocks, `0` `Env.override`)! -/
theorem sfStrict_accel_modeV_selfClosed_full_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k e e' Aty m}
    {Q : Post t1} (hv : okV lps) (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
  sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _
    (sfStrict_accel_modeV_selfClosed_spec hv hModeV hm hd heT hQ)

/-- **Self-Closed Mode-V Accel directly in `725`-Fn `sfMasterTcCbClosedEnv ro Ψ`
(`SfStrictTcInvHAt → SfStrictTcInvHAt`!):** real compiled `lk_tc_accel_dispatch` when
`cfg.base.hooks ≠ 0#64` (and Plain `hooks = 0#64`) returning FULL `SfStrictTcInvHAt`
(`lkNameGenMem (st+24)` + `Fr.headPin` intact, ZERO downgrade to `SfUnifiedTcInvAt`, `0` mocks,
`0` `Env.override`)! -/
theorem sfStrict_accel_modeV_selfClosed_sound {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post t1}
    (hv : okV lps) (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') :
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
  sfFullCompiledTcEnv_sub_master ro Ψ hΨM sfMasterBotRemEnv _ _ _ _ _ _ _
    (sfStrict_accel_modeV_selfClosed_full_sound hv hModeV hm hd heT hQ)

/-- **Existential-`R` `SfStrictTcInvH` Self-Closed Mode-V Accel directly in `725`-Fn
`sfMasterTcCbClosedEnv ro Ψ`:** real compiled `lk_tc_accel_dispatch` returning FULL
`SfStrictTcInvH` (`lkNameGenMem (st+24)` + `Fr.headPin` intact, `0` mocks)! -/
theorem sfStrict_accel_modeV_selfClosed_invH_sound {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {H Fr Δ lps k e e' Aty m} {Q : Post t1}
    (hv : okV lps) (hModeV : SfStrictModeVAccelSound cfg Ψ)
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') :
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat⟩ := hm
  exact sfStrict_accel_modeV_selfClosed_sound hΨM hv hModeV hat hd heT
    fun ar H' m' _ hat' hres => hQ ar H' m' hat'.to_invH hres

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfStrict_accel_modeV_selfClosed_spec
#assert_std3 sfStrict_accel_modeV_selfClosed_full_sound
#assert_std3 sfStrict_accel_modeV_selfClosed_sound
#assert_std3 sfStrict_accel_modeV_selfClosed_invH_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictDispatch
