/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unified Zero-Mock `LkTwoZoneExtInv`-Backed `TcLowerCicInv` Env Discharge (`UnivTcCicEnvWp`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) top-level module completing ALL `11`
structural invariants (`UnivTcCicEnvWpInv`) and ALL `23`
`Env` / `State` / `HashMap` / `PSet` / `LocalCtx` / `AccelHook` / `LitType` extern discharges
(Externs 1–13 & 19–21 in `UnivTcCicEnvWpState`; Externs 14–18 in `UnivTcCicEnvWpCache`;
Externs 22–23 and master bundle `SfTcLowerCicEnvBundle` proved here):

1. **AccelHook Extern (`22`, `[P0-2]`, `[P0-4]`)**: `sf_accel_sound` (Plain `hooks = 0` AND Live
   Mode-V `hooks ≠ 0` with explicit `AllocMap.insert cs.bufLive raw capRaw` + owned-return
   `LkDecOomSafeOnExt` witness!).
2. **Delta-Unfold Extern (`23`, `[P0-1]`, `[P0-4]`, `[P1-3]`)**: `sf_unfoldDef_sound` (BOTH
   `lk_tc_unfold_definition` AND `lk_sf_tc_unfold_definition`, zero global `∀ res` `hDisc`,
   zero `hEnvPow` hyp, real `lkExprMkAppExtSpec` + `lkExprInstantiateLParamsExtSpec` +
   `lkDecExtCoreSpec`!).
3. **Master Bundle (`SfTcLowerCicEnvBundle` + `sfTcLowerCicEnvBundle_of_env`)**: bundles all
   `11` structural invariants and all `23` extern proofs (`34` fields total), unified with
   `SF-2a1` via `sfTcCicInvAt_to_univTcZoneInv` (`[P0-5]`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCache
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWp leaked arch imports: {arch.toList}"

public section

/-! ## 1. AccelHook Extern (`22`, Plain + Live Mode-V, `[P0-2]`, `[P0-4]`) -/

private theorem heapReach_to_domE0 {H H' : LkHeapMap} {E : BitVec 64 → Prop}
    (hle : H ⊆_heap H') :
    ∀ {p o}, HeapReach H E p → H p = some o →
      HeapReach H' (fun q => E q ∧ ∃ o0, H q = some o0) p := by
  intro p o hp hHo
  induction hp generalizing o with
  | root hE => exact TwoZoneReach.root ⟨hE, o, hHo⟩
  | @step q1 q2 _ hedge ih =>
    have hq1 : ∃ o1, H q1 = some o1 := by
      rcases hedge with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _⟩ | ⟨_, hp, _⟩⟩, _⟩ |
          ⟨_, ⟨_, _, ⟨o1, _, ho1, _⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
      · exact ⟨o1, ho1⟩
      · cases hp
      · exact ⟨o1, ho1⟩
      · cases hp
    obtain ⟨o1, ho1⟩ := hq1
    exact .step (ih ho1) (twoZoneEdge_mono hle hedge)

private theorem sf_accel_sound_spec {cfg env lkenv Ψ fvSt H Δ lps k e eE e' A m} {Q : Post [i64]}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ar H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (ar ≠ 0#64 →
        (∃ r', denVOf env lkenv lps (LiveExprIn H') Δ ar r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) ∧
        (∀ (E : BitVec 64 → Prop) (Qd : Post [i32]),
          (∀ r' H2 m2, LkHeapLeOn (HeapReach H E) H H2 →
            SfTcCicInvAt cfg env lkenv Ψ fvSt H2 Δ lps k m2 → Qd (r', ()) m2) →
          lkDecExtCoreSpec (cfg.rt, ar, ()) m' Qd (fun _ _ _ _ => False))) →
      Q (ar, ()) m') :
    lkTcAccelDispatchSpec Ψ (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
  have hm0 : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m :=
    ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
  dsimp only [lkTcAccelDispatchSpec]
  refine ⟨cfg.hooks, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hh0 : cfg.hooks = 0#64
  · rw [ite_eq_left hh0]; exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
  · rw [ite_eq_right hh0]
    have hHsep : (SfHooksMem cfg env lkenv Ψ ⋆
        (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
         region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ R)) m := by fperm hmem
    obtain ⟨mH, mR, huH, hdH, hH, hmR⟩ := sep_iff.mp hHsep
    rcases hH with ⟨h0, _⟩ | ⟨_, cb, cbCtx, inHook, wpMode, hits, misses, rej, hHmem, hSound⟩
    · exact absurd h0 hh0
    have hmHook : (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆
        (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
         region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ R)) m :=
      sep_iff.mpr ⟨mH, mR, huH, hdH, hHmem, hmR⟩
    have mkRej : ∀ m', (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆
        (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
         region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ R)) m' → Q (0#64, ()) m' := fun m' hm' =>
      hQ 0#64 H m' (LkHeapLe.refl H) ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch,
        hlp, by
          have h1 := sep_mono (P' := SfHooksMem cfg env lkenv Ψ) (fun _ hx =>
            Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej + 1#64, hx, hSound⟩) hm'
          fperm h1⟩ fun h => absurd rfl h
    refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, _, hmHook, ?_⟩
    by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
    · rw [ite_eq_left hdis]; exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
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
          refine ⟨cfg.st, cfg.rt, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
          let Fmal : Mem 64 → Prop :=
            lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
              dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
              cfg.natMax ⋆
            cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
            cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
            cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
            lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
            lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R
          refine lkTwoZoneExt_malloc_buf (by dsimp only [Fmal]; fperm hmHook :
            (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆ Fmal) m) fun raw m1 hres => ?_
          dsimp only
          rcases hres with ⟨rfl, hm1⟩ |
            ⟨capRaw, hrawNe, _, h96le, _, _, _, hfitRaw, hrawExtNone, _, hm1⟩
          · rw [ite_eq_left rfl]
            have hm1Inv : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m1 := by
              have hH' := sep_mono (P' := SfHooksMem cfg env lkenv Ψ) (fun _ hx =>
                Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej, hx, hSound⟩)
                (by dsimp only [Fmal] at hm1; fperm hm1 :
                  (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ _) m1)
              exact ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, by fperm hH'⟩
            exact sf_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm1Inv (Or.inl rfl) (Or.inl rfl)
              (Or.inl rfl) fun H' m2 hle hm2 => hQ 0#64 H' m2 hle hm2 fun h => absurd rfl h
          · rw [ite_eq_right hrawNe]
            have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
            have hspRaw := region_split_r (p := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
              (by omega) (by omega)
              (by fperm hm1 :
                (region raw capRaw ⋆
                 (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (cs.bufLive.insert raw capRaw) ⋆
                  Fmal)) m1)
            let FrEnv : Mem 64 → Prop :=
              region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
              LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (cs.bufLive.insert raw capRaw) ⋆
              lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
              cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R
            have hEsep : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ FrEnv) m1 := by
              dsimp only [Fmal] at hspRaw; dsimp only [FrEnv]; fperm hspRaw
            obtain ⟨mE, mRE, huE, hdE, ⟨⟨henvNe, eE', cE, lE, tE, ver, uE, qi, tl, sl,
              hqi, htl, hsl, hcne, h1E, h2E, hmE⟩, hUpVer, hPowE⟩, hmRE⟩ := sep_iff.mp hEsep
            have hveq : ver = cfg.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
            have hE' : (cell64 (cfg.envP + 40#64) cfg.envVer ⋆
                (lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆
                 cell64 (cfg.envP + 56#64) uE ⋆
                 (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) mE := by fperm hmE
            have hComb := sep_iff.mpr ⟨mE, mRE, huE, hdE, hE', hmRE⟩
            let R1 : Mem 64 → Prop :=
              lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
              cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
              cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
              cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
              cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
              lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
              cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
              cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆
              cell64 (cfg.envP + 56#64) uE ⋆
              (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl) ⋆
              region (raw + 96#64) (capRaw - 96) ⋆
              LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (cs.bufLive.insert raw capRaw) ⋆
              lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R
            refine ⟨cfg.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
            refine ⟨cfg.envVer, by
              dsimp only [FrEnv, R1] at hComb ⊢; unfold lkTypeCheckerMem at hComb; fperm hComb,
              fun m2 hm2 => ?_⟩
            have hm2Core : SfTcCoreInv cfg env lkenv fvSt H Δ lps k raw capRaw
                (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                 TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
                   dyn.fl 0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
                 region (raw + 96#64) (capRaw - 96) ⋆ R) m2 := by
              have hEnvBack : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                  (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
                    dyn.fl 0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
                   region (raw + 96#64) (capRaw - 96) ⋆
                   LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (cs.bufLive.insert raw capRaw) ⋆
                   lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                     dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                     cfg.hooks cfg.natMax ⋆
                   cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                   cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                   cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                   lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R)) m2 := by
                have h2 : ((cell64 (cfg.envP + 40#64) cfg.envVer ⋆
                    (lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆
                     cell64 (cfg.envP + 56#64) uE ⋆
                     (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) ⋆
                    (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
                      dyn.fl 0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
                     region (raw + 96#64) (capRaw - 96) ⋆
                     LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (cs.bufLive.insert raw capRaw) ⋆
                     lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
                       dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2
                       dyn.dn cfg.hooks cfg.natMax ⋆
                     cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                     cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                     cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                     lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R)) m2 := by
                  dsimp only [R1] at hm2; unfold lkTypeCheckerMem; fperm hm2
                refine sep_mono (P' := lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv)
                  (fun mx hx => ⟨⟨henvNe, eE', cE, lE, tE, cfg.envVer, uE, qi, tl, sl,
                    hqi, htl, hsl, hcne, h1E, h2E, by fperm hx⟩, ⟨_, hx⟩,
                    fun cap0 Rc0 hcap0 hc0 => by
                      have hcapE : cap0 = cE := by
                        unfold lkEnvStructMem at hx
                        exact Option.some.inj ((loadVal_cell64 hcap0).symm.trans
                          (loadVal_cell64 (by fperm hx)))
                      subst hcapE
                      exact hPowE cap0 _ (by unfold lkEnvStructMem at hmE; fperm hmE) hc0⟩) h2
              exact ⟨dyn, cs, hrawExtNone, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp,
                by fperm hEnvBack⟩
            refine hSound fvSt H Δ lps k raw e eE e' A cb cbCtx inHook wpMode hits misses rej
              dyn.fl capRaw R m2 _ he htr heT hcb0 hwp0 hin0 hrawNe h96le hfl hm2Core
              fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
                fuelN cenv' cver' m3 hle' hflN hErrR hOkR
                ⟨dyn', cs', hrawNone', htc', hcs0', hcs', hwf', hnd', hch', hlp', hDec', hm3⟩ => ?_
            let R3 : Mem 64 → Prop :=
              LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (cs'.bufLive.insert raw capRaw) ⋆
              cell64 cfg.tc cfg.st ⋆
              lkLocalCtxMem (cfg.tc + 8#64) dyn'.head dyn'.numIdx cfg.pool ⋆
              cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
              cell (t := i32) (cfg.tc + 36#64) dyn'.er ⋆
              cell64 (cfg.tc + 40#64) dyn'.lpP ⋆ cell64 (cfg.tc + 48#64) dyn'.recD ⋆
              cell64 (cfg.tc + 56#64) dyn'.maxRecD ⋆
              lkKernelDiagMem (cfg.tc + 72#64) dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn ⋆
              cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs'.mem cfg.st ⋆
              cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆
              lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
              region (raw + 96#64) (capRaw - 96) ⋆ R
            refine ⟨dyn'.fl, fuelN, werr, ew', wcE, wcC, wcL, dcE, dcC, dcL, cenv', cver', uc',
              pi', cpi', R3, by unfold lkTypeCheckerMem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
            let FrM4 : Mem 64 → Prop :=
              lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety dyn'.er
                dyn'.lpP dyn'.recD dyn'.maxRecD fuelN dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
                cfg.hooks cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
              cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆
              lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ R ⋆ cs'.mem cfg.st
            have hm4Mrg :
                (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (cs'.bufLive.insert raw capRaw) ⋆
                 region raw capRaw ⋆ FrM4) m4 := by
              have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
                  (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (cs'.bufLive.insert raw capRaw) ⋆
                   FrM4)) m4 := by
                dsimp only [FrM4, R3] at hm4 ⊢; unfold lkTypeCheckerMem; fperm hm4
              rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                (by omega) (by omega)] at hsp4; fperm hsp4
            have hEraseEq : (cs'.bufLive.insert raw capRaw).erase raw = cs'.bufLive := by
              funext q; by_cases hq : q = raw
              · subst hq; simp [AllocMap.erase, hrawNone']
              · simp [AllocMap.erase, AllocMap.insert, hq]
            refine lkTwoZoneExt_free_buf hrawNe (by omega) (AllocMap.insert_self _ _ _)
              (by rw [hEraseEq]; exact lkExtFramed_sep_right (sfTcCaches_extFramed hcs'))
              hm4Mrg fun m5 hm5 => ?_
            rw [hEraseEq] at hm5
            have hm5Inv : SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m5 := by
              have hH5 := sep_mono (P' := SfHooksMem cfg env lkenv Ψ) (fun _ hx =>
                Or.inr ⟨hh0, cb', cbCtx', ih', wm', hi', mi', rj', hx, hSound⟩)
                (by dsimp only [FrM4] at hm5; fperm hm5 :
                  (lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ _) m5)
              exact ⟨R, { dyn' with fl := fuelN }, cs', htc', hcs0', hcs', hflN, hcompat,
                hwf', hnd', hch', hlp', by fperm hH5⟩
            dsimp only; by_cases hw0 : werr ≠ 0#32
            · rw [ite_eq_left hw0, ite_eq_right (by rw [hErrR hw0]; decide)]
              exact sf_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm5Inv (Or.inl rfl)
                (Or.inl rfl) (Or.inl rfl) fun H6 m6 hle6 hm6 =>
                  hQ 0#64 H6 m6 (hle'.trans hle6) hm6 fun h => absurd rfl h
            · rw [ite_eq_right hw0]
              have hwEq : werr = 0#32 := Decidable.of_not_not hw0
              refine hQ r H' m5 hle' hm5Inv fun hr0 => ⟨hOkR hwEq hr0, fun E Qd hQd => ?_⟩
              let E0 : BitVec 64 → Prop := fun p => E p ∧ ∃ o, H p = some o
              let S0 := SfTcRootSet lkenv H' dyn' cs' E0
              have hcl0 : HeapClosed H' S0 := heapClosed_reach H' _
              have hDecR : LkDecOomSafeOnExt cfg.M H' S0 r := hDec' hwEq hr0 E0 (fun _ h => h.2)
              refine lkTwoZoneExt_dec_oom_step (F := FrM4)
                (lkExtFramed_sep_right (sfTcCaches_extFramed hcs')) htc' hcs0' hDecR hm5
                fun r' H2 m6 hle2 htc2 hcs02 hm6 => ?_
              have hcs2 := sfTcCaches_wf_mono_on hle2 hcl0
                (fun q hq => TwoZoneReach.root (Or.inr (Or.inr (Or.inl hq)))) hcs'
              have hle02 : LkHeapLeOn (HeapReach H E) H H2 := fun p o hp hHo =>
                hle'.to_on.trans (hle2.anti fun q hq => by
                  induction hq with
                  | root he0 => exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl he0))))
                  | step _ hedge ih => exact .step ih hedge) p o
                  (heapReach_to_domE0 hle' hp hHo) hHo
              have h1 : (lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆
                  (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty cs'.bufLive ⋆
                   lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety
                     dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD fuelN dyn'.err dyn'.pad dyn'.d1
                     dyn'.d2 dyn'.dn cfg.hooks cfg.natMax ⋆
                   cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                   cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs'.mem cfg.st ⋆
                   cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                   lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ R)) m6 := by
                dsimp only [FrM4] at hm6; fperm hm6
              have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle2 hcl0
                (fun q nm hnm hf =>
                  TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, hnm, hf⟩))))))
                (fun q ci hci ⟨nm, hf⟩ =>
                  TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, hci, hf⟩))))))
                hx) h1
              have hH6 := sep_mono (P' := SfHooksMem cfg env lkenv Ψ) (fun _ hx =>
                Or.inr ⟨hh0, cb', cbCtx', ih', wm', hi', mi', rj', hx, hSound⟩)
                (by fperm h2 : (lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ _) m6)
              exact hQd r' H2 m6 hle02 ⟨R, { dyn' with fl := fuelN }, cs', htc2, hcs02, hcs2,
                hflN, hcompat, hwf', hnd',
                liveVLCtxChainWf_mono_on hle2 hcl0 (TwoZoneReach.root (Or.inl rfl)) hch',
                liveLpsIn_mono_on hle2 hcl0 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hlp',
                by fperm hH6⟩

/-- Extern 22 (`accel_sound`, ZERO MOCKS, `[P0-2]`): compiled `lk_tc_accel_dispatch` (Plain
`hooks = 0` AND Live Mode-V `hooks ≠ 0` via `LiveAccelWp.lk_tc_accel_dispatch_wpRoInd`). -/
theorem sf_accel_sound {Γ cfg env lkenv Ψ fvSt H Δ lps k e eE e' A m} {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ar H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (ar ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ ar r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ar, ()) m') :
    Γ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  hEnv.hAccel _ _ _ _ (sf_accel_sound_spec hm he htr heT fun ar H' m' hle hm' har =>
    hQ ar H' m' hle hm' fun ha0 => (har ha0).1)

/-! ## 2. Delta-Unfold Extern (`23`, Zero Global `hDisc`, Zero `hEnvPow`, Zero Mocks) -/

private theorem liveList_to_chainAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} {α : Type}
    {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty P xs p →
      lkListChainAt xs.length p m
  | [], _, h => by rw [h]; rfl
  | _ :: tl, _, ⟨_, tp, hc, _, htl⟩ => by
    obtain ⟨F, hcell⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact ⟨hc.2.1, tp, F, hcell, liveList_to_chainAt hinv htl⟩

private theorem sf_setErr_zero_frame {cfg : SfTcConfig} {c : BitVec 32} {m : Mem 64}
    {dyn : SfTcDyn} {F : Mem 64 → Prop} {Q : Post []}
    (hm : (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
      dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
      cfg.natMax ⋆ F) m)
    (hQ : ∀ err' m', (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl err' dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
      cfg.natMax ⋆ F) m' → Q () m') :
    lkCps lkTcSetErrSpec (cfg.tc, c, 0#64, 0#64, 0#64, ()) Q m := by
  unfold lkTypeCheckerMem at hm
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, by fperm hm, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ dyn.err m (by unfold lkTypeCheckerMem; exact hm)
  · rw [ite_eq_right herr]; intro m1 hm1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact hQ c m1 (by unfold lkTypeCheckerMem; fperm hm1)

/-- Scoped framed universe-polymorphic instantiation bridge (`[P0-4]`, `[P0-6]`, `[R2-P0-1]`):
invoked ONLY when `dvVal.structHasLevelParam = true ∧ cvLps ≠ [] ∧ us ≠ []` (for all
monomorphic / level-param-free definitions, `lkExprInstantiateLParamsFastExtSpec` runs directly
over `LkTwoZoneExtInv` and `SfPolyInstBridge` is NEVER called!). Frames arbitrary untouched
caller memory `F` (matching `lk_expr_instantiate_lparams(rt, pool, valp, clp, usp)`), and scopes
owned-return `LkDecOomSafeOnExt` strictly to pre-call `LiveObjPtrOrNull H` so freshly allocated
`rc = 1#32` objects `res ∉ dom(H)` satisfy it cleanly (`sfFreshRc1_scoped_dec_witness`)! -/
@[expose] def SfPolyInstBridge (cfg : SfTcConfig) : Prop :=
  ∀ (H : LkHeapMap) (ext : AllocMap) (valp clp usp : BitVec 64) (dvVal : LkExpr)
    (cvLps : List LkName) (us : List LkLevel) (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    dvVal.structHasLevelParam = true → cvLps ≠ [] → us ≠ [] →
    LkHeapTcWf cfg.M H → (∀ p o, H p = some o → LkObjCsSzWf o) →
    LkExtFramed ext F →
    LiveExprIn H valp dvVal → LiveLpsIn H clp cvLps →
    LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usp →
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty ext ⋆ F) m →
    (∀ res H' m', H ⊆_heap H' → LkHeapTcWf cfg.M H' → (∀ p o, H' p = some o → LkObjCsSzWf o) →
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveExprIn H' res (dvVal.instantiateLParamsPure cvLps us) ∧
        ∀ S : BitVec 64 → Prop, HeapClosed H' S → (∀ p, S p → LiveObjPtrOrNull H p) →
          LkDecOomSafeOnExt cfg.M H' S res) →
      Q (res, ()) m') →
    lkExprInstantiateLParamsSpec (cfg.rt, cfg.pool, valp, clp, usp, ()) m Q
      (fun _ _ _ _ => False)

private theorem lkDecRc1_incRcN_eq_or_sticky (h : LeanObjHdr) (h0 : h.rc ≠ 0#32) :
    lkDecRc1 (lkIncRcN h 1) = h ∨ RcAtLeast1More h.rc (lkDecRc1 (lkIncRcN h 1)).rc := by
  have hcond : ¬ ((1 : Nat) = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) h0
  have hstLo : 2 ^ 31 ≤ lkRcSticky.toNat := by decide
  have hstLe : lkRcSticky.toNat ≤ lkRcStickyDrop.toNat := by decide
  have hskLo : 2 ^ 31 ≤ lkRcStuckSt.toNat := by decide
  have hskLe : lkRcStuckSt.toNat ≤ lkRcStickyDrop.toNat := by decide
  have h1Pos : 1 ≤ h.rc.toNat := Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
  have hstickyNoop : ∀ x : LeanObjHdr,
      2 ^ 31 ≤ x.rc.toNat → x.rc.toNat ≤ lkRcStickyDrop.toNat → lkDecRc1 x = x := by
    intro x hlo hhi; unfold lkDecRc1
    have c1 : ¬ (1 < x.rc.toNat ∧ x.rc.toNat < 2 ^ 31) := by omega
    have c2 : ¬ (lkRcStickyDrop.toNat < x.rc.toNat ∧ x.rc.toNat < 0xFFFFFFFF) := by omega
    rw [ite_eq_right c1, ite_eq_right c2]
  unfold lkIncRcN; rw [ite_eq_right hcond]
  by_cases hlt : h.rc.toNat < 2 ^ 31
  · rw [ite_eq_left hlt]
    by_cases hlt1 : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left hlt1]; left; unfold lkDecRc1
      have htn : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left (by dsimp only; rw [htn]; omega)]
      have hrcEq : BitVec.ofNat 32 (h.rc.toNat + 1) - 1#32 = h.rc := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; rw [htn]; change 1 ≤ _; omega), htn,
          show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
      cases h; simp only [LeanObjHdr.mk.injEq, and_true]; exact hrcEq
    · rw [ite_eq_right hlt1]; right
      rw [hstickyNoop _ hskLo hskLe]; exact Or.inr (Or.inl ⟨hskLo, hskLe⟩)
  · rw [ite_eq_right hlt]
    by_cases hleS : h.rc.toNat ≤ lkRcSticky.toNat
    · rw [ite_eq_left hleS]; left; exact hstickyNoop h (by omega) (Nat.le_trans hleS hstLe)
    · rw [ite_eq_right hleS]
      by_cases h1 : 1 < h.rc.toNat - lkRcSticky.toNat
      · rw [ite_eq_left h1]
        have hsubN : (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat = h.rc.toNat - 1 := by
          have := h.rc.isLt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hsd : h.rc.toNat - 1 ≤ lkRcStickyDrop.toNat
        · right
          rw [hstickyNoop _ (by dsimp only; rw [hsubN]; omega)
            (by dsimp only; rw [hsubN]; exact hsd)]
          exact Or.inr (Or.inl ⟨by dsimp only; rw [hsubN]; omega,
            by dsimp only; rw [hsubN]; exact hsd⟩)
        · left; unfold lkDecRc1
          have c1 : ¬ (1 < (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat ∧
              (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat < 2 ^ 31) := by rw [hsubN]; omega
          have c2 : lkRcStickyDrop.toNat < (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat ∧
              (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat < 0xFFFFFFFF := by
            have := h.rc.isLt; rw [hsubN]; omega
          rw [ite_eq_right c1, ite_eq_left c2]
          have hrcEq : BitVec.ofNat 32 (h.rc.toNat - 1) + 1#32 = h.rc := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hsubN, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          cases h; simp only [LeanObjHdr.mk.injEq, and_true]; exact hrcEq
      · rw [ite_eq_right h1]; right
        rw [hstickyNoop _ hstLo hstLe]; exact Or.inr (Or.inl ⟨hstLo, hstLe⟩)

private theorem lkObjCsSzWf_decSharedAt_u {H : LkHeapMap} {c : BitVec 64}
    (hcs : ∀ q obj, H q = some obj → LkObjCsSzWf obj) :
    ∀ q obj, (H.decSharedAt c) q = some obj → LkObjCsSzWf obj :=
  lkObjCsSzWf_decSharedAt hcs c

private theorem lkHeapLe_incAtN_back_u (H : LkHeapMap) (v : BitVec 64) :
    LkHeapLe (H.incAtN v 1) H := by
  intro q o _ hq; unfold LkHeapMap.incAtN at hq
  cases hv : H v with
  | none => rw [hv] at hq; exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
  | some ov =>
    rw [hv] at hq; by_cases hqv : q = v
    · subst hqv; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      obtain ⟨o1, h1, hp, ht, ho, hc⟩ := lkHeapLe_of_incAtN H q 1 q ov trivial hv
      unfold LkHeapMap.incAtN at h1; rw [hv] at h1
      simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1; subst h1
      exact ⟨ov, hv, hp.symm, ht.symm, ho.symm, hc.symm⟩
    · simp only [LkHeapMap.insert, hqv, ↓reduceIte] at hq; exact ⟨o, hq, rfl, rfl, rfl, rfl⟩

/-- Fresh `app(cur, arg)` OOM-drop preservation (`[P0-4]`): if `cur` is `LkDecOomSafeOnExt` in `H`
and `arg` is a protected live root (`S arg`) whose rc was bumped (`H1 = H.incAtN arg 1`), then a
fresh `rc = 1` `app(cur, arg)` allocated into `H2 = H1.insert nxt eo` is ALSO `LkDecOomSafeOnExt`
in `H2`! -/
theorem lkDecOomSafeOnExt_app_fresh {M : Nat} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {cur arg nxt : BitVec 64} {eo : LkHeapObj} {sc : List UInt8}
    (hwfH : LkHeapWf H) (htc : LkHeapTcWf M H)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hSarg : S arg) (hargLive : ∃ oa, H arg = some oa)
    (hrcArg : ∀ oa, H arg = some oa → oa.hdr.rc ≠ 0#32)
    (hOomCur : LkDecOomSafeOnExt M H S cur)
    (hfresh : (H.incAtN arg 1) nxt = none) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hpay : eo.pay = .ctor [cur, arg] sc) (hnxtNotS : ¬ S nxt)
    (hcurNe : cur ≠ nxt) (hargNe : arg ≠ nxt) :
    LkDecOomSafeOnExt M ((H.incAtN arg 1).insert nxt eo) S nxt := by
  let H1 := H.incAtN arg 1
  let H2 := H1.insert nxt eo
  have hInc1 := heapIncAt_of_incAtN (H := H) (v := arg) hrcArg
  have htc1 : LkHeapTcWf M H1 := lkHeapTcWf_incAtN htc arg 1
  have hcs1 : ∀ p o, H1 p = some o → LkObjCsSzWf o := lkObjCsSzWf_incAtN hcs arg 1
  have hEr2 : H2.erase nxt = H1 := by
    funext q; dsimp only [H2]; by_cases hq : q = nxt
    · subst hq; rw [lkHeapMap_erase_self]; dsimp only [H1]; rw [hfresh]
    · rw [lkHeapMap_erase_ne _ hq, lkHeapMap_insert_ne _ hq]
  have hle21 : LkHeapLeOn S H2 H1 := fun q o hSq hq => by
    have hqn : q ≠ nxt := fun h => hnxtNotS (h ▸ hSq)
    dsimp only [H2] at hq; rw [lkHeapMap_insert_ne _ hqn] at hq
    exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
  obtain ⟨oa0, hoa0⟩ := hargLive
  have hargNotSkip : ¬ (arg = 0#64 ∨ isTaggedScalar arg = true) := fun h =>
    h.elim (hwfH arg oa0 hoa0).1 (fun hs => by rw [(hwfH arg oa0 hoa0).2] at hs; cases hs)
  have hH1arg : H1 arg = some { oa0 with hdr := lkIncRcN oa0.hdr 1 } := by
    unfold H1 LkHeapMap.incAtN; rw [hoa0]; simp [LkHeapMap.insert]
  have hnlArg1 : lkRcIsLastRef (lkIncRcN oa0.hdr 1).rc = false :=
    rcAtLeast1More_not_lastRef (rcAtLeast1More_inc1 oa0.hdr (hrcArg oa0 hoa0)) (hrcArg oa0 hoa0)
  have hDec1Arg : ∀ (H' : LkHeapMap) (S' : BitVec 64 → Prop),
      LkHeapLeOn S' H1 H' → LkHeapTcWf M H' → (∀ p o, H' p = some o → LkObjCsSzWf o) →
      LkDecNonFreeAt H' arg →
      LkDecChildOomPost H' LkHeapMap.empty LkPersistMap.empty [] arg
        (fun H'' Q'' Hq'' => Q'' = [] ∧ Hq'' = LkHeapMap.empty ∧
          LkHeapLeOn S' H1 H'' ∧ LkHeapTcWf M H'' ∧ ∀ p o, H'' p = some o → LkObjCsSzWf o) := by
    intro H' S' hle' htc' hcs' hnf'
    unfold LkDecChildOomPost; rw [ite_eq_right hargNotSkip]; dsimp only [LkPersistMap.empty]
    rcases hnf' with h0 | hsc | ⟨oa', hoa', hnl'⟩
    · exact absurd (Or.inl h0) hargNotSkip
    · exact absurd (Or.inr hsc) hargNotSkip
    · rw [hoa']; dsimp only; rw [ite_eq_right (by rw [hnl']; decide)]
      exact ⟨rfl, rfl, hle'.trans (lkHeapLe_of_decSharedAt H' arg).to_on,
        lkHeapTcWf_decSharedAt htc' arg, lkObjCsSzWf_decSharedAt_u hcs'⟩
  rcases hOomCur with hnfCur | ⟨eoC, stepsC, hCurH, hLastC, hDropC⟩
  · -- Non-freeing `cur`: `steps = 0`!
    refine Or.inr ⟨eo, 0, by simp [LkHeapMap.insert], hlast, ?_⟩
    unfold LkWorklistDropOomSafe; rw [hpay]; dsimp only [LkObjPayload.children]; rw [hEr2]
    unfold LkDecChildrenOomPost; unfold LkDecChildOomPost
    by_cases hskipC : cur = 0#64 ∨ isTaggedScalar cur = true
    · rw [ite_eq_left hskipC]
      exact lkDecChildOomPost_mono (hDec1Arg H1 S (LkHeapLeOn.refl S H1) htc1 hcs1
        (heapIncAt_nonFreeAt hInc1 ⟨oa0, hoa0⟩))
        fun _ _ _ h => ⟨h.1, h.2.1, hle21.trans h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · rw [ite_eq_right hskipC]; dsimp only [LkPersistMap.empty]
      rcases hnfCur with h0 | hsc | ⟨oc, hoc, hnlC⟩
      · exact absurd (Or.inl h0) hskipC
      · exact absurd (Or.inr hsc) hskipC
      · by_cases hca : cur = arg
        · subst hca; rw [hH1arg]; dsimp only; rw [ite_eq_right (by rw [hnlArg1]; decide)]
          have hnfAfter : LkDecNonFreeAt (H1.decSharedAt cur) cur := by
            unfold LkHeapMap.decSharedAt; rw [hH1arg]; dsimp only
            refine Or.inr (Or.inr ⟨{ oa0 with hdr := lkDecRc1 (lkIncRcN oa0.hdr 1) },
              by simp [LkHeapMap.insert], ?_⟩)
            rw [hoa0] at hoc; injection hoc with hEq; subst hEq
            rcases lkDecRc1_incRcN_eq_or_sticky oa0.hdr (hrcArg oa0 hoa0) with hEq' | hrc'
            · dsimp only; rw [hEq']; exact hnlC
            · exact rcAtLeast1More_not_lastRef hrc' (hrcArg oa0 hoa0)
          exact lkDecChildOomPost_mono
            (hDec1Arg (H1.decSharedAt cur) S (lkHeapLe_of_decSharedAt H1 cur).to_on
              (lkHeapTcWf_decSharedAt htc1 cur) (lkObjCsSzWf_decSharedAt_u hcs1) hnfAfter)
            fun _ _ _ h => ⟨h.1, h.2.1, hle21.trans h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        · have hH1c : H1 cur = some oc := by dsimp only [H1]; rw [hInc1.1 cur hca]; exact hoc
          rw [hH1c]; dsimp only; rw [ite_eq_right (by rw [hnlC]; decide)]
          have hnfAfter : LkDecNonFreeAt (H1.decSharedAt cur) arg := by
            unfold LkHeapMap.decSharedAt; rw [hH1c]; dsimp only
            exact Or.inr (Or.inr ⟨{ oa0 with hdr := lkIncRcN oa0.hdr 1 },
              by simp [LkHeapMap.insert, Ne.symm hca, hH1arg], hnlArg1⟩)
          exact lkDecChildOomPost_mono
            (hDec1Arg (H1.decSharedAt cur) S (lkHeapLe_of_decSharedAt H1 cur).to_on
              (lkHeapTcWf_decSharedAt htc1 cur) (lkObjCsSzWf_decSharedAt_u hcs1) hnfAfter)
            fun _ _ _ h => ⟨h.1, h.2.1, hle21.trans h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · -- Freeing `cur` in `stepsC` steps: `nxt` frees in `stepsC + 1` steps!
    have hca : cur ≠ arg := fun heq => by
      subst heq
      obtain ⟨H', hN', ⟨hle', _, _⟩⟩ :=
        lkWorklistDropOomSafe_never_in_dom_u stepsC cur eoC (H.erase cur) [] LkHeapMap.empty
          (lkHeapMap_erase_self H cur) hDropC
      obtain ⟨_, h1, _⟩ := hle' cur oa0 hSarg hoa0; rw [hN'] at h1; cases h1
    have hcurNotSkip : ¬ (cur = 0#64 ∨ isTaggedScalar cur = true) := fun h =>
      h.elim (hwfH cur eoC hCurH).1 (fun hs => by rw [(hwfH cur eoC hCurH).2] at hs; cases hs)
    have hH1c : H1 cur = some eoC := by dsimp only [H1]; rw [hInc1.1 cur hca]; exact hCurH
    refine Or.inr ⟨eo, stepsC + 1, by simp [LkHeapMap.insert], hlast, ?_⟩
    simp only [LkWorklistDropOomSafe, hpay, LkObjPayload.children, LkDecChildrenOomPost]
    rw [hEr2]
    unfold LkDecChildOomPost
    rw [ite_eq_right hcurNotSkip]; dsimp only [LkPersistMap.empty]; rw [hH1c]; dsimp only
    rw [ite_eq_left hLastC]
    refine ⟨?_, ?_⟩
    · -- Branch 1: `cur` pushed to `Q = [cur]`, now drop `arg` in `H1.erase cur`
      rw [ite_eq_right hargNotSkip]
      have hErArg : (H1.erase cur) arg = some { oa0 with hdr := lkIncRcN oa0.hdr 1 } := by
        rw [lkHeapMap_erase_ne _ (Ne.symm hca), hH1arg]
      rw [hErArg]; dsimp only; rw [ite_eq_right (by rw [hnlArg1]; decide)]
      refine Or.inr ⟨[], cur, eoC, rfl, by simp [LkHeapMap.insert], ?_⟩
      have hEqHq : (LkHeapMap.empty.insert cur eoC).erase cur = LkHeapMap.empty := by
        funext q; by_cases hq : q = cur
        · subst hq; simp [LkHeapMap.erase, LkHeapMap.empty]
        · simp [LkHeapMap.erase, LkHeapMap.insert, hq, LkHeapMap.empty]
      rw [hEqHq]
      have hleBack : LkHeapLe H1 H := lkHeapLe_incAtN_back_u H arg
      rcases lkDecRc1_incRcN_eq_or_sticky oa0.hdr (hrcArg oa0 hoa0) with hEq' | hrc'
      · have hHeapEq : (H1.erase cur).decSharedAt arg = H.erase cur := by
          funext q; unfold LkHeapMap.decSharedAt; rw [hErArg]; dsimp only
          by_cases hqa : q = arg
          · subst hqa; simp only [LkHeapMap.insert, ↓reduceIte, hEq']
            rw [lkHeapMap_erase_ne _ (Ne.symm hca), hoa0]
          · simp only [LkHeapMap.insert, hqa, ↓reduceIte]
            by_cases hqc : q = cur
            · subst hqc; simp [LkHeapMap.erase]
            · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_erase_ne _ hqc]
              dsimp only [H1]; exact hInc1.1 q hqa
        rw [hHeapEq]
        exact lkWorklistDropOomSafe_mono (fun H' ⟨hleH, htc', hcs'⟩ =>
          ⟨hle21.trans (hleBack.to_on.trans hleH), htc', hcs'⟩)
          stepsC cur eoC (H.erase cur) [] LkHeapMap.empty hDropC
      · have hIncAfter : HeapIncAt arg (H.erase cur) ((H1.erase cur).decSharedAt arg) := by
          refine ⟨fun q hqa => by
            unfold LkHeapMap.decSharedAt; rw [hErArg]; dsimp only
            simp only [LkHeapMap.insert, hqa, ↓reduceIte]
            by_cases hqc : q = cur
            · subst hqc; simp [LkHeapMap.erase]
            · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_erase_ne _ hqc]
              dsimp only [H1]; exact hInc1.1 q hqa, ?_⟩
          rw [lkHeapMap_erase_ne _ (Ne.symm hca), hoa0]
          unfold LkHeapMap.decSharedAt; rw [hErArg]; dsimp only
          simp only [LkHeapMap.insert, ↓reduceIte]
          have hdecNe0 : (lkDecRc1 (lkIncRcN oa0.hdr 1)).rc ≠ 0#32 := by
            rcases hrc' with h0 | ⟨hlo, _⟩ | ⟨_, heq, _⟩ | ⟨hlo, _, _⟩
            · exfalso; have hne0 := (heapIncAt_of_incAtN (H := H) (v := arg) hrcArg).2
              rw [hoa0] at hne0; obtain ⟨oh, hoh, _, hoh0, _, _, _, _, _, _⟩ := hne0
              dsimp only [H1] at hH1arg; rw [hH1arg] at hoh; injection hoh with hEq; subst hEq
              -- `lkDecRc1` never produces `0` from non-zero `rc`:
              have : (lkDecRc1 (lkIncRcN oa0.hdr 1)).rc = 0#32 := h0
              unfold lkDecRc1 at this; split at this
              · have ht := congrArg BitVec.toNat this
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                  show (1#32 : BitVec 32).toNat = 1 from rfl] at ht; simp at ht; omega
              · split at this
                · have ht := congrArg BitVec.toNat this
                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
                · exact hoh0 this
            · intro hz; rw [hz] at hlo; simp at hlo
            · intro hz; rw [hz] at heq; simp at heq
            · intro hz; have h0n : (lkDecRc1 (lkIncRcN oa0.hdr 1)).rc.toNat = 0 := by rw [hz]; rfl
              have : 0 < lkRcStickyDrop.toNat := by decide
              omega
          have hfields : (lkDecRc1 (lkIncRcN oa0.hdr 1)).tag = oa0.hdr.tag ∧
              (lkDecRc1 (lkIncRcN oa0.hdr 1)).other = oa0.hdr.other ∧
              (lkDecRc1 (lkIncRcN oa0.hdr 1)).csSz = oa0.hdr.csSz := by
            have hinc := hInc1.2; rw [hoa0] at hinc
            obtain ⟨oh, hoh, _, _, _, _, ht, ho, hc, _⟩ := hinc
            dsimp only [H1] at hH1arg; rw [hH1arg] at hoh; injection hoh with hEq; subst hEq
            unfold lkDecRc1; split; · exact ⟨ht, ho, hc⟩
            · split <;> exact ⟨ht, ho, hc⟩
          exact ⟨{ oa0 with hdr := lkDecRc1 (lkIncRcN oa0.hdr 1) }, rfl, hrcArg oa0 hoa0, hdecNe0,
            rfl, rfl, hfields.1, hfields.2.1, hfields.2.2, hrc'⟩
        have hdropHi := lkWorklistDropOomSafe_incAtN hSarg ⟨oa0, hoa0⟩ stepsC cur eoC (H.erase cur)
          [] LkHeapMap.empty hDropC ((H1.erase cur).decSharedAt arg) hIncAfter
        exact lkWorklistDropOomSafe_mono (fun H' ⟨H_base, hInc', hleB, htcB, hcsB⟩ =>
          ⟨hle21.trans (hleBack.to_on.trans (hleB.trans (heapIncAt_to_heapLe hInc').to_on)),
           heapIncAt_to_heapTcWf hInc' htcB, heapIncAt_to_csSzWf hInc' hcsB⟩)
          stepsC cur eoC ((H1.erase cur).decSharedAt arg) [] LkHeapMap.empty hdropHi
    · -- Branch 2: `cur` sticky-frozen on `del_stack` OOM, now drop `arg` non-freeing
      rw [ite_eq_right hargNotSkip]
      let H1s := H1.insert cur { eoC with hdr := { eoC.hdr with rc := lkRcStuckSt } }
      have hH1sArg : H1s arg = some { oa0 with hdr := lkIncRcN oa0.hdr 1 } := by
        simp [H1s, LkHeapMap.insert, Ne.symm hca, hH1arg]
      rw [show (H1.insert cur { eoC with hdr := { eoC.hdr with rc := lkRcStuckSt } }) arg =
        some { oa0 with hdr := lkIncRcN oa0.hdr 1 } from hH1sArg]
      dsimp only; rw [ite_eq_right (by rw [hnlArg1]; decide)]
      have htc1s : LkHeapTcWf M H1s :=
        lkHeapTcWf_of_rcOnly (hdr' := { eoC.hdr with rc := lkRcStuckSt }) htc1 hH1c rfl rfl
      have hcs1s : ∀ p o, H1s p = some o → LkObjCsSzWf o := by
        intro p o hp; by_cases hpc : p = cur
        · subst hpc; simp only [H1s, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
          subst hp; exact hcs1 p eoC hH1c
        · simp only [H1s, LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hcs1 p o hp
      have hle1s : H1 ⊆_heap H1s := fun q o _ hq => by
        by_cases hqc : q = cur
        · subst hqc; rw [hH1c] at hq; injection hq with hEq; subst hEq
          exact ⟨{ eoC with hdr := { eoC.hdr with rc := lkRcStuckSt } },
            by simp [H1s, LkHeapMap.insert], rfl, rfl, rfl, rfl⟩
        · exact ⟨o, by simp [H1s, LkHeapMap.insert, hqc, hq], rfl, rfl, rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl,
        hle21.trans (hle1s.to_on.trans (lkHeapLe_of_decSharedAt H1s arg).to_on),
        lkHeapTcWf_decSharedAt htc1s arg, lkObjCsSzWf_decSharedAt_u hcs1s⟩
where
  lkWorklistDropOomSafe_never_in_dom_u {PostH : LkHeapMap → Prop} {p : BitVec 64} :
      ∀ (steps : Nat) (cur : BitVec 64) (o_cur : LkHeapObj)
        (H : LkHeapMap) (Q : List (BitVec 64)) (Hq : LkHeapMap),
        H p = none →
        LkWorklistDropOomSafe LkPersistMap.empty PostH steps cur o_cur H Q Hq →
        ∃ H', H' p = none ∧ PostH H' := by
    have hch : ∀ {H Hq : LkHeapMap} {Q : List (BitVec 64)} {c : BitVec 64}
        {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
        H p = none → LkDecChildOomPost H Hq LkPersistMap.empty Q c P →
        LkDecChildOomPost H Hq LkPersistMap.empty Q c
          (fun H' Q' Hq' => H' p = none ∧ P H' Q' Hq') := by
      intro H Hq Q c P hn h; unfold LkDecChildOomPost at h ⊢
      by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
      · rw [ite_eq_left hskip] at h ⊢; exact ⟨hn, h⟩
      · rw [ite_eq_right hskip] at h ⊢; dsimp only [LkPersistMap.empty] at h ⊢
        cases hHc : H c with
        | none => rw [hHc] at h; exact False.elim h
        | some eo =>
          rw [hHc] at h; dsimp only at h ⊢
          have hpc : p ≠ c := fun heq => by rw [heq, hHc] at hn; cases hn
          by_cases hl : lkRcIsLastRef eo.hdr.rc = true
          · rw [ite_eq_left hl] at h ⊢
            exact ⟨⟨by rw [lkHeapMap_erase_ne _ hpc]; exact hn, h.1⟩,
                   ⟨by simp [LkHeapMap.insert, hpc, hn], h.2⟩⟩
          · rw [ite_eq_right hl] at h ⊢
            exact ⟨by unfold LkHeapMap.decSharedAt; rw [hHc]; simp [LkHeapMap.insert, hpc, hn], h⟩
    have hcs' : ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
        {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
        H p = none → LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P →
        ∃ H' Q' Hq', H' p = none ∧ P H' Q' Hq' := by
      intro cs; induction cs with
      | nil => intro H Hq Q P hn h; exact ⟨H, Q, Hq, hn, h⟩
      | cons c tl ih =>
        intro H Hq Q P hn h
        have h1 := hch hn h; unfold LkDecChildOomPost at h1
        by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
        · rw [ite_eq_left hskip] at h1; exact ih h1.1 h1.2
        · rw [ite_eq_right hskip] at h1; dsimp only [LkPersistMap.empty] at h1
          cases hHc : H c with
          | none => rw [hHc] at h1; exact False.elim h1
          | some eo =>
            rw [hHc] at h1; dsimp only at h1
            by_cases hl : lkRcIsLastRef eo.hdr.rc = true
            · rw [ite_eq_left hl] at h1; exact ih h1.1.1 h1.1.2
            · rw [ite_eq_right hl] at h1; exact ih h1.1 h1.2
    intro steps; induction steps with
    | zero =>
      intro cur o_cur H Q Hq hn h
      obtain ⟨H', _, _, hn', _, _, hp⟩ := hcs' hn h; exact ⟨H', hn', hp⟩
    | succ k ih =>
      intro cur o_cur H Q Hq hn h
      obtain ⟨H1, _, _, hn1, hbr⟩ := hcs' hn h
      rcases hbr with ⟨_, _, hp⟩ | ⟨_, nxt, o_nxt, _, _, hsub⟩
      · exact ⟨H1, hn1, hp⟩
      · exact ih nxt o_nxt H1 _ _ hn1 hsub

private theorem sf_dec_oom_inv_spec {cfg env lkenv Ψ fvSt H Δ lps k p m} {E : BitVec 64 → Prop}
    {Q : Post [i32]} (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hp : ∀ S : BitVec 64 → Prop, HeapClosed H S → LkDecOomSafeOnExt cfg.M H S p)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.rt, p, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
  let S := SfTcRootSet lkenv H dyn cs E
  have hcl : HeapClosed H S := heapClosed_reach H _
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R ⋆ cs.mem cfg.st
  refine lkTwoZoneExt_dec_oom_step (F := Frest)
    (lkExtFramed_sep_right (sfTcCaches_extFramed hcs)) htc hcs0
    (hp S hcl) (by dsimp only [Frest]; fperm hmem) fun r H' m' hle htc' hcs0' hm' => ?_
  have hcs' := sfTcCaches_wf_mono_on hle hcl
    (fun q hq => TwoZoneReach.root (Or.inr (Or.inr (Or.inl hq)))) hcs
  have hleE : LkHeapLeOn (HeapReach H E) H H' :=
    hle.anti fun q hq => by
      induction hq with
      | root he => exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl he))))
      | step _ hedge ih => exact .step ih hedge
  have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty cs.bufLive ⋆
       lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       SfHooksMem cfg env lkenv Ψ ⋆ R)) m' := by dsimp only [Frest] at hm'; fperm hm'
  have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle hcl
    (fun q nm hnm hf =>
      TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, hnm, hf⟩))))))
    (fun q ci hci ⟨nm, hf⟩ =>
      TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, hci, hf⟩)))))) hx) h1
  exact hQ r H' m' hleE ⟨R, dyn, cs, htc', hcs0', hcs', hfl, hcompat, hwf, hnd,
    liveVLCtxChainWf_mono_on hle hcl (TwoZoneReach.root (Or.inl rfl)) hch,
    liveLpsIn_mono_on hle hcl (TwoZoneReach.root (Or.inr (Or.inl rfl))) hlp, by fperm h2⟩

private theorem heapClosed_of_dom_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : H ⊆_heap H') (hcl : HeapClosed H S) (hdom : ∀ p, S p → LiveObjPtrOrNull H p) :
    HeapClosed H' S := by
  intro p q hSp hedge
  rcases hedge with ⟨t, objs, sc, ⟨h0, hns, ⟨o, ho, htg, hoth, hpay⟩ | ⟨_, hp, _⟩⟩, hq⟩ |
      ⟨elems, ⟨h0, hns, ⟨o, ac, ho, htg, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hq⟩
  · rcases hdom p hSp with rfl | hsc | ⟨o0, ho0⟩
    · exact absurd rfl h0
    · rw [hns] at hsc; cases hsc
    · obtain ⟨o1, ho1, hp1, ht1, ho2, _⟩ := hle p o0 trivial ho0
      rw [ho] at ho1; injection ho1 with hEq; subst hEq
      exact hcl p q hSp (Or.inl ⟨t, objs, sc,
        ⟨h0, hns, Or.inl ⟨o0, ho0, by rw [← ht1]; exact htg, by rw [← ho2]; exact hoth,
          by rw [← hp1]; exact hpay⟩⟩, hq⟩)
  · cases hp
  · rcases hdom p hSp with rfl | hsc | ⟨o0, ho0⟩
    · exact absurd rfl h0
    · rw [hns] at hsc; cases hsc
    · obtain ⟨o1, ho1, hp1, ht1, _, _⟩ := hle p o0 trivial ho0
      rw [ho] at ho1; injection ho1 with hEq; subst hEq
      exact hcl p q hSp (Or.inr ⟨elems,
        ⟨h0, hns, Or.inl ⟨o0, ac, ho0, by rw [← ht1]; exact htg, by rw [← hp1]; exact hpay⟩⟩, hq⟩)
  · cases hp

private theorem lkDecOomSafeOnExt_of_domH_nonFree {M : Nat} {H H' : LkHeapMap} {res : BitVec 64}
    {o0 : LkHeapObj} (hle : H ⊆_heap H') (hnd : LkHeapNoDangling H) (hResH : H res = some o0)
    (hOom : ∀ S : BitVec 64 → Prop, HeapClosed H' S → (∀ p, S p → LiveObjPtrOrNull H p) →
      LkDecOomSafeOnExt M H' S res) :
    LkDecNonFreeAt H' res := by
  let S := HeapReach H' (fun q => q = res)
  have hDom : ∀ p, S p → LiveObjPtrOrNull H p := by
    intro p hp; induction hp with
    | root hr => subst hr; exact Or.inr (Or.inr ⟨o0, hResH⟩)
    | @step q1 q2 _ hedge ih =>
      rcases hedge with ⟨_, objs, _, ⟨h0, hns, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hq⟩ |
          ⟨elems, ⟨h0, hns, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hq⟩
      · rcases ih with rfl | hsc | ⟨o1, ho1⟩
        · exact absurd rfl h0
        · rw [hns] at hsc; cases hsc
        · obtain ⟨o2, ho2, hp2, _⟩ := hle q1 o1 trivial ho1
          rw [ho] at ho2; injection ho2 with hEq; subst hEq
          exact hnd q1 o1 ho1 q2 (by rw [← hp2, hpay]; exact hq)
      · cases hp
      · rcases ih with rfl | hsc | ⟨o1, ho1⟩
        · exact absurd rfl h0
        · rw [hns] at hsc; cases hsc
        · obtain ⟨o2, ho2, hp2, _⟩ := hle q1 o1 trivial ho1
          rw [ho] at ho2; injection ho2 with hEq; subst hEq
          exact hnd q1 o1 ho1 q2 (by rw [← hp2, hpay]; exact hq)
      · cases hp
  rcases hOom S (heapClosed_reach H' _) hDom with hnf | ⟨eo, steps, hH', _, hDrop⟩
  · exact hnf
  · exfalso
    obtain ⟨H'', hNone, hle'', _, _⟩ :=
      lkDecOomSafeOnExt_app_fresh.lkWorklistDropOomSafe_never_in_dom_u steps res eo (H'.erase res)
        [] LkHeapMap.empty (lkHeapMap_erase_self H' res) hDrop
    obtain ⟨_, h1, _⟩ := hle'' res eo (TwoZoneReach.root rfl) hH'
    rw [hNone] at h1; cases h1

private theorem sf_unfoldCore_spec {cfg env lkenv Ψ fvSt H Δ lps k e eE m} {E : BitVec 64 → Prop}
    {Q : Post [i64]} (hMeta : SfTcCicEnvMeta env lkenv)
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : ∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      LkNoNonMissingSyntaxMData (LiveNatIn H') m')
    (he : LiveExprIn H e eE)
    (hSmall : (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
        dv.toConstantVal.levelParams.length < 2 ^ 64) ∧
      (∀ nm us, eE = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfPolyInstBridge cfg)
    (hEvict : ∀ H' v' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      SfMapEvictSafe cfg env lkenv Ψ fvSt H' Δ lps k .unfold v' (fun p => E p ∨ p = v') m')
    (hQ : ∀ res H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (res ≠ 0#64 → ∃ rE, LiveExprIn H' res rE ∧
        (∀ S : BitVec 64 → Prop, HeapClosed H' S → LkDecOomSafeOnExt cfg.M H' S res) ∧
        ∀ e' A, TrExprS env lkenv lps Δ eE e' → env.HasType lps.length Δ.toVCtx e' A →
          ∃ r', TrExprS env lkenv lps Δ rE r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (res, ()) m') :
    SfUnfoldCoreSpec (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfC := sf_inv_ctx_wf hm; have hwfH := hm.to_heapWf
  dsimp only [SfUnfoldCoreSpec, lkTcUnfoldCoreLiveSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]; exact hQ 0#64 H m (LkHeapLeOn.refl _ H) hm fun h => absurd rfl h
  · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    have husSmall : us.length < 2 ^ 64 := hSmall.2 nm us rfl
    rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
    have heOrig : LiveExprIn H e (.const nm us) := ⟨nmp, usp, hc, hnm, hus, hdb⟩
    rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
    have hm0 : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m :=
      ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
    dsimp only [lkCps, lkTcIsDeltaSpec]
    refine ⟨e, 0, by
      obtain ⟨hdr, F, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
      exact ⟨rfl, hc.2.1, hdr, _, fun h => by have h5 : hdr.tag.toNat = 5 := by rw [h]; rfl
                                              omega, by fperm hmE⟩, ?_⟩
    refine liveCtor_objTag hinv hc (by decide) ?_; dsimp only
    rw [ite_eq_right (by decide)]
    have hEL : ∃ F, (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ F) m := ⟨_, by fperm hmem⟩
    obtain ⟨Fenv, hFenvVer⟩ := hEL
    have hFenv : (lkEnvLiveMem H cfg.envP lkenv ⋆ Fenv) m := sep_mono (fun _ h => h.1) hFenvVer
    have hEnvPow : ∀ cap Rc, (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
        (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
      intro cap Rc hcap hne0
      obtain ⟨mE, mF, huE, hdE, ⟨hE0, _, hPowE⟩, hFm⟩ := sep_iff.mp hFenvVer
      obtain ⟨_, _, cE, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩ := hE0
      have hcapEq : cap = cE := by
        unfold lkEnvStructMem at hmE
        obtain ⟨Fe1, hE1⟩ : ∃ Fe1, (cell64 (cfg.envP + 8#64) cE ⋆ Fe1) mE := ⟨_, by fperm hmE⟩
        have h1 : (cell64 (cfg.envP + 8#64) cE ⋆ (Fe1 ⋆ Eq mF)) m := by
          have h0 := sep_iff.mpr ⟨mE, mF, huE, hdE, hE1, rfl⟩; fperm h0
        exact Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 h1))
      subst hcapEq; exact hPowE cap _ (by unfold lkEnvStructMem at hmE; fperm hmE) hne0
    have henvNe : cfg.envP ≠ 0#64 := by
      obtain ⟨_, _, _, _, hE0, _⟩ := sep_iff.mp hFenv; exact hE0.1
    refine ⟨cfg.st, cfg.envP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    rw [ite_eq_right henvNe]
    refine ⟨cfg.rt, cfg.pool, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    refine lkEnvLiveMem_to_sfEnvFindLocal hinv htc.1 hnm hFenv hEnvPow fun ci hci => ?_; dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]; exact hQ 0#64 H m (LkHeapLeOn.refl _ H) hm0 fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨ciV, hciLive, hfind⟩ := hci hci0
      cases ciV with
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        have hct : ∃ tag vp, tag ≠ 1 ∧ tag < 256 ∧
            LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] := by
          first | (rcases hciLive with ⟨vp, hcc, _⟩; exact ⟨_, vp, by decide, by decide, hcc⟩)
        obtain ⟨tag, vp, ht1, htlt, hcc⟩ := hct
        dsimp only [lkCps, lkCinfoHasValueSpec]
        refine liveCtor_objTag hinv hcc htlt ?_; dsimp only
        have h0 : (if BitVec.ofNat 32 tag = 1#32 then 1#32
            else if BitVec.ofNat 32 tag = 2#32 ∨ BitVec.ofNat 32 tag = 3#32 then
              if (0#32 : BitVec 32) ≠ 0#32 then 1#32 else 0#32 else 0#32) = 0#32 := by
          have hne1 : BitVec.ofNat 32 tag ≠ 1#32 := fun h =>
            ht1 (by have := congrArg BitVec.toNat h
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
          rw [ite_eq_right hne1]; split <;> rfl
        rw [h0, ite_eq_left rfl]
        exact hQ 0#64 H m (LkHeapLeOn.refl _ H) hm0 fun h => absurd rfl h
      | defnInfo dv =>
        have hcvSmall : dv.toConstantVal.levelParams.length < 2 ^ 64 := hSmall.1 nm dv hfind
        have hdvBvr : dv.value.BVarRangeBounded := hBvr nm dv hfind
        rcases hciLive with ⟨dvp, hcic, cvp, valp, hp, ap, hdvc, hcv, hval, _, _⟩
        rcases dv with ⟨⟨cvNm, cvLps, cvTy⟩, dvVal, dvHints, dvSafe, dvAll⟩
        rcases hcv with ⟨cnp, clp, ctp, hcvc, _, hcvLps, _⟩
        dsimp only [lkCps, lkCinfoHasValueSpec]
        refine liveCtor_objTag hinv hcic (by decide) ?_; dsimp only
        rw [ite_eq_left rfl, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := usp) (by simp) (by decide) rfl ?_
        refine ⟨us.length, liveList_to_chainAt hinv hus, ?_⟩
        obtain ⟨Fc1, hFc1⟩ := liveCtor_field_cell64 hinv hcic (i := 0) (by simp)
        obtain ⟨Fc2, hFc2⟩ := liveCtor_field_cell64 hinv hdvc (i := 0) (by simp)
        obtain ⟨Fc3, hFc3⟩ := liveCtor_field_cell64 hinv hcvc (i := 1) (by simp)
        refine ⟨dvp, cvp, clp, cvLps.length, Fc1, Fc2, Fc3, hFc1, hFc2, hFc3,
          liveList_to_chainAt hinv hcvLps, ?_⟩; dsimp only
        by_cases hlenNe : BitVec.ofNat 64 us.length ≠ BitVec.ofNat 64 cvLps.length
        · rw [ite_eq_left hlenNe, ite_eq_left rfl]
          exact hQ 0#64 H m (LkHeapLeOn.refl _ H) hm0 fun h => absurd rfl h
        · rw [ite_eq_right hlenNe, ite_eq_right hci0]
          have hlenEq : us.length = cvLps.length := by
            have htn := congrArg BitVec.toNat (Decidable.of_not_not hlenNe)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt husSmall,
              Nat.mod_eq_of_lt hcvSmall] at htn; exact htn
          refine ⟨cfg.st, cfg.rt, cfg.pool, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
          refine liveCtor_ctorGet hinv hc (i := 1) (v := usp)
            (by simp) (by decide) rfl ?_; dsimp only
          have hValSpec : ∀ {mV : Mem 64} {H' : LkHeapMap} {QV : Post [i64]},
              H ⊆_heap H' → LkLiveHeapInv cfg.rt H' mV → QV (valp, ()) mV →
              lkCps lkCinfoValueOrNullSpec (ci, 0#32, ()) QV mV := fun hleV hinvV hQV => by
            have hcic' := lkTwoZoneCtor_mono hleV.to_lkHeapMono hcic
            have hdvc' := lkTwoZoneCtor_mono hleV.to_lkHeapMono hdvc
            obtain ⟨hdrC, FC, htagC, _, _, hmC⟩ := liveCtor_sep hinvV hcic'
            have ht1 : hdrC.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htagC)
            obtain ⟨F1, hF1⟩ := liveCtor_field_cell64 hinvV hcic' (i := 0) (by simp)
            obtain ⟨F2, hF2⟩ := liveCtor_field_cell64 hinvV hdvc' (i := 1) (by simp)
            exact ⟨hcic'.2.1, hdrC, _, by fperm hmC,
              by rw [ite_eq_left (Or.inl ht1)]; exact ⟨dvp, valp, F1, F2, hF1, hF2, hQV⟩⟩
          by_cases hsc : (usp &&& 1#64) = 0#64
          · rw [ite_eq_left hsc]
            refine sf_syncEnv_spec hm0 ?_
            refine sfMapFind_spec (slot := .unfold) hm0 (hNoSyn H m (LkHeapLe.refl H) hm0) heOrig
              fun hit m1 hm1 hhit => ?_; dsimp only
            by_cases h2 : hit = 2#64
            · rw [ite_eq_left h2]
              exact sf_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm1 (Or.inl rfl) (Or.inl rfl)
                (Or.inl rfl) fun H2 m2 hle2 hm2 =>
                  hQ 0#64 H2 m2 hle2.to_on hm2 fun h => absurd rfl h
            · rw [ite_eq_right h2]
              by_cases hne0 : hit ≠ 0#64
              · rw [ite_eq_left hne0]
                obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit h2 hne0
                rcases hok with ⟨kE', vE, hk', hvLive, hpost⟩
                have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
                rcases hm1 with ⟨R1, dyn1, cs1, htc1, hcs01, hcs1, hfl1, hcompat1, hwf1, hnd1,
                  hch1, hlp1, hmem1⟩
                obtain ⟨objHit, hHit⟩ := (liveExpr_ptr_props hvLive).2.2
                have hrcHit : ∀ o, H hit = some o → o.hdr.rc ≠ 0#32 := fun o ho =>
                  lkTwoZoneExt_rc_ne0 (F := _) (by fperm hmem1 :
                    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs1.bufLive ⋆
                     (lkTypeCheckerMem cfg.tc cfg.st dyn1.head dyn1.numIdx cfg.pool cfg.defSafety
                        dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err dyn1.pad dyn1.d1
                        dyn1.d2 dyn1.dn cfg.hooks cfg.natMax ⋆
                      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                      cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                      cs1.mem cfg.st ⋆
                      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                      lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                      SfHooksMem cfg env lkenv Ψ ⋆ R1)) m1) hit o ho
                refine sfTcInv_inc_step htc1 hcs01 (Or.inr (Or.inr ⟨objHit, hHit⟩))
                  (by fperm hmem1) fun m2 htc2 hcs02 hm2 => ?_
                have hleI := lkHeapLe_of_incAtN H hit 1
                have hm2Inv := sfTcInv_repack_mono hleI htc2 hcs02 hcs1 hfl1 hcompat1 hwf1 hnd1
                  hch1 hlp1 (by fperm hm2)
                exact hQ hit (H.incAtN hit 1) m2 hleI.to_on hm2Inv fun _ =>
                  ⟨vE, liveExprIn_mono hleI hvLive,
                   fun _ _ => Or.inl
                     (heapIncAt_nonFreeAt (heapIncAt_of_incAtN hrcHit) ⟨objHit, hHit⟩),
                   fun e' A htr heT =>
                     hpost Δ e' A hcompat (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htr) heT⟩
              · rw [ite_eq_right hne0]
                refine hValSpec (LkHeapLe.refl H) hm1.to_liveHeapInv ?_
                obtain ⟨Fc1', hFc1'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hcic (i := 0) (by simp)
                obtain ⟨Fc2', hFc2'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hdvc (i := 0) (by simp)
                obtain ⟨Fc3', hFc3'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hcvc (i := 1) (by simp)
                refine ⟨dvp, cvp, clp, Fc1', Fc2', Fc3', hFc1', hFc2', hFc3', ?_⟩
                rcases hm1 with ⟨R1, dyn1, cs1, htc1, hcs01, hcs1, hfl1, hcompat1, hwf1, hnd1,
                  hch1, hlp1, hmem1⟩
                let Frest1 : Mem 64 → Prop :=
                  lkTypeCheckerMem cfg.tc cfg.st dyn1.head dyn1.numIdx cfg.pool cfg.defSafety
                    dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err dyn1.pad dyn1.d1
                    dyn1.d2 dyn1.dn cfg.hooks cfg.natMax ⋆
                  cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                  cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                  cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                  lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R1
                let F1 : Mem 64 → Prop := Frest1 ⋆ cs1.mem cfg.st
                have hAfterInst : ∀ (res : BitVec 64) (H2 : LkHeapMap) (m2 : Mem 64),
                    H ⊆_heap H2 → LkHeapTcWf cfg.M H2 → (∀ p o, H2 p = some o → LkObjCsSzWf o) →
                    (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty cs1.bufLive ⋆ F1) m2 →
                    (res ≠ 0#64 → LiveExprIn H2 res (dvVal.instantiateLParamsPure cvLps us) ∧
                      ∀ S : BitVec 64 → Prop, HeapClosed H2 S →
                        (∀ p, S p → LiveObjPtrOrNull H p) → LkDecOomSafeOnExt cfg.M H2 S res) →
                    (if res = 0#64 then
                      lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ())
                        (fun () m3 => Q (0#64, ()) m3) m2
                     else
                      lkCps (lkExprMapInsertLiveSpec lkDecExtCoreSpec)
                        (cfg.rt, cfg.pool, cfg.st + 136#64, e, res, ())
                        (fun (ins, ()) m3 =>
                          if ins = 2#32 then
                            lkCps lkDecExtCoreSpec (cfg.rt, res, ()) (fun _ =>
                              lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ())
                                (fun () m4 => Q (0#64, ()) m4)) m3
                          else Q (res, ()) m3) m2) := by
                  intro res H2 m2 hle2 htc2 hcs02 hm2Raw hres
                  have hm2Inv : SfTcCicInvAt cfg env lkenv Ψ fvSt H2 Δ lps k m2 :=
                    sfTcInv_repack_mono hle2 htc2 hcs02 hcs1 hfl1 hcompat1 hwf1 hnd1 hch1 hlp1
                      (by dsimp only [F1, Frest1] at hm2Raw; fperm hm2Raw)
                  by_cases hr0 : res = 0#64
                  · rw [ite_eq_left hr0]
                    exact sf_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm2Inv (Or.inl rfl)
                      (Or.inl rfl) (Or.inl rfl) fun H3 m3 hle3 hm3 =>
                        hQ 0#64 H3 m3 (hle2.trans hle3).to_on hm3 fun h => absurd rfl h
                  · rw [ite_eq_right hr0]
                    obtain ⟨hresLive, hresOom⟩ := hres hr0
                    have hEntryOk : SfCacheSlot.unfold.entryOk env lkenv lps fvSt H2 e res :=
                      ⟨.const nm us, dvVal.instantiateLParamsPure cvLps us,
                        liveExprIn_mono hle2 heOrig, hresLive,
                        fun Δ' e'' A' hcompat' htr' heT' =>
                          lkUnfoldConst_isDefEq hMeta hcompat'.1 hfind hlenEq htr' heT'⟩
                    have hcs1_2 := sfTcCaches_wf_mono hle2 hcs1
                    have hch1_2 := liveVLCtxChainWf_mono_on hle2.to_on (heapClosed_true H)
                      trivial hch1
                    have hlp1_2 := liveLpsIn_mono hle2 hlp1
                    have hm2Env2 : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty cs1.bufLive ⋆
                        lkTypeCheckerMem cfg.tc cfg.st dyn1.head dyn1.numIdx cfg.pool cfg.defSafety
                          dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err dyn1.pad dyn1.d1
                          dyn1.d2 dyn1.dn cfg.hooks cfg.natMax ⋆
                        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                        cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                        cs1.mem cfg.st ⋆
                        cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                        lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆
                        SfHooksMem cfg env lkenv Ψ ⋆ R1) m2 := by
                      have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                          (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty cs1.bufLive ⋆
                           lkTypeCheckerMem cfg.tc cfg.st dyn1.head dyn1.numIdx cfg.pool
                             cfg.defSafety dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl
                             dyn1.err dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn cfg.hooks cfg.natMax ⋆
                           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                           cs1.mem cfg.st ⋆
                           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                           SfHooksMem cfg env lkenv Ψ ⋆ R1)) m2 := by
                        dsimp only [F1, Frest1] at hm2Raw; fperm hm2Raw
                      have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle2.to_on
                        (heapClosed_true H) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1
                      fperm h2
                    have hEv2 := hEvict H2 res m2 hle2 hm2Inv R1 dyn1 cs1 htc2 hcs02 hcs1_2 hfl1
                      hcompat1 hwf1 hnd1 hch1_2 hlp1_2 hm2Env2
                    refine sfMapInsert_core_spec (slot := .unfold) (E := fun p => E p ∨ p = res)
                      (Frest := Frest1) htc2 hcs02 hcs1_2
                      (by dsimp only [F1] at hm2Raw; fperm hm2Raw) (hNoSyn H2 m2 hle2 hm2Inv)
                      hEntryOk hEv2 fun ins H3 cs3 m3 hle23 htc3 hcs03 hcs3 hOom3 hV3 hm3 => ?_
                    dsimp only
                    by_cases hi2 : ins = 2#32
                    · rw [ite_eq_left hi2]
                      obtain ⟨hEq32, hSubRoots⟩ := hOom3 hi2
                      rw [hEq32] at hm3 hcs3
                      let E0 : BitVec 64 → Prop := fun p => E p ∧ ∃ o, H p = some o
                      let S0 := SfTcRootSet lkenv H dyn1 cs1 E0
                      have hDom0 : ∀ p, S0 p → LiveObjPtrOrNull H p :=
                        sfTcRootSet_liveObjPtrOrNull htc1 hcs1 hch1 hlp1
                          (fun _ h => Or.inr (Or.inr h.2))
                      have hcl0 : HeapClosed H S0 := heapClosed_reach H _
                      have hcl2 : HeapClosed H2 S0 := heapClosed_of_dom_mono hle2 hcl0 hDom0
                      refine lkTwoZoneExt_dec_oom_step (F := Frest1 ⋆ cs3.mem cfg.st)
                        (lkExtFramed_sep_right (sfTcCaches_extFramed hcs3)) htc2 hcs02
                        (hresOom S0 hcl2 hDom0) (by fperm hm3)
                        fun _ H4 m4 hle24 htc4 hcs04 hm4 => ?_
                      have hle04 : LkHeapLeOn S0 H H4 := hle2.to_on.trans hle24
                      have hcs4 := sfTcCaches_wf_mono_on hle24 hcl2 (fun q hq =>
                        TwoZoneReach.root (Or.inr (Or.inr (Or.inl (hSubRoots q hq))))) hcs3
                      have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                          (LkTwoZoneExtInv cfg.rt H4 LkPersistMap.empty cs3.bufLive ⋆
                           lkTypeCheckerMem cfg.tc cfg.st dyn1.head dyn1.numIdx cfg.pool
                             cfg.defSafety dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl
                             dyn1.err dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn cfg.hooks cfg.natMax ⋆
                           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                           cs3.mem cfg.st ⋆
                           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                           SfHooksMem cfg env lkenv Ψ ⋆ R1)) m4 := by
                        dsimp only [Frest1] at hm4; fperm hm4
                      have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle04 hcl0
                        (fun q nm hnm hf =>
                          TwoZoneReach.root
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, hnm, hf⟩))))))
                        (fun q ci hci ⟨nm, hf⟩ =>
                          TwoZoneReach.root
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, hci, hf⟩)))))) hx) h1
                      have hm4Inv : SfTcCicInvAt cfg env lkenv Ψ fvSt H4 Δ lps k m4 :=
                        ⟨R1, dyn1, cs3, htc4, hcs04, hcs4, hfl1, hcompat1, hwf1, hnd1,
                         liveVLCtxChainWf_mono_on hle04 hcl0 (TwoZoneReach.root (Or.inl rfl)) hch1,
                         liveLpsIn_mono_on hle04 hcl0 (TwoZoneReach.root (Or.inr (Or.inl rfl)))
                           hlp1, by fperm h2⟩
                      have hleE04 : LkHeapLeOn (HeapReach H E) H H4 := fun p o hp hHo =>
                        hle04 p o (by
                          have hr := heapReach_to_domE0 (LkHeapLe.refl H) hp hHo
                          clear hp hHo; induction hr with
                          | root he0 =>
                            exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl he0))))
                          | step _ hedge ih => exact .step ih hedge) hHo
                      exact sf_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm4Inv (Or.inl rfl)
                        (Or.inl rfl) (Or.inl rfl) fun H5 m5 hle45 hm5 =>
                          hQ 0#64 H5 m5 (hleE04.trans hle45.to_on) hm5 fun h => absurd rfl h
                    · rw [ite_eq_right hi2]
                      have hcl3 := heapClosed_reach H2 (fun p =>
                        p = dyn1.head ∨ p = dyn1.lpP ∨ cs3.roots p ∨ (E p ∨ p = res) ∨
                        (∃ nm, LiveNameIn H2 p nm ∧ lkenv.find? nm ≠ none) ∨
                        (∃ ci nm, LiveCInfoIn H2 p ci ∧ lkenv.find? nm = some ci))
                      have hle03 : LkHeapLeOn (HeapReach H E) H H3 :=
                        hle2.to_on.trans (hle23.anti fun p hp => by
                          induction hp with
                          | root he' =>
                            exact TwoZoneReach.root
                              (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl he')))))
                          | step _ hedge ih => exact .step ih (twoZoneEdge_mono hle2 hedge))
                      have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                          (LkTwoZoneExtInv cfg.rt H3 LkPersistMap.empty cs3.bufLive ⋆
                           lkTypeCheckerMem cfg.tc cfg.st dyn1.head dyn1.numIdx cfg.pool
                             cfg.defSafety dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl
                             dyn1.err dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn cfg.hooks cfg.natMax ⋆
                           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                           cs3.mem cfg.st ⋆
                           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                           SfHooksMem cfg env lkenv Ψ ⋆ R1)) m3 := by
                        dsimp only [Frest1] at hm3; fperm hm3
                      have h2 := sep_mono (fun _ hx =>
                        lkEnvLiveMemVer_mono_on hle23 hcl3
                          (fun q nm hnm hf =>
                            TwoZoneReach.root
                              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, hnm, hf⟩))))))
                          (fun q ci hci ⟨nm, hf⟩ =>
                            TwoZoneReach.root
                              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, hci, hf⟩))))))
                          (lkEnvLiveMemVer_mono_on hle2.to_on (heapClosed_true H)
                            (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx)) h1
                      have hm3Inv : SfTcCicInvAt cfg env lkenv Ψ fvSt H3 Δ lps k m3 :=
                        ⟨R1, dyn1, cs3, htc3, hcs03, hcs3, hfl1, hcompat1, hwf1, hnd1,
                         liveVLCtxChainWf_mono_on hle23 hcl3 (TwoZoneReach.root (Or.inl rfl))
                           hch1_2,
                         liveLpsIn_mono_on hle23 hcl3 (TwoZoneReach.root (Or.inr (Or.inl rfl)))
                           hlp1_2, by fperm h2⟩
                      have hresLive3 : LiveExprIn H3 res (dvVal.instantiateLParamsPure cvLps us) :=
                        liveExprIn_mono_on hle23 hcl3
                          (TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))))
                          hresLive
                      have hnfRes3 : LkDecNonFreeAt H3 res := by
                        rcases hV3 hi2 with hnf | ⟨rfl, hroot⟩
                        · exact hnf
                        · have hDomR := sfTcRootSet_liveObjPtrOrNull htc1 hcs1 hch1 hlp1
                            (E := fun _ => False) (fun _ h => False.elim h) res
                            (TwoZoneReach.root (Or.inr (Or.inr (Or.inl hroot))))
                          rcases hDomR with h0 | hsc | ⟨o0, ho0⟩
                          · exact absurd h0 (liveExpr_ptr_props hresLive).1
                          · rw [(liveExpr_ptr_props hresLive).2.1] at hsc; cases hsc
                          · exact lkDecOomSafeOnExt_of_domH_nonFree hle2 htc1.2.1 ho0 hresOom
                      exact hQ res H3 m3 hle03 hm3Inv fun _ =>
                        ⟨dvVal.instantiateLParamsPure cvLps us, hresLive3,
                         fun _ _ => Or.inl hnfRes3,
                         fun e' A htr heT => lkUnfoldConst_isDefEq hMeta hwfC hfind hlenEq htr heT⟩
                by_cases hFast : dvVal.structHasLevelParam = false ∨ cvLps = [] ∨ us = []
                · have hrcVal : ∀ o, H valp = some o → o.hdr.rc ≠ 0#32 := fun o ho =>
                    lkTwoZoneExt_rc_ne0 (by dsimp only [F1, Frest1]; fperm hmem1 :
                      (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs1.bufLive ⋆ F1) m1) valp o ho
                  refine Or.inr ⟨H, cs1.bufLive, dvVal, cvLps, us, F1, hFast, hdvBvr, hcs01, hval,
                    hcvLps, hus, by dsimp only [F1, Frest1]; fperm hmem1, fun m2 hm2 => ?_⟩
                  have hle2 := lkHeapLe_of_incAtN H valp 1
                  have hinstId : dvVal.instantiateLParamsPure cvLps us = dvVal :=
                    instantiateLParamsPure_shortCircuit dvVal cvLps us hFast
                  refine hAfterInst valp (H.incAtN valp 1) m2 hle2 (lkHeapTcWf_incAtN htc1 valp 1)
                    (lkObjCsSzWf_incAtN hcs01 valp 1) hm2 fun _ =>
                    ⟨by rw [hinstId]; exact liveExprIn_mono hle2 hval,
                     fun _ _ _ => Or.inl (heapIncAt_nonFreeAt (heapIncAt_of_incAtN hrcVal)
                       (liveExpr_ptr_props hval).2.2)⟩
                · have hHasLP : dvVal.structHasLevelParam = true := by
                    cases hlp0 : dvVal.structHasLevelParam with
                    | true => rfl
                    | false => exact absurd (Or.inl hlp0) hFast
                  have hcvNe : cvLps ≠ [] := fun h => hFast (Or.inr (Or.inl h))
                  have husNe : us ≠ [] := fun h => hFast (Or.inr (Or.inr h))
                  exact Or.inl (hPoly H cs1.bufLive valp clp usp dvVal cvLps us F1 m1 _ hHasLP
                    hcvNe husNe htc1 hcs01 (lkExtFramed_sep_right (sfTcCaches_extFramed hcs1))
                    hval hcvLps hus (by dsimp only [F1, Frest1]; fperm hmem1) hAfterInst)
          · rw [ite_eq_right hsc]
            have husNil : us = [] := by
              cases us with
              | nil => rfl
              | cons _ _ =>
                rcases hus with ⟨_, _, huc, _, _⟩
                exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
            refine hValSpec (LkHeapLe.refl H) hinv ?_
            obtain ⟨objVal, hValH⟩ := (liveExpr_ptr_props hval).2.2
            have hrcVal : ∀ o, H valp = some o → o.hdr.rc ≠ 0#32 := fun o ho =>
              lkTwoZoneExt_rc_ne0 (by fperm hmem :
                (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
                 (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
                    dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
                    dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
                  cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                  cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                  cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                  lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                  SfHooksMem cfg env lkenv Ψ ⋆ R)) m) valp o ho
            refine sfTcInv_inc_step htc hcs0 (Or.inr (Or.inr ⟨objVal, hValH⟩)) (by fperm hmem)
              fun m1 htc1 hcs01 hm1 => ?_
            have hle1 := lkHeapLe_of_incAtN H valp 1
            have hm1Inv := sfTcInv_repack_mono hle1 htc1 hcs01 hcs hfl hcompat hwf hnd hch hlp
              (by fperm hm1)
            have hcvNil : cvLps = [] := by
              cases cvLps with | nil => rfl | cons _ _ => subst husNil; simp at hlenEq
            have hinstId : dvVal.instantiateLParamsPure [] [] = dvVal := by
              unfold LkExpr.instantiateLParamsPure; simp
            subst husNil; subst hcvNil
            exact hQ valp (H.incAtN valp 1) m1 hle1.to_on hm1Inv fun _ =>
              ⟨dvVal, liveExprIn_mono hle1 hval,
               fun _ _ => Or.inl (heapIncAt_nonFreeAt (heapIncAt_of_incAtN hrcVal) ⟨objVal, hValH⟩),
               fun e' A htr heT => by
                 simpa [hinstId] using lkUnfoldConst_isDefEq hMeta hwfC hfind hlenEq htr heT⟩

private theorem sf_applyRevArgs_spec {cfg env lkenv Ψ fvSt} {Δ : VLCtx} {lps : List LkName}
    {k : Nat} {raw : BitVec 64} {E1 : BitVec 64 → Prop}
    (revP : List (BitVec 64)) (revE : List LkExpr) (hlen : revP.length = revE.length)
    (capRaw : Nat) (Hstart : LkHeapMap) (dyn0 : SfTcDyn) (cs0 : SfTcCaches)
    (hcsStart : cs0.Wf env lkenv lps fvSt Hstart)
    (hArgsStart : ∀ i (hi : i < revP.length) (hi' : i < revE.length),
      LiveExprIn Hstart (revP[i]'hi) (revE[i]'hi') ∧
      SfTcRootSet lkenv Hstart dyn0 cs0 E1 (revP[i]'hi)) :
    let S0 : BitVec 64 → Prop := fun p =>
      SfTcRootSet lkenv Hstart dyn0 cs0 E1 p ∧ ∃ o, Hstart p = some o
    ∀ (rem : Nat) (_hrem : rem ≤ revP.length) (H : LkHeapMap) (cur : BitVec 64) (curE : LkExpr)
      (m : Mem 64) (Q : Post [i64]),
      Hstart ⊆_heap H →
      LkDecOomSafeOnExt cfg.M H S0 cur →
      LiveExprIn H cur curE →
      (∃ (R : Mem 64 → Prop),
        LkHeapTcWf cfg.M H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
        dyn0.fl.toNat ≤ k ∧ SfCtxCompat env lkenv lps fvSt Δ ∧
        VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
        (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (cs0.bufLive.insert raw capRaw) ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn0.head dyn0.numIdx cfg.pool cfg.defSafety dyn0.er
           dyn0.lpP dyn0.recD dyn0.maxRecD dyn0.fl dyn0.err dyn0.pad dyn0.d1 dyn0.d2 dyn0.dn
           cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
         cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs0.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer Hstart cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
         array64 raw revP ⋆
         region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R) m) →
      (∀ out H' m', LkHeapLeOn S0 Hstart H' →
        (∃ (R : Mem 64 → Prop),
          LkHeapTcWf cfg.M H' ∧ (∀ p o, H' p = some o → LkObjCsSzWf o) ∧
          (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (cs0.bufLive.insert raw capRaw) ⋆
           lkTypeCheckerMem cfg.tc cfg.st dyn0.head dyn0.numIdx cfg.pool cfg.defSafety dyn0.er
             dyn0.lpP dyn0.recD dyn0.maxRecD dyn0.fl dyn0.err dyn0.pad dyn0.d1 dyn0.d2 dyn0.dn
             cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs0.mem cfg.st ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           lkEnvLiveMemVer Hstart cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
           array64 raw revP ⋆
           region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R) m') →
        (out ≠ 0#64 → LiveExprIn H' out (lkMkAppSpine curE (revE.take rem).reverse)) →
        Q (out, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.rt raw rem cur Q m := by
  intro S0 rem; induction rem with
  | zero =>
    intro _ H cur curE m Q hleS _ hcur ⟨R, htc, hcs0, _, _, _, _, hmem⟩ hQ
    exact hQ cur H m hleS.to_on ⟨R, htc, hcs0, hmem⟩ fun _ => by simpa [lkMkAppSpine] using hcur
  | succ r ih =>
    intro hrem H cur curE m Q hleS hOomCur hcur ⟨R, htc, hcs0, hfl, hcompat, hwf, hnd, hmem⟩ hQ
    have hrLt : r < revP.length := by omega
    have hrLtE : r < revE.length := by omega
    have hwfH := lkTwoZoneExt_heapWf (by fperm hmem)
    let arg := revP[r]'hrLt
    let argE := revE[r]'hrLtE
    have hargStart := hArgsStart r hrLt hrLtE
    have hargLive : LiveExprIn H arg argE := liveExprIn_mono hleS hargStart.1
    have hSarg : S0 arg := ⟨hargStart.2, (liveExpr_ptr_props hargStart.1).2.2⟩
    let Fstep : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.tc cfg.st dyn0.head dyn0.numIdx cfg.pool cfg.defSafety dyn0.er
        dyn0.lpP dyn0.recD dyn0.maxRecD dyn0.fl dyn0.err dyn0.pad dyn0.d1 dyn0.d2 dyn0.dn
        cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVer Hstart cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
      region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R ⋆
      array64 raw revP ⋆ cs0.mem cfg.st
    have hExtFr : LkExtFramed (cs0.bufLive.insert raw capRaw) Fstep := by
      have hArrMem : ∀ mA, array64 raw revP mA → raw ∈ mA := by
        cases hrv : revP with
        | nil => rw [hrv] at hrLt; simp at hrLt
        | cons x xs =>
          intro mA hmA; rw [array64_cons] at hmA
          exact sep_mem_of_left hmA fun _ => cell64_mem_base
      have h1 : LkExtFramed (cs0.bufLive.insert raw capRaw) (array64 raw revP ⋆ cs0.mem cfg.st) :=
        lkExtFramed_insert hArrMem (sfTcCaches_extFramed hcsStart)
      intro q c hqc m' hm'
      have h2 : ((array64 raw revP ⋆ cs0.mem cfg.st) ⋆
          (lkTypeCheckerMem cfg.tc cfg.st dyn0.head dyn0.numIdx cfg.pool cfg.defSafety dyn0.er
            dyn0.lpP dyn0.recD dyn0.maxRecD dyn0.fl dyn0.err dyn0.pad dyn0.d1 dyn0.d2 dyn0.dn
            cfg.hooks cfg.natMax ⋆
          cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
          cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
          cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
          lkEnvLiveMemVer Hstart cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
          region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R)) m' := by
        dsimp only [Fstep] at hm'; fperm hm'
      exact sep_mem_of_left h2 (h1 q c hqc)
    obtain ⟨Fsp, hsp⟩ : ∃ Fsp, (array64 raw revP ⋆ Fsp) m := ⟨_, by fperm hmem⟩
    rw [array64_focus raw revP hrLt, Nat.mul_comm 8 r] at hsp
    refine ⟨arg, _, by fperm hsp, ?_⟩
    have hargPtr : LiveObjPtrOrNull H arg := Or.inr (Or.inr (liveExpr_ptr_props hargLive).2.2)
    have hmFstep : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (cs0.bufLive.insert raw capRaw) ⋆
        Fstep) m := by dsimp only [Fstep]; fperm hmem
    have hrcArg : ∀ oa, H arg = some oa → oa.hdr.rc ≠ 0#32 :=
      fun oa hoa => lkTwoZoneExt_rc_ne0 hmFstep arg oa hoa
    refine sfTcInv_inc_step htc hcs0 hargPtr hmFstep fun m1 htc1 hcs01 hm1 => ?_
    let H1 := H.incAtN arg 1
    have hle1 := lkHeapLe_of_incAtN H arg 1
    have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hcs01
    obtain ⟨fHdr, Rf, hmF⟩ := lkLiveHeapInv_extract_expr_data hinv1 (liveExprIn_mono hle1 hcur)
    obtain ⟨aHdr, Ra, hmA⟩ := lkLiveHeapInv_extract_expr_data hinv1 (liveExprIn_mono hle1 hargLive)
    obtain ⟨regs1, live1, rm1, R1, hmU1, _, hKeep1, hIns1⟩ := lkTwoZoneExt_unpack_mh hm1
    refine ⟨fHdr, aHdr, curE.data, argE.data, regs1, live1, rm1, R1, ⟨Rf, hmF⟩, ⟨Ra, hmA⟩, hmU1,
      fun m1' _ hm1' => ?_,
      fun nxt m2 ⟨regs2, cap2, hgeom2, hnx0, hnxAl, hnxNs, h32le, hcapAc2, hnone2, hm2⟩ => ?_⟩
    · -- OOM in `lk_expr_mk_app`: drop `cur` (preserving `HeapIncAt arg`), then drop `arg` non-free!
      have hm1Ext := hKeep1 regs1 m1' (sameRegionsGeom_refl regs1) hm1'
      have hInc1 := heapIncAt_of_incAtN (H := H) (v := arg) hrcArg
      obtain ⟨oa0, hoa0⟩ := (liveExpr_ptr_props hargLive).2.2
      have hDropArg : ∀ (H2 : LkHeapMap) (m2 : Mem 64),
          LkHeapLeOn S0 Hstart H2 → LkHeapTcWf cfg.M H2 →
          (∀ p o, H2 p = some o → LkObjCsSzWf o) → LkDecNonFreeAt H2 arg →
          (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (cs0.bufLive.insert raw capRaw) ⋆
            Fstep) m2 →
          lkDecExtCoreSpec (cfg.rt, arg, ()) m2 (fun _ m3 => Q (0#64, ()) m3)
            (fun _ _ _ _ => False) := fun H2 m2 hleS2 htc2 hcs2 hnfArg2 hm2' =>
        lkTwoZoneExt_dec_nonfree_step hExtFr hm2' hnfArg2 fun m3 hm3 =>
          hQ 0#64 (H2.decSharedAt arg) m3 (hleS2.trans (lkHeapLe_of_decSharedAt H2 arg).to_on)
            ⟨R, lkHeapTcWf_decSharedAt htc2 arg, lkObjCsSzWf_decSharedAt_u hcs2,
             by dsimp only [Fstep] at hm3; fperm hm3⟩ (fun h => absurd rfl h)
      rcases hOomCur with hnfCur | ⟨eoC, stepsC, hCurH, hLastC, hDropC⟩
      · by_cases hca : cur = arg
        · subst hca
          refine lkTwoZoneExt_dec_nonfree_step hExtFr hm1Ext (heapIncAt_nonFreeAt hInc1 ⟨oa0, hoa0⟩)
            fun m2 hm2' => ?_
          have hnfA2 : LkDecNonFreeAt (H1.decSharedAt arg) arg := by
            have hH1c : H1 arg = some { oa0 with hdr := lkIncRcN oa0.hdr 1 } := by
              unfold H1 LkHeapMap.incAtN; rw [hoa0]; simp [LkHeapMap.insert]
            unfold LkHeapMap.decSharedAt; rw [hH1c]; dsimp only
            refine Or.inr (Or.inr ⟨{ oa0 with hdr := lkDecRc1 (lkIncRcN oa0.hdr 1) },
              by simp [LkHeapMap.insert], ?_⟩)
            rcases lkDecRc1_incRcN_eq_or_sticky oa0.hdr (hrcArg oa0 hoa0) with hEq | hrc'
            · dsimp only; rw [hEq]
              rcases hnfCur with h0 | hsc | ⟨oc, hoc, hnl⟩
              · exact absurd h0 (hwfH arg oa0 hoa0).1
              · rw [(hwfH arg oa0 hoa0).2] at hsc; cases hsc
              · rw [hoa0] at hoc; injection hoc with he; subst he; exact hnl
            · exact rcAtLeast1More_not_lastRef hrc' (hrcArg oa0 hoa0)
          exact hDropArg (H1.decSharedAt arg) m2
            (hleS.to_on.trans (hle1.to_on.trans (lkHeapLe_of_decSharedAt H1 arg).to_on))
            (lkHeapTcWf_decSharedAt htc1 arg) (lkObjCsSzWf_decSharedAt_u hcs01) hnfA2 hm2'
        · have hnfCur1 : LkDecNonFreeAt H1 cur := by
            rcases hnfCur with rfl | hsc | ⟨oc, hoc, hnl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hsc)
            · exact Or.inr (Or.inr ⟨oc, by dsimp only [H1]; rw [hInc1.1 cur hca]; exact hoc, hnl⟩)
          refine lkTwoZoneExt_dec_nonfree_step hExtFr hm1Ext hnfCur1 fun m2 hm2' => ?_
          have hnfA2 : LkDecNonFreeAt (H1.decSharedAt cur) arg := by
            have hH1a : H1 arg = some { oa0 with hdr := lkIncRcN oa0.hdr 1 } := by
              unfold H1 LkHeapMap.incAtN; rw [hoa0]; simp [LkHeapMap.insert]
            have hDecA :
                (H1.decSharedAt cur) arg = some { oa0 with hdr := lkIncRcN oa0.hdr 1 } := by
              unfold LkHeapMap.decSharedAt; cases h1c : H1 cur with
              | none => exact hH1a
              | some _ => simp [LkHeapMap.insert, Ne.symm hca, hH1a]
            exact Or.inr (Or.inr ⟨_, hDecA,
              rcAtLeast1More_not_lastRef (rcAtLeast1More_inc1 oa0.hdr (hrcArg oa0 hoa0))
                (hrcArg oa0 hoa0)⟩)
          exact hDropArg (H1.decSharedAt cur) m2
            (hleS.to_on.trans (hle1.to_on.trans (lkHeapLe_of_decSharedAt H1 cur).to_on))
            (lkHeapTcWf_decSharedAt htc1 cur) (lkObjCsSzWf_decSharedAt_u hcs01) hnfA2 hm2'
      · by_cases hca : cur = arg
        · subst hca
          exfalso
          obtain ⟨_, hNoneB, hleB, _, _⟩ : ∃ H_base, H_base arg = none ∧
              LkHeapLeOn S0 H H_base ∧ LkHeapTcWf cfg.M H_base ∧
              ∀ p o, H_base p = some o → LkObjCsSzWf o :=
            lkDecOomSafeOnExt_app_fresh.lkWorklistDropOomSafe_never_in_dom_u stepsC arg eoC
              (H.erase arg) [] LkHeapMap.empty (lkHeapMap_erase_self H arg) hDropC
          obtain ⟨_, h1, _⟩ := hleB arg oa0 hSarg hoa0
          rw [hNoneB] at h1; cases h1
        · have hIncEr : HeapIncAt arg (H.erase cur) (H1.erase cur) := by
            refine ⟨fun q hqa => by
              by_cases hqc : q = cur
              · subst hqc; simp [LkHeapMap.erase]
              · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_erase_ne _ hqc]
                dsimp only [H1]; exact hInc1.1 q hqa, ?_⟩
            rw [lkHeapMap_erase_ne _ (Ne.symm hca), lkHeapMap_erase_ne _ (Ne.symm hca)]
            exact hInc1.2
          have hdropHi := lkWorklistDropOomSafe_incAtN hSarg ⟨oa0, hoa0⟩ stepsC cur eoC
            (H.erase cur) [] LkHeapMap.empty hDropC (H1.erase cur) hIncEr
          refine lkTwoZoneExt_dec_free_step hExtFr hm1Ext
            (by rw [hInc1.1 cur hca]; exact hCurH)
            hLastC hdropHi fun H2 m2 ⟨H_base, hInc', hleB, htcB, hcsB⟩ hm2' => ?_
          have hargBase : ∃ ob, H_base arg = some ob := by
            obtain ⟨ob, hob, _⟩ := hleB arg oa0 hSarg hoa0; exact ⟨ob, hob⟩
          exact hDropArg H2 m2
            (hleS.to_on.trans (hleB.trans (heapIncAt_to_heapLe hInc').to_on))
            (heapIncAt_to_heapTcWf hInc' htcB) (heapIncAt_to_csSzWf hInc' hcsB)
            (heapIncAt_nonFreeAt hInc' hargBase) hm2'
    · -- Success in `lk_expr_mk_app`: allocate fresh `nxt`, prove `LkDecOomSafeOnExt`, recurse!
      dsimp only; rw [ite_eq_right hnx0]
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 5 2 8, cap := cap2
          pay := .ctor [cur, arg] (scalarToBytes i64 (LkExpr.app curE argE).data) }
      have hcapLe2 : cap2 ≤ 2 ^ 64 := by rw [hcapAc2]; decide
      have hwfP : eo.pay.Wf eo.hdr cap2 := by
        dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
        exact ⟨by decide, by simp, by simp,
          by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe2⟩
      have hm2' : (MultiHeapInv cfg.rt regs2 (live1.insert nxt cap2) ⋆
          lkRtMetaMem cfg.rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr nxt eo.hdr ⋆ eo.pay.atPtr nxt cap2 ⋆ R1) m2 := by
        dsimp only [eo, LkObjPayload.atPtr]
        rw [array64_cons, array64_cons, array64_nil, sep_emp,
          show nxt + 8#64 + 8 = nxt + 16#64 by rw [BitVec.add_assoc]; rfl]
        simp only [List.length_cons, List.length_nil, scalarToBytes_length]
        rw [← lkExprMkAppData_eq_app_data curE argE]
        change (MultiHeapInv cfg.rt regs2 (live1.insert nxt cap2) ⋆
          lkRtMetaMem cfg.rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr nxt (lkMkCtorHdr 5 2 8) ⋆
          ((cell64 (nxt + 8#64) cur ⋆ cell64 (nxt + 16#64) arg) ⋆
           cell64 (nxt + 24#64) (lkExprMkAppData curE.data argE.data) ⋆
           region (nxt + 32#64) (cap2 - 32)) ⋆ R1) m2
        fperm hm2
      obtain ⟨hH1nxNone, hm2Ext⟩ := hIns1 nxt cap2 regs2 m2 eo.hdr eo.pay hgeom2 hnx0 hnxAl hnxNs
        (by dsimp only [eo, lkMkCtorHdr]; decide) hnone2 hwfP rfl hm2'
      let H2 := H1.insert nxt eo
      have hle12 : H1 ⊆_heap H2 := lkHeapLe_of_alloc hH1nxNone
      have hle02 : H ⊆_heap H2 := hle1.trans hle12
      have hHnxNone : H nxt = none := by
        cases h : H nxt with
        | none => rfl
        | some o => obtain ⟨_, h1, _⟩ := hle1 nxt o trivial h; rw [hH1nxNone] at h1; cases h1
      have hHstartNxNone : Hstart nxt = none := by
        cases h : Hstart nxt with
        | none => rfl
        | some o => obtain ⟨_, h1, _⟩ := hleS nxt o trivial h; rw [hHnxNone] at h1; cases h1
      have hnxNotS0 : ¬ S0 nxt := fun ⟨_, o, ho⟩ => by rw [hHstartNxNone] at ho; cases ho
      have hcurNeNx : cur ≠ nxt := fun h => by
        subst h; obtain ⟨o, ho⟩ := (liveExpr_ptr_props hcur).2.2; rw [hHnxNone] at ho; cases ho
      have hargNeNx : arg ≠ nxt := fun h => by
        subst h; obtain ⟨o, ho⟩ := (liveExpr_ptr_props hargLive).2.2; rw [hHnxNone] at ho; cases ho
      have hOomNxt : LkDecOomSafeOnExt cfg.M H2 S0 nxt :=
        lkDecOomSafeOnExt_app_fresh hwfH htc hcs0 hSarg (liveExpr_ptr_props hargLive).2.2 hrcArg
          hOomCur hH1nxNone (by dsimp only [eo, lkMkCtorHdr]; decide) rfl hnxNotS0 hcurNeNx hargNeNx
      have htc2 : LkHeapTcWf cfg.M H2 := by
        refine lkHeapTcWf_of_fresh_insert htc1 hH1nxNone hnx0 hnxNs
          (fun _ _ _ _ _ h => by cases h) (fun c hc => ?_) (fun ex hex => ?_)
        · simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · obtain ⟨oc, hoc⟩ := (liveExpr_ptr_props (liveExprIn_mono hle1 hcur)).2.2
            exact Or.inr (Or.inr ⟨oc, hoc⟩)
          · obtain ⟨oa, hoa⟩ := (liveExpr_ptr_props (liveExprIn_mono hle1 hargLive)).2.2
            exact Or.inr (Or.inr ⟨oa, hoa⟩)
        · cases ex with
          | app f a =>
            rcases hex with ⟨fp, ap, hcApp, hf, ha⟩
            rcases hcApp with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpers, _⟩⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              dsimp only [eo] at hp; injection hp with hOb _; injection hOb with h1 htl
              injection htl with h2; subst h1; subst h2
              have hfEq : f = curE := liveExprIn_func (lkTwoZoneExt_heapWf hm2Ext) hf
                (liveExprIn_mono hle02 hcur)
              have haEq : a = argE := liveExprIn_func (lkTwoZoneExt_heapWf hm2Ext) ha
                (liveExprIn_mono hle02 hargLive)
              rw [hfEq, haEq]
              exact ⟨Nat.zero_le _, ⟨(htc.2.2 cur curE hcur).2, (htc.2.2 arg argE hargLive).2⟩⟩
            · cases hpers
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
          | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
            have htag5 : ∀ t objs sc, LkTwoZoneCtor H2 LkPersistMap.empty nxt t objs sc → t = 5 :=
              fun _ _ _ ⟨_, _, h⟩ => by
                rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩
                · simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
                  dsimp only [eo, lkMkCtorHdr] at htg; exact htg.symm
                · cases hp
            first
            | (rcases hex with ⟨_, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide))
            | (rcases hex with ⟨_, _, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide))
            | (rcases hex with ⟨_, _, _, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide))
      have hcs2 : ∀ q o, H2 q = some o → LkObjCsSzWf o := by
        intro q o hq; by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
          have h1 : lkCtorAlignedSize [cur, arg].length
              (scalarToBytes i64 (LkExpr.app curE argE).data).length = 32 := by
            simp only [List.length_cons, List.length_nil, scalarToBytes_length]
            unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; decide
          let obj : LkHeapObj :=
            { hdr := lkMkCtorHdr 5 [cur, arg].length
                (scalarToBytes i64 (LkExpr.app curE argE).data).length,
              cap := cap2,
              pay := .ctor [cur, arg] (scalarToBytes i64 (LkExpr.app curE argE).data) }
          have h2 : LkObjCsSzWf obj :=
            lkObjCsSzWf_mkCtor (by rw [h1]; decide) (by rw [h1]; exact h32le)
          have hEqObj : obj = eo := by
            dsimp only [obj, eo]
            rw [show [cur, arg].length = 2 from rfl,
              show (scalarToBytes i64 (LkExpr.app curE argE).data).length = 8 from by
                rw [scalarToBytes_length]; rfl]
          exact hEqObj ▸ h2
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact hcs01 q o hq
      have hCtorApp : LkTwoZoneCtor H2 LkPersistMap.empty nxt 5 [cur, arg]
          (scalarToBytes i64 (LkExpr.app curE argE).data) :=
        ⟨hnx0, hnxNs, Or.inl ⟨eo, by simp [H2, LkHeapMap.insert],
          by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
      have hnxtLive : LiveExprIn H2 nxt (.app curE argE) :=
        ⟨cur, arg, hCtorApp, liveExprIn_mono hle02 hcur, liveExprIn_mono hle02 hargLive⟩
      refine ih (by omega) H2 nxt (.app curE argE) m2 Q (hleS.trans hle02) hOomNxt hnxtLive
        ⟨R, htc2, hcs2, hfl, hcompat, hwf, hnd, by dsimp only [Fstep] at hm2Ext; fperm hm2Ext⟩
        fun out H3 m3 hleS3 hst3 hout =>
          hQ out H3 m3 hleS3 hst3 fun ho0 => by
            have htk : (revE.take (r + 1)).reverse = argE :: (revE.take r).reverse := by
              rw [List.take_succ_eq_append_getElem hrLtE, List.reverse_append]; simp [argE]
            rw [htk]; simpa [lkMkAppSpine] using hout ho0

private theorem lkDecOomSafeOnExt_anti_S {M : Nat} {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    {p : BitVec 64} (hsub : ∀ q, S1 q → S2 q) (h : LkDecOomSafeOnExt M H S2 p) :
    LkDecOomSafeOnExt M H S1 p := by
  rcases h with hnf | ⟨eo, steps, hH, hl, hd⟩
  · exact Or.inl hnf
  · exact Or.inr ⟨eo, steps, hH, hl,
      lkWorklistDropOomSafe_mono (fun H' ⟨hle, htc, hcs⟩ => ⟨hle.anti hsub, htc, hcs⟩)
        steps p eo (H.erase p) [] LkHeapMap.empty hd⟩

private theorem lkMkAppSpine_inj : ∀ (a b : LkExpr) (xs ys : List LkExpr),
    (∀ x y, a ≠ .app x y) → (∀ x y, b ≠ .app x y) →
    lkMkAppSpine a xs.reverse = lkMkAppSpine b ys.reverse → a = b ∧ xs = ys := by
  intro a b xs; induction xs with
  | nil =>
    intro ys ha hb heq
    cases ys with
    | nil => exact ⟨by simpa [lkMkAppSpine] using heq, rfl⟩
    | cons y yr =>
      simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.reverse_nil] at heq
      exact absurd heq (ha _ _)
  | cons x xr ih =>
    intro ys ha hb heq
    cases ys with
    | nil =>
      simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.reverse_nil] at heq
      exact absurd heq.symm (hb _ _)
    | cons y yr =>
      simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil] at heq
      injection heq with h1 h2; subst h2
      obtain ⟨hab, hxy⟩ := ih yr ha hb h1; exact ⟨hab, congrArg (x :: ·) hxy⟩

private theorem liveExpr_appSpine_reach {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {S : BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) (hcl : HeapClosed H S) :
    ∀ {e : BitVec 64} {eE : LkExpr}, S e → LiveExprIn H e eE →
      ∃ (hd : BitVec 64) (fnE : LkExpr) (revP : List (BitVec 64)) (revE : List LkExpr),
        (∀ f a, fnE ≠ .app f a) ∧ LiveExprIn H hd fnE ∧
        revP.length = revE.length ∧
        (∀ i (hi : i < revP.length) (hi' : i < revE.length),
          LiveExprIn H (revP[i]'hi) (revE[i]'hi') ∧ S (revP[i]'hi)) ∧
        eE = lkMkAppSpine fnE revE.reverse ∧
        lkAppSpineMem m e hd revP.length ∧ lkAppRevArgsMem m e hd revP := by
  intro e eE; induction eE generalizing e with
  | app f a ihf _ =>
    intro hSe he; rcases he with ⟨fp, ap, hc, hf, ha⟩
    have hEdges : TwoZoneEdge H LkPersistMap.empty e fp ∧
        TwoZoneEdge H LkPersistMap.empty e ap :=
      ⟨Or.inl ⟨5, [fp, ap], _, hc, by simp⟩, Or.inl ⟨5, [fp, ap], _, hc, by simp⟩⟩
    have hSfp : S fp := hcl _ _ hSe hEdges.1
    have hSap : S ap := hcl _ _ hSe hEdges.2
    obtain ⟨hd, fnE, revP, revE, hna, hhd, hlen, hargs, hsp, hsm, hrm⟩ := ihf hSfp hf
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hm
    refine ⟨hd, fnE, ap :: revP, a :: revE, hna, hhd, by simp [hlen], fun i hi hi' => ?_,
      ?_, ?_, ?_⟩
    · cases i with
      | zero => exact ⟨ha, hSap⟩
      | succ j =>
        exact hargs j (by simp only [List.length_cons] at hi; omega)
          (by simp only [List.length_cons] at hi'; omega)
    · simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil]; exact congrArg (LkExpr.app · a) hsp
    · exact ⟨hc.2.1, hdr, fp, _, BitVec.eq_of_toNat_eq (by simpa using htag), by fperm hm, hsm⟩
    · exact ⟨fp, _, _, by fperm hm, by fperm hm, hrm⟩
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro _ he
    obtain ⟨hd, fnE, revP, revE, hna', hhd, hlen, _, hsp, hsm, hrm⟩ :=
      liveExpr_appSpine_nonApp hinv he fun _ _ h => by cases h
    have hrevENil : revE = [] := by
      cases revE with
      | nil => rfl
      | cons y yr =>
        simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
          List.foldl_nil] at hsp
        cases hsp
    have hnil : revP = [] := by
      cases revP with
      | nil => rfl
      | cons _ _ => rw [hrevENil] at hlen; simp at hlen
    subst hnil
    exact ⟨hd, fnE, [], revE, hna', hhd, hlen, (fun _ hi _ => by cases hi), hsp, hsm, hrm⟩

private theorem sf_dec_scalar1_spec {cfg env lkenv Ψ fvSt H Δ lps k m} {Q : Post [i32]}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hQ : ∀ r m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.rt, 1#64, ()) m Q (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  have hEq : H.decSharedAt 1#64 = H := by
    unfold LkHeapMap.decSharedAt; cases h : H 1#64 with
    | none => rfl
    | some o => have hns := (hwfH 1#64 o h).2; simp [isTaggedScalar] at hns
  rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R ⋆ cs.mem cfg.st
  refine lkTwoZoneExt_dec_nonfree_step (F := Frest)
    (lkExtFramed_sep_right (sfTcCaches_extFramed hcs))
    (by dsimp only [Frest]; fperm hmem) (Or.inr (Or.inl (by decide))) fun m' hm' => ?_
  rw [hEq] at hm'
  exact hQ 0#32 m' ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp,
    by dsimp only [Frest] at hm'; fperm hm'⟩

private theorem sf_unfoldAppSpine_afterCore_spec {cfg env lkenv Ψ fvSt H0 H2 Δ lps k e eE e' A
    fnE} {revE : List LkExpr} {f fE m2} {E : BitVec 64 → Prop} {Q : Post [i64]}
    (hMeta : SfTcCicEnvMeta env lkenv)
    (hm2 : SfTcCicInvAt cfg env lkenv Ψ fvSt H2 Δ lps k m2)
    (hle02 : LkHeapLeOn (HeapReach H0 E) H0 H2)
    (he2 : LiveExprIn H2 e eE) (hfLive : LiveExprIn H2 f fE)
    (hfOom : ∀ S : BitVec 64 → Prop, HeapClosed H2 S → LkDecOomSafeOnExt cfg.M H2 S f)
    (hna : ∀ x y, fnE ≠ .app x y) (hspEq : eE = lkMkAppSpine fnE revE.reverse)
    (hrevSmall : revE.length < 2 ^ 64)
    (htr : TrExprS env lkenv lps Δ eE e') (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hfSem : ∀ fn0' B, TrExprS env lkenv lps Δ fnE fn0' →
      env.HasType lps.length Δ.toVCtx fn0' B →
      ∃ fn1', TrExprS env lkenv lps Δ fE fn1' ∧ env.IsDefEq lps.length Δ.toVCtx fn0' fn1' B)
    (hQ : ∀ nxt H' m', LkHeapLeOn (HeapReach H0 E) H0 H' →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (nxt ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ nxt r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (nxt, ()) m') :
    let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
      if ret = 0#64 then
        lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
        lkCps lkTcU64VecFreeSpec (cfg.rt, data, ()) (fun () =>
        lkCps lkDecExtCoreSpec (cfg.rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
      else
        lkCps (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (cfg.rt, f, data, sz, ())
          (fun (out, ()) m5 =>
            if out = 0#64 then
              lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (cfg.rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
            else
              lkCps lkTcU64VecFreeSpec (cfg.rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
    lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
      if n = 0#64 then cont 0#64 0#64 e m3
      else lkCps lkTcU64VecAllocSpec (cfg.rt, 0#64, n, ()) (fun (raw, ()) m4 =>
        if raw = 0#64 then cont 0#64 0#64 0#64 m4
        else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
          cont raw n hd m5) m4) m3) m2 := by
  intro cont
  have hwfC := sf_inv_ctx_wf hm2
  let E1 : BitVec 64 → Prop := fun p => E p ∨ p = e
  have hEdge02 : ∀ p q, HeapReach H0 E p → TwoZoneEdge H0 LkPersistMap.empty p q →
      TwoZoneEdge H2 LkPersistMap.empty p q := by
    intro p q hp hedge
    rcases hedge with ⟨t, objs, sc, hc, hq⟩ | ⟨elems, ha, hq⟩
    · exact Or.inl ⟨t, objs, sc, lkTwoZoneCtor_monoOn hle02.to_lkHeapMonoOn hp hc, hq⟩
    · exact Or.inr ⟨elems, lkArrayPtrs_monoOn hle02.to_lkHeapMonoOn hp ha, hq⟩
  have lift02 : ∀ {H3}, LkHeapLeOn (HeapReach H2 E) H2 H3 → LkHeapLeOn (HeapReach H0 E) H0 H3 :=
    fun hle23 => hle02.trans (hle23.anti fun p hp => by
      induction hp with
      | root h => exact TwoZoneReach.root h
      | @step p q hp0 hedge ih => exact .step ih (hEdge02 p q hp0 hedge))
  have hOomCont : ∀ m3, SfTcCicInvAt cfg env lkenv Ψ fvSt H2 Δ lps k m3 →
      cont 0#64 0#64 0#64 m3 := by
    intro m3 ⟨R3, dyn3, cs3, htc3, hcs03, hcs3, hfl3, hcompat3, hwf3, hnd3, hch3, hlp3, hmem3⟩
    dsimp only [cont]; rw [ite_eq_left rfl]
    refine sf_setErr_zero_frame (by fperm hmem3) fun err' m4 hm4 => ?_
    have hm4Inv : SfTcCicInvAt cfg env lkenv Ψ fvSt H2 Δ lps k m4 :=
      ⟨R3, { dyn3 with err := err' }, cs3, htc3, hcs03, hcs3, hfl3, hcompat3, hwf3, hnd3,
       hch3, hlp3, by fperm hm4⟩
    dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    exact sf_dec_oom_inv_spec (E := E) hm4Inv hfOom fun _ H4 m5 hle24 hm5 =>
      hQ 0#64 H4 m5 (lift02 hle24) hm5 fun h => absurd rfl h
  obtain ⟨_, fn2, revP2, revE2, hna2, _, hlen2, _, hspEq2, hspMem2, _⟩ :=
    liveExpr_appSpine hm2.to_liveHeapInv he2
  have hfnEq := lkMkAppSpine_inj fn2 fnE revE2 revE hna2 hna (hspEq2.symm.trans hspEq)
  have hnLt64 : revP2.length < 2 ^ 64 := by rw [hlen2, hfnEq.2]; exact hrevSmall
  refine ⟨_, revP2.length, hspMem2, ?_⟩; dsimp only
  by_cases hn0 : BitVec.ofNat 64 revP2.length = 0#64
  · rw [ite_eq_left hn0]; dsimp only [cont]; rw [ite_eq_right (liveExpr_ptr_props he2).1]
    have hlen0 : revP2.length = 0 := by
      have h := congrArg BitVec.toNat hn0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h; exact h
    have hrevNil : revE = [] := by
      rw [← hfnEq.2]; cases revE2 with | nil => rfl | cons _ _ => simp [hlen2] at hlen0
    dsimp only [lkCps, lkApplyRevArgsLiveSpec]
    refine ⟨by decide, ?_⟩
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; dsimp only [lkApplyRevArgsLiveLoop]
    rw [ite_eq_right (liveExpr_ptr_props hfLive).1]
    dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    refine sf_dec_scalar1_spec hm2 fun _ m3 hm3 => hQ f H2 m3 hle02 hm3 fun _ => ?_
    have htrFn : TrExprS env lkenv lps Δ fnE e' := by
      have heq : eE = fnE := by simpa [hrevNil, lkMkAppSpine] using hspEq
      rw [← heq]; exact htr
    obtain ⟨r', hrTr, hdef⟩ := hfSem e' A htrFn heT
    exact ⟨r', ⟨fE, hfLive, hrTr⟩, hdef⟩
  · rw [ite_eq_right hn0]; dsimp only [lkCps, lkTcU64VecAllocSpec]
    by_cases hBig : (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 revP2.length) = true
    · rw [ite_eq_left hBig, ite_eq_left rfl]; exact hOomCont m2 hm2
    · rw [ite_eq_right hBig, ite_eq_left rfl]
      have hnLe : revP2.length ≤ 0x01000000 := by
        have hlt : ¬ ((0x01000000#64 : BitVec 64).toNat <
            (BitVec.ofNat 64 revP2.length).toNat) := fun h => by
          apply hBig; unfold BitVec.ult; exact decide_eq_true h
        rw [show (BitVec.ofNat 64 revP2.length).toNat = revP2.length from by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]] at hlt
        have : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := rfl; omega
      have hnPos : 0 < revP2.length :=
        Nat.pos_of_ne_zero fun h0 => hn0 (by rw [h0])
      rcases hm2 with ⟨R2, dyn2, cs2, htc2, hcs02, hcs2, hfl2, hcompat2, hwf2, hnd2, hch2, hlp2,
        hmem2⟩
      let Fr2 : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.tc cfg.st dyn2.head dyn2.numIdx cfg.pool cfg.defSafety dyn2.er
          dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn
          cfg.hooks cfg.natMax ⋆
        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
        region (cfg.st + 24#64) 16 ⋆ cs2.mem cfg.st ⋆
        cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
        lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R2
      refine lkTwoZoneExt_malloc_buf (F := Fr2) (by dsimp only [Fr2]; fperm hmem2)
        fun raw m3 hres => ?_
      rcases hres with ⟨rfl, hm3⟩ |
        ⟨capRaw, hrawNe, _, hszLe, _, h16, _, hfitRaw, hrawNone, _, hm3⟩
      · dsimp only; rw [ite_eq_left rfl]
        exact hOomCont m3 ⟨R2, dyn2, cs2, htc2, hcs02, hcs2, hfl2, hcompat2, hwf2, hnd2, hch2,
          hlp2, by dsimp only [Fr2] at hm3; fperm hm3⟩
      · dsimp only; rw [ite_eq_right hrawNe]
        have h8n : ((BitVec.ofNat 64 revP2.length) <<< (3 : Nat)).toNat = 8 * revP2.length := by
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
            Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        rw [h8n] at hszLe
        have hspRaw := region_split_r (p := raw) (n1 := 8 * revP2.length)
          (n2 := capRaw - 8 * revP2.length) (n := capRaw) (by omega) (by omega)
          (by fperm hm3 : (region raw capRaw ⋆ _) m3)
        obtain ⟨mArr, mSp, hu3, hd3, hmReg, hmSp⟩ := sep_iff.mp hspRaw
        obtain ⟨old, holdLen, hmArr⟩ := region_to_array64 revP2.length (by omega) hmReg
        have hinvSp : LkLiveHeapInv cfg.rt H2 mSp :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hmSp) hcs02
        let SR := SfTcRootSet lkenv H2 dyn2 cs2 E1
        have heInSR : SR e := TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl)))))
        obtain ⟨hdS, fnS, revPS, revES, hnaS, hhdS, hlenS, hargsS, hspEqS, _, hrevSp⟩ :=
          liveExpr_appSpine_reach hinvSp (heapClosed_reach H2 _) heInSR he2
        have hfnEqS := lkMkAppSpine_inj fnS fnE revES revE hnaS hna (hspEqS.symm.trans hspEq)
        have hlenPS : revPS.length = revP2.length := by
          rw [hlenS, hfnEqS.2, ← hfnEq.2, hlen2]
        refine ⟨hdS, revPS, old, mSp, fun _ => True,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, hlenPS],
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; exact holdLen,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega,
          hrevSp, trivial, sep_iff.mpr ⟨mArr, mSp, hu3, hd3, hmArr, rfl⟩, fun m4 hm4 => ?_⟩
        dsimp only [cont]; rw [ite_eq_right (liveExpr_ptr_props hhdS).1]
        have hm4Full :
            (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (cs2.bufLive.insert raw capRaw) ⋆
            lkTypeCheckerMem cfg.tc cfg.st dyn2.head dyn2.numIdx cfg.pool cfg.defSafety dyn2.er
              dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn
              cfg.hooks cfg.natMax ⋆
            cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
            cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs2.mem cfg.st ⋆
            cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
            lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
            array64 raw revPS ⋆
            region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
            R2) m4 := by
          have h1 := sep_mono (fun _ hx => by subst hx; exact hmSp)
            (by fperm hm4 : (Eq mSp ⋆ array64 raw revPS) m4)
          rw [hlenPS]; dsimp only [Fr2] at h1; fperm h1
        dsimp only [lkCps, lkApplyRevArgsLiveSpec]
        refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, ← hlenPS]
        refine sf_applyRevArgs_spec revPS revES hlenS capRaw H2 dyn2 cs2 hcs2 hargsS
          revPS.length (Nat.le_refl _) H2 f fE m4 _ (LkHeapLe.refl H2)
          (lkDecOomSafeOnExt_anti_S (fun _ h => h.1) (hfOom SR (heapClosed_reach H2 _))) hfLive
          ⟨R2, htc2, hcs02, hfl2, hcompat2, hwf2, hnd2, hm4Full⟩
          fun out H3 m5 hleS23 ⟨R3, htc3, hcs03, hm5⟩ hout => ?_
        have hle23 : LkHeapLeOn SR H2 H3 := fun p o hS hp => hleS23 p o ⟨hS, o, hp⟩ hp
        have hleE23 : LkHeapLeOn (HeapReach H2 E) H2 H3 :=
          hle23.anti fun p hp => by
            induction hp with
            | root h => exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h)))))
            | step _ hedge ih => exact .step ih hedge
        have hcs3 := sfTcCaches_wf_mono_on hle23 (heapClosed_reach H2 _)
          (fun q hq => TwoZoneReach.root (Or.inr (Or.inr (Or.inl hq)))) hcs2
        have hch3 := liveVLCtxChainWf_mono_on hle23 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inl rfl)) hch2
        have hlp3 := liveLpsIn_mono_on hle23 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inr (Or.inl rfl))) hlp2
        have hEraseEq : (cs2.bufLive.insert raw capRaw).erase raw = cs2.bufLive := by
          funext q; by_cases hq : q = raw
          · subst hq; simp [AllocMap.erase, hrawNone]
          · simp [AllocMap.erase, AllocMap.insert, hq]
        have finishFree : ∀ (err' : BitVec 32) (retV : BitVec 64) (mF : Mem 64),
            (LkTwoZoneExtInv cfg.rt H3 LkPersistMap.empty (cs2.bufLive.insert raw capRaw) ⋆
             lkTypeCheckerMem cfg.tc cfg.st dyn2.head dyn2.numIdx cfg.pool cfg.defSafety dyn2.er
               dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl err' dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn
               cfg.hooks cfg.natMax ⋆
             cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
             cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs2.mem cfg.st ⋆
             cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
             lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
             array64 raw revPS ⋆
             region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
             R3) mF →
            (retV ≠ 0#64 →
              ∃ r', denVOf env lkenv lps (LiveExprIn H3) Δ retV r' ∧
                env.IsDefEq lps.length Δ.toVCtx e' r' A) →
            lkCps lkTcU64VecFreeSpec (cfg.rt, raw, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.rt, 1#64, ()) (fun _ m8 => Q (retV, ()) m8)) mF := by
          intro err' retV mF hmF hRetSem
          dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_right hrawNe]
          let FrF : Mem 64 → Prop :=
            lkTypeCheckerMem cfg.tc cfg.st dyn2.head dyn2.numIdx cfg.pool cfg.defSafety dyn2.er
              dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl err' dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn
              cfg.hooks cfg.natMax ⋆
            cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
            cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
            cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
            lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
            R3 ⋆ cs2.mem cfg.st
          have hmFReg : (LkTwoZoneExtInv cfg.rt H3 LkPersistMap.empty
              (cs2.bufLive.insert raw capRaw) ⋆ region raw capRaw ⋆ FrF) mF := by
            have hA := sep_mono (fun _ ha => array64_to_region (by rw [hlenPS]; omega) ha)
              (by dsimp only [FrF]; fperm hmF : (array64 raw revPS ⋆
                (region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
                 (LkTwoZoneExtInv cfg.rt H3 LkPersistMap.empty (cs2.bufLive.insert raw capRaw) ⋆
                  FrF))) mF)
            have hMrg : ((region raw (8 * revPS.length) ⋆
                region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length)) ⋆
                (LkTwoZoneExtInv cfg.rt H3 LkPersistMap.empty (cs2.bufLive.insert raw capRaw) ⋆
                 FrF)) mF := by fperm hA
            rw [region_merge_eq (a := raw) (n1 := 8 * revPS.length)
              (n2 := capRaw - 8 * revPS.length) (n := capRaw)
              (by rw [hlenPS]; omega) (by omega)] at hMrg
            fperm hMrg
          refine lkTwoZoneExt_free_buf hrawNe (by omega) (AllocMap.insert_self _ _ _)
            (by rw [hEraseEq]; exact lkExtFramed_sep_right (sfTcCaches_extFramed hcs3))
            hmFReg fun m6 hm6 => ?_
          rw [hEraseEq] at hm6
          have hEnv3 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle23 (heapClosed_reach H2 _)
            (fun q nm hnm hf' =>
              TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, hnm, hf'⟩))))))
            (fun q ci hci ⟨nm, hf'⟩ =>
              TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, hci, hf'⟩)))))) hx)
            (by dsimp only [FrF] at hm6; fperm hm6 :
              (lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ _) m6)
          have hm6Inv : SfTcCicInvAt cfg env lkenv Ψ fvSt H3 Δ lps k m6 :=
            ⟨R3, { dyn2 with err := err' }, cs2, htc3, hcs03, hcs3, hfl2, hcompat2, hwf2, hnd2,
             hch3, hlp3, by fperm hEnv3⟩
          exact sf_dec_scalar1_spec hm6Inv fun _ m7 hm7 =>
            hQ retV H3 m7 (lift02 hleE23) hm7 hRetSem
        dsimp only; by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0]
          refine sf_setErr_zero_frame (by fperm hm5) fun err' m5' hm5' =>
            finishFree err' 0#64 m5' (by fperm hm5') fun h => absurd rfl h
        · rw [ite_eq_right ho0]
          refine finishFree dyn2.err out m5 hm5 fun _ => ?_
          have houtL : LiveExprIn H3 out (lkMkAppSpine fE revE.reverse) := by
            have h1 := hout ho0
            rw [List.take_of_length_le (by rw [hlenS]; exact Nat.le_refl _), hfnEqS.2] at h1
            exact h1
          obtain ⟨r', hrTr, hdef⟩ := lkUnfoldAppSpine_isDefEq hMeta hwfC hfSem revE
            (by rw [← hspEq]; exact htr) heT
          exact ⟨r', ⟨lkMkAppSpine fE revE.reverse, houtL, hrTr⟩, hdef⟩

/-- Extern 23 (`unfoldDef_sound`, ZERO MOCKS, ZERO global `hDisc`, ZERO `hEnvPow`, `[P0-4]`,
`[P1-3]`): discharges BOTH `lk_tc_unfold_definition` AND `lk_sf_tc_unfold_definition`
(Mode-V accel + delta-unfold + app-spine rebuild). -/
theorem sf_unfoldDef_sound {Γ cfg env lkenv Ψ fvSt H Δ lps k e eE e' A m} {E : BitVec 64 → Prop}
    {Q : Post [i64]} (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : ∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      LkNoNonMissingSyntaxMData (LiveNatIn H') m')
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, eE = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfPolyInstBridge cfg)
    (hEvict : ∀ H' v' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      SfMapEvictSafe cfg env lkenv Ψ fvSt H' Δ lps k .unfold v'
        (fun p => E p ∨ p = e ∨ p = v') m')
    (hQ : ∀ nxt H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (nxt ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ nxt r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (nxt, ()) m') :
    Γ "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  let E1 : BitVec 64 → Prop := fun p => E p ∨ p = e
  have hAfterPlain : ∀ (H1 : LkHeapMap) (m1 : Mem 64), H ⊆_heap H1 →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H1 Δ lps k m1 →
      SfUnfoldDefPlainSpec (cfg.tc, e, ()) m1 Q (fun _ _ _ _ => False) := by
    intro H1 m1 hle1 hm1
    have hinv1 := hm1.to_liveHeapInv; have he1 := liveExprIn_mono hle1 he
    have liftE1 : ∀ {H2}, LkHeapLeOn (HeapReach H1 E1) H1 H2 → LkHeapLeOn (HeapReach H E) H H2 :=
      fun hle12 => hle1.to_on.trans (hle12.anti fun p hp => by
        induction hp with
        | root h => exact TwoZoneReach.root (Or.inl h)
        | step _ hedge ih => exact .step ih (twoZoneEdge_mono hle1 hedge))
    have hNoSyn1 : ∀ H' m', H1 ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
        LkNoNonMissingSyntaxMData (LiveNatIn H') m' :=
      fun H' m' hle' hm' => hNoSyn H' m' (hle1.trans hle') hm'
    have hEv1 : ∀ H' v' m', H1 ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
        SfMapEvictSafe cfg env lkenv Ψ fvSt H' Δ lps k .unfold v' (fun p => E1 p ∨ p = v') m' :=
      fun H' v' m' hle' hm' => by
        have h := hEvict H' v' m' (hle1.trans hle') hm'; simpa only [E1, or_assoc] using h
    dsimp only [SfUnfoldDefPlainSpec, lkTcUnfoldDefinitionLiveSpec]
    refine liveExpr_objTag_ctor hinv1 he1 fun t _ _ _ _ _ => ?_; dsimp only
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]
      obtain ⟨hd1, fnE, revP1, revE, hna1, hhd1, _, _, hspEq, hspMem1, _⟩ :=
        liveExpr_appSpine hinv1 he1
      have hspB := hSpineSmall fnE revE.reverse hspEq
      have hrevSmall : revE.length < 2 ^ 64 := by simpa [List.length_reverse] using hspB.1
      refine ⟨hd1, _, hspMem1, ?_⟩
      dsimp only [lkCps]
      refine sf_unfoldCore_spec (E := E1) hMeta hm1 hNoSyn1 hhd1 ⟨hSmall, hspB.2⟩
        hBvr hPoly hEv1 fun f H2 m2 hle12 hm2 hf => ?_
      dsimp only
      by_cases hf0 : f = 0#64
      · rw [ite_eq_left hf0]; exact hQ 0#64 H2 m2 (liftE1 hle12) hm2 fun h => absurd rfl h
      · rw [ite_eq_right hf0]
        obtain ⟨fE, hfLive, hfOom, hfSem⟩ := hf hf0
        have he2 : LiveExprIn H2 e eE :=
          liveExprIn_mono_on hle12 (heapClosed_reach H1 _) (TwoZoneReach.root (Or.inr rfl)) he1
        have ⟨R2p, hR2p⟩ : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆ R0) m2 := by
          rcases hm2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmem2⟩
          exact ⟨_, by unfold lkTypeCheckerMem at hmem2; fperm hmem2⟩
        exact ⟨cfg.st, cfg.rt, R2p, hR2p,
          sf_unfoldAppSpine_afterCore_spec hMeta hm2 (liftE1 hle12) he2 hfLive
            hfOom hna1 hspEq hrevSmall htr heT hfSem hQ⟩
    · rw [ite_eq_right ht5]
      have hsp0 := hSpineSmall eE [] (by rfl)
      exact sf_unfoldCore_spec (E := E1) hMeta hm1 hNoSyn1 he1 ⟨hSmall, hsp0.2⟩ hBvr hPoly hEv1
        fun res H2 m2 hle12 hm2 hres => hQ res H2 m2 (liftE1 hle12) hm2 fun hr0 => by
          obtain ⟨rE, hrL, _, hdef⟩ := hres hr0
          obtain ⟨r', hrTr, hEq⟩ := hdef e' A htr heT
          exact ⟨r', ⟨rE, hrL, hrTr⟩, hEq⟩
  have hAfterSf : ∀ (H1 : LkHeapMap) (m1 : Mem 64), H ⊆_heap H1 →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H1 Δ lps k m1 →
      lkCps lkObjTagSpec (e, ()) (fun (t, ()) m2 =>
        if t = 5#32 then
          lkCps (lkSfTcUnfoldAppSpineSpec SfUnfoldCoreSpec lkDecExtCoreSpec
            (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)) (cfg.tc, e, ()) Q m2
        else lkCps SfUnfoldCoreSpec (cfg.tc, e, ()) Q m2) m1 := by
    intro H1 m1 hle1 hm1
    have hinv1 := hm1.to_liveHeapInv; have he1 := liveExprIn_mono hle1 he
    have liftE1 : ∀ {H2}, LkHeapLeOn (HeapReach H1 E1) H1 H2 → LkHeapLeOn (HeapReach H E) H H2 :=
      fun hle12 => hle1.to_on.trans (hle12.anti fun p hp => by
        induction hp with
        | root h => exact TwoZoneReach.root (Or.inl h)
        | step _ hedge ih => exact .step ih (twoZoneEdge_mono hle1 hedge))
    have hNoSyn1 : ∀ H' m', H1 ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
        LkNoNonMissingSyntaxMData (LiveNatIn H') m' :=
      fun H' m' hle' hm' => hNoSyn H' m' (hle1.trans hle') hm'
    have hEv1 : ∀ H' v' m', H1 ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
        SfMapEvictSafe cfg env lkenv Ψ fvSt H' Δ lps k .unfold v' (fun p => E1 p ∨ p = v') m' :=
      fun H' v' m' hle' hm' => by
        have h := hEvict H' v' m' (hle1.trans hle') hm'; simpa only [E1, or_assoc] using h
    refine liveExpr_objTag_ctor hinv1 he1 fun t _ _ _ _ _ => ?_; dsimp only
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]
      obtain ⟨hd1, fnE, revP1, revE, hna1, hhd1, _, _, hspEq, hspMem1, _⟩ :=
        liveExpr_appSpine hinv1 he1
      have hspB := hSpineSmall fnE revE.reverse hspEq
      have hrevSmall : revE.length < 2 ^ 64 := by simpa [List.length_reverse] using hspB.1
      dsimp only [lkCps, lkSfTcUnfoldAppSpineSpec]
      have ⟨R1p, hR1p⟩ : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆ R0) m1 := by
        rcases hm1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩
        exact ⟨_, by unfold lkTypeCheckerMem at hmem1; fperm hmem1⟩
      refine ⟨cfg.st, cfg.rt, R1p, hR1p, hd1, _, hspMem1, ?_⟩
      dsimp only [lkCps]
      refine sf_unfoldCore_spec (E := E1) hMeta hm1 hNoSyn1 hhd1 ⟨hSmall, hspB.2⟩
        hBvr hPoly hEv1 fun f H2 m2 hle12 hm2 hf => ?_
      dsimp only
      by_cases hf0 : f = 0#64
      · rw [ite_eq_left hf0]; exact hQ 0#64 H2 m2 (liftE1 hle12) hm2 fun h => absurd rfl h
      · rw [ite_eq_right hf0]
        obtain ⟨fE, hfLive, hfOom, hfSem⟩ := hf hf0
        have he2 : LiveExprIn H2 e eE :=
          liveExprIn_mono_on hle12 (heapClosed_reach H1 _) (TwoZoneReach.root (Or.inr rfl)) he1
        exact sf_unfoldAppSpine_afterCore_spec hMeta hm2 (liftE1 hle12) he2 hfLive
          hfOom hna1 hspEq hrevSmall htr heT hfSem hQ
    · rw [ite_eq_right ht5]
      have hsp0 := hSpineSmall eE [] (by rfl)
      exact sf_unfoldCore_spec (E := E1) hMeta hm1 hNoSyn1 he1 ⟨hSmall, hsp0.2⟩ hBvr hPoly hEv1
        fun res H2 m2 hle12 hm2 hres => hQ res H2 m2 (liftE1 hle12) hm2 fun hr0 => by
          obtain ⟨rE, hrL, _, hdef⟩ := hres hr0
          obtain ⟨r', hrTr, hEq⟩ := hdef e' A htr heT
          exact ⟨r', ⟨rE, hrL, hrTr⟩, hEq⟩
  constructor
  · exact hEnv.hUnfold _ _ _ _ (hAfterPlain H m (LkHeapLe.refl H) hm)
  · refine hEnv.hSfUnfold _ _ _ _ ?_
    have ⟨R0p, hR0p⟩ : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
        cell64 (cfg.tc + 104#64) cfg.hooks ⋆ R0) m := by
      rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩
      exact ⟨_, by unfold lkTypeCheckerMem at hmem0; fperm hmem0⟩
    refine ⟨cfg.st, cfg.rt, cfg.hooks, R0p, hR0p, ?_⟩
    by_cases hh0 : cfg.hooks = 0#64
    · rw [ite_eq_left hh0]; exact hAfterSf H m (LkHeapLe.refl H) hm
    · rw [ite_eq_right hh0]
      refine sf_accel_sound_spec hm he htr heT fun ar H1 m1 hle1 hm1 har => ?_
      obtain ⟨err, Re, hErr⟩ := sf_inv_err hm1
      refine ⟨err, Re, hErr, ?_⟩
      by_cases herr : err ≠ 0#32
      · rw [ite_eq_left herr]
        by_cases ha0 : ar ≠ 0#64
        · rw [ite_eq_left ha0]
          exact (har ha0).2 E _ fun _ H2 m2 hle02 hm2 =>
            hQ 0#64 H2 m2 hle02 hm2 fun h => absurd rfl h
        · rw [ite_eq_right ha0]
          exact hQ 0#64 H1 m1 hle1.to_on hm1 fun h => absurd rfl h
      · rw [ite_eq_right herr]
        by_cases ha0 : ar ≠ 0#64
        · rw [ite_eq_left ha0]; exact hQ ar H1 m1 hle1.to_on hm1 fun _ => (har ha0).1
        · rw [ite_eq_right ha0]; exact hAfterSf H1 m1 hle1 hm1

/-! ## 3. Master Discharged Env Bundle (`SfTcLowerCicEnvBundle`, All 34 Fields) -/

/-- Complete discharged bundle of ALL `11` structural invariants (`SfTcCicInvAt`, unified with
`SF-2a1` via `LkTwoZoneExtInv` + `sfTcCicInvAt_to_univTcZoneInv`) and ALL `23` `Env` / `State` /
`HashMap` / `PSet` / `LocalCtx` / `AccelHook` / `LitType` / `Unfold` extern fields (`34` fields
total), with ZERO mocks, ZERO global `hDisc`, ZERO `hEnvPow`, `(lps, fvSt)`-scoped caches,
env-scoped `Nat`/`String` typing, and alpha-equiv-invariant `SfTcInferPost`. -/
structure SfTcLowerCicEnvBundle (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (Γ : Env) : Prop where
  inv_mono : ∀ {fvSt H Δ lps k1 k2 m}, k1 ≤ k2 →
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k1 m →
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k2 m
  inv_ctx_wf : ∀ {fvSt H Δ lps k m},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → env.CtxWF lps.length Δ.toVCtx
  inv_ptrs : ∀ {fvSt H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    ∃ st R1, (cell64 cfg.tc st ⋆ R1) m ∧ ∃ rt R2, (cell64 st rt ⋆ R2) m ∧
    ∃ pool R3, (cell64 (st + 8#64) pool ⋆ R3) m ∧
    ∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ True
  inv_err : ∀ {fvSt H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    ∃ err R, (cell (t := i32) (cfg.tc + 72#64) err ⋆ R) m
  inv_hooks : ∀ {fvSt H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    ∃ hooks R, (cell64 (cfg.tc + 104#64) hooks ⋆ R) m
  inv_eager : ∀ {fvSt H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    ∃ er R, (cell (t := i32) (cfg.tc + 36#64) er ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (cfg.tc + 36#64) v ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m'
  inv_lparams : ∀ {fvSt H Δ lpsOld lpsNew lp k m},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lpsOld k m → LiveLpsIn H lp lpsNew →
    (SfCtxCompat env lkenv lpsNew fvSt Δ ∧ VLCtx.WF env lpsNew.length Δ.entries ∧
      (∀ head, LiveVLCtxChainWf env lkenv lpsOld H head Δ.entries →
        LiveVLCtxChainWf env lkenv lpsNew H head Δ.entries) ∧
      (lpsOld = lpsNew ∨ ∀ cs : SfTcCaches, cs.Wf env lkenv lpsOld fvSt H →
        cs.Wf env lkenv lpsNew fvSt H)) →
    (∀ {S H2 head}, LkHeapLeOn S H H2 → HeapClosed H S →
      LiveVLCtxChainWf env lkenv lpsNew H2 head Δ.entries →
      LiveVLCtxChainWf env lkenv lpsOld H2 head Δ.entries) →
    (∀ {H2 fvSt2} {cs2 : SfTcCaches},
      cs2.Wf env lkenv lpsNew fvSt2 H2 → cs2.Wf env lkenv lpsOld fvSt2 H2) →
    (∀ {fvSt2}, SfCtxCompat env lkenv lpsNew fvSt2 Δ → SfCtxCompat env lkenv lpsOld fvSt2 Δ) →
    ∃ prevLp R, (cell64 (cfg.tc + 40#64) prevLp ⋆ R) m ∧
      (∀ m1, (cell64 (cfg.tc + 40#64) lp ⋆ R) m1 →
        SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lpsNew k m1) ∧
      (∀ (S : BitVec 64 → Prop) H2 fvSt2 k' m2,
        LkHeapLeOn S H H2 → HeapClosed H S → S prevLp →
        SfTcCicInvAt cfg env lkenv Ψ fvSt2 H2 Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (cfg.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.tc + 40#64) prevLp ⋆ R2) m3 →
            SfTcCicInvAt cfg env lkenv Ψ fvSt2 H2 Δ lpsOld k' m3)
  inv_fuel : ∀ {fvSt H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    ∃ fl R, (cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps (fl.toNat - 1) m')
  inv_rec : ∀ {fvSt H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    ∃ rd maxRd fl R,
      (cell64 (cfg.tc + 48#64) rd ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
       cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (cfg.tc + 48#64) (rd + 1#64) ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
               cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m1 →
          SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps (fl.toNat - 1) m1)
  inv_rec_exit : ∀ {fvSt H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    ∃ rd R, (cell64 (cfg.tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (rd - 1#64) ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m'
  inv_lctx_save : ∀ {fvSt H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    ∃ sh sn R, (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R) m ∧
      ∀ (S : BitVec 64 → Prop) H' fvSt' Δ' k' m',
        LkHeapLeOn S H H' → HeapClosed H S → S sh →
        SfCtxCompat env lkenv lps fvSt' Δ →
        SfTcCicInvAt cfg env lkenv Ψ fvSt' H' Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R') m'' →
            SfTcCicInvAt cfg env lkenv Ψ fvSt' H' Δ lps k' m''
  setErr_ok : ∀ {fvSt H Δ lps k c e1 e2 nm m} {Q : Post []},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    LiveObjPtrOrNull H e1 → LiveObjPtrOrNull H e2 → LiveObjPtrOrNull H nm →
    (∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' → Q () m') →
    Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (cfg.tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  syncEnv_ok : ∀ {fvSt H Δ lps k m} {Q : Post []},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    (∀ m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (∀ st, (∃ R, (cell64 cfg.tc st ⋆ R) m) → ∃ R', (cell64 cfg.tc st ⋆ R') m') → Q () m') →
    Γ "lk_tc_sync_env" [i64] [] (cfg.tc, ()) m Q (fun _ _ _ _ => False)
  isEagerReduce_ok : ∀ {fvSt H Δ lps k e eE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' → Q r m') →
    Γ "lk_tc_is_eager_reduce" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ {fvSt H Δ lps k idxNat n m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveNatIn H idxNat n →
    (∀ idx m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) → Q (idx, ()) m') →
    Γ "lk_tc_to_proj_idx" [i64] [i64] (idxNat, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ {fvSt H Δ lps k nb m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' → Q r m') →
    Γ "lk_tc_check_nat_size" [i64, i64] [i32] (cfg.tc, nb, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ {fvSt H Δ lps k u uE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveLevelIn H u uE →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    Γ "lk_tc_check_level" [i64, i64] [i32] (cfg.tc, u, ()) m Q (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ {fvSt H Δ lps k e eE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (r ≠ 0#32 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H) Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A → e' = vBoolCtor true) → Q (r, ()) m') →
    Γ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatZero_sound : ∀ {fvSt H Δ lps k e eE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (r ≠ 0#32 → ∀ e', denVOf env lkenv lps (LiveExprIn H) Δ e e' → e' = trNatLit 0) →
      Q (r, ()) m') →
    Γ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ {fvSt H Δ lps k e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ p', denVOf env lkenv lps (LiveExprIn H') Δ r p' ∧
          env.HasType lps.length Δ.toVCtx p' (.const vNameNat []) ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.app vNatSucc p') (.const vNameNat []) ∧
          env.HasType lps.length Δ.toVCtx vNatSucc
            (.forallE (.const vNameNat []) (.const vNameNat []))) → Q (r, ()) m') →
    Γ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  isQuotInit_ok : ∀ {fvSt H Δ lps k m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    (∀ qi m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') →
    Γ "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m Q (fun _ _ _ _ => False)
  isStrOfList_ok : ∀ {fvSt H Δ lps k s sE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H s sE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' → Q r m') →
    Γ "lk_is_str_oflist_app" [i64] [i32] (s, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_sound : ∀ {fvSt H Δ lps k e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
    Γ "lk_str_lit_to_ctor" [i64, i64] [i64] (cfg.rt, e, ()) m Q (fun _ _ _ _ => False)
  litType_ok : ∀ {fvSt H Δ lps k lit l m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveLitIn H lit l →
    ((∃ n, l = .natVal n) → env.constants vNameNat ≠ none) →
    ((∃ bs, l = .strVal bs) → env.constants vNameString ≠ none) →
    (∀ ty H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (ty ≠ 0#64 → TcInferPost env lkenv lps (LiveExprIn H') Δ (.lit l) ty) → Q (ty, ()) m') →
    Γ "lk_lit_type" [i64, i64] [i64] (cfg.rt, lit, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ {fvSt H Δ lps k slot kE v m} {E : BitVec 64 → Prop} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    LkNoNonMissingSyntaxMData (LiveNatIn H) m →
    slot.entryOk env lkenv lps fvSt H kE v →
    SfMapEvictSafe cfg env lkenv Ψ fvSt H Δ lps k slot v E m →
    (∀ r H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' → Q (r, ()) m') →
    Γ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, kE, v, ()) m Q (fun _ _ _ _ => False)
  mapFind_whnf_sound : ∀ {fvSt H Δ lps k st mp e eE e' A m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    LkNoNonMissingSyntaxMData (LiveNatIn H) m →
    (∃ R1, (cell64 cfg.tc st ⋆ R1) m) → (mp = st + 88#64 ∨ mp = st + 112#64) →
    LiveExprIn H e eE → TrExprS env lkenv lps Δ eE e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ hit m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H) Δ hit r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (hit, ()) m') →
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64] (cfg.rt, cfg.pool, mp, e, ()) m Q
      (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ {fvSt H Δ lps k st} {io : Bool} {e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    LkNoNonMissingSyntaxMData (LiveNatIn H) m →
    (∃ R1, (cell64 cfg.tc st ⋆ R1) m) →
    LiveExprIn H e eE → LkExprFVarsIn Δ eE → TcInferPre env lkenv lps Δ io eE →
    (∀ hit m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → SfTcInferPost env lkenv lps (LiveExprIn H) Δ eE hit) →
      Q (hit, ()) m') →
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, if io = true then st + 64#64 else st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False)
  psetInsert_ok : ∀ {fvSt H Δ lps k} {slot : SfPsetSlot} {a b m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    LkNoNonMissingSyntaxMData (LiveNatIn H) m →
    slot.entryOk env lkenv lps fvSt H a b →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' → Q (r, ()) m') →
    Γ "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q (fun _ _ _ _ => False)
  psetContains_defEq_sound : ∀ {fvSt H Δ lps k st a b aE bE a' b' A m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    LkNoNonMissingSyntaxMData (LiveNatIn H) m →
    (∃ R1, (cell64 cfg.tc st ⋆ R1) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    env.HasType lps.length Δ.toVCtx a' A →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) → Q (r, ()) m') →
    Γ "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, st + 160#64, a, b, ()) m Q (fun _ _ _ _ => False)
  isLetFvar_ok : ∀ {fvSt H Δ lps k e eE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' → Q r m') →
    Γ "lk_lctx_is_let_fvar" [i64, i64] [i32] (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxFindDeclFvar_ok : ∀ {fvSt H Δ lps k e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    (∀ d m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (d ≠ 0#64 → ∀ id, LiveExprIn H e (.fvar id) →
        ∀ fvSt1 H1 k1 m1 (Q1 : Post [i64]), H ⊆_heap H1 →
          SfTcCicInvAt cfg env lkenv Ψ fvSt1 H1 Δ lps k1 m1 →
          (∀ ty m2, SfTcCicInvAt cfg env lkenv Ψ fvSt1 H1 Δ lps k1 m2 →
            TcInferPost env lkenv lps (LiveExprIn H1) Δ (.fvar id) ty → Q1 (ty, ()) m2) →
          Γ "lk_ctor_get" [i64, i32] [i64] (d, 3#32, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (d, ()) m') →
    Γ "lk_lctx_find_decl_fvar" [i64, i64] [i64] (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ {fvSt H Δ lps k e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    (∀ v H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (v ≠ 0#64 → ∀ e', denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        denVOf env lkenv lps (LiveExprIn H') Δ v e') → Q (v, ()) m') →
    Γ "lk_lctx_whnf_fvar" [i64, i64] [i64] (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  accel_sound : ∀ {fvSt H Δ lps k e eE e' A m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m → LiveExprIn H e eE →
    TrExprS env lkenv lps Δ eE e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ ar H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (ar ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ ar r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ar, ()) m') →
    Γ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ {fvSt H Δ lps k e eE e' A m} {E : BitVec 64 → Prop} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m →
    (∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      LkNoNonMissingSyntaxMData (LiveNatIn H') m') →
    LiveExprIn H e eE → TrExprS env lkenv lps Δ eE e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64) →
    (∀ fn revA, eE = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64)) →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded) →
    SfPolyInstBridge cfg →
    (∀ H' v' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      SfMapEvictSafe cfg env lkenv Ψ fvSt H' Δ lps k .unfold v'
        (fun p => E p ∨ p = e ∨ p = v') m') →
    (∀ nxt H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' →
      (nxt ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ nxt r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (nxt, ()) m') →
    Γ "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)

/-- Master constructor discharging ALL `34` fields (`11` structural + `23` externs) directly from
`SfTcCicEnvMeta` and zero-mock compiled FrameCalc WP environment `SfLowerCalleeEnv`. -/
theorem sfTcLowerCicEnvBundle_of_env {cfg env lkenv Ψ Γ}
    (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ) :
    SfTcLowerCicEnvBundle cfg env lkenv Ψ Γ where
  inv_mono := sf_inv_mono
  inv_ctx_wf := sf_inv_ctx_wf
  inv_ptrs := sf_inv_ptrs
  inv_err := sf_inv_err
  inv_hooks := sf_inv_hooks
  inv_eager := sf_inv_eager
  inv_lparams := sf_inv_lparams
  inv_fuel := sf_inv_fuel
  inv_rec := sf_inv_rec
  inv_rec_exit := sf_inv_rec_exit
  inv_lctx_save := sf_inv_lctx_save
  setErr_ok := sf_setErr_ok hEnv
  syncEnv_ok := sf_syncEnv_ok hEnv
  isEagerReduce_ok := sf_isEagerReduce_ok hEnv
  toProjIdx_ok := sf_toProjIdx_ok hEnv
  checkNatSize_ok := sf_checkNatSize_ok hEnv
  checkLevel_ok := sf_checkLevel_ok hEnv
  isBoolTrue_sound := sf_isBoolTrue_sound hMeta hEnv
  isNatZero_sound := sf_isNatZero_sound hEnv
  isNatSucc_sound := sf_isNatSucc_sound hMeta hEnv
  isQuotInit_ok := sf_isQuotInit_ok hEnv
  isStrOfList_ok := sf_isStrOfList_ok hEnv
  strLitToCtor_sound := sf_strLitToCtor_sound hEnv
  litType_ok := sf_litType_ok hMeta hEnv
  mapInsert_ok := sf_mapInsert_ok hEnv
  mapFind_whnf_sound := sf_mapFind_whnf_sound hEnv
  mapFind_infer_sound := sf_mapFind_infer_sound hEnv
  psetInsert_ok := sf_psetInsert_ok hEnv
  psetContains_defEq_sound := sf_psetContains_defEq_sound hEnv
  isLetFvar_ok := sf_isLetFvar_ok hMeta hEnv
  lctxFindDeclFvar_ok := sf_lctxFindDeclFvar_ok hMeta hEnv
  lctxWhnfFvar_ok := sf_lctxWhnfFvar_ok hMeta hEnv
  accel_sound := sf_accel_sound hEnv
  unfoldDef_sound := sf_unfoldDef_sound hMeta hEnv

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sf_accel_sound
#assert_std3 SfPolyInstBridge
#assert_std3 lkDecOomSafeOnExt_app_fresh
#assert_std3 sf_unfoldDef_sound
#assert_std3 SfTcLowerCicEnvBundle
#assert_std3 sfTcLowerCicEnvBundle_of_env

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
