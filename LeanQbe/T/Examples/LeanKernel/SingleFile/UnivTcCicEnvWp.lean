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
# Complete `UnivHeapDen`-Backed `TcLowerCicInv` Env/State/Map/PSet/LCtx/Accel Discharge

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) top-level module completing ALL `11`
structural invariants (re-exported via `UnivTcCicEnvWpMaps`) and ALL `23`
`Env` / `State` / `HashMap` / `PSet` / `LocalCtx` / `AccelHook` / `LitType` extern discharges
(Externs 1–13 & 19–21 re-exported via `UnivTcCicEnvWpState`; Externs 14–18 re-exported via
`UnivTcCicEnvWpCache`; Externs 22–23 and master bundle `SfTcLowerCicEnvBundle` proved here):

1. **AccelHook Extern (`22`)**: `sf_accel_sound` (Plain `hooks = 0` AND Live Mode-V `hooks ≠ 0`
   via `LiveAccelWp.lk_tc_accel_dispatch_wpRoInd`).
2. **Delta-Unfold Extern (`23`)**: `sf_unfoldDef_sound` (BOTH `lk_tc_unfold_definition` AND
   `lk_sf_tc_unfold_definition`).
3. **Master Bundle (`SfTcLowerCicEnvBundle` + `sfTcLowerCicEnvBundle_of_env`)**: bundles all
   `11` structural invariants and all `23` extern proofs (`34` fields total).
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
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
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

/-! ## 1. AccelHook (`22`) & Delta-Unfold (`23`) Externs + Master Bundle -/

private theorem sf_accel_sound_spec {cfg env lkenv Ψ H Δ lps k e eE e' A m} {Q : Post [i64]}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ar H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (ar ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ ar r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ar, ()) m') :
    lkTcAccelDispatchSpec Ψ (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hm0 : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m :=
    ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hwf0 : SfHeapWf live H addrs := sfTcCore_wf_of_mem hmem
  dsimp only [lkTcAccelDispatchSpec]
  refine ⟨cfg.hooks, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hh0 : cfg.hooks = 0#64
  · rw [ite_eq_left hh0]; exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
  · rw [ite_eq_right hh0]
    have hHsep : (SfHooksMem cfg env lkenv Ψ ⋆
        (SfHeapCore cfg.rt regs live rm H addrs ⋆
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
        (SfHeapCore cfg.rt regs live rm H addrs ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
         region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ R)) m :=
      sep_iff.mpr ⟨mH, mR, huH, hdH, hHmem, hmR⟩
    have mkRej : ∀ m', (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆
        (SfHeapCore cfg.rt regs live rm H addrs ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
         region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ R)) m' → Q (0#64, ()) m' := fun m' hm' =>
      hQ 0#64 H m' (LkHeapLe.refl H) ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch,
        hlp, by
          have h1 := sep_mono (P' := SfHooksMem cfg env lkenv Ψ) (fun _ hx =>
            Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej + 1#64, hx, hSound⟩) hm'
          fperm h1⟩ fun h => absurd rfl h
    refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, _, hmHook, ?_⟩
    by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
    · rw [ite_eq_left hdis]; exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
    · rw [ite_eq_right hdis]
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
          have hmMH : (MultiHeapInv cfg.rt regs live ⋆
              (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
               lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                 dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                 cfg.natMax ⋆
               cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
               cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
               cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
               lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
               lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R)) m := by
            have h1 := sep_mono (fun _ hc => hc.2) (by fperm hmHook :
              (SfHeapCore cfg.rt regs live rm H addrs ⋆ _) m); fperm h1
          refine ⟨regs, live, _, hmMH, fun raw m1 hres => ?_⟩; dsimp only
          rcases hres with ⟨rfl, _, hm1⟩ |
            ⟨regs1, capRaw, _, hrawNe, _, h96le, _, _, _, hfitRaw, hnoneRaw, hm1⟩
          · rw [ite_eq_left rfl]
            have hm1Inv : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m1 := by
              let F1 : Mem 64 → Prop :=
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                  cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R
              have hC := sep_mono (P' := SfHeapCore cfg.rt regs live rm H addrs)
                (fun _ hc => ⟨hwf0, hc⟩)
                (by fperm hm1 : ((MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
                  lkHeapObjsMem H addrs) ⋆ F1) m1)
              let F2 : Mem 64 → Prop :=
                SfHeapCore cfg.rt regs live rm H addrs ⋆
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                  cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ R
              have hH' := sep_mono (P' := SfHooksMem cfg env lkenv Ψ) (fun _ hx =>
                Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej, hx, hSound⟩)
                (by fperm hC :
                  (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ F2) m1)
              exact ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, by fperm hH'⟩
            exact sf_setErr_spec hm1Inv (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun H' m2 hle hm2 => hQ 0#64 H' m2 hle hm2 fun h => absurd rfl h
          · rw [ite_eq_right hrawNe]
            have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
            let FrRaw : Mem 64 → Prop :=
              MultiHeapInv cfg.rt regs1 (live.insert raw capRaw) ⋆
              lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
              lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
              cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
              lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R
            have hspRaw := region_split_r (p := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
              (by omega) (by omega) (by fperm hm1 : (region raw capRaw ⋆ FrRaw) m1)
            let FrEnv : Mem 64 → Prop :=
              region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
              MultiHeapInv cfg.rt regs1 (live.insert raw capRaw) ⋆
              lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
              lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
              cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R
            have hEsep : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ FrEnv) m1 := by fperm hspRaw
            obtain ⟨mE, mRE, huE, hdE, ⟨⟨henvNe, eE', cE, lE, tE, ver, uE, qi, tl, sl,
              hqi, htl, hsl, hcne, h1E, h2E, hmE⟩, hUpVer⟩, hmRE⟩ := sep_iff.mp hEsep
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
              MultiHeapInv cfg.rt regs1 (live.insert raw capRaw) ⋆
              lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
              lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R
            refine ⟨cfg.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
            refine ⟨cfg.envVer, by
              dsimp only [FrEnv, R1] at hComb ⊢; unfold lkTypeCheckerMem at hComb; fperm hComb,
              fun m2 hm2 => ?_⟩
            have hwf1 : SfHeapWf (live.insert raw capRaw) H addrs :=
              sfHeapWf_insert_buf hwf0 hnoneRaw
            have hcs1 : cs.Wf env lkenv (live.insert raw capRaw) H :=
              sfTcCaches_wf_mono_on (LkHeapLe.refl H) (heapClosed_true H) (fun _ _ => trivial) hcs
                fun b c _ hlb hnb _ => by
                  have hbr : b ≠ raw := fun h => by subst h; rw [hnoneRaw] at hlb; cases hlb
                  exact ⟨by simp [AllocMap.insert, hbr, hlb], hnb⟩
            have hm2Core : SfTcCoreInv cfg env lkenv H Δ lps k
                (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                 TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
                   dyn.fl 0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
                 region (raw + 96#64) (capRaw - 96) ⋆ R) m2 := by
              let FrE2 : Mem 64 → Prop :=
                TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
                  dyn.fl 0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
                region (raw + 96#64) (capRaw - 96) ⋆
                MultiHeapInv cfg.rt regs1 (live.insert raw capRaw) ⋆
                lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                  cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ R
              have hEnvBack : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ FrE2) m2 := by
                have h2 : ((cell64 (cfg.envP + 40#64) cfg.envVer ⋆
                    (lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆
                     cell64 (cfg.envP + 56#64) uE ⋆
                     (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) ⋆ FrE2) m2 := by
                  dsimp only [FrE2, R1] at hm2 ⊢; unfold lkTypeCheckerMem; fperm hm2
                refine sep_mono (P' := lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv)
                  (fun _ hx => ⟨⟨henvNe, eE', cE, lE, tE, cfg.envVer, uE, qi, tl, sl,
                    hqi, htl, hsl, hcne, h1E, h2E, by fperm hx⟩, ⟨_, hx⟩⟩) h2
              let FrC2 : Mem 64 → Prop :=
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                  cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
                  dyn.fl 0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
                region (raw + 96#64) (capRaw - 96) ⋆ R
              have hC2 := sep_mono
                (P' := SfHeapCore cfg.rt regs1 (live.insert raw capRaw) rm H addrs)
                (fun _ hc => ⟨hwf1, hc⟩)
                (by fperm hEnvBack : ((MultiHeapInv cfg.rt regs1 (live.insert raw capRaw) ⋆
                  lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs) ⋆ FrC2) m2)
              exact ⟨regs1, live.insert raw capRaw, rm, addrs, dyn, cs, hcs1, hfl, hwf, hnd, hch,
                hlp, by fperm hC2⟩
            refine hSound H Δ lps k raw e eE e' A cb cbCtx inHook wpMode hits misses rej dyn.fl
              capRaw R m2 _ he htr heT hrawNe h96le (sfBufNotInH_of_live_none hwf0 hnoneRaw)
              hm2Core fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL
                dcE dcC dcL fuelN cenv' cver' m3 hle' hflN hnbRaw hErrR hOkR
                ⟨regs', live', rm', addrs', dyn', cs', hliveRaw, hcs',
                  hwf', hnd', hch', hlp', hm3⟩ => ?_
            let R3 : Mem 64 → Prop :=
              SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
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
              cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs'.mem cfg.st ⋆
              cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆
              lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ R
            have hm4Fold : (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
                region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆ FrM4) m4 := by
              dsimp only [FrM4, R3] at hm4 ⊢; unfold lkTypeCheckerMem; fperm hm4
            have hwf'0 : SfHeapWf live' H' addrs' := by
              have hC : (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
                  (region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆ FrM4)) m4 := by
                fperm hm4Fold
              obtain ⟨_, _, _, _, hc, _⟩ := sep_iff.mp hC; exact hc.1
            have hm4Mrg : (region raw capRaw ⋆
                (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆ FrM4)) m4 := by
              have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
                  (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆ FrM4)) m4 := by fperm hm4Fold
              rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                (by omega) (by omega)] at hsp4; exact hsp4
            let FrNoCs4 : Mem 64 → Prop :=
              SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
              lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety dyn'.er
                dyn'.lpP dyn'.recD dyn'.maxRecD fuelN dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
                cfg.hooks cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
              cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆
              lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ R
            have hdisjRaw := region_disj_caches hcs' (by omega) (by omega)
              (by fperm hm4Mrg : (region raw capRaw ⋆ cs'.mem cfg.st ⋆ FrNoCs4) m4)
            have hm4Free : (MultiHeapInv cfg.rt regs' live' ⋆ region raw capRaw ⋆
                (lkRtMetaMem cfg.rt rm' ⋆ lkHeapObjsMem H' addrs' ⋆ FrM4)) m4 := by
              have hC := sep_mono (fun _ hc => hc.2) (by fperm hm4Mrg :
                (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆ (region raw capRaw ⋆ FrM4)) m4)
              fperm hC
            refine ⟨regs', live', (lkRtMetaMem cfg.rt rm' ⋆ lkHeapObjsMem H' addrs' ⋆ FrM4), ?_⟩
            rw [ite_eq_right hrawNe]
            refine ⟨capRaw, hliveRaw, hm4Free, fun regs5 m5 _ hm5 => ?_⟩
            have hwf5 : SfHeapWf (live'.erase raw) H' addrs' := sfHeapWf_erase_buf hwf'0 hnbRaw
            have hcs5 : cs'.Wf env lkenv (live'.erase raw) H' :=
              sfTcCaches_wf_mono_on (LkHeapLe.refl H') (heapClosed_true H')
                (fun _ _ => trivial) hcs'
                fun b c hb0 hlb hnb hmemB =>
                  ⟨by simp [AllocMap.erase, hdisjRaw b hb0 hmemB, hlb], hnb⟩
            have hm5Inv : SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m5 := by
              have hC5 := sep_mono (P' := SfHeapCore cfg.rt regs5 (live'.erase raw) rm' H' addrs')
                (fun _ hc => ⟨hwf5, hc⟩)
                (by fperm hm5 : ((MultiHeapInv cfg.rt regs5 (live'.erase raw) ⋆
                  lkRtMetaMem cfg.rt rm' ⋆ lkHeapObjsMem H' addrs') ⋆ FrM4) m5)
              let FrH5 : Mem 64 → Prop :=
                SfHeapCore cfg.rt regs5 (live'.erase raw) rm' H' addrs' ⋆
                lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety dyn'.er
                  dyn'.lpP dyn'.recD dyn'.maxRecD fuelN dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
                  cfg.hooks cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs'.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆ R
              have hH5 := sep_mono (P' := SfHooksMem cfg env lkenv Ψ) (fun _ hx =>
                Or.inr ⟨hh0, cb', cbCtx', ih', wm', hi', mi', rj', hx, hSound⟩)
                (by fperm hC5 :
                  (lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ FrH5) m5)
              exact ⟨R, regs5, live'.erase raw, rm', addrs', { dyn' with fl := fuelN }, cs', hcs5,
                hflN, hwf', hnd', hch', hlp', by fperm hH5⟩
            dsimp only; by_cases hw0 : werr ≠ 0#32
            · rw [ite_eq_left hw0, ite_eq_right (by rw [hErrR hw0]; decide)]
              exact sf_setErr_spec hm5Inv (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun H6 m6 hle6 hm6 => hQ 0#64 H6 m6 (hle'.trans hle6) hm6 fun h => absurd rfl h
            · rw [ite_eq_right hw0]
              exact hQ r H' m5 hle' hm5Inv (hOkR (Decidable.of_not_not hw0))

/-- Extern 22 (`accel_sound`): compiled `lk_tc_accel_dispatch` (Plain `hooks = 0` AND Live Mode-V
`hooks ≠ 0` via `LiveAccelWp.lk_tc_accel_dispatch_wpRoInd`). -/
theorem sf_accel_sound {Γ cfg env lkenv Ψ H Δ lps k e eE e' A m} {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ar H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (ar ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ ar r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ar, ()) m') :
    Γ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  hEnv.hAccel _ _ _ _ (sf_accel_sound_spec hm he htr heT hQ)

private theorem liveList_to_chainAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} {α : Type}
    {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty P xs p →
      lkListChainAt xs.length p m
  | [], _, h => by rw [h]; rfl
  | _ :: tl, _, ⟨_, tp, hc, _, htl⟩ => by
    obtain ⟨F, hcell⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact ⟨hc.2.1, tp, F, hcell, liveList_to_chainAt hinv htl⟩

/-- Owned-temporary `lk_dec` contract for error/OOM discard paths inside `unfold_definition`:
every returned owned temporary `p ≠ 0` either has `rc ≠ 1` (`lkRcIsLastRef = false`) or is
unreachable from the preserved live root set `SfTcRootSet`. -/
@[expose] def SfOwnedTmpDecSafe (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (H : LkHeapMap) (_Δ : VLCtx) (_lps : List LkName) (_k : Nat)
    (E : BitVec 64 → Prop) (p : BitVec 64) (m : Mem 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨
    ∃ o, H p = some o ∧
      (lkRcIsLastRef o.hdr.rc = false ∨
        ∀ (dyn : SfTcDyn) (cs : SfTcCaches),
          (∃ (R : Mem 64 → Prop) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
            (addrs : List (BitVec 64)), (SfHeapCore cfg.rt regs live rm H addrs ⋆
            lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
              dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
              cfg.natMax ⋆
            cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
            cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
            cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
            lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R) m) →
          ¬ SfTcRootSet lkenv H dyn cs E p)

private theorem sf_dec_owned_spec {cfg env lkenv Ψ H Δ lps k p m} {E : BitVec 64 → Prop}
    {Q : Post [i32]} (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hp : SfOwnedTmpDecSafe cfg env lkenv Ψ H Δ lps k E p m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q (r, ()) m') :
    SfDecLiveSpec (cfg.rt, p, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  let S := SfTcRootSet lkenv H dyn cs E
  have hcl : HeapClosed H S := heapClosed_reach H _
  have hok : p = 0#64 ∨ isTaggedScalar p = true ∨
      ∃ obj, H p = some obj ∧ (lkRcIsLastRef obj.hdr.rc = false ∨ ¬ S p) := by
    rcases hp with rfl | hs | ⟨o, ho, hnl | hns⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨o, ho, Or.inl hnl⟩)
    · exact Or.inr (Or.inr ⟨o, ho, Or.inr (hns dyn cs ⟨R, regs, live, rm, addrs, by fperm hmem⟩)⟩)
  refine ⟨S, regs, live, cs.bufLive, rm, H, addrs, _, hcl, sfTcCaches_bufLive_ok hcs, hok,
    by fperm hmem, fun r regs' live' rm' H' addrs' m' _ hle hbl hm' => ?_⟩
  have hcs' := sfTcCaches_wf_of_bufLive hle hcl
    (fun q hq => TwoZoneReach.root (Or.inr (Or.inr (Or.inl hq)))) hcs hbl
  have hleE : LkHeapLeOn (HeapReach H E) H H' :=
    hle.anti fun q hq => by
      induction hq with
      | root he => exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl he))))
      | step _ hedge ih => exact .step ih hedge
  have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
      (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
       lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       SfHooksMem cfg env lkenv Ψ ⋆ R)) m' := by fperm hm'
  have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle hcl
    (fun q nm hnm hf =>
      TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, hnm, hf⟩))))))
    (fun q ci hci ⟨nm, hf⟩ =>
      TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, hci, hf⟩)))))) hx) h1
  exact hQ r H' m' hleE ⟨R, regs', live', rm', addrs', dyn, cs, hcs', hfl, hwf, hnd,
    liveVLCtxChainWf_mono_on hle hcl (TwoZoneReach.root (Or.inl rfl)) hch,
    liveLpsIn_mono_on hle hcl (TwoZoneReach.root (Or.inr (Or.inl rfl))) hlp, by fperm h2⟩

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

private theorem sf_unfoldCore_spec {cfg env lkenv Ψ H Δ lps k e eE m} {E : BitVec 64 → Prop}
    {Q : Post [i64]} (hMeta : SfTcCicEnvMeta env lkenv)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (he : LiveExprIn H e eE)
    (hEnvPow : ∀ cap Rc, (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59)
    (hSmall : (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
        dv.toConstantVal.levelParams.length < 2 ^ 64) ∧
      (∀ nm us, eE = .const nm us → us.length < 2 ^ 64))
    (hEvict : ∀ H' v' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      SfMapEvictSafe cfg env lkenv Ψ H' Δ lps k .unfold v' (fun p => E p ∨ p = v') m')
    (hDisc : ∀ H' res m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      res ≠ 0#64 → (∃ rE, LiveExprIn H' res rE) →
      SfOwnedTmpDecSafe cfg env lkenv Ψ H' Δ lps k E res m')
    (hQ : ∀ res H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (res ≠ 0#64 → ∃ rE, LiveExprIn H' res rE ∧
        ∀ e' A, TrExprS env lkenv lps Δ eE e' → env.HasType lps.length Δ.toVCtx e' A →
          ∃ r', TrExprS env lkenv lps Δ rE r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (res, ()) m') :
    SfUnfoldCoreSpec (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfC := sf_inv_ctx_wf hm
  have hwfH := lkLiveHeapInv_wf hinv
  dsimp only [SfUnfoldCoreSpec, lkTcUnfoldCoreLiveSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]; exact hQ 0#64 H m (LkHeapLeOn.refl _ H) hm fun h => absurd rfl h
  · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    have husSmall : us.length < 2 ^ 64 := hSmall.2 nm us rfl
    rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
    have heOrig : LiveExprIn H e (.const nm us) := ⟨nmp, usp, hc, hnm, hus, hdb⟩
    rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
    have hm0 : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m :=
      ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
    have hmpz : LkHeapMpzBounded H := (sfTcCore_wf_of_mem hmem).2.2.1
    dsimp only [lkCps, lkTcIsDeltaSpec]
    refine ⟨e, 0, by
      obtain ⟨hdr, F, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
      exact ⟨rfl, hc.2.1, hdr, _, fun h => by have h5 : hdr.tag.toNat = 5 := by rw [h]; rfl
                                              omega, by fperm hmE⟩, ?_⟩
    refine liveCtor_objTag hinv hc (by decide) ?_; dsimp only
    rw [ite_eq_right (by decide)]
    have hEL : ∃ F, (lkEnvLiveMem H cfg.envP lkenv ⋆ F) m := by
      have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
          (SfHeapCore cfg.rt regs live rm H addrs ⋆
           lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
             dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by fperm hmem
      exact ⟨_, sep_mono (fun _ h => h.1) h1⟩
    obtain ⟨Fenv, hFenv⟩ := hEL
    have henvNe : cfg.envP ≠ 0#64 := by
      obtain ⟨_, _, _, _, hE0, _⟩ := sep_iff.mp hFenv; exact hE0.1
    refine ⟨cfg.st, cfg.envP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    rw [ite_eq_right henvNe]
    refine ⟨cfg.rt, cfg.pool, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    refine lkEnvLiveMem_to_sfEnvFindLocal hinv hmpz hnm hFenv hEnvPow fun ci hci => ?_; dsimp only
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
            refine sfMapFind_spec (slot := .unfold) hm0 heOrig fun hit m1 hm1 hhit => ?_; dsimp only
            by_cases h2 : hit = 2#64
            · rw [ite_eq_left h2]
              exact sf_setErr_spec hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H2 m2 hle2 hm2 =>
                hQ 0#64 H2 m2 hle2.to_on hm2 fun h => absurd rfl h
            · rw [ite_eq_right h2]
              by_cases hne0 : hit ≠ 0#64
              · rw [ite_eq_left hne0]
                obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit h2 hne0
                rcases hok with ⟨kE', vE, hk', hvLive, hpost⟩
                have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
                rcases hm1 with ⟨R1, regs1, live1, rm1, addrs1, dyn1, cs1, hcs1, hfl1, hwf1, hnd1,
                  hch1, hlp1, hmem1⟩
                obtain ⟨objHit, hHit⟩ := (liveExpr_ptr_props hvLive).2.2
                refine sfHeapCore_inc (by fperm hmem1) (Or.inr (Or.inr ⟨objHit, hHit⟩))
                  fun m2 hm2 => ?_
                have hleI := lkHeapLe_of_incAtN H hit 1
                have hm2Inv : SfTcCicInvAt cfg env lkenv Ψ (H.incAtN hit 1) Δ lps k m2 := by
                  refine ⟨R1, regs1, live1, rm1, addrs1, dyn1, cs1, sfTcCaches_wf_inc hcs1, hfl1,
                    hwf1, hnd1, liveVLCtxChainWf_mono_on hleI (heapClosed_true H) trivial hch1,
                    liveLpsIn_mono hleI hlp1, ?_⟩
                  let Fr1 : Mem 64 → Prop :=
                    SfHeapCore cfg.rt regs1 live1 rm1 (H.incAtN hit 1) addrs1 ⋆
                    lkTypeCheckerMem cfg.tc cfg.st dyn1.head dyn1.numIdx cfg.pool cfg.defSafety
                      dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err dyn1.pad dyn1.d1
                      dyn1.d2 dyn1.dn cfg.hooks cfg.natMax ⋆
                    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                    cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                    cs1.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                    SfHooksMem cfg env lkenv Ψ ⋆ R1
                  have h1' : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ Fr1) m2 := by fperm hm2
                  have h2' := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hleI (heapClosed_true H)
                    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1'
                  fperm h2'
                exact hQ hit (H.incAtN hit 1) m2 hleI.to_on hm2Inv fun _ =>
                  ⟨vE, liveExprIn_mono hleI hvLive, fun e' A htr heT =>
                    hpost lps Δ e' A hwfC (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htr) heT⟩
              · rw [ite_eq_right hne0]
                refine hValSpec (LkHeapLe.refl H) hm1.to_liveHeapInv ?_
                obtain ⟨Fc1', hFc1'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hcic (i := 0) (by simp)
                obtain ⟨Fc2', hFc2'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hdvc (i := 0) (by simp)
                obtain ⟨Fc3', hFc3'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hcvc (i := 1) (by simp)
                refine ⟨dvp, cvp, clp, Fc1', Fc2', Fc3', hFc1', hFc2', hFc3', ?_⟩
                rcases hm1 with ⟨R1, regs1, live1, rm1, addrs1, dyn1, cs1, hcs1, hfl1, hwf1, hnd1,
                  hch1, hlp1, hmem1⟩
                refine ⟨H, dvVal, cvLps, us, regs1, live1, cs1.bufLive, rm1, addrs1, _, hval,
                  hcvLps, hus, sfTcCaches_bufLive_ok hcs1, by fperm hmem1,
                  fun res H2 m2 hst2 hres => ?_⟩
                obtain ⟨hle2, hm2⟩ := sfTcInv_mono_step hcs1 hfl1 hwf1 hnd1 hch1 hlp1
                  (fun _ hx => by fperm hx) hst2; dsimp only
                by_cases hr0 : res = 0#64
                · rw [ite_eq_left hr0]
                  exact sf_setErr_spec hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                    fun H3 m3 hle3 hm3 =>
                      hQ 0#64 H3 m3 (hle2.trans hle3).to_on hm3 fun h => absurd rfl h
                · rw [ite_eq_right hr0]
                  have hEntryOk : SfCacheSlot.unfold.entryOk env lkenv H2 e res :=
                    ⟨.const nm us, dvVal.instantiateLParamsPure cvLps us,
                      liveExprIn_mono hle2 heOrig, hres hr0,
                      fun lps' Δ' e'' A' hwf' htr' heT' =>
                        lkUnfoldConst_isDefEq hMeta hwf' hfind hlenEq htr' heT'⟩
                  refine sfMapInsert_spec (slot := .unfold) (E := fun p => E p ∨ p = res) hm2
                    hEntryOk (hEvict H2 res m2 hle2 hm2)
                    (fun _ _ h => by rcases h with h | h <;> cases h)
                    fun ins H3 m3 hle23 hOomEq hm3 => ?_; dsimp only
                  have hle03 : LkHeapLeOn (HeapReach H E) H H3 :=
                    hle2.to_on.trans (hle23.anti fun p hp => by
                      induction hp with
                      | root he' => exact TwoZoneReach.root (Or.inl he')
                      | step _ hedge ih => exact .step ih (twoZoneEdge_mono hle2 hedge))
                  by_cases hi2 : ins = 2#32
                  · rw [ite_eq_left hi2]
                    rw [hOomEq hi2] at hm3
                    refine sf_dec_owned_spec (E := E) hm3
                      (hDisc H2 res m3 hle2 hm3 hr0 ⟨_, hres hr0⟩)
                      fun _ H4 m4 hle34 hm4 => ?_
                    have hle04 : LkHeapLeOn (HeapReach H E) H H4 :=
                      hle2.to_on.trans (hle34.anti fun p hp => by
                        induction hp with
                        | root he' => exact TwoZoneReach.root he'
                        | step _ hedge ih => exact .step ih (twoZoneEdge_mono hle2 hedge))
                    exact sf_setErr_spec hm4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                      fun H5 m5 hle45 hm5 =>
                        hQ 0#64 H5 m5 (hle04.trans hle45.to_on) hm5 fun h => absurd rfl h
                  · rw [ite_eq_right hi2]
                    have hresLive3 : LiveExprIn H3 res (dvVal.instantiateLParamsPure cvLps us) :=
                      liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
                        (TwoZoneReach.root (Or.inr rfl)) (hres hr0)
                    exact hQ res H3 m3 hle03 hm3 fun _ =>
                      ⟨dvVal.instantiateLParamsPure cvLps us, hresLive3,
                        fun e' A htr heT => lkUnfoldConst_isDefEq hMeta hwfC hfind hlenEq htr heT⟩
          · rw [ite_eq_right hsc]
            have husNil : us = [] := by
              cases us with
              | nil => rfl
              | cons _ _ =>
                rcases hus with ⟨_, _, huc, _, _⟩
                exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
            refine hValSpec (LkHeapLe.refl H) hinv ?_
            obtain ⟨objVal, hValH⟩ := (liveExpr_ptr_props hval).2.2
            refine sfHeapCore_inc (by fperm hmem) (Or.inr (Or.inr ⟨objVal, hValH⟩)) fun m1 hm1 => ?_
            have hle1 := lkHeapLe_of_incAtN H valp 1
            have hm1Inv : SfTcCicInvAt cfg env lkenv Ψ (H.incAtN valp 1) Δ lps k m1 := by
              refine ⟨R, regs, live, rm, addrs, dyn, cs, sfTcCaches_wf_inc hcs, hfl, hwf, hnd,
                liveVLCtxChainWf_mono_on hle1 (heapClosed_true H) trivial hch,
                liveLpsIn_mono hle1 hlp, ?_⟩
              let Fr0 : Mem 64 → Prop :=
                SfHeapCore cfg.rt regs live rm (H.incAtN valp 1) addrs ⋆
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
                  cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                SfHooksMem cfg env lkenv Ψ ⋆ R
              have h1' : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ Fr0) m1 := by fperm hm1
              have h2' := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle1 (heapClosed_true H)
                (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1'
              fperm h2'
            have hcvNil : cvLps = [] := by
              cases cvLps with | nil => rfl | cons _ _ => subst husNil; simp at hlenEq
            have hinstId : dvVal.instantiateLParamsPure [] [] = dvVal := by
              unfold LkExpr.instantiateLParamsPure; simp
            subst husNil; subst hcvNil
            exact hQ valp (H.incAtN valp 1) m1 hle1.to_on hm1Inv fun _ =>
              ⟨dvVal, liveExprIn_mono hle1 hval, fun e' A htr heT => by
                simpa [hinstId] using lkUnfoldConst_isDefEq hMeta hwfC hfind hlenEq htr heT⟩

private theorem sf_applyRevArgs_spec {cfg env lkenv Ψ} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {raw : BitVec 64}
    (revP : List (BitVec 64)) (revE : List LkExpr) (hlen : revP.length = revE.length)
    (capRaw : Nat) :
    ∀ (rem : Nat) (_hrem : rem ≤ revP.length) (H : LkHeapMap) (cur : BitVec 64) (curE : LkExpr)
      (m : Mem 64) (Q : Post [i64]),
      (∀ i (hi : i < revP.length) (hi' : i < revE.length),
        LiveExprIn H (revP[i]'hi) (revE[i]'hi')) →
      LiveExprIn H cur curE →
      (∃ (R : Mem 64 → Prop) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
        (addrs : List (BitVec 64)) (dyn : SfTcDyn) (cs : SfTcCaches),
        live raw = some capRaw ∧ SfBufNotInH H raw ∧ cs.Wf env lkenv live H ∧ dyn.fl.toNat ≤ k ∧
        VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
        LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries ∧ LiveLpsIn H dyn.lpP lps ∧
        (SfHeapCore cfg.rt regs live rm H addrs ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
         cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
         array64 raw revP ⋆
         region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R) m) →
      (∀ out H' m', H ⊆_heap H' →
        (∃ (R : Mem 64 → Prop) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
          (addrs : List (BitVec 64)) (dyn : SfTcDyn) (cs : SfTcCaches),
          live raw = some capRaw ∧ SfBufNotInH H' raw ∧ cs.Wf env lkenv live H' ∧ dyn.fl.toNat ≤ k ∧
          VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
          LiveVLCtxChainWf env lkenv lps H' dyn.head Δ.entries ∧ LiveLpsIn H' dyn.lpP lps ∧
          (SfHeapCore cfg.rt regs live rm H' addrs ⋆
           lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
             dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
           array64 raw revP ⋆
           region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R) m') →
        (out ≠ 0#64 → LiveExprIn H' out (lkMkAppSpine curE (revE.take rem).reverse)) →
        Q (out, ()) m') →
      lkApplyRevArgsLiveLoop SfExprMkAppLiveSpec cfg.rt raw rem cur Q m := by
  intro rem; induction rem with
  | zero =>
    intro _ H cur curE m Q _ hcur hst hQ
    exact hQ cur H m (LkHeapLe.refl H) hst fun _ => by simpa [lkMkAppSpine] using hcur
  | succ r ih =>
    intro hrem H cur curE m Q hargs hcur
      ⟨R, regs, live, rm, addrs, dyn, cs, hliveRaw, hnbRaw, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩ hQ
    have hrLt : r < revP.length := by omega
    have hrLtE : r < revE.length := by omega
    have hsp : (array64 raw revP ⋆
        (SfHeapCore cfg.rt regs live rm H addrs ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
         cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
         region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R)) m := by
      fperm hmem
    rw [array64_focus raw revP hrLt, Nat.mul_comm 8 r] at hsp
    have hargLive := hargs r hrLt hrLtE
    refine ⟨revP[r]'hrLt, _, by fperm hsp, ?_⟩
    refine sfHeapCore_inc (by fperm hmem) (Or.inr (Or.inr (liveExpr_ptr_props hargLive).2.2))
      fun m1 hm1 => ?_
    have hle1 := lkHeapLe_of_incAtN H (revP[r]'hrLt) 1; let H1 := H.incAtN (revP[r]'hrLt) 1
    have hcs1 := sfTcCaches_wf_inc (o := revP[r]'hrLt) hcs
    have hnb1 := sfBufNotInH_inc (o := revP[r]'hrLt) hnbRaw
    let extL : AllocMap := AllocMap.insert cs.bufLive raw capRaw
    have hext1 : ∀ b c, extL b = some c → live b = some c ∧ SfBufNotInH H1 b := fun b c hbc => by
      dsimp only [extL] at hbc; by_cases hbr : b = raw
      · subst hbr; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hbc; subst hbc
        exact ⟨hliveRaw, hnb1⟩
      · simp only [AllocMap.insert, hbr, ↓reduceIte] at hbc
        exact sfTcCaches_bufLive_ok hcs1 b c hbc
    refine ⟨H1, curE, revE[r]'hrLtE, regs, live, extL, rm, addrs, _,
      liveExprIn_mono hle1 hcur, liveExprIn_mono hle1 hargLive, hext1, hm1,
      fun nxt H2 m2 ⟨regs2, live2, rm2, addrs2, _, hle12, hext2, hm2⟩ hnxt => ?_⟩
    have hle02 := hle1.trans hle12
    have hliveRaw2 : live2 raw = some capRaw ∧ SfBufNotInH H2 raw :=
      hext2 raw capRaw (by simp [extL])
    have hcs2 : cs.Wf env lkenv live2 H2 := by
      have hbl2 : ∀ b c, cs.bufLive b = some c → live2 b = some c ∧ SfBufNotInH H2 b :=
        fun b c hbc => by
          by_cases hbr : b = raw
          · subst hbr
            have h1 := sfTcCaches_bufLive_ok hcs1 b c hbc
            have hcEq : c = capRaw := Option.some.inj (h1.1.symm.trans hliveRaw)
            subst hcEq; exact hliveRaw2
          · exact hext2 b c (by simp [extL, hbr, hbc])
      exact sfTcCaches_wf_of_bufLive hle12 (heapClosed_true H1) (fun _ _ => trivial) hcs1 hbl2
    have hm2Env : (SfHeapCore cfg.rt regs2 live2 rm2 H2 addrs2 ⋆
        lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
          dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
        cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
        cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
        lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
        array64 raw revP ⋆
        region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R) m2 := by
      let Fr2 : Mem 64 → Prop :=
        SfHeapCore cfg.rt regs2 live2 rm2 H2 addrs2 ⋆
        lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
          dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
        cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
        cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
        SfHooksMem cfg env lkenv Ψ ⋆ array64 raw revP ⋆
        region (raw + BitVec.ofNat 64 (8 * revP.length)) (capRaw - 8 * revP.length) ⋆ R
      have h1' : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ Fr2) m2 := by fperm hm2
      have h2' := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle02 (heapClosed_true H)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1'
      fperm h2'
    dsimp only; by_cases h0 : nxt = 0#64
    · rw [ite_eq_left h0]
      exact hQ 0#64 H2 m2 hle02 ⟨R, regs2, live2, rm2, addrs2, dyn, cs, hliveRaw2.1, hliveRaw2.2,
        hcs2, hfl, hwf, hnd, liveVLCtxChainWf_mono_on hle02 (heapClosed_true H) trivial hch,
        liveLpsIn_mono hle02 hlp, hm2Env⟩ fun h => absurd rfl h
    · rw [ite_eq_right h0]
      refine ih (by omega) H2 nxt (.app curE (revE[r]'hrLtE)) m2 Q
        (fun i hi hi' => liveExprIn_mono hle02 (hargs i hi hi')) (hnxt h0)
        ⟨R, regs2, live2, rm2, addrs2, dyn, cs, hliveRaw2.1, hliveRaw2.2, hcs2, hfl, hwf, hnd,
          liveVLCtxChainWf_mono_on hle02 (heapClosed_true H) trivial hch,
          liveLpsIn_mono hle02 hlp, hm2Env⟩
        fun out H3 m3 hle23 hst3 hout =>
          hQ out H3 m3 (hle02.trans hle23) hst3 fun ho0 => by
            have htk : (revE.take (r + 1)).reverse = (revE[r]'hrLtE) :: (revE.take r).reverse := by
              rw [List.take_succ_eq_append_getElem hrLtE, List.reverse_append]; simp
            rw [htk]; simpa [lkMkAppSpine] using hout ho0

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

/-- Extern 23 (`unfoldDef_sound`): discharges BOTH `lk_tc_unfold_definition` AND
`lk_sf_tc_unfold_definition` (Mode-V accel + delta-unfold + app-spine rebuild). -/
theorem sf_unfoldDef_sound {Γ cfg env lkenv Ψ H Δ lps k e eE e' A m} {E : BitVec 64 → Prop}
    {Q : Post [i64]} (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hEnvPow : ∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      ∀ cap Rc, (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m' → cap ≠ 0#64 →
        (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, eE = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hEvict : ∀ H' v' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      SfMapEvictSafe cfg env lkenv Ψ H' Δ lps k .unfold v' (fun p => E p ∨ p = e ∨ p = v') m')
    (hDisc : ∀ H' res m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → res ≠ 0#64 → (∃ rE, LiveExprIn H' res rE) →
      SfOwnedTmpDecSafe cfg env lkenv Ψ H' Δ lps k (fun p => E p ∨ p = e) res m')
    (hQ : ∀ nxt H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (nxt ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ nxt r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (nxt, ()) m') :
    Γ "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hspec : SfUnfoldDefSpec Ψ (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
    let E1 : BitVec 64 → Prop := fun p => E p ∨ p = e
    have hAfter : ∀ (H1 : LkHeapMap) (m1 : Mem 64), H ⊆_heap H1 →
        SfTcCicInvAt cfg env lkenv Ψ H1 Δ lps k m1 →
        lkCps lkObjTagSpec (e, ()) (fun (t, ()) m2 =>
          if t = 5#32 then
            lkCps (lkSfTcUnfoldAppSpineSpec SfUnfoldCoreSpec SfDecLiveSpec
              (lkApplyRevArgsLiveSpec SfExprMkAppLiveSpec)) (cfg.tc, e, ()) Q m2
          else lkCps SfUnfoldCoreSpec (cfg.tc, e, ()) Q m2) m1 := by
      intro H1 m1 hle1 hm1
      have hinv1 := hm1.to_liveHeapInv; have he1 := liveExprIn_mono hle1 he
      have hwfC := sf_inv_ctx_wf hm1
      have liftE1 : ∀ {H2}, LkHeapLeOn (HeapReach H1 E1) H1 H2 → LkHeapLeOn (HeapReach H E) H H2 :=
        fun hle12 => hle1.to_on.trans (hle12.anti fun p hp => by
          induction hp with
          | root h => exact TwoZoneReach.root (Or.inl h)
          | step _ hedge ih => exact .step ih (twoZoneEdge_mono hle1 hedge))
      have hEv1 : ∀ H' v' m', H1 ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
          SfMapEvictSafe cfg env lkenv Ψ H' Δ lps k .unfold v' (fun p => E1 p ∨ p = v') m' :=
        fun H' v' m' hle' hm' => by
          have h := hEvict H' v' m' (hle1.trans hle') hm'
          simpa [E1, or_assoc] using h
      refine liveExpr_objTag_ctor hinv1 he1 fun t _ _ _ h5 _ => ?_; dsimp only
      by_cases ht5 : t = 5#32
      · rw [ite_eq_left ht5]; dsimp only [lkCps, lkSfTcUnfoldAppSpineSpec]
        obtain ⟨hd, fnE, revP, revE, hna1, hhd, hlen, _, hspEq, hspM, _⟩ :=
          liveExpr_appSpine hinv1 he1
        rcases hm1 with ⟨R1, regs1, live1, rm1, addrs1, dyn1, cs1, hcs1, hfl1, hwf1, hnd1, hch1,
          hlp1, hmem1⟩
        have hm1' : SfTcCicInvAt cfg env lkenv Ψ H1 Δ lps k m1 :=
          ⟨R1, regs1, live1, rm1, addrs1, dyn1, cs1, hcs1, hfl1, hwf1, hnd1, hch1, hlp1, hmem1⟩
        refine ⟨cfg.st, cfg.rt, _, by unfold lkTypeCheckerMem at hmem1; fperm hmem1, ?_⟩
        refine ⟨hd, revP.length, hspM, ?_⟩
        have hSp := hSpineSmall fnE revE.reverse hspEq
        dsimp only [lkCps]
        refine sf_unfoldCore_spec (E := E1) hMeta hm1' hhd (hEnvPow H1 m1 hle1 hm1')
          ⟨hSmall, hSp.2⟩ hEv1
          (fun H' res m' hle' hm' hr0 hex => hDisc H' res m' (hle1.trans hle').to_on hm' hr0 hex)
          fun f H2 m2 hle12 hm2 hf => ?_; dsimp only
        have hle02 := liftE1 hle12
        by_cases hf0 : f = 0#64
        · rw [ite_eq_left hf0]; exact hQ 0#64 H2 m2 hle02 hm2 fun h => absurd rfl h
        · rw [ite_eq_right hf0]
          obtain ⟨fE, hfLive, hfHead⟩ := hf hf0
          have he2 : LiveExprIn H2 e eE :=
            liveExprIn_mono_on hle12 (heapClosed_reach H1 _) (TwoZoneReach.root (Or.inr rfl)) he1
          obtain ⟨hd2, fnE2, revP2, revE2, hna2, _, hlen2, _, hspEq2, hspM2, _⟩ :=
            liveExpr_appSpine hm2.to_liveHeapInv he2
          refine ⟨hd2, revP2.length, hspM2, ?_⟩; dsimp only
          have hSp2 := hSpineSmall fnE2 revE2.reverse hspEq2
          have hfnEq := lkMkAppSpine_inj fnE2 fnE revE2 revE hna2 hna1 (hspEq2.symm.trans hspEq)
          have hnPos : 0 < revP2.length := by
            obtain ⟨f0, a0, heApp⟩ := h5 ht5
            cases hrv : revE2 with
            | nil =>
              rw [hrv] at hspEq2
              simp only [List.reverse_nil, lkMkAppSpine, List.foldl_nil] at hspEq2
              exact absurd (hspEq2.symm.trans heApp) (hna2 f0 a0)
            | cons _ _ => rw [hlen2, hrv]; simp
          have hnLt64 : revP2.length < 2 ^ 64 := by rw [hlen2, ← List.length_reverse]; exact hSp2.1
          have hnNe0 : BitVec.ofNat 64 revP2.length ≠ 0#64 := fun h => by
            have htn := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
              show (0#64 : BitVec 64).toNat = 0 from rfl] at htn; omega
          rw [ite_eq_right hnNe0]; dsimp only [lkCps, lkTcU64VecAllocSpec]
          have hOomCont : ∀ (mO : Mem 64), SfTcCicInvAt cfg env lkenv Ψ H2 Δ lps k mO →
              lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (cfg.rt, 0#64, ()) (fun () =>
              lkCps SfDecLiveSpec (cfg.rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) mO :=
            fun mO hmO =>
              sf_setErr_spec hmO (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m3 hle23 hm3 => by
                dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
                have hle03 : LkHeapLeOn (HeapReach H E) H H3 := hle02.trans
                  (hle23.to_on.anti (heapReach_mono_on hle02 fun _ h => h))
                exact sf_dec_owned_spec (E := E1) hm3
                  (hDisc H3 f m3 hle03 hm3 hf0 ⟨fE, liveExprIn_mono hle23 hfLive⟩)
                  fun _ H4 m4 hle34 hm4 =>
                    hQ 0#64 H4 m4
                      (hle03.trans (hle34.anti (heapReach_mono_on hle03 fun _ => Or.inl)))
                      hm4 fun h => absurd rfl h
          by_cases hbig : (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 revP2.length) = true
          · rw [ite_eq_left hbig]; rw [ite_eq_left rfl]; exact hOomCont m2 hm2
          · rw [ite_eq_right hbig, ite_eq_left rfl]
            have hnSmall : revP2.length ≤ 0x01000000 := by
              have hf' := Bool.eq_false_iff.mpr hbig
              unfold BitVec.ult at hf'; simp only [decide_eq_false_iff_not, Nat.not_lt] at hf'
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at hf'; exact hf'
            rcases hm2 with ⟨R2, regs2, live2, rm2, addrs2, dyn2, cs2, hcs2, hfl2, hwf2, hnd2,
              hch2, hlp2, hmem2⟩
            have hwf2' : SfHeapWf live2 H2 addrs2 := sfTcCore_wf_of_mem hmem2
            have hm2MH : (MultiHeapInv cfg.rt regs2 live2 ⋆
                (lkRtMetaMem cfg.rt rm2 ⋆ lkHeapObjsMem H2 addrs2 ⋆
                 lkTypeCheckerMem cfg.tc cfg.st dyn2.head dyn2.numIdx cfg.pool cfg.defSafety
                   dyn2.er dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad dyn2.d1 dyn2.d2
                   dyn2.dn cfg.hooks cfg.natMax ⋆
                 cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                 cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs2.mem cfg.st ⋆
                 cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                 lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
                 R2)) m2 := by
              have h1 := sep_mono (fun _ hc => hc.2) (by fperm hmem2 :
                (SfHeapCore cfg.rt regs2 live2 rm2 H2 addrs2 ⋆ _) m2); fperm h1
            refine ⟨regs2, live2, _, hm2MH, fun raw m3 hres => ?_⟩; dsimp only
            rcases hres with ⟨rfl, _, hm3⟩ |
              ⟨regs3, capRaw, _, hrawNe, _, hszLe, _, _, _, hfitRaw, hnoneRaw, hm3⟩
            · rw [ite_eq_left rfl]; rw [ite_eq_left rfl]
              let Fr3 : Mem 64 → Prop :=
                lkTypeCheckerMem cfg.tc cfg.st dyn2.head dyn2.numIdx cfg.pool cfg.defSafety
                  dyn2.er dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad dyn2.d1 dyn2.d2
                  dyn2.dn cfg.hooks cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs2.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R2
              have hm3Inv : SfTcCicInvAt cfg env lkenv Ψ H2 Δ lps k m3 :=
                ⟨R2, regs2, live2, rm2, addrs2, dyn2, cs2, hcs2, hfl2, hwf2, hnd2, hch2, hlp2,
                  by
                    have hC := sep_mono (P' := SfHeapCore cfg.rt regs2 live2 rm2 H2 addrs2)
                      (fun _ hc => ⟨hwf2', hc⟩)
                      (by fperm hm3 : ((MultiHeapInv cfg.rt regs2 live2 ⋆ lkRtMetaMem cfg.rt rm2 ⋆
                        lkHeapObjsMem H2 addrs2) ⋆ Fr3) m3)
                    fperm hC⟩
              exact hOomCont m3 hm3Inv
            · rw [ite_eq_right hrawNe]
              have h8n : ((BitVec.ofNat 64 revP2.length) <<< (3 : Nat)).toNat =
                  8 * revP2.length := by
                rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                  Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
              rw [h8n] at hszLe
              have hspRaw := region_split_r (p := raw) (n1 := 8 * revP2.length)
                (n2 := capRaw - 8 * revP2.length) (n := capRaw) (by omega) (by omega)
                (by fperm hm3 : (region raw capRaw ⋆ _) m3)
              obtain ⟨mArr, mSp, hu3, hd3, hmReg, hmSp⟩ := sep_iff.mp hspRaw
              obtain ⟨old, holdLen, hmArr⟩ := region_to_array64 revP2.length (by omega) hmReg
              have hwf4 : SfHeapWf (live2.insert raw capRaw) H2 addrs2 :=
                sfHeapWf_insert_buf hwf2' hnoneRaw
              have hinvSp : LkLiveHeapInv cfg.rt H2 mSp := by
                have hC : (SfHeapCore cfg.rt regs3 (live2.insert raw capRaw) rm2 H2 addrs2 ⋆
                    _) mSp :=
                  sep_mono (fun _ hc => ⟨hwf4, hc⟩) (by fperm hmSp)
                exact sfHeapCore_to_liveHeapInv hC
              obtain ⟨hdS, fnS, revPS, revES, hnaS, hhdS, hlenS, hargsS, hspEqS, _, hrevSp⟩ :=
                liveExpr_appSpine hinvSp he2
              have hfnEqS := lkMkAppSpine_inj fnS fnE revES revE hnaS hna1 (hspEqS.symm.trans hspEq)
              have hlenPS : revPS.length = revP2.length := by
                rw [hlenS, hfnEqS.2, ← hfnEq.2, hlen2]
              refine ⟨hdS, revPS, old, mSp, fun _ => True,
                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, hlenPS],
                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; exact holdLen,
                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega,
                hrevSp, trivial, sep_iff.mpr ⟨mArr, mSp, hu3, hd3, hmArr, rfl⟩, fun m4 hm4 => ?_⟩
              dsimp only; rw [ite_eq_right (liveExpr_ptr_props hhdS).1]
              have hcs4 : cs2.Wf env lkenv (live2.insert raw capRaw) H2 :=
                sfTcCaches_wf_mono_on (LkHeapLe.refl H2) (heapClosed_true H2) (fun _ _ => trivial)
                  hcs2 fun b c _ hlb hnb _ => by
                    have hbr : b ≠ raw := fun h => by subst h; rw [hnoneRaw] at hlb; cases hlb
                    exact ⟨by simp [AllocMap.insert, hbr, hlb], hnb⟩
              have hm4Full : (SfHeapCore cfg.rt regs3 (live2.insert raw capRaw) rm2 H2 addrs2 ⋆
                  lkTypeCheckerMem cfg.tc cfg.st dyn2.head dyn2.numIdx cfg.pool cfg.defSafety
                    dyn2.er dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad dyn2.d1
                    dyn2.d2 dyn2.dn cfg.hooks cfg.natMax ⋆
                  cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                  cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs2.mem cfg.st ⋆
                  cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                  lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
                  array64 raw revPS ⋆
                  region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
                  R2) m4 := by
                have h1 := sep_mono (fun _ hx => by subst hx; exact hmSp)
                  (by fperm hm4 : (Eq mSp ⋆ array64 raw revPS) m4)
                let Fr4 : Mem 64 → Prop :=
                  lkTypeCheckerMem cfg.tc cfg.st dyn2.head dyn2.numIdx cfg.pool cfg.defSafety
                    dyn2.er dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad dyn2.d1
                    dyn2.d2 dyn2.dn cfg.hooks cfg.natMax ⋆
                  cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                  cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs2.mem cfg.st ⋆
                  cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                  lkEnvLiveMemVer H2 cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
                  array64 raw revPS ⋆
                  region (raw + BitVec.ofNat 64 (8 * revP2.length)) (capRaw - 8 * revP2.length) ⋆ R2
                have h2 := sep_mono
                  (P' := SfHeapCore cfg.rt regs3 (live2.insert raw capRaw) rm2 H2 addrs2)
                  (fun _ hc => ⟨hwf4, hc⟩)
                  (by fperm h1 : ((MultiHeapInv cfg.rt regs3 (live2.insert raw capRaw) ⋆
                    lkRtMetaMem cfg.rt rm2 ⋆ lkHeapObjsMem H2 addrs2) ⋆ Fr4) m4)
                rw [hlenPS]; fperm h2
              refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega, ?_⟩
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, ← hlenPS]
              refine sf_applyRevArgs_spec revPS revES hlenS capRaw revPS.length (Nat.le_refl _)
                H2 f fE m4 _ hargsS hfLive
                ⟨R2, regs3, live2.insert raw capRaw, rm2, addrs2, dyn2, cs2,
                  by simp [AllocMap.insert], sfBufNotInH_of_live_none hwf2' hnoneRaw, hcs4,
                  hfl2, hwf2, hnd2, hch2, hlp2, hm4Full⟩
                fun out H3 m5 hle23
                  ⟨R3, regs5, live5, rm5, addrs5, dyn5, cs5, hlive5, hnb5, hcs5, hfl5, hwf5,
                    hnd5, hch5, hlp5, hm5⟩ hout => ?_
              have freeVec : ∀ (H' : LkHeapMap) (m' : Mem 64)
                  (hSt : ∃ (R' : Mem 64 → Prop) (regs' : List RegionEntry) (live' : AllocMap)
                    (rm' : LkRtMeta) (addrs' : List (BitVec 64))
                    (dyn' : SfTcDyn) (cs' : SfTcCaches),
                    live' raw = some capRaw ∧ SfBufNotInH H' raw ∧ cs'.Wf env lkenv live' H' ∧
                    dyn'.fl.toNat ≤ k ∧ VLCtx.WF env lps.length Δ.entries ∧
                    VLCtx.FVarsNodup Δ.entries ∧
                    LiveVLCtxChainWf env lkenv lps H' dyn'.head Δ.entries ∧
                    LiveLpsIn H' dyn'.lpP lps ∧
                    (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
                     lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety
                       dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1
                       dyn'.d2 dyn'.dn cfg.hooks cfg.natMax ⋆
                     cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                     cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                     cs'.mem cfg.st ⋆
                     cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                     lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆
                     array64 raw revPS ⋆
                     region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
                     R') m') (QF : Post []),
                  (∀ mF, SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k mF → QF () mF) →
                  lkCps lkTcU64VecFreeSpec (cfg.rt, raw, ()) QF m' := by
                intro H' m' ⟨R', regs', live', rm', addrs', dyn', cs', hlr, hnbr, hcs', hfl',
                  hwf', hnd', hch', hlp', hm'⟩ QF hQF
                dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_right hrawNe]
                let FrB : Mem 64 → Prop :=
                  lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety
                    dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1
                    dyn'.d2 dyn'.dn cfg.hooks cfg.natMax ⋆
                  cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                  cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs'.mem cfg.st ⋆
                  cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                  lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R'
                have hwf'0 : SfHeapWf live' H' addrs' := by
                  have hC : (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
                      (array64 raw revPS ⋆ region (raw + BitVec.ofNat 64 (8 * revPS.length))
                        (capRaw - 8 * revPS.length) ⋆ FrB)) m' := by fperm hm'
                  obtain ⟨_, _, _, _, hc', _⟩ := sep_iff.mp hC; exact hc'.1
                have hmReg : (region raw capRaw ⋆
                    (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆ FrB)) m' := by
                  have hA := sep_mono (fun _ ha => array64_to_region (by omega) ha)
                    (by fperm hm' : (array64 raw revPS ⋆
                      (region (raw + BitVec.ofNat 64 (8 * revPS.length))
                        (capRaw - 8 * revPS.length) ⋆
                       SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆ FrB)) m')
                  have hsp : ((region raw (8 * revPS.length) ⋆
                      region (raw + BitVec.ofNat 64 (8 * revPS.length))
                        (capRaw - 8 * revPS.length)) ⋆
                      (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆ FrB)) m' := by fperm hA
                  rw [region_merge_eq (a := raw) (n1 := 8 * revPS.length)
                    (n2 := capRaw - 8 * revPS.length) (n := capRaw)
                    (by omega) (by omega)] at hsp
                  exact hsp
                let FrNoCs : Mem 64 → Prop :=
                  SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
                  lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety
                    dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1
                    dyn'.d2 dyn'.dn cfg.hooks cfg.natMax ⋆
                  cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                  cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
                  cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                  lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R'
                have hdisj := region_disj_caches hcs' (by omega) (by omega)
                  (by fperm hmReg : (region raw capRaw ⋆ cs'.mem cfg.st ⋆ FrNoCs) m')
                have hmF : (MultiHeapInv cfg.rt regs' live' ⋆ region raw capRaw ⋆
                    (lkRtMetaMem cfg.rt rm' ⋆ lkHeapObjsMem H' addrs' ⋆ FrB)) m' := by
                  have hC := sep_mono (fun _ hc => hc.2) (by fperm hmReg :
                    (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
                      (region raw capRaw ⋆ FrB)) m')
                  fperm hC
                refine ⟨regs', live', (lkRtMetaMem cfg.rt rm' ⋆ lkHeapObjsMem H' addrs' ⋆ FrB), ?_⟩
                rw [ite_eq_right hrawNe]
                refine ⟨capRaw, hlr, hmF, fun regsF mF _ hmF' => hQF mF ?_⟩
                have hwfF := sfHeapWf_erase_buf hwf'0 hnbr
                have hcsF : cs'.Wf env lkenv (live'.erase raw) H' :=
                  sfTcCaches_wf_mono_on (LkHeapLe.refl H') (heapClosed_true H')
                    (fun _ _ => trivial) hcs' fun b c hb0 hlb hnb hmb =>
                      ⟨by simp [AllocMap.erase, hdisj b hb0 hmb, hlb], hnb⟩
                exact ⟨R', regsF, live'.erase raw, rm', addrs', dyn', cs', hcsF, hfl', hwf', hnd',
                  hch', hlp', by
                    have hC := sep_mono
                      (P' := SfHeapCore cfg.rt regsF (live'.erase raw) rm' H' addrs')
                      (fun _ hc => ⟨hwfF, hc⟩)
                      (by fperm hmF' : ((MultiHeapInv cfg.rt regsF (live'.erase raw) ⋆
                        lkRtMetaMem cfg.rt rm' ⋆ lkHeapObjsMem H' addrs') ⋆ FrB) mF)
                    fperm hC⟩
              dsimp only; by_cases ho0 : out = 0#64
              · rw [ite_eq_left ho0]
                refine sf_setErr_zero_frame (dyn := dyn5) (by fperm hm5) fun err' m6 hm6 => ?_
                refine freeVec H3 m6 ⟨R3, regs5, live5, rm5, addrs5, { dyn5 with err := err' }, cs5,
                  hlive5, hnb5, hcs5, hfl5, hwf5, hnd5, hch5, hlp5, by fperm hm6⟩ _ fun m7 hm7 => ?_
                refine sf_dec_owned_spec (E := E1) hm7 (Or.inr (Or.inl rfl))
                  fun _ H4 m8 hle34 hm8 =>
                    let hle03 :=
                      hle02.trans (hle23.to_on.anti (heapReach_mono_on hle02 fun _ h => h))
                    hQ 0#64 H4 m8
                      (hle03.trans (hle34.anti (heapReach_mono_on hle03 fun _ => Or.inl)))
                      hm8 fun h => absurd rfl h
              · rw [ite_eq_right ho0]
                refine freeVec H3 m5 ⟨R3, regs5, live5, rm5, addrs5, dyn5, cs5, hlive5, hnb5,
                  hcs5, hfl5, hwf5, hnd5, hch5, hlp5, hm5⟩ _ fun m6 hm6 => ?_
                refine sf_dec_owned_spec (E := fun p => E1 p ∨ p = out) hm6 (Or.inr (Or.inl rfl))
                  fun _ H4 m7 hle34 hm7 => ?_
                have hle03 : LkHeapLeOn (HeapReach H E) H H3 :=
                  hle02.trans (hle23.to_on.anti (heapReach_mono_on hle02 fun _ h => h))
                have hle04 : LkHeapLeOn (HeapReach H E) H H4 :=
                  hle03.trans (hle34.anti (heapReach_mono_on hle03 fun _ h => Or.inl (Or.inl h)))
                have hout3 : LiveExprIn H3 out (lkMkAppSpine fE revES.reverse) := by
                  have htk : revES.take revPS.length = revES := by
                    rw [hlenS]; exact List.take_length
                  simpa [htk] using hout ho0
                have hout4 : LiveExprIn H4 out (lkMkAppSpine fE revES.reverse) :=
                  liveExprIn_mono_on hle34 (heapClosed_reach H3 _)
                    (TwoZoneReach.root (Or.inr rfl)) hout3
                obtain ⟨r', hrTr, hdeq⟩ := lkUnfoldAppSpine_isDefEq hMeta hwfC
                  (by rw [hfnEqS.1]; exact hfHead) revES (hspEqS ▸ htr) heT
                exact hQ out H4 m7 hle04 hm7 fun _ =>
                  ⟨r', ⟨lkMkAppSpine fE revES.reverse, hout4, hrTr⟩, hdeq⟩
      · rw [ite_eq_right ht5]; dsimp only [lkCps]
        exact sf_unfoldCore_spec (E := E1) hMeta hm1 he1 (hEnvPow H1 m1 hle1 hm1)
          ⟨hSmall, fun nm us heq => (hSpineSmall (.const nm us) []
            (by simpa [lkMkAppSpine] using heq)).2 nm us rfl⟩
          hEv1 (fun H' res m' hle' hm' hr0 hex =>
            hDisc H' res m' (hle1.trans hle').to_on hm' hr0 hex)
          fun res H2 m2 hle12 hm2 hres =>
            hQ res H2 m2 (liftE1 hle12) hm2 fun hr0 =>
              let ⟨rE, hrLive, hhead⟩ := hres hr0
              let ⟨r', hrTr, hdeq⟩ := hhead e' A htr heT
              ⟨r', ⟨rE, hrLive, hrTr⟩, hdeq⟩
    rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
    have hm0 : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m :=
      ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
    refine ⟨cfg.st, cfg.rt, cfg.hooks, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    by_cases hh0 : cfg.hooks = 0#64
    · rw [ite_eq_left hh0]; exact hAfter H m (LkHeapLe.refl H) hm0
    · rw [ite_eq_right hh0]
      refine sf_accel_sound_spec hm0 he htr heT fun ar H1 m1 hle1 hm1 har => ?_
      obtain ⟨err1, Re1, hmErr1⟩ := sf_inv_err hm1
      refine ⟨err1, Re1, hmErr1, ?_⟩
      by_cases herr : err1 ≠ 0#32
      · rw [ite_eq_left herr]
        by_cases har0 : ar ≠ 0#64
        · rw [ite_eq_left har0]
          obtain ⟨r', ⟨rE, hrLive, _⟩, _⟩ := har har0
          refine sf_dec_owned_spec (E := E1) hm1
            (hDisc H1 ar m1 hle1.to_on hm1 har0 ⟨rE, hrLive⟩)
            fun _ H2 m2 hle12 hm2 =>
              hQ 0#64 H2 m2 (hle1.to_on.trans (hle12.anti fun p hp => by
                induction hp with
                | root h => exact TwoZoneReach.root (Or.inl h)
                | step _ hedge ih => exact .step ih (twoZoneEdge_mono hle1 hedge)))
                hm2 fun h => absurd rfl h
        · rw [ite_eq_right har0]; exact hQ 0#64 H1 m1 hle1.to_on hm1 fun h => absurd rfl h
      · rw [ite_eq_right herr]
        by_cases har0 : ar ≠ 0#64
        · rw [ite_eq_left har0]; exact hQ ar H1 m1 hle1.to_on hm1 har
        · rw [ite_eq_right har0]; exact hAfter H1 m1 hle1 hm1
  exact ⟨hEnv.hUnfold _ _ _ _ hspec, hEnv.hSfUnfold _ _ _ _ hspec⟩

/-! ## 3. Master Bundle (`SfTcLowerCicEnvBundle` — All `11` Structural + `23` Extern Discharges) -/

/-- Complete concrete `SingleFile/UnivHeapDen`-backed discharge bundle for ALL `11` structural
invariants and ALL `23` `Env` / `State` / `HashMap` / `PSet` / `LocalCtx` / `AccelHook` /
`LitType` extern fields of `TypeChecker.EngineWpFullCic.TcLowerCicInv` (`34` fields total). -/
structure SfTcLowerCicEnvBundle (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (Γ : Env) : Prop where
  -- 11 structural invariants (`UnivTcCicEnvWpMaps`)
  inv_mono : ∀ {H Δ lps k1 k2 m}, k1 ≤ k2 →
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k1 m → SfTcCicInvAt cfg env lkenv Ψ H Δ lps k2 m
  inv_ctx_wf : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    env.CtxWF lps.length Δ.toVCtx
  inv_ptrs : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    ∃ st R1, (cell64 cfg.tc st ⋆ R1) m ∧ ∃ rt R2, (cell64 st rt ⋆ R2) m ∧
    ∃ pool R3, (cell64 (st + 8#64) pool ⋆ R3) m ∧
    ∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ True
  inv_err : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    ∃ err R, (cell (t := i32) (cfg.tc + 72#64) err ⋆ R) m
  inv_hooks : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    ∃ hooks R, (cell64 (cfg.tc + 104#64) hooks ⋆ R) m
  inv_eager : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    ∃ er R, (cell (t := i32) (cfg.tc + 36#64) er ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (cfg.tc + 36#64) v ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m'
  inv_lparams : ∀ {H Δ lpsOld lpsNew lp k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lpsOld k m →
    LiveLpsIn H lp lpsNew →
    (VLCtx.WF env lpsNew.length Δ.entries ∧
      ∀ head, LiveVLCtxChainWf env lkenv lpsOld H head Δ.entries →
        LiveVLCtxChainWf env lkenv lpsNew H head Δ.entries) →
    (∀ H2 head, H ⊆_heap H2 → LiveVLCtxChainWf env lkenv lpsNew H2 head Δ.entries →
      LiveVLCtxChainWf env lkenv lpsOld H2 head Δ.entries) →
    ∃ prevLp R, (cell64 (cfg.tc + 40#64) prevLp ⋆ R) m ∧
      (∀ m1, (cell64 (cfg.tc + 40#64) lp ⋆ R) m1 →
        SfTcCicInvAt cfg env lkenv Ψ H Δ lpsNew k m1) ∧
      (∀ H2 k' m2, H ⊆_heap H2 → SfTcCicInvAt cfg env lkenv Ψ H2 Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (cfg.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.tc + 40#64) prevLp ⋆ R2) m3 →
            SfTcCicInvAt cfg env lkenv Ψ H2 Δ lpsOld k' m3)
  inv_fuel : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    ∃ fl R, (cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ H Δ lps (fl.toNat - 1) m')
  inv_rec : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    ∃ rd maxRd fl R, (cell64 (cfg.tc + 48#64) rd ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
      cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (cfg.tc + 48#64) (rd + 1#64) ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
          cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m1 →
          SfTcCicInvAt cfg env lkenv Ψ H Δ lps (fl.toNat - 1) m1)
  inv_rec_exit : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    ∃ rd R, (cell64 (cfg.tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (rd - 1#64) ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m'
  inv_lctx_save : ∀ {H Δ lps k m}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    ∃ sh sn R, (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R) m ∧
      ∀ H' Δ' k' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R') m'' →
            SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k' m''
  -- 23 extern discharges (`UnivTcCicEnvWpState` + `UnivTcCicEnvWp`)
  setErr_ok : ∀ {H Δ lps k c e1 e2 nm m} {Q : Post []},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    LiveObjPtrOrNull H e1 → LiveObjPtrOrNull H e2 → LiveObjPtrOrNull H nm →
    (∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q () m') →
    Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (cfg.tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  syncEnv_ok : ∀ {H Δ lps k m} {Q : Post []}, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    (∀ m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (∀ st, (∃ R, (cell64 cfg.tc st ⋆ R) m) → ∃ R', (cell64 cfg.tc st ⋆ R') m') → Q () m') →
    Γ "lk_tc_sync_env" [i64] [] (cfg.tc, ()) m Q (fun _ _ _ _ => False)
  isEagerReduce_ok : ∀ {H Δ lps k e eE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' → Q r m') →
    Γ "lk_tc_is_eager_reduce" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ {H Δ lps k idxNat n m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveNatIn H idxNat n →
    (∀ idx m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) → Q (idx, ()) m') →
    Γ "lk_tc_to_proj_idx" [i64] [i64] (idxNat, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ {H Δ lps k nb m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q r m') →
    Γ "lk_tc_check_nat_size" [i64, i64] [i32] (cfg.tc, nb, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ {H Δ lps k u uE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveLevelIn H u uE →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    Γ "lk_tc_check_level" [i64, i64] [i32] (cfg.tc, u, ()) m Q (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ {H Δ lps k e eE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (r ≠ 0#32 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H) Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A → e' = vBoolCtor true) → Q (r, ()) m') →
    Γ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatZero_sound : ∀ {H Δ lps k e eE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (r ≠ 0#32 → ∀ e', denVOf env lkenv lps (LiveExprIn H) Δ e e' → e' = trNatLit 0) →
      Q (r, ()) m') →
    Γ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ {H Δ lps k e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ p', denVOf env lkenv lps (LiveExprIn H') Δ r p' ∧
          env.HasType lps.length Δ.toVCtx p' (.const vNameNat []) ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.app vNatSucc p') (.const vNameNat []) ∧
          env.HasType lps.length Δ.toVCtx vNatSucc
            (.forallE (.const vNameNat []) (.const vNameNat []))) → Q (r, ()) m') →
    Γ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  isQuotInit_ok : ∀ {H Δ lps k m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m →
    (∀ qi m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') →
    Γ "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m Q (fun _ _ _ _ => False)
  isStrOfList_ok : ∀ {H Δ lps k s sE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H s sE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' → Q r m') →
    Γ "lk_is_str_oflist_app" [i64] [i32] (s, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_sound : ∀ {H Δ lps k e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
    Γ "lk_str_lit_to_ctor" [i64, i64] [i64] (cfg.rt, e, ()) m Q (fun _ _ _ _ => False)
  litType_ok : ∀ {H Δ lps k lit l m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveLitIn H lit l →
    (∀ ty H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (ty ≠ 0#64 → TcInferPost env lkenv lps (LiveExprIn H') Δ (.lit l) ty) → Q (ty, ()) m') →
    Γ "lk_lit_type" [i64, i64] [i64] (cfg.rt, lit, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ {H Δ lps k slot kE v m} {E : BitVec 64 → Prop} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → slot.entryOk env lkenv H kE v →
    SfMapEvictSafe cfg env lkenv Ψ H Δ lps k slot v E m →
    (∀ kExpr, LiveExprIn H kE kExpr → SfMapInferBindCompat cfg env lkenv Ψ H Δ lps k slot kExpr m) →
    (∀ r H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q (r, ()) m') →
    Γ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, kE, v, ()) m Q (fun _ _ _ _ => False)
  mapFind_whnf_sound : ∀ {H Δ lps k st mp e eE e' A m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → (∃ R1, (cell64 cfg.tc st ⋆ R1) m) →
    (mp = st + 88#64 ∨ mp = st + 112#64) →
    LiveExprIn H e eE → TrExprS env lkenv lps Δ eE e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ hit m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H) Δ hit r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (hit, ()) m') →
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64] (cfg.rt, cfg.pool, mp, e, ()) m Q
      (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ {H Δ lps k st} {io : Bool} {e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → (∃ R1, (cell64 cfg.tc st ⋆ R1) m) →
    LiveExprIn H e eE → TcInferPre env lkenv lps Δ io eE →
    (∀ hit m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ kE rE e' r' u, kE.eqv eE = true ∧ LiveExprIn H hit rE ∧
          TrTyping env lkenv lps Δ eE rE ∧ TrExprS env lkenv lps Δ eE e' ∧
          TrExprS env lkenv lps Δ rE r' ∧ env.HasType lps.length Δ.toVCtx e' r' ∧
          env.HasType lps.length Δ.toVCtx r' (.sort u) ∧
          (LkExprLamBinderMatch kE eE → TcInferPost env lkenv lps (LiveExprIn H) Δ eE hit)) →
      Q (hit, ()) m') →
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, if io = true then st + 64#64 else st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False)
  psetInsert_ok : ∀ {H Δ lps k} {slot : SfPsetSlot} {a b m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → slot.entryOk env lkenv H a b →
    (∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q (r, ()) m') →
    Γ "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q (fun _ _ _ _ => False)
  psetContains_defEq_sound : ∀ {H Δ lps k st a b aE bE a' b' A m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → (∃ R1, (cell64 cfg.tc st ⋆ R1) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    env.HasType lps.length Δ.toVCtx a' A →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) → Q (r, ()) m') →
    Γ "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, st + 160#64, a, b, ()) m Q (fun _ _ _ _ => False)
  isLetFvar_ok : ∀ {H Δ lps k e eE m} {Q : Post [i32]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    (∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' → Q r m') →
    Γ "lk_lctx_is_let_fvar" [i64, i64] [i32] (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxFindDeclFvar_ok : ∀ {H Δ lps k e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    (∀ d m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (d ≠ 0#64 → ∀ id, LiveExprIn H e (.fvar id) →
        ∀ H1 k1 m1 (Q1 : Post [i64]), H ⊆_heap H1 → SfTcCicInvAt cfg env lkenv Ψ H1 Δ lps k1 m1 →
          (∀ ty m2, SfTcCicInvAt cfg env lkenv Ψ H1 Δ lps k1 m2 →
            TcInferPost env lkenv lps (LiveExprIn H1) Δ (.fvar id) ty → Q1 (ty, ()) m2) →
          Γ "lk_ctor_get" [i64, i32] [i64] (d, 3#32, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (d, ()) m') →
    Γ "lk_lctx_find_decl_fvar" [i64, i64] [i64] (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ {H Δ lps k e eE m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    (∀ v H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (v ≠ 0#64 → ∀ e', denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        denVOf env lkenv lps (LiveExprIn H') Δ v e') → Q (v, ()) m') →
    Γ "lk_lctx_whnf_fvar" [i64, i64] [i64] (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  accel_sound : ∀ {H Δ lps k e eE e' A m} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    TrExprS env lkenv lps Δ eE e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ ar H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (ar ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ ar r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ar, ()) m') →
    Γ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ {H Δ lps k e eE e' A m} {E : BitVec 64 → Prop} {Q : Post [i64]},
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m → LiveExprIn H e eE →
    TrExprS env lkenv lps Δ eE e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      ∀ cap Rc, (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m' → cap ≠ 0#64 →
        (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59) →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64) →
    (∀ fn revA, eE = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64)) →
    (∀ H' v' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      SfMapEvictSafe cfg env lkenv Ψ H' Δ lps k .unfold v' (fun p => E p ∨ p = e ∨ p = v') m') →
    (∀ H' res m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → res ≠ 0#64 → (∃ rE, LiveExprIn H' res rE) →
      SfOwnedTmpDecSafe cfg env lkenv Ψ H' Δ lps k (fun p => E p ∨ p = e) res m') →
    (∀ nxt H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (nxt ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ nxt r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (nxt, ()) m') →
    Γ "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)

/-- Master constructor discharging ALL `34` fields (`11` structural + `23` externs) directly from
`SfTcCicEnvMeta` and compiled FrameCalc WP environment `SfLowerCalleeEnv`. -/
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

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sf_accel_sound
#assert_std3 SfOwnedTmpDecSafe
#assert_std3 sf_unfoldDef_sound
#assert_std3 SfTcLowerCicEnvBundle
#assert_std3 sfTcLowerCicEnvBundle_of_env

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
