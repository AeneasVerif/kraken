/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E4 Zero-Algebraic WHNF & Infer: All `18/18` Real-C0 `AlgNatRec` + `AlgExpr` Externs
(`SingleFile/UnivTcZeroAlgWhnf`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of ALL **`18/18`** merged
Wave-E3 WHNF/Infer real-C0 algebraic externs (`7` `AlgNatRec` + `11` `AlgExpr`) directly inside
zero-shadowing `sfFullCompiledTcEnv Ψ` (**`0` `Γrem`**, **`0` mocks**, **`0` `Env.override`**!):

1. **All `7/7` `AlgNatRec` Real-C0 Discharges (`0` `Γrem`):**
   - `sfZeroAlg_getRecRuleFor_ok`: verbatim `SfAssemblyWhnfAlgExt.getRecRuleFor_ok` on
     `SfAssemblyInvH` (`0` extra hyps!).
   - `sfZeroAlg_isCtorApp_ok`: verbatim `SfAssemblyWhnfAlgExt.isCtorApp_ok` on `SfAssemblyInvH`
     (`0` extra hyps!).
   - `sfZeroAlg_isQuotName_ok`: verbatim `SfAssemblyWhnfAlgExt.isQuotName_ok` on `SfAssemblyInvH`
     (`0` extra hyps!).
   - `sfZeroAlg_exprToNatVal_ok`: verbatim `SfAssemblyWhnfAlgExt.exprToNatVal_ok` on
     `SfAssemblyInvH` (`0` extra hyps!).
   - `sfZeroAlg_natSucc_ok_le` (`SfAssemblyInvHLe`, **0 limb-bound hyps**, Audit Fact 2!) AND
     `sfZeroAlg_natSucc_ok` (`SfAssemblyInvH` with sharp `limbLenNat (n + 1) ≠ lkMaxMpzLimbs`,
     BOTH yielding unconditional `BorrowStepH` AND `FreshOwnedH` with `0` `LkAllStuck`!).
   - `sfZeroAlg_natLitToCtor_ok` (`SfAssemblyInvHCore`, `0` `Γrem`, with 19-rule `IsDefEqCastB`!).
   - `sfZeroAlg_reduceNatBinop_ok_le` (`SfAssemblyInvHCoreLe`, **0 limb-bound hyps**, Audit Fact 2!)
     AND `sfZeroAlg_reduceNatBinop_ok` (`SfAssemblyInvHCore`, sharp `lkNatBinOpStrictOk`,
     `0` `Γrem`).
2. **All `11/11` `AlgExpr` Real-C0 Discharges (`0` `Γrem`):**
   - `sfZeroAlg_exprMkBVar_ok`, `sfZeroAlg_exprMkLam_ok`, `sfZeroAlg_exprMkProj_ok`,
     `sfZeroAlg_levelMkIMax_ok`, `sfZeroAlg_tcMkDontCare_ok`, `sfZeroAlg_tcObjVecFree_ok`,
     `sfZeroAlg_tcMkAppSlice_ok`, `sfZeroAlg_exprInstantiate_ok`, `sfZeroAlg_exprInstantiateRev_ok`,
     `sfZeroAlg_exprInstantiate1_ok`, `sfZeroAlg_exprCheapBetaReduce_ok`.
3. **Candid `0`-Hypothesis Sharpness Obstructions for `SfAssemblyHeapWf`:**
   - `obstruct_exprMkApp_appNumArgs_ceiling`, `obstruct_levelMkIMax_size_ceiling`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData (lkLevel_mkIMax_sem)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (lkLevelSize)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers (lkExprCheapBetaReduce)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp lkInDeg rc_le_add1 heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkEnvLiveMemCov_to_liveMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore (lkBox_isTaggedScalar_f)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcZeroAlgWhnf leaked arch imports: {arch.toList}"

private theorem sfAssemblyHeapWf_insert_mpz_w {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hndH : LkHeapNoDanglingH H) (hw : SfAssemblyHeapWf H)
    (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false) (hfresh : H p = none)
    (hmpzHdr : eo.hdr = lkMkMpzHdr) :
    SfAssemblyHeapWf (H.insert p eo) := by
  have hNeP : ∀ {q tag objs sc}, tag ≤ 11 →
      LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty q tag objs sc →
      LkLiveObjAtH H q := by
    intro q tag objs sc hle ⟨_, _, hbr⟩
    rcases hbr with ⟨o, ho, htg, _, _⟩ | ⟨_, hp', _⟩
    · by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
        rw [hmpzHdr] at htg
        have hgt11 : 11 < lkMkMpzHdr.tag.toNat := by decide
        omega
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at ho
        exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp'
  have hback := lkHeapLeOn_insert_back_live (eo := eo) hp0 hpNs hfresh
  have hcl := heapClosed_insert_old (eo := eo) hndH hfresh
  refine ⟨fun q u hu => ?_, fun q e he => ?_, fun ci cinfo hci => ?_, fun lsP lvls hls => ?_⟩
  · cases u with
    | zero => exact hw.1 1#64 .zero rfl
    | succ u0 =>
      have hlive : LkLiveObjAtH H q := by rcases hu with ⟨_, hc, _⟩; exact hNeP (by decide) hc
      exact hw.1 q (.succ u0) (liveLevelIn_mono_on hback hcl hlive hu)
    | max u1 u2 =>
      have hlive : LkLiveObjAtH H q := by rcases hu with ⟨_, _, hc, _⟩; exact hNeP (by decide) hc
      exact hw.1 q (.max u1 u2) (liveLevelIn_mono_on hback hcl hlive hu)
    | imax u1 u2 =>
      have hlive : LkLiveObjAtH H q := by rcases hu with ⟨_, _, hc, _⟩; exact hNeP (by decide) hc
      exact hw.1 q (.imax u1 u2) (liveLevelIn_mono_on hback hcl hlive hu)
    | param nm =>
      have hlive : LkLiveObjAtH H q := by rcases hu with ⟨_, hc, _⟩; exact hNeP (by decide) hc
      exact hw.1 q (.param nm) (liveLevelIn_mono_on hback hcl hlive hu)
    | mvar nm =>
      have hlive : LkLiveObjAtH H q := by rcases hu with ⟨_, hc, _⟩; exact hNeP (by decide) hc
      exact hw.1 q (.mvar nm) (liveLevelIn_mono_on hback hcl hlive hu)
  · have hliveQ : LkLiveObjAtH H q := by
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩; exact hNeP (by decide) hc
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩; exact hNeP (by decide) hc
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; exact hNeP (by decide) hc
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩; exact hNeP (by decide) hc
    exact hw.2.1 q e (liveExprIn_mono_on hback hcl hliveQ he)
  · have hliveC : LkLiveObjAtH H ci := by
      cases cinfo <;> (rcases hci with ⟨_, hc, _⟩; exact hNeP (by decide) hc)
    exact hw.2.2.1 ci cinfo (liveCInfoIn_mono_on hback hcl hliveC hci)
  · intro u hu
    cases lvls with
    | nil => cases hu
    | cons u0 us0 =>
      have hlive : LkLiveObjAtH H lsP := by rcases hls with ⟨_, _, hc, _⟩; exact hNeP (by decide) hc
      exact hw.2.2.2 lsP (u0 :: us0) (liveLevelsIn_mono_on hback hcl hlive hls) u hu

private theorem rcAdd1_core_eq_w (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (if r = 0#64 then (fun p => R_loc p + rcFull R_env R p)
     else rcAdd1 (fun p => R_loc p + rcFull R_env R p) r) =
    (fun p => R_loc p + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
  by_cases hr : r = 0#64
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; funext p; simp only [rcAdd1, rcFull]; omega

private theorem headPin_preserve_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Fr : SfAssemblyFrame} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hPres : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m') :
    ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' :=
  fun h hh => hPres h (hp h hh)

private theorem headCell_eq_dyn_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H A F}
    {dyn : SfTcDyn} {cs : SfTcCaches} {ngPfx ngIdx h : BitVec 64} {m : Mem 64}
    (hmem : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m)
    (hc : ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) : h = dyn.head := by
  obtain ⟨R0, hR0⟩ := hc
  have h1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨_, hR1⟩ := h1
  exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))

private theorem sfAssemblyCore_repack_leOn_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R R' A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {m m' : Mem 64}
    (hdisj : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hndH : LkHeapNoDanglingH H)
    (hRliveTot : ∀ q, rcSupp (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p +
      rcUnit ngPfx p) + rcFull cfg.R_env R p) q → LkLiveObjAtH H q)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head)
    (hleTot : LkHeapLeOn (HeapReach H (rcSupp (fun p => (rcUnit dyn.head p +
      sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R p))) H H')
    (hSt' : LkAlgRcState cfg.base.M H' (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p +
      R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R' p))
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    SfAssemblyCoreBodyAt cfg Ψ fvSt H' R' A F Δ lps k m' ∧
    (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m') := by
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega)
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRliveTot q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
    hleCs hcs
  have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch
  have hngR : HeapReach H (rcSupp R_tot) ngPfx :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hng' := liveNameIn_mono_on hleTot (heapClosed_reach H _) hngR hng
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hfpPinEnv : UnivTcWhnfDeepWpBase.LiveFootprint H
      (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    let h := liveFootprint_reach hndH fun q hq =>
      hRliveTot q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega)
    ⟨h.2, h.1⟩
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpPinEnv hlePinEnv
        (fun _ hp0 => TwoZoneReach.root hp0) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp0 => hRliveTot p (by
        unfold rcSupp at hp0 ⊢; dsimp only at hp0 ⊢; unfold rcFull; omega))
      hleEnv hx) (by fperm hm')
  refine ⟨⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt', hcs', hfl, hcompat, hndV, hch',
    hlp', hrlp', hng', by fperm hmEnv⟩, fun h hc => ?_⟩
  rw [hHeadM h hc]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv; exact ⟨_, by fperm hmEnv⟩

private theorem sfZeroAlg_instArr_ok_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ : CodeSpecEnv} {nm : Sym} {g : LkExpr → List LkExpr → LkExpr}
    {H : LkHeapMap} {FrBase : SfAssemblyFrame} {Δ lps k ep n subst eE m}
    {ss : List LkExpr} {ps : List (BitVec 64)} {Q : Post [i64]}
    (hSpec : (sfFullCompiledTcEnv Ψ).Has (as := [i64, i64, i64, i64]) (bs := [i64]) nm
      (fun (rt, ep0, n0, sub0, ()) m0 Q0 _ => LkInstArrRcSpec g rt ep0 n0 sub0 m0 Q0))
    (hFr : LkExtFramed FrBase.tcFr.allocs (array64 subst ps ⋆ FrBase.tcFr.mem))
    (hm : SfAssemblyInvHCore cfg Ψ H
      ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m)
    (he : LiveExprIn H ep eE) (hsub : LkExprListLiveBvr H ss ps)
    (hnLen : ss.length = n.toNat) (hfit8 : 8 * ps.length < 2 ^ 64)
    (hMd : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth ss ≤ cfg.base.M)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfAssemblyInvHCore cfg Ψ H'
        ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (g eE ss)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ nm [i64, i64, i64, i64] [i64]
      (cfg.base.rt, ep, n, subst, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ FrBase.tcFr.mem
  have hFrExt : LkExtFramed (allocMapUnion cs.bufLive FrBase.tcFr.allocs)
      (array64 subst ps ⋆ Frest) := by
    have h1 := sfu_extFramed (cfg := cfg) hFr hcs (G :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ)
    intro p c hp0 m1 hm1; exact h1 p c hp0 m1 (by dsimp only [Frest] at hm1; fperm hm1)
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h => headCell_eq_dyn_w hmem
  apply hSpec
  refine ⟨cfg.base.M, cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p,
    allocMapUnion cs.bufLive FrBase.tcFr.allocs, eE, ss, ps, Frest, Nat.le_refl _, hMd, hFrExt,
    hSt, he, hsub, hnLen, hfit8, by dsimp only [Frest]; fperm hmem,
    fun r H' m' hle hSt' hm' hRes => ?_⟩
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_w hdisj hSt.2.1 hSt.2.2.2.2.2.2.2 hcs hfl
    hcompat hndV hch hlp hrlp hng hHeadM hle.to_on (hsum ▸ hSt')
    (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' hle ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hRes

public section

/-! ## 1. All `7/7` `AlgNatRec` Real-C0 Discharges on `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!) -/

/-- **Target 1/25 (`lk_tc_get_rec_rule_for`):** verbatim `SfAssemblyWhnfAlgExt.getRecRuleFor_ok`
on `SfAssemblyInvH` inside `sfFullCompiledTcEnv Ψ` (`0` extra hyps, `0` `Γrem`!). -/
theorem sfZeroAlg_getRecRuleFor_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k rvP rv maj majE m}
    {Q : Post [i64]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (_hfp : LiveFootprint H S)
    (hrv : UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv) (hmaj : LiveExprIn H maj majE)
    (hQ : ∀ rP H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (rP ≠ 0#64 → ∃ rV us args, UnivTcWhnfDeepWpBase.LiveRecRuleIn H' rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H' (fun p => p = rvP) rP ∧ majE = lkMkAppSpine (.const rV.ctor us) args) →
      Q (rP, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_get_rec_rule_for" [i64, i64, i64] [i64]
      (cfg.base.tc, rvP, maj, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := sfAssemblyInvH_to_liveHeapInv hm
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB,
    hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩, hw, hp⟩
  have hTcPool : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  have hmOrig : SfAssemblyInvH cfg Ψ H Fr Δ lps k m :=
    ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB,
      hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩, hw, hp⟩
  exact (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.1 _ _ _ _
    (lkAlg_getRecRuleFor_live hinv hmpzB hTcPool hrv hmaj fun rP hres _ =>
      hQ rP H m (borrowStepH_refl S H) hmOrig hres)

/-- **Target 2/25 (`lk_tc_is_constructor_app`):** verbatim `SfAssemblyWhnfAlgExt.isCtorApp_ok`
on `SfAssemblyInvH` inside `sfFullCompiledTcEnv Ψ` (`0` extra hyps, `0` `Γrem`!). -/
theorem sfZeroAlg_isCtorApp_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k e eE m}
    {Q : Post [i32]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (_hfp : LiveFootprint H S)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ nm us args cv,
        eE = lkMkAppSpine (.const nm us) args ∧ lkenv.find? nm = some (.ctorInfo cv)) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_is_constructor_app" [i64, i64] [i32]
      (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := sfAssemblyInvH_to_liveHeapInv hm
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB,
    hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩, hw, hp⟩
  have hTcSt : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  have hmCov : ∃ Fe,
      (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ Fe) m :=
    ⟨_, by fperm hmem⟩
  obtain ⟨Fe, hCovM⟩ := hmCov
  have hEnv : ∃ Fe', (lkEnvLiveMem H cfg.base.envP lkenv ⋆ Fe') m :=
    ⟨Fe, sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM⟩
  have hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mF, rfl, hd, hCov, _⟩ := sep_iff.mp hCovM
    have hcapE : ∃ Re, (cell64 (cfg.base.envP + 8#64) cap ⋆ Re) mE := by
      rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cap0, len, tomb, ver, up, qi, tl, sl,
        _, _, _, _, _, _, hmE⟩
      unfold lkEnvStructMem at hmE
      have hmE0 : (cell64 (cfg.base.envP + 8#64) cap0 ⋆
          (cell64 cfg.base.envP es ⋆ cell64 (cfg.base.envP + 16#64) len ⋆
           cell64 (cfg.base.envP + 24#64) tomb ⋆ cell (t := i32) (cfg.base.envP + 32#64) qi ⋆
           cell (t := i32) (cfg.base.envP + 36#64) tl ⋆ cell64 (cfg.base.envP + 40#64) ver ⋆
           cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) up ⋆
           (if cap0 = 0#64 then emp else lkEnvEntriesMem es sl))) mE := by fperm hmE
      have hcap0 : ((cell64 (cfg.base.envP + 8#64) cap0 ⋆
          (cell64 cfg.base.envP es ⋆ cell64 (cfg.base.envP + 16#64) len ⋆
           cell64 (cfg.base.envP + 24#64) tomb ⋆ cell (t := i32) (cfg.base.envP + 32#64) qi ⋆
           cell (t := i32) (cfg.base.envP + 36#64) tl ⋆ cell64 (cfg.base.envP + 40#64) ver ⋆
           cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) up ⋆
           (if cap0 = 0#64 then emp else lkEnvEntriesMem es sl))) ⋆ Eq mF) (mE ∪ mF) :=
        sep_iff.mpr ⟨mE, mF, rfl, hd, hmE0, rfl⟩
      have heq : cap = cap0 := Option.some.inj ((loadVal_cell64 hcap).symm.trans
        (loadVal_cell64 (by fperm hcap0)))
      subst heq; exact ⟨_, hmE0⟩
    obtain ⟨Re, hRe⟩ := hcapE
    exact hCov.2.2 cap Re hRe hc0
  have hmOrig : SfAssemblyInvH cfg Ψ H Fr Δ lps k m :=
    ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB,
      hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩, hw, hp⟩
  exact (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.1 _ _ _ _
    (lkAlg_isCtorApp_live hinv hmpzB hTcSt hEnv hPow he fun r hr _ =>
      hQ r H m (borrowStepH_refl S H) hmOrig hr)

/-- **Target 3/25 (`lk_tc_is_quot_name`):** verbatim `SfAssemblyWhnfAlgExt.isQuotName_ok`
on `SfAssemblyInvH` inside `sfFullCompiledTcEnv Ψ` (`0` extra hyps, `0` `Γrem`!). -/
theorem sfZeroAlg_isQuotName_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k nm nmN m}
    {Q : Post [i32]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r, (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) :
    sfFullCompiledTcEnv Ψ "lk_tc_is_quot_name" [i64] [i32] (nm, ()) m Q (fun _ _ _ _ => False) :=
  (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.2 _ _ _ _
    (lkAlg_isQuotName_live (sfAssemblyInvH_to_liveHeapInv hm) hnm fun r h1 h2 h3 =>
      hQ r h1.mp h2.mp h3.mp)

/-- **Target 4/25 (`lk_expr_to_nat_val`):** verbatim `SfAssemblyWhnfAlgExt.exprToNatVal_ok`
on `SfAssemblyInvH` inside `sfFullCompiledTcEnv Ψ` (`0` extra hyps, `0` `Γrem`!). -/
theorem sfZeroAlg_exprToNatVal_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k e eE m}
    {Q : Post [i64]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ val, (val ≠ 0#64 → ∃ n : Nat, LiveNatIn H val n ∧
      (isTaggedScalar val = true ∨ HeapReach H (fun p => p = e) val) ∧
      ∀ e', TrExprS env lkenv lps Δ eE e' → e' = trNatLit n) → Q (val, ()) m) :
    sfFullCompiledTcEnv Ψ "lk_expr_to_nat_val" [i64] [i64] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply (sfFullCompiledTcEnv_algNatRec Ψ).2.1
  refine ⟨cfg.base.rt, H, eE, sfAssemblyInvH_to_liveHeapInv hm, he,
    fun val hval => hQ val fun hne => ?_⟩
  obtain ⟨n, hnat, hreach, hcase⟩ := hval hne
  refine ⟨n, hnat, hreach, fun e' htr => ?_⟩
  rcases hcase with rfl | ⟨rfl, rfl⟩
  · cases htr; rfl
  · cases htr with
    | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl

/-- **Target 5/25 (`lk_nat_succ`, Inclusive `SfAssemblyInvHLe`, `0` limb-bound hyps, Audit Fact
2!):**
executes real compiled `lk_nat_succ` directly on `SfAssemblyInvHLe` (`0` `Γrem`, `0` `LkAllStuck`!),
returning **BOTH `BorrowStepH S H H'` AND unconditional `FreshOwnedH H H' S v1`**! -/
theorem sfZeroAlg_natSucc_ok_le {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S} {Fr : SfAssemblyFrame}
    {Δ lps k v0 n m} {Q : Post [i64]}
    (hm : SfAssemblyInvHLe cfg Ψ H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hv0 : LiveNatIn H v0 n)
    (hQ : ∀ v1 H' m', BorrowStepH S H H' → SfAssemblyInvHLe cfg Ψ H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_nat_succ" [i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, v0, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, hmd, hmpz,
    hmpzLe, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩, hw, hp⟩
  let R_loc : BitVec 64 → Nat := fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hAlg0 : LkAlgHeapInvLe cfg.base.M H R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs0, hrc, hRlive⟩
  apply (sfFullCompiledTcEnv_algNatRec Ψ).1
  refine lkAlg_natSucc_twoZoneExt (F := Frest) hmpzLe hv0 (by dsimp only [Frest]; fperm hmem)
    fun v1 H' m' hStep _ hm' => ?_
  obtain ⟨hle, hLe', _⟩ := lkAlgHeapInvLe_of_freshMpzStep hAlg0 hStep
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R v1
  rw [hsum] at hLe'
  obtain ⟨hwf', hnd', hmd', hmpz', hmpzLe', hcs0', hrc', hRlive'⟩ := hLe'
  have hcs' := sfUnifiedCachesWf_mono_on hnd
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega))
    hle.to_on hcs
  have hch' := liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch
  have hlp' := liveLpsIn_mono hle hlp
  have hng' := liveNameIn_mono hle hng
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hnd
      (fun p hp0 => hRlive p (by
        unfold rcSupp at hp0 ⊢; dsimp only [R_tot, R_loc] at hp0 ⊢; unfold rcFull; omega))
      hle.to_on hx) (by dsimp only [Frest] at hm'; fperm hm')
  have hHead : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' :=
    headPin_preserve_w hp fun h ⟨R0, hR0⟩ => by
      have heq : h = dyn.head :=
        Option.some.inj ((loadVal_cell64 hR0).symm.trans
          (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
      rw [heq]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv; exact ⟨_, by fperm hmEnv⟩
  rcases hStep.1 with hHeq | ⟨hp0, hpNs, eo, hfresh, hHeq, hhdr, hchNil, _, _⟩
  · subst H'
    refine hQ v1 H m' (borrowStepH_refl S H)
      ⟨fvSt, if v1 = 0#64 then R else rcAdd1 R v1,
        ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf', hnd', hmd', hmpz', hmpzLe', hcs0',
          hrc', hRlive', hcs', hfl, hcompat, hndV, hch', hLc, hLu, hlp', hng', by fperm hmEnv⟩,
        hw, hHead⟩
      fun hv1 => ?_
    obtain ⟨hNat1, hNoneOrSc⟩ := hStep.2 hv1
    have hsc : isTaggedScalar v1 = true := by
      rcases hNoneOrSc with hnone | hsc
      · rcases hNat1 with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
        · exact lkBox_isTaggedScalar_f _
        · rw [hnone] at ho; cases ho
        · cases hp'
      · exact hsc
    exact ⟨freshOwnedH_of_scalar (Or.inr hsc), hNat1⟩
  · subst hHeq
    have hnotLctx : ¬ (eo.hdr.tag = 0#8 ∧ eo.hdr.other = 2#8) := fun ⟨ht, _⟩ => by
      rw [hhdr] at ht; exact absurd ht (by decide)
    have hLc' : ∀ (Δ0 : VLCtx) q,
        LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.insert v1 eo) q Δ0.entries →
        SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0 := fun Δ0 q h =>
      hLc Δ0 q (liveVLCtxChainWfCastB_back_of_nonLctx hnd hp0 hpNs hfresh hnotLctx h)
    have hLu' : ∀ (Δ0 : VLCtx) q1 q2,
        LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.insert v1 eo) q1 Δ0.entries →
        LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.insert v1 eo) q2 Δ0.entries →
        q1 = q2 := fun Δ0 q1 q2 h1 h2 =>
      hLu Δ0 q1 q2 (liveVLCtxChainWfCastB_back_of_nonLctx hnd hp0 hpNs hfresh hnotLctx h1)
        (liveVLCtxChainWfCastB_back_of_nonLctx hnd hp0 hpNs hfresh hnotLctx h2)
    have hw' := sfAssemblyHeapWf_insert_mpz_w hnd hw hp0 hpNs hfresh hhdr
    obtain ⟨hBor, hFr⟩ := freshOwnedH_of_leaf_alloc (S := S) hwf hnd hfp hp0 hpNs hfresh
      (by rw [hhdr]; rfl) (fun c hc => by rw [hchNil] at hc; cases hc)
    exact hQ v1 (H.insert v1 eo) m' hBor
      ⟨fvSt, if v1 = 0#64 then R else rcAdd1 R v1,
        ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf', hnd', hmd', hmpz', hmpzLe', hcs0',
          hrc', hRlive', hcs', hfl, hcompat, hndV, hch', hLc', hLu', hlp', hng', by fperm hmEnv⟩,
        hw', hHead⟩
      fun hv1 => ⟨hFr, (hStep.2 hv1).1⟩

/-- **Target 5/25 (`lk_nat_succ`, Strict `SfAssemblyInvH`, sharp `limbLenNat (n + 1) ≠
lkMaxMpzLimbs`, Audit Fact 2!):** exact strict `SfAssemblyInvH` counterpart (`0` `Γrem`, `0`
`LkAllStuck`!). -/
theorem sfZeroAlg_natSucc_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S} {Fr : SfAssemblyFrame}
    {Δ lps k v0 n m} {Q : Post [i64]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hv0 : LiveNatIn H v0 n) (hLim : limbLenNat (n + 1) ≠ lkMaxMpzLimbs)
    (hQ : ∀ v1 H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_nat_succ" [i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, v0, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB,
    hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩, hw, hp⟩
  let R_loc : BitVec 64 → Nat := fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hAlg0 : LkAlgHeapInv cfg.base.M H R_tot :=
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive⟩
  apply (sfFullCompiledTcEnv_algNatRec Ψ).1
  refine lkAlg_natSucc_twoZoneExt (F := Frest) hAlg0.to_le.2.2.2.2.1 hv0
    (by dsimp only [Frest]; fperm hmem) fun v1 H' m' hStep _ hm' => ?_
  obtain ⟨hle, _, hSt'⟩ := lkAlgHeapInv_of_freshMpzStep hAlg0 hStep
  have hInv' := hSt' hLim
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R v1
  rw [hsum] at hInv'
  obtain ⟨hwf', hnd', htc', hmpz', hmpzB', hcs0', hrc', hRlive'⟩ := hInv'
  have hcs' := sfUnifiedCachesWf_mono_on hnd
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega))
    hle.to_on hcs
  have hch' := liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch
  have hlp' := liveLpsIn_mono hle hlp
  have hng' := liveNameIn_mono hle hng
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hnd
      (fun p hp0 => hRlive p (by
        unfold rcSupp at hp0 ⊢; dsimp only [R_tot, R_loc] at hp0 ⊢; unfold rcFull; omega))
      hle.to_on hx) (by dsimp only [Frest] at hm'; fperm hm')
  have hHead : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' :=
    headPin_preserve_w hp fun h ⟨R0, hR0⟩ => by
      have heq : h = dyn.head :=
        Option.some.inj ((loadVal_cell64 hR0).symm.trans
          (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
      rw [heq]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv; exact ⟨_, by fperm hmEnv⟩
  rcases hStep.1 with hHeq | ⟨hp0, hpNs, eo, hfresh, hHeq, hhdr, hchNil, _, _⟩
  · subst H'
    refine hQ v1 H m' (borrowStepH_refl S H)
      ⟨fvSt, if v1 = 0#64 then R else rcAdd1 R v1,
        ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf', hnd', htc', hmpz', hmpzB', hcs0',
          hrc', hRlive', hcs', hfl, hcompat, hndV, hch', hLc, hLu, hlp', hng', by fperm hmEnv⟩,
        hw, hHead⟩
      fun hv1 => ?_
    obtain ⟨hNat1, hNoneOrSc⟩ := hStep.2 hv1
    have hsc : isTaggedScalar v1 = true := by
      rcases hNoneOrSc with hnone | hsc
      · rcases hNat1 with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
        · exact lkBox_isTaggedScalar_f _
        · rw [hnone] at ho; cases ho
        · cases hp'
      · exact hsc
    exact ⟨freshOwnedH_of_scalar (Or.inr hsc), hNat1⟩
  · subst hHeq
    have hnotLctx : ¬ (eo.hdr.tag = 0#8 ∧ eo.hdr.other = 2#8) := fun ⟨ht, _⟩ => by
      rw [hhdr] at ht; exact absurd ht (by decide)
    have hLc' : ∀ (Δ0 : VLCtx) q,
        LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.insert v1 eo) q Δ0.entries →
        SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0 := fun Δ0 q h =>
      hLc Δ0 q (liveVLCtxChainWfCastB_back_of_nonLctx hnd hp0 hpNs hfresh hnotLctx h)
    have hLu' : ∀ (Δ0 : VLCtx) q1 q2,
        LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.insert v1 eo) q1 Δ0.entries →
        LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.insert v1 eo) q2 Δ0.entries →
        q1 = q2 := fun Δ0 q1 q2 h1 h2 =>
      hLu Δ0 q1 q2 (liveVLCtxChainWfCastB_back_of_nonLctx hnd hp0 hpNs hfresh hnotLctx h1)
        (liveVLCtxChainWfCastB_back_of_nonLctx hnd hp0 hpNs hfresh hnotLctx h2)
    have hw' := sfAssemblyHeapWf_insert_mpz_w hnd hw hp0 hpNs hfresh hhdr
    obtain ⟨hBor, hFr⟩ := freshOwnedH_of_leaf_alloc (S := S) hwf hnd hfp hp0 hpNs hfresh
      (by rw [hhdr]; rfl) (fun c hc => by rw [hchNil] at hc; cases hc)
    exact hQ v1 (H.insert v1 eo) m' hBor
      ⟨fvSt, if v1 = 0#64 then R else rcAdd1 R v1,
        ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf', hnd', htc', hmpz', hmpzB', hcs0',
          hrc', hRlive', hcs', hfl, hcompat, hndV, hch', hLc', hLu', hlp', hng', by fperm hmEnv⟩,
        hw', hHead⟩
      fun hv1 => ⟨hFr, (hStep.2 hv1).1⟩

/-- **Target 6/25 (`lk_nat_lit_to_ctor`):** real compiled `lk_nat_lit_to_ctor` directly on
`SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with 19-rule `IsDefEqCastB`! -/
theorem sfZeroAlg_natLitToCtor_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k e eE m} {Q : Post [i64]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_nat_lit_to_ctor" [i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hb, hp⟩
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAt_unpack hFr hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply (sfFullCompiledTcEnv_algNatRec Ψ).2.2.1
  refine ⟨cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p, eE,
    allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, hExtFr, hSt, he, hmTZ,
    fun r H' m' hleTot hAlg' hm' hr => ?_⟩
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := hRepack (if r = 0#64 then R else rcAdd1 R r) H' m' hleTot (hsum ▸ hAlg')
    hm'
  refine hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ fun hr0 => ?_
  obtain ⟨hleM, hnone, n, hcase, hres⟩ := hr hr0
  refine ⟨hleM, hnone, fun e' Aty htr heT => ?_⟩
  have heEq : e' = trNatLit n := by
    rcases hcase with rfl | ⟨rfl, rfl⟩
    · cases htr; rfl
    · cases htr with
      | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl
  subst heEq
  rcases hres with ⟨rfl, hZero⟩ | ⟨hnPos, hSucc⟩
  · refine ⟨trNatLit 0, ⟨.const (lkStrName2 "Nat" "zero") [], hZero, rfl,
      trExprCohSub_of_noProj trivial, ?_⟩, heT⟩
    exact .const (by simp [lkLevelsToVLevels])
  · cases n with
    | zero => omega
    | succ j =>
      refine ⟨trNatLit (j + 1), ⟨.app (.const (lkStrName2 "Nat" "succ") []) (.lit (.natVal j)),
        by simpa using hSucc, (lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩,
        trExprCohSub_of_noProj ⟨trivial, trivial⟩, ?_⟩, heT⟩
      exact .app (.const (by simp [lkLevelsToVLevels])) .lit

/-- **Target 7/25 (`lk_reduce_nat_binop`, Inclusive `SfAssemblyInvHCoreLe`, `0` limb-bound hyps,
Audit Fact 2!):** all 14 ops directly in `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_reduceNatBinop_ok_le {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k op v1 v2 n1 n2 m} {Q : Post [i64]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvHCoreLe cfg Ψ H Fr Δ lps k m)
    (hv1 : LiveNatIn H v1 n1) (hv2 : LiveNatIn H v2 n2)
    (hQ : ∀ res H' m', SfAssemblyInvHCoreLe cfg Ψ H' Fr Δ lps k m' →
      ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
        lkMaxMpzLimbs < limbLenNat (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2) →
        res = 0#64 ∧ H' = H) →
      (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' res (.lit (.natVal (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' res (.const
            (if UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) →
      Q (res, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hb, hp⟩
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAtLe_unpack hFr hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.1
  refine lkAlgLe_reduceNatBinop_alg hExtFr hSt hv1 hv2 hmTZ
    fun res H' m' hleTot hLe' hm' hOv hres => ?_
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R res
  obtain ⟨hb', hPres⟩ := hRepack (if res = 0#64 then R else rcAdd1 R res) H' m' hleTot
    (hsum ▸ hLe') hm'
  exact hQ res H' m' ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hOv hres

/-- **Target 7/25 (`lk_reduce_nat_binop`, Strict `SfAssemblyInvHCore`, sharp `lkNatBinOpStrictOk`,
Audit Fact 2!):** all 14 ops directly in `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_reduceNatBinop_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k op v1 v2 n1 n2 m} {Q : Post [i64]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m)
    (hv1 : LiveNatIn H v1 n1) (hv2 : LiveNatIn H v2 n2)
    (hStrict : lkNatBinOpStrictOk op n1 n2)
    (hQ : ∀ res H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
        lkMaxMpzLimbs < limbLenNat (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2) →
        res = 0#64 ∧ H' = H) →
      (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' res (.lit (.natVal (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' res (.const
            (if UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) →
      Q (res, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hb, hp⟩
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAt_unpack hFr hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  have hAlg0 : LkAlgHeapInv cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) := hSt
  apply (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.1
  refine ⟨cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p, n1, n2,
    allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, hExtFr, hAlg0.to_le, hv1, hv2, hmTZ,
    fun res H' m' hleTot _ hSt' hm' hOv hres => ?_⟩
  have hInv' := hSt' hAlg0.2.2.2.2.1 hStrict
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R res
  obtain ⟨hb', hPres⟩ := hRepack (if res = 0#64 then R else rcAdd1 R res) H' m' hleTot
    (hsum ▸ hInv') hm'
  exact hQ res H' m' ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hOv hres

/-! ## 2. All `11/11` `AlgExpr` Real-C0 Discharges on `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!) -/

/-- Exact caller-owned root wrapper for `SfAssemblyCoreBodyAt`: pins caller-owned handles `owned`
as `+1` roots in `rcAddList R owned` (generalizing `SF-E1`'s `SfAssemblyDropOwned`). -/
@[expose] def SfAssemblyCoreOwned {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (owned : List (BitVec 64)) (m : Mem 64) : Prop :=
  ∃ fvSt R,
    SfAssemblyCoreBodyAt cfg Ψ fvSt H (UnivAlgExprWpBase.rcAddList R owned)
      Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
    (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

/-- **Target 8/25 (`lk_expr_mk_bvar`):** real compiled `lk_expr_mk_bvar` directly on
`SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_exprMkBVar_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k bx n m} {Q : Post [i64]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m)
    (hn : LiveNatIn H bx n) (hsc : isTaggedScalar bx = true)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar n)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_bvar" [i64, i64] [i64] (cfg.base.rt, bx, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hb, hp⟩
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAt_unpack hFr hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply (sfFullCompiledTcEnv_algExpr Ψ).hMkBVar
  refine lkAlgRc_expr_mk_bvar hSt hn hsc hmTZ fun r H' m' hPin hSt' hm' hReal => ?_
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := hRepack (if r = 0#64 then R else rcAdd1 R r) H' m' hPin.1.to_on
    (hsum ▸ hSt') hm'
  exact hQ r H' m' hPin.1 ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hReal

/-- **Target 9/25 (`lk_expr_mk_lam`):** real compiled `lk_expr_mk_lam` directly on
`SfAssemblyCoreOwned [bn, bd, body]` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_exprMkLam_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k bn bd body nm dE bE biE m} {Q : Post [i64]}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k [bn, bd, body] m)
    (hnm : LiveNameIn H bn nm) (hd : LiveExprIn H bd dE) (hbd : LiveExprIn H body bE)
    (hQ : ∀ r H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_lam" [i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, bn, bd, body, biE.toU8.setWidth 32, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest := sfu_extFramed hFr hcs
  have hIn : (fun p => R_loc p + rcFull cfg.R_env
        (UnivAlgExprWpBase.rcAddList R [bn, bd, body]) p) =
      rcAdd1 (rcAdd1 (rcAdd1 R_tot bn) bd) body := by
    funext p; simp only [R_tot, rcFull, UnivAlgExprWpBase.rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, UnivAlgExprWpBase.rcAddList, rcAdd1] at hq ⊢; omega)
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h => headCell_eq_dyn_w hmem
  apply (sfFullCompiledTcEnv_algExpr Ψ).hMkLam
  refine lkAlgRc_expr_mk_binder false hExtFr lkPinBase_empty (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hIn ▸ hSt) hnm hd hbd (by dsimp only [Frest]; fperm hmem)
    fun r H' m' _ hleTot hSt' hm' hReal => ?_
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_w hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng hHeadM hleTot (hsum ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hReal

/-- **Target 10/25 (`lk_expr_mk_proj`):** real compiled `lk_expr_mk_proj` (small scalar AND big MPZ
`idx`) directly on `SfAssemblyCoreOwned [sn, idx, e]` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!).
-/
theorem sfZeroAlg_exprMkProj_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k sn idx e snN idxN eE m} {Q : Post [i64]}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyCoreOwned cfg Ψ H Fr Δ lps k [sn, idx, e] m)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.proj snN idxN eE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_proj" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, sn, idx, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest := sfu_extFramed hFr hcs
  have hIn : (fun p => R_loc p + rcFull cfg.R_env
        (UnivAlgExprWpBase.rcAddList R [sn, idx, e]) p) =
      rcAdd1 (rcAdd1 (rcAdd1 R_tot sn) idx) e := by
    funext p; simp only [R_tot, rcFull, UnivAlgExprWpBase.rcAddList, rcAdd1]; omega
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, UnivAlgExprWpBase.rcAddList, rcAdd1] at hq ⊢; omega)
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h => headCell_eq_dyn_w hmem
  apply (sfFullCompiledTcEnv_algExpr Ψ).hMkProj
  refine lkAlgRc_expr_mk_proj hExtFr lkPinBase_empty (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hIn ▸ hSt) hsn hidx he (by dsimp only [Frest]; fperm hmem)
    fun r H' m' _ hleTot hSt' hm' hReal => ?_
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_w hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng hHeadM hleTot (hsum ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hReal

/-- **Target 11/25 (`lk_level_mk_imax`):** real compiled `lk_level_mk_imax` directly on
`SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with exact `LkLevel.eval`
semantics! -/
theorem sfZeroAlg_levelMkIMax_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k uP vP uE vE m} {Q : Post [i64]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m)
    (hu : LiveLevelIn H uP uE) (hv : LiveLevelIn H vP vE)
    (hdbU : uE.DepthBounded) (hdbV : vE.DepthBounded)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkIMax uE vE) ∧
        (LkLevel.mkIMax uE vE).DepthBounded ∧
        ∀ ρ, (LkLevel.mkIMax uE vE).eval ρ = (LkLevel.imax uE vE).eval ρ) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, uP, vP, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hb, hp⟩
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAt_unpack hFr hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply (sfFullCompiledTcEnv_algExpr Ψ).hMkIMax
  refine ⟨cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p,
    allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, uE, vE, hExtFr, hSt, hu, hv, hdbU, hdbV, hmTZ,
    fun r H' m' hle hSt' hm' hRes => ?_⟩
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := hRepack (if r = 0#64 then R else rcAdd1 R r) H' m' hle.to_on
    (hsum ▸ hSt') hm'
  exact hQ r H' m' hle ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ fun hr0 =>
    let ⟨hrl, hdb⟩ := hRes hr0
    ⟨hrl, hdb, fun ρ => lkLevel_mkIMax_sem ρ uE vE⟩

/-- **Target 12/25 (`lk_tc_mk_dont_care`):** real compiled `lk_tc_mk_dont_care` directly on
`SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_tcMkDontCare_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k m} {Q : Post [i64]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r lkDontCareExpr ∧ UnivTcFullCicBase.lkExprLC lkDontCareExpr) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_mk_dont_care" [i64] [i64] (cfg.base.rt, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hb, hp⟩
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAt_unpack hFr hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply (sfFullCompiledTcEnv_algExpr Ψ).hMkDontCare
  refine lkAlgRc_tc_mk_dont_care hExtFr hSt hmTZ fun r H' m' hle hSt' hm' hRes => ?_
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := hRepack (if r = 0#64 then R else rcAdd1 R r) H' m' hle.to_on
    (hsum ▸ hSt') hm'
  exact hQ r H' m' hle ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hRes

/-- **Target 13/25 (`lk_tc_obj_vec_free`):** real compiled `lk_tc_obj_vec_free` directly on
`SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_tcObjVecFree_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k data size capB xs m} {Q : Post []}
    (hsz : size.toNat = xs.length)
    (hcase :
      (data = 0#64 ∧ xs = [] ∧ SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m) ∨
      (data ≠ 0#64 ∧ Fr.tcFr.allocs data = none ∧ 8 * xs.length ≤ capB ∧ capB < 2 ^ 64 ∧
        0 < capB ∧ LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem ∧
        SfAssemblyCoreOwned cfg Ψ H
          ⟨⟨Fr.tcFr.allocs.insert data capB,
            array64 data xs ⋆
              region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
              Fr.tcFr.mem⟩, Fr.headPin⟩ Δ lps k xs m))
    (hQ : ∀ H' m', SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' → Q () m') :
    sfFullCompiledTcEnv Ψ "lk_tc_obj_vec_free" [i64, i64, i64] []
      (cfg.base.rt, data, size, ()) m Q (fun _ _ _ _ => False) := by
  apply (sfFullCompiledTcEnv_algExpr Ψ).hObjVecFree
  rcases hcase with ⟨rfl, rfl, hm⟩ | ⟨hd0, hAnone, hcapGe, hcapLt, hcapPos, hFrA, hm⟩
  · dsimp only [lkTcObjVecFreeExtSpec]; rw [ite_eq_left rfl]; exact hQ H m hm
  · rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA1, hSt, hcs, hfl, hcompat,
      hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
    have hBufDisj : cs.bufLive data = none := by
      rcases hdisjA1 data with h1 | h2
      · exact h1
      · dsimp only at h2; rw [AllocMap.insert_self] at h2; cases h2
    have hDisj0 : ∀ p, cs.bufLive p = none ∨ Fr.tcFr.allocs p = none := fun p => by
      by_cases hp0 : p = data
      · subst hp0; exact Or.inl hBufDisj
      · rcases hdisjA1 p with h1 | h2
        · exact Or.inl h1
        · dsimp only at h2; rw [AllocMap.insert_ne _ hp0] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion cs.bufLive (Fr.tcFr.allocs.insert data capB) =
        (allocMapUnion cs.bufLive Fr.tcFr.allocs).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hq : q = data
      · subst hq; rw [hBufDisj, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hq, AllocMap.insert_ne _ hq]
    have hExtNone : allocMapUnion cs.bufLive Fr.tcFr.allocs data = none := by
      unfold allocMapUnion; rw [hBufDisj, hAnone]
    let R_loc : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
    have hIn : (fun p => R_loc p + rcFull cfg.R_env (UnivAlgExprWpBase.rcAddList R xs) p) =
        UnivAlgExprWpBase.rcAddList R_tot xs := by
      funext p; dsimp only [R_tot, R_loc]; simp only [rcFull, UnivAlgExprWpBase.rcAddList_eval]
      omega
    let Frest : Mem 64 → Prop :=
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
    have hFrRest : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest :=
      sfu_extFramed hFrA hcs
    have hm0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert data capB) ⋆
        array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
        Frest) m := by rw [← hUnionEq]; dsimp only [Frest]; fperm hmem
    have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by
        unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
        simp only [rcFull, UnivAlgExprWpBase.rcAddList_eval] at hq ⊢; omega)
    have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
      fun h => headCell_eq_dyn_w hmem
    refine lkAlgRc_tc_obj_vec_free hFrRest (hIn ▸ hSt) hsz
      (Or.inr ⟨hd0, hExtNone, hcapGe, hcapLt, hcapPos, hm0⟩) fun H' m' hleTot hSt' hm' => ?_
    obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_w hDisj0 hSt.2.1 hRliveTot hcs hfl hcompat
      hndV hch hlp hrlp hng hHeadM hleTot hSt' (by dsimp only [Frest] at hm'; fperm hm')
    exact hQ H' m' ⟨fvSt, R, hb', headPin_preserve_w hp hPres⟩

/-- **Target 14/25 (`lk_tc_mk_app_slice`):** real compiled `lk_tc_mk_app_slice` directly on
`SfAssemblyCoreOwned [fnOwned]` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_tcMkAppSlice_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {FrBase : SfAssemblyFrame}
    {Δ lps k fnOwned args start count fnE ptrs m} {argEs : List LkExpr} {Q : Post [i64]}
    (hFr : LkExtFramed FrBase.tcFr.allocs (array64 args ptrs ⋆ FrBase.tcFr.mem))
    (hm : SfAssemblyCoreOwned cfg Ψ H
      ⟨⟨FrBase.tcFr.allocs, array64 args ptrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩
      Δ lps k [fnOwned] m)
    (hfn : LiveExprIn H fnOwned fnE) (hlen : ptrs.length = argEs.length)
    (hargs : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(hlen ▸ hi)))
    (hbound : start.toNat + count.toNat ≤ ptrs.length) (hfit : 8 * ptrs.length < 2 ^ 64)
    (hQ : ∀ r H' m',
      SfAssemblyInvHCore cfg Ψ H'
        ⟨⟨FrBase.tcFr.allocs, array64 args ptrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take count.toNat))) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, fnOwned, args, start, count, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hIn : (fun p => R_loc p + rcFull cfg.R_env
        (UnivAlgExprWpBase.rcAddList R [fnOwned]) p) = rcAdd1 R_tot fnOwned := by
    funext p; simp only [R_tot, rcFull, UnivAlgExprWpBase.rcAddList, rcAdd1]; omega
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ FrBase.tcFr.mem
  have hFrExt : LkExtFramed (allocMapUnion cs.bufLive FrBase.tcFr.allocs)
      (array64 args ptrs ⋆ Frest) := by
    have h1 := sfu_extFramed (cfg := cfg) hFr hcs (G :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ)
    intro p c hp0 m1 hm1; exact h1 p c hp0 m1 (by dsimp only [Frest] at hm1; fperm hm1)
  have hRliveTot : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢
      simp only [rcFull, UnivAlgExprWpBase.rcAddList, rcAdd1] at hq ⊢; omega)
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h => headCell_eq_dyn_w hmem
  apply (sfFullCompiledTcEnv_algExpr Ψ).hMkAppSlice
  refine lkAlgRc_tc_mk_app_slice hFrExt (hIn ▸ hSt) hfn hlen hargs hbound hfit
    (by dsimp only [Frest]; fperm hmem) fun r H' m' hleTot hSt' hm' hRes => ?_
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := sfAssemblyCore_repack_leOn_w hdisj hSt.2.1 hRliveTot hcs hfl hcompat hndV
    hch hlp hrlp hng hHeadM hleTot (hsum ▸ hSt') (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ r H' m' ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hRes

/-- **Target 15/25 (`lk_expr_instantiate`):** real compiled `lk_expr_instantiate` directly on
`SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with sharp Audit Fact 3 bound
`lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth ss ≤ cfg.base.M`! -/
theorem sfZeroAlg_exprInstantiate_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {FrBase : SfAssemblyFrame}
    {Δ lps k ep n subst eE m} {ss : List LkExpr} {ps : List (BitVec 64)} {Q : Post [i64]}
    (hFr : LkExtFramed FrBase.tcFr.allocs (array64 subst ps ⋆ FrBase.tcFr.mem))
    (hm : SfAssemblyInvHCore cfg Ψ H
      ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m)
    (he : LiveExprIn H ep eE) (hsub : LkExprListLiveBvr H ss ps)
    (hnLen : ss.length = n.toNat) (hfit8 : 8 * ps.length < 2 ^ 64)
    (hMd : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth ss ≤ cfg.base.M)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfAssemblyInvHCore cfg Ψ H'
        ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 ss false)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, ep, n, subst, ()) m Q (fun _ _ _ _ => False) :=
  sfZeroAlg_instArr_ok_w (sfFullCompiledTcEnv_algExpr Ψ).hInst hFr hm he hsub hnLen hfit8 hMd hQ

/-- **Target 16/25 (`lk_expr_instantiate_rev`):** real compiled `lk_expr_instantiate_rev` directly
on `SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with sharp Audit Fact 3 bound
`lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth ss ≤ cfg.base.M`! -/
theorem sfZeroAlg_exprInstantiateRev_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {FrBase : SfAssemblyFrame}
    {Δ lps k ep n subst eE m} {ss : List LkExpr} {ps : List (BitVec 64)} {Q : Post [i64]}
    (hFr : LkExtFramed FrBase.tcFr.allocs (array64 subst ps ⋆ FrBase.tcFr.mem))
    (hm : SfAssemblyInvHCore cfg Ψ H
      ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m)
    (he : LiveExprIn H ep eE) (hsub : LkExprListLiveBvr H ss ps)
    (hnLen : ss.length = n.toNat) (hfit8 : 8 * ps.length < 2 ^ 64)
    (hMd : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth ss ≤ cfg.base.M)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfAssemblyInvHCore cfg Ψ H'
        ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 ss true)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, ep, n, subst, ()) m Q (fun _ _ _ _ => False) :=
  sfZeroAlg_instArr_ok_w (sfFullCompiledTcEnv_algExpr Ψ).hInstRev hFr hm he hsub hnLen hfit8 hMd hQ

/-- **Target 17/25 (`lk_expr_instantiate1`):** real compiled `lk_expr_instantiate1` directly on
`SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with sharp Audit Fact 3 bound
`lkExprMaxSubMDataDepth eE + lkMDataDepth vE ≤ cfg.base.M`! -/
theorem sfZeroAlg_exprInstantiate1_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k ep vp eE vE m} {Q : Post [i64]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H ep eE) (hv : LiveExprIn H vp vE)
    (hMd : lkExprMaxSubMDataDepth eE + lkMDataDepth vE ≤ cfg.base.M)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [vE] false)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate1" [i64, i64, i64] [i64]
      (cfg.base.rt, ep, vp, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hb, hp⟩
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAt_unpack hFr hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply (sfFullCompiledTcEnv_algExpr Ψ).hInst1
  refine ⟨cfg.base.M, cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p,
    allocMapUnion cs.bufLive Fr.tcFr.allocs, eE, vE, Frest, Nat.le_refl _, hMd, hExtFr, hSt, he,
    hv, hmTZ, fun r H' m' hle hSt' hm' hRes => ?_⟩
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := hRepack (if r = 0#64 then R else rcAdd1 R r) H' m' hle.to_on
    (hsum ▸ hSt') hm'
  exact hQ r H' m' hle ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hRes

/-- **Target 18/25 (`lk_expr_cheap_beta_reduce`):** real compiled `lk_expr_cheap_beta_reduce`
directly on `SfAssemblyInvHCore` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfZeroAlg_exprCheapBetaReduce_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {Fr : SfAssemblyFrame}
    {Δ lps k ep eE m} {Q : Post [i64]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H ep eE) (hnargs : lkExprAppNumArgs eE < 2 ^ 61)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfAssemblyInvHCore cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkExprCheapBetaReduce eE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_cheap_beta_reduce" [i64, i64] [i64]
      (cfg.base.rt, ep, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨fvSt, R, hb, hp⟩
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfAssemblyCoreBodyAt_unpack hFr hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply (sfFullCompiledTcEnv_algExpr Ψ).hCheapBeta
  refine ⟨cfg.base.M, H, fun p => R_loc p + rcFull cfg.R_env R p,
    allocMapUnion cs.bufLive Fr.tcFr.allocs, eE, Frest, hExtFr, hSt, he, hnargs, hmTZ,
    fun r H' m' hle hSt' hm' hRes => ?_⟩
  have hsum := rcAdd1_core_eq_w R_loc cfg.R_env R r
  obtain ⟨hb', hPres⟩ := hRepack (if r = 0#64 then R else rcAdd1 R r) H' m' hle.to_on
    (hsum ▸ hSt') hm'
  exact hQ r H' m' hle ⟨fvSt, _, hb', headPin_preserve_w hp hPres⟩ hRes

/-! ## 3. Candid `0`-Hypothesis (`isForall = false`) `SfAssemblyHeapWf` Sharpness Obstructions -/

private def mkAppChainW : Nat → LkExpr
  | 0 => .sort .zero
  | n + 1 => .app (mkAppChainW n) (.sort .zero)

private theorem lkExprAppNumArgs_mkAppChainW : ∀ n, lkExprAppNumArgs (mkAppChainW n) = n
  | 0 => rfl
  | n + 1 => by simp [mkAppChainW, lkExprAppNumArgs, lkExprAppNumArgs_mkAppChainW n]

private def mkParamTreeW (nm : LkName) : Nat → LkLevel
  | 0 => .param nm
  | k + 1 => .max (mkParamTreeW nm k) (mkParamTreeW nm k)

private theorem lkLevelSize_mkParamTreeW (nm : LkName) :
    ∀ k, lkLevelSize (mkParamTreeW nm k) = 2 ^ (k + 1) - 1
  | 0 => rfl
  | k + 1 => by
    have ih := lkLevelSize_mkParamTreeW nm k
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    simp only [mkParamTreeW, lkLevelSize, ih, Nat.pow_succ]; omega

private theorem mkParamTreeW_isNeverZero (nm : LkName) :
    ∀ k, (mkParamTreeW nm k).isNeverZero = false
  | 0 => rfl
  | k + 1 => by simp [mkParamTreeW, LkLevel.isNeverZero, mkParamTreeW_isNeverZero nm k]

private theorem mkParamTreeW_depth (nm : LkName) :
    ∀ k, (mkParamTreeW nm k).structDepth = k
  | 0 => rfl
  | k + 1 => by simp [mkParamTreeW, LkLevel.structDepth, mkParamTreeW_depth nm k]

private theorem mkParamTreeW_ne_of_ne {a b : LkName} (h : a ≠ b) :
    ∀ k, mkParamTreeW a k ≠ mkParamTreeW b k
  | 0 => fun heq => h (LkLevel.param.inj heq)
  | k + 1 => fun heq => mkParamTreeW_ne_of_ne h k (LkLevel.max.inj heq).1

/-- **Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstruction
(`obstruct_exprMkApp_appNumArgs_ceiling`):**
`SfAssemblyHeapWf`'s fixed `lkExprAppNumArgs e < 2 ^ 61` ceiling is mathematically NOT closed under
`lk_expr_mk_app` / `lk_expr_instantiate1`: there EXISTS a concrete `fE : LkExpr` with
`lkExprAppNumArgs fE < 2 ^ 61` whose `.app fE (.sort .zero)` AND
`instantiatePure (.app (.bvar 0) (.sort .zero)) [fE]` BOTH break `< 2 ^ 61`! -/
theorem obstruct_exprMkApp_appNumArgs_ceiling :
    ∃ fE : LkExpr,
      lkExprAppNumArgs fE < 2 ^ 61 ∧
      ¬ (lkExprAppNumArgs (.app fE (.sort .zero)) < 2 ^ 61) ∧
      ¬ (lkExprAppNumArgs ((LkExpr.app (.bvar 0) (.sort .zero)).instantiatePure 0 [fE] false)
        < 2 ^ 61) := by
  have hEx : ∃ fE : LkExpr, lkExprAppNumArgs fE = 2 ^ 61 - 1 :=
    ⟨mkAppChainW (2 ^ 61 - 1), lkExprAppNumArgs_mkAppChainW _⟩
  obtain ⟨fE, h⟩ := hEx
  have hInst : (LkExpr.app (.bvar 0) (.sort .zero)).instantiatePure 0 [fE] false =
      .app fE (.sort .zero) := by
    simp [LkExpr.instantiatePure]
  refine ⟨fE, by omega, ?_, ?_⟩
  · simp [lkExprAppNumArgs, h]
  · rw [hInst]; simp [lkExprAppNumArgs, h]

/-- **Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstruction
(`obstruct_levelMkIMax_size_ceiling`):**
`SfAssemblyHeapWf`'s fixed `lkLevelSize u < 2 ^ 60` ceiling is mathematically NOT closed under
smart constructor `LkLevel.mkIMax`: there EXIST concrete depth-bounded `uE, vE : LkLevel`
(`structDepth = 59 < lkLevelMaxDepth`) with BOTH `lkLevelSize uE < 2 ^ 60` AND
`lkLevelSize vE < 2 ^ 60`, yet `LkLevel.mkIMax uE vE = .imax uE vE` has
`lkLevelSize (LkLevel.mkIMax uE vE) = 2 ^ 61 - 1 ≥ 2 ^ 60`! -/
theorem obstruct_levelMkIMax_size_ceiling :
    ∃ uE vE : LkLevel,
      uE.structDepth < lkLevelMaxDepth ∧ vE.structDepth < lkLevelMaxDepth ∧
      lkLevelSize uE < 2 ^ 60 ∧ lkLevelSize vE < 2 ^ 60 ∧
      LkLevel.mkIMax uE vE = .imax uE vE ∧
      ¬ (lkLevelSize (LkLevel.mkIMax uE vE) < 2 ^ 60) := by
  have hNe : LkName.num .anonymous 0 ≠ LkName.num .anonymous 1 := fun h => by cases h
  have hEx : ∃ uE vE : LkLevel,
      uE.structDepth = 59 ∧ vE.structDepth = 59 ∧
      lkLevelSize uE = 2 ^ 60 - 1 ∧ lkLevelSize vE = 2 ^ 60 - 1 ∧
      vE.isNeverZero = false ∧ uE ≠ vE :=
    ⟨mkParamTreeW (.num .anonymous 0) 59, mkParamTreeW (.num .anonymous 1) 59,
     mkParamTreeW_depth _ 59, mkParamTreeW_depth _ 59,
     lkLevelSize_mkParamTreeW _ 59, lkLevelSize_mkParamTreeW _ 59,
     mkParamTreeW_isNeverZero _ 59, mkParamTreeW_ne_of_ne hNe 59⟩
  obtain ⟨uE, vE, huD, hvD, huSz, hvSz, hvNZ, huv⟩ := hEx
  have hv0 : vE ≠ .zero := fun h => by subst h; cases hvD
  have hu0 : uE ≠ .zero := fun h => by subst h; cases huD
  have hu1 : uE ≠ .succ .zero := fun h => by subst h; cases huD
  have hMk : LkLevel.mkIMax uE vE = .imax uE vE := by
    unfold LkLevel.mkIMax
    rw [hvNZ, beq_false_of_ne hv0, beq_false_of_ne hu0, beq_false_of_ne hu1, beq_false_of_ne huv]
    rfl
  refine ⟨uE, vE, ?_, ?_, by omega, by omega, hMk, ?_⟩
  · rw [huD]; unfold lkLevelMaxDepth; decide
  · rw [hvD]; unfold lkLevelMaxDepth; decide
  · rw [hMk]; simp only [lkLevelSize, huSz, hvSz]; omega

end

-- Compile-time `isForall = false` check on BOTH sharpness obstructions!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``obstruct_exprMkApp_appNumArgs_ceiling, ``obstruct_levelMkIMax_size_ceiling] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfZeroAlg_getRecRuleFor_ok
#assert_std3 sfZeroAlg_isCtorApp_ok
#assert_std3 sfZeroAlg_isQuotName_ok
#assert_std3 sfZeroAlg_exprToNatVal_ok
#assert_std3 sfZeroAlg_natSucc_ok_le
#assert_std3 sfZeroAlg_natSucc_ok
#assert_std3 sfZeroAlg_natLitToCtor_ok
#assert_std3 sfZeroAlg_reduceNatBinop_ok_le
#assert_std3 sfZeroAlg_reduceNatBinop_ok
#assert_std3 SfAssemblyCoreOwned
#assert_std3 sfZeroAlg_exprMkBVar_ok
#assert_std3 sfZeroAlg_exprMkLam_ok
#assert_std3 sfZeroAlg_exprMkProj_ok
#assert_std3 sfZeroAlg_levelMkIMax_ok
#assert_std3 sfZeroAlg_tcMkDontCare_ok
#assert_std3 sfZeroAlg_tcObjVecFree_ok
#assert_std3 sfZeroAlg_tcMkAppSlice_ok
#assert_std3 sfZeroAlg_exprInstantiate_ok
#assert_std3 sfZeroAlg_exprInstantiateRev_ok
#assert_std3 sfZeroAlg_exprInstantiate1_ok
#assert_std3 sfZeroAlg_exprCheapBetaReduce_ok
#assert_std3 obstruct_exprMkApp_appNumArgs_ceiling
#assert_std3 obstruct_levelMkIMax_size_ceiling

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
