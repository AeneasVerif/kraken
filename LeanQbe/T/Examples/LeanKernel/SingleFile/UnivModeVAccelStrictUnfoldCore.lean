/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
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
# Wave-E6 Strict Mode-V Unfold-Core Helpers (`SingleFile/UnivModeVAccelStrictUnfoldCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) strict `SfStrictTcInvHAt`-
preserving `SfUnifiedUnfoldCoreSpec` and shared app-spine/repack helpers backing
`SingleFile/UnivModeVAccelStrictUnfold.lean`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfoldCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData (instantiateLParamsPure_shortCircuit)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkAppSpineMem)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2 (lkTcIsDeltaSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf lkHeapTcWf_incAtN lkObjCsSzWf_incAtN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcDyn SfTcCaches SfCacheSlot lkEnvLiveMemVer)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_dec_nonfree_step)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (isTaggedScalar_false_and1 liveCtor_objTag liveCtor_ctorGet liveExpr_objTag_ctor
   liveExpr_ptr_props liveExpr_appSpine_nonApp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState (sfu_syncEnv_spec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
  (lkExprMapInsertRcLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
  (SfUnifiedUnfoldCoreSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_inc lkExtFramed_union)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase (SfAssemblyFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
  (sfStrict_setErr_ext_spec sfStrict_dec_core_spec sfStrict_lk_inc_spec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2
  (sfStrict_mapInsert_spec sfStrict_mapFind_spec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3 (SfStrictPolyInstBridge)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVAccelStrictUnfoldCore leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)

private theorem mv_vLCtxLookupBVar_lt :
    ∀ (es : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr),
      vLCtxLookupBVar es i = some e' → i < es.length := by
  intro es; induction es with
  | nil => intro i e' h; simp [vLCtxLookupBVar] at h
  | cons hd tl ih =>
    rcases hd with ⟨_, d⟩
    intro i e' h; cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j =>
      cases d with
      | vlam _ | vlet _ _ =>
        simp only [vLCtxLookupBVar] at h
        cases h0 : vLCtxLookupBVar tl j with
        | none => simp [h0] at h
        | some v => exact Nat.succ_lt_succ (ih j v h0)

private theorem mv_trExprS_bvar_le {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ e e' → e.structLooseBVarRange ≤ Δ.entries.length := by
  intro Δ e e' h; induction h with
  | bvar hl =>
    have hlt := mv_vLCtxLookupBVar_lt _ _ _ hl
    simp [LkExpr.structLooseBVarRange]; omega
  | fvar _ | sort _ | const _ | lit => simp [LkExpr.structLooseBVarRange]
  | app _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange]; exact Nat.max_le.mpr ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange]
    simp only [VLCtx.pushLam, List.length_cons] at ih2
    exact Nat.max_le.mpr ⟨ih1, by omega⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [LkExpr.structLooseBVarRange]
    simp only [VLCtx.pushLet, List.length_cons] at ih3
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ih1, ih2⟩, by omega⟩
  | mdata _ ih | proj _ _ _ ih => simpa [LkExpr.structLooseBVarRange] using ih

private theorem mv_structLooseBVarRange_instL (ps : List LkName) (us : List LkLevel) :
    ∀ e : LkExpr,
      (e.instantiateLParamsPure ps us).structLooseBVarRange = e.structLooseBVarRange := by
  intro e; by_cases hE : ps.isEmpty ∨ us.isEmpty
  · unfold LkExpr.instantiateLParamsPure; rw [ite_eq_left hE]
  · induction e with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]; try rfl
    | app f a ihf iha =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]
      simp only [LkExpr.structLooseBVarRange, ihf, iha]
    | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]
      simp only [LkExpr.structLooseBVarRange, iht, ihb]
    | letE _ t v b _ iht ihv ihb =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]
      simp only [LkExpr.structLooseBVarRange, iht, ihv, ihb]
    | mdata _ e ihe | proj _ _ e ihe =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]
      simp only [LkExpr.structLooseBVarRange, ihe]

private theorem mv_liveList_to_chainAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} {α : Type}
    {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty P xs p →
      lkListChainAt xs.length p m
  | [], _, h => by rw [h]; rfl
  | _ :: tl, _, ⟨_, tp, hc, _, htl⟩ => by
    obtain ⟨F, hcell⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact ⟨hc.2.1, tp, F, hcell, mv_liveList_to_chainAt hinv htl⟩

private theorem mv_heapState_incAtN {M : Nat} {H : LkHeapMap} (x : BitVec 64)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (htc : LkHeapTcWf M H)
    (hmpz : UnivTcWhnfDeepWpBase.LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o) :
    H ⊆_heap H.incAtN x 1 ∧ LkHeapWf (H.incAtN x 1) ∧ LkHeapNoDanglingH (H.incAtN x 1) ∧
    LkHeapTcWf M (H.incAtN x 1) ∧ UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.incAtN x 1) ∧
    LkHeapMpzBoundWf (H.incAtN x 1) ∧ (∀ p o, (H.incAtN x 1) p = some o → LkObjCsSzWf o) := by
  have hle := lkHeapLe_of_incAtN H x 1
  have hpayOf : ∀ p o, (H.incAtN x 1) p = some o → ∃ o0, H p = some o0 ∧ o.pay = o0.pay := by
    intro p o hp; unfold LkHeapMap.incAtN at hp
    cases hx : H x with
    | none => rw [hx] at hp; exact ⟨o, hp, rfl⟩
    | some ox =>
      rw [hx] at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
        subst hp; exact ⟨ox, hx, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact ⟨o, hp, rfl⟩
  refine ⟨hle,
    fun p o hp => let ⟨o0, h0, _⟩ := hpayOf p o hp; hwf p o0 h0,
    fun p o hp c hc => let ⟨o0, h0, hpay⟩ := hpayOf p o hp
      lkLiveObjAtH_mono_on hle trivial (hnd p o0 h0 c (hpay ▸ hc)),
    lkHeapTcWf_incAtN htc x 1,
    fun p o a s d ls c hp hpay =>
      let ⟨o0, h0, hpeq⟩ := hpayOf p o hp; hmpz p o0 a s d ls c h0 (hpeq ▸ hpay),
    fun p o a s d ls c hp hpay =>
      let ⟨o0, h0, hpeq⟩ := hpayOf p o hp; hmpzB p o0 a s d ls c h0 (hpeq ▸ hpay),
    lkObjCsSzWf_incAtN hcs0 x 1⟩

public section

/-! ## 1. Shared Strict `headPin` / Repack / App-Spine Helpers -/

theorem sfModeV_headPin_of_headEq {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Fr : SfAssemblyFrame}
    {dyn : SfTcDyn} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m)
    (hM1 : ∃ R2, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R2) m') :
    ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' := by
  intro h hh
  obtain ⟨R0, hR0⟩ := hp h hh
  obtain ⟨R1, hR1⟩ := hM0
  have hEq : h = dyn.head := Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))
  rw [hEq]; exact hM1

theorem sfModeV_repack_mono_cs {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R Fr Δ lps k m m'}
    {dyn : SfTcDyn} {cs' : SfTcCaches} {R_pin' : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hdisjA : ∀ p, cs'.bufLive p = none ∨ Fr.tcFr.allocs p = none)
    (hle : H ⊆_heap H') (hndH : LkHeapNoDanglingH H)
    (hSt' : LkAlgRcState cfg.base.M H'
      (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs' q + R_pin' q + rcUnit ngPfx q) +
        rcFull cfg.R_env R q))
    (hRpinEnv : ∀ p, rcSupp (fun q => R_pin' q + cfg.R_env q) p → LkLiveObjAtH H p)
    (hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H' R_pin' cs')
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
        (allocMapUnion cs'.bufLive Fr.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
        dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs'.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) m') :
    SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' := by
  have hfpPinEnv : UnivTcWhnfDeepWpBase.LiveFootprint H
      (HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q))) :=
    let h := liveFootprint_reach hndH hRpinEnv; ⟨h.2, h.1⟩
  have hch' := liveVLCtxChainWfCastB_mono_on hle.to_on (heapClosed_true H) trivial hch
  have hlp' := liveLpsIn_mono hle hlp
  have hng' := liveNameIn_mono hle hng
  have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpPinEnv hle.to_on
        (fun _ hp0 => TwoZoneReach.root hp0) dyn.lpP hhr
  have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
    (fun q hq => hRpinEnv q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hle.to_on hx)
    (by fperm hm' : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m')
  refine ⟨⟨hFr, dyn, cs', R_pin', ngPfx, ngIdx, pfxNm, hdisjA, hSt', hcs', hfl, hcompat, hndV,
    hch', hlp', hrlp', hng', by fperm hmEnv⟩,
    sfModeV_headPin_of_headEq hp hM0 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv
                                         exact ⟨_, by fperm hmEnv⟩)⟩

theorem sfModeV_dec_scalar1_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k m}
    {Q : Post [i32]}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hQ : ∀ r m', SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  have hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  have hEq : H.decSharedAt 1#64 = H := by
    unfold LkHeapMap.decSharedAt; cases h : H 1#64 with
    | none => rfl
    | some o => have hns := (hSt.1 1#64 o h).2; simp [isTaggedScalar] at hns
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ (cs.mem cfg.base.st ⋆ Fr.tcFr.mem)
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest :=
    lkExtFramed_sep_right (lkExtFramed_union (sfUnifiedCachesWf_extFramed hcs) hFr)
  refine lkTwoZoneExt_dec_nonfree_step (F := Frest) hExtFr
    (by dsimp only [Frest]; fperm hmem) (Or.inr (Or.inl (by decide))) fun m' hm' => ?_
  rw [hEq] at hm'
  exact hQ 0#32 m' ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, by dsimp only [Frest] at hm'; fperm hm'⟩,
    sfModeV_headPin_of_headEq hp hM0 (by dsimp only [Frest] at hm'
                                         unfold lkTypeCheckerMem lkLocalCtxMem at hm'
                                         exact ⟨_, by fperm hm'⟩)⟩

theorem sfModeV_allocMapUnion_insert_right {B A : AllocMap} {p : BitVec 64} {c : Nat}
    (hNone : allocMapUnion B A p = none) :
    (∀ q, B q = none ∨ A q = none) →
    (∀ q, B q = none ∨ (A.insert p c) q = none) ∧
    allocMapUnion B (A.insert p c) = (allocMapUnion B A).insert p c := by
  have hBp : B p = none := by
    cases h : B p with
    | none => rfl
    | some c0 => unfold allocMapUnion at hNone; rw [h] at hNone; cases hNone
  intro hdisj; constructor
  · intro q; by_cases hqp : q = p
    · subst hqp; exact Or.inl hBp
    · rw [AllocMap.insert_ne _ hqp]; exact hdisj q
  · funext q; unfold allocMapUnion
    by_cases hqp : q = p
    · subst hqp; rw [hBp, AllocMap.insert_self, AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]

theorem sfModeV_lkMkAppSpine_inj : ∀ (a b : LkExpr) (xs ys : List LkExpr),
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

theorem sfModeV_denVOfHC_appSpine_parts {InBound bud env oc lkenv lps v Δ} :
    ∀ {fnE : LkExpr} (revE : List LkExpr),
      UnivTcFullCicBase.lkExprLC (lkMkAppSpine fnE revE.reverse) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (lkMkAppSpine fnE revE.reverse) →
      UnivTcFullCicBase.lkExprLC fnE ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ fnE ∧
      (∀ a ∈ revE, UnivTcFullCicBase.lkExprLC a ∧
        TrExprCohSub InBound bud env oc lkenv lps v Δ a) := by
  intro fnE revE; induction revE with
  | nil => intro hlc hcoh; exact ⟨by simpa [lkMkAppSpine] using hlc,
      by simpa [lkMkAppSpine] using hcoh, fun _ h => by cases h⟩
  | cons a rest ih =>
    intro hlc hcoh
    have hsp : lkMkAppSpine fnE (a :: rest).reverse = .app (lkMkAppSpine fnE rest.reverse) a := by
      simp [lkMkAppSpine, List.reverse_cons, List.foldl_append]
    rw [hsp] at hlc hcoh
    obtain ⟨hlcF, hlcA⟩ := (lkExprLC_app_iff _ _).mp hlc
    obtain ⟨h1, h2, h3⟩ := ih hlcF hcoh.2.1
    exact ⟨h1, h2, fun x hx =>
      (List.mem_cons.mp hx).elim (fun heq => heq ▸ ⟨hlcA, hcoh.2.2⟩) (h3 x)⟩

theorem sfModeV_liveExpr_appSpine_reach {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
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
    have hSfp : S fp := hcl _ _ hSe (Or.inl ⟨5, [fp, ap], _, hc, by simp⟩)
    have hSap : S ap := hcl _ _ hSe (Or.inl ⟨5, [fp, ap], _, hc, by simp⟩)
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

/-! ## 2. Self-Closed `SfUnifiedUnfoldCoreSpec` on `SfStrictTcInvHAt` -/

/-- Strict `SfStrictTcInvHAt`-preserving discharge of `SfUnifiedUnfoldCoreSpec` (preserving BOTH
`lkNameGenMem (st+24)` AND `Fr.headPin`). -/
theorem sfModeV_unfoldCore_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k e eE m}
    {Q : Post t1}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hSmall : (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
        dv.toConstantVal.levelParams.length < 2 ^ 64) ∧
      (∀ nm us, eE = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfStrictPolyInstBridge cfg Ψ)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if res = 0#64 then R else rcAdd1 R res) Fr Δ lps k m' →
      (res ≠ 0#64 → ∃ rE, LiveExprIn H' res rE ∧ UnivTcFullCicBase.lkExprLC rE ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', TrExprCohSub InBound bud env oc lkenv lps v Δ rE ∧
            TrExprS env lkenv lps Δ rE r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (res, ()) m') :
    SfUnifiedUnfoldCoreSpec (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  have hwfH := hm.to_invH.to_heapWf
  dsimp only [SfUnifiedUnfoldCoreSpec, lkTcUnfoldCoreLiveSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]
    exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm)
      fun h => absurd rfl h
  · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    have husSmall : us.length < 2 ^ 64 := hSmall.2 nm us rfl
    rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
    have heOrig : LiveExprIn H e (.const nm us) := ⟨nmp, usp, hc, hnm, hus, hdb⟩
    have hm0 := hm
    rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
      hch, hlp, hrlp, hng, hmem⟩, hp⟩
    have hfpRc : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) :=
      let h := liveFootprint_reach hSt.2.1 fun q hq =>
        hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
      ⟨h.2, h.1⟩
    dsimp only [lkCps, lkTcIsDeltaSpec]
    refine ⟨e, 0, by
      obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
      exact ⟨rfl, hc.2.1, hdr, _, fun h => by have h5 : hdr.tag.toNat = 5 := by rw [h]; rfl
                                              omega, by fperm hmE⟩, ?_⟩
    refine liveCtor_objTag hinv hc (by decide) ?_; dsimp only; rw [ite_eq_right (by decide)]
    have hEL : ∃ Fenv, (lkEnvLiveMemVer H cfg.base.envP cfg.base.envVer lkenv ⋆ Fenv) m :=
      ⟨_, sep_mono (fun _ h => lkEnvLiveMemVerCov_to_ver h)
        (by fperm hmem :
          (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m)⟩
    obtain ⟨Fenv, hFenvVer⟩ := hEL
    have hFenv : (lkEnvLiveMem H cfg.base.envP lkenv ⋆ Fenv) m := sep_mono (fun _ h => h.1) hFenvVer
    have hEnvPow : ∀ cap Rc, (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
        (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
      intro cap Rc hcap hne0
      obtain ⟨mE, mF, huE, hdE, ⟨hE0, _, hPowE⟩, hFm⟩ := sep_iff.mp hFenvVer
      obtain ⟨_, _, cE, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩ := hE0
      have hcapEq : cap = cE := by
        unfold lkEnvStructMem at hmE
        obtain ⟨Fe1, hE1⟩ : ∃ Fe1, (cell64 (cfg.base.envP + 8#64) cE ⋆ Fe1) mE := ⟨_, by fperm hmE⟩
        have h1 : (cell64 (cfg.base.envP + 8#64) cE ⋆ (Fe1 ⋆ Eq mF)) m := by
          have h0 := sep_iff.mpr ⟨mE, mF, huE, hdE, hE1, rfl⟩; fperm h0
        exact Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 h1))
      subst hcapEq; exact hPowE cap _ (by unfold lkEnvStructMem at hmE; fperm hmE) hne0
    refine ⟨cfg.base.st, cfg.base.envP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    rw [ite_eq_right cfg.envPNe]
    refine ⟨cfg.base.rt, cfg.base.pool, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    refine lkEnvLiveMem_to_sfEnvFindLocal hinv hSt.2.2.1.1 hnm hFenv hEnvPow fun ci hci => ?_
    dsimp only; by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
        fun h => absurd rfl h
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
        exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
          fun h => absurd rfl h
      | defnInfo dv =>
        have hcvSmall : dv.toConstantVal.levelParams.length < 2 ^ 64 := hSmall.1 nm dv hfind
        have hdvBvr : dv.value.BVarRangeBounded := hBvr nm dv hfind
        rcases hciLive with ⟨dvp, hcic, cvp, valp, hp', ap, hdvc, hcv, hval, _, _⟩
        rcases dv with ⟨⟨cvNm, cvLps, cvTy⟩, dvVal, dvHints, dvSafe, dvAll⟩
        rcases hcv with ⟨cnp, clp, ctp, hcvc, _, hcvLps, _⟩
        dsimp only [lkCps, lkCinfoHasValueSpec]
        refine liveCtor_objTag hinv hcic (by decide) ?_; dsimp only
        rw [ite_eq_left rfl, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := usp) (by simp) (by decide) rfl ?_
        refine ⟨us.length, mv_liveList_to_chainAt hinv hus, ?_⟩
        obtain ⟨Fc1, hFc1⟩ := liveCtor_field_cell64 hinv hcic (i := 0) (by simp)
        obtain ⟨Fc2, hFc2⟩ := liveCtor_field_cell64 hinv hdvc (i := 0) (by simp)
        obtain ⟨Fc3, hFc3⟩ := liveCtor_field_cell64 hinv hcvc (i := 1) (by simp)
        refine ⟨dvp, cvp, clp, cvLps.length, Fc1, Fc2, Fc3, hFc1, hFc2, hFc3,
          mv_liveList_to_chainAt hinv hcvLps, ?_⟩; dsimp only
        by_cases hlenNe : BitVec.ofNat 64 us.length ≠ BitVec.ofNat 64 cvLps.length
        · rw [ite_eq_left hlenNe, ite_eq_left rfl]
          exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
            fun h => absurd rfl h
        · rw [ite_eq_right hlenNe, ite_eq_right hci0]
          have hlenEq : us.length = cvLps.length := by
            have htn := congrArg BitVec.toNat (Decidable.of_not_not hlenNe)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt husSmall,
              Nat.mod_eq_of_lt hcvSmall] at htn; exact htn
          refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, _,
            by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
          refine liveCtor_ctorGet hinv hc (i := 1) (v := usp)
            (by simp) (by decide) rfl ?_; dsimp only
          have hValSpec : ∀ {mV : Mem 64} {H' : LkHeapMap} {QV : Post t1},
              H ⊆_heap H' → LkLiveHeapInv cfg.base.rt H' mV → QV (valp, ()) mV →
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
            refine sfu_syncEnv_spec hm0.to_sfUnifiedInvAt ?_
            refine sfStrict_mapFind_spec (slot := .unfold) hm0 heOrig fun hit m1 hm1 hhit => ?_
            dsimp only; by_cases h2 : hit = 2#64
            · rw [ite_eq_left h2]
              exact sfStrict_setErr_ext_spec (Q := fun () m => Q (0#64, ()) m) hm1 (Or.inl rfl)
                (Or.inl rfl) (Or.inl rfl) fun H2 m2 he2 hm2 =>
                  hQ 0#64 H2 m2 he2.1.to_on (by rw [ite_eq_left rfl]; exact hm2)
                    fun h => absurd rfl h
            · rw [ite_eq_right h2]; by_cases hne0 : hit ≠ 0#64
              · rw [ite_eq_left hne0]
                obtain ⟨kP, kE, hkLive, heqv, kE', vE, hk', hvLive, hlcV, hpost⟩ := hhit h2 hne0
                have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
                refine sfStrict_lk_inc_spec hm1 (liveExprIn_liveObjAtH hvLive) fun m2 heI hm2 => ?_
                exact hQ hit (H.incAtN hit 1) m2 heI.1.to_on
                  (by rw [ite_eq_right hne0]; exact hm2) fun _ =>
                  ⟨vE, liveExprIn_mono heI.1 hvLive, hlcV, fun e' Aty htr heT =>
                    hpost Δ e' Aty hcompat (trExprCohSub_of_noProj (by
                      have hsym := lkExpr_eqv_symm _ _ heqv
                      cases kE <;> try cases hsym
                      trivial))
                      (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htr) heT⟩
              · rw [ite_eq_right hne0]
                have hinv1 := hm1.to_liveHeapInv
                refine hValSpec (LkHeapLe.refl H) hinv1 ?_
                obtain ⟨Fc1', hFc1'⟩ := liveCtor_field_cell64 hinv1 hcic (i := 0) (by simp)
                obtain ⟨Fc2', hFc2'⟩ := liveCtor_field_cell64 hinv1 hdvc (i := 0) (by simp)
                obtain ⟨Fc3', hFc3'⟩ := liveCtor_field_cell64 hinv1 hcvc (i := 1) (by simp)
                refine ⟨dvp, cvp, clp, Fc1', Fc2', Fc3', hFc1', hFc2', hFc3', ?_⟩
                have hAfterInst : ∀ (res : BitVec 64) (H2 : LkHeapMap) (m2 : Mem 64),
                    H ⊆_heap H2 →
                    SfStrictTcInvHAt cfg Ψ fvSt H2 (if res = 0#64 then R else rcAdd1 R res)
                      Fr Δ lps k m2 →
                    (res ≠ 0#64 → LiveExprIn H2 res (dvVal.instantiateLParamsPure cvLps us)) →
                    (if res = 0#64 then
                      lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ())
                        (fun () m3 => Q (0#64, ()) m3) m2
                     else
                      lkCps (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec)
                        (cfg.base.rt, cfg.base.pool, cfg.base.st + 136#64, e, res, ())
                        (fun (ins, ()) m3 =>
                          if ins = 2#32 then
                            lkCps lkDecExtCoreSpec (cfg.base.rt, res, ()) (fun _ =>
                              lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ())
                                (fun () m4 => Q (0#64, ()) m4)) m3
                          else Q (res, ()) m3) m2) := by
                  intro res H2 m2 hle2 hm2 hres
                  by_cases hr0 : res = 0#64
                  · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm2
                    exact sfStrict_setErr_ext_spec (Q := fun () m => Q (0#64, ()) m) hm2
                      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m3 he3 hm3 =>
                        hQ 0#64 H3 m3 (hle2.trans he3.1).to_on
                          (by rw [ite_eq_left rfl]; exact hm3) fun h => absurd rfl h
                  · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm2
                    have hresLive := hres hr0
                    have hlcInst : UnivTcFullCicBase.lkExprLC
                        (dvVal.instantiateLParamsPure cvLps us) := by
                      have hfd : lkenv.findDefn? nm = some ⟨⟨cvNm, cvLps, cvTy⟩, dvVal, dvHints,
                          dvSafe, dvAll⟩ := by unfold LkEnv.findDefn?; rw [hfind]
                      obtain ⟨_, _, _, htr0, _⟩ :=
                        hMeta.trEnv.defns_tr nm _ hfd (hMeta.safe_defns nm _ hfd)
                      have h0 : dvVal.structLooseBVarRange ≤ 0 := mv_trExprS_bvar_le htr0
                      unfold UnivTcFullCicBase.lkExprLC
                      rw [mv_structLooseBVarRange_instL]; omega
                    have hEntryOk : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v
                        fvSt H2 .unfold e res :=
                      ⟨.const nm us, dvVal.instantiateLParamsPure cvLps us,
                        liveExprIn_mono hle2 heOrig, hresLive, hlcInst,
                        fun Δ' e'' A' _ _ htr' heT' =>
                          let ⟨r', _, hcohR, hrTr, hdef⟩ :=
                            lkUnfoldConst_isDefEqCastB hMeta hfind hlenEq htr' heT'
                          ⟨r', hcohR, hrTr, hdef⟩⟩
                    refine sfStrict_mapInsert_spec (slot := .unfold) hm2 hEntryOk
                      fun ins H3 m3 hle23 _ hm3 => ?_
                    have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
                      hle2.to_on.trans (hle23.anti fun p hp =>
                        heapReach_mono_root (fun q hq => by
                          unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega) p
                          (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc hle2.to_on
                            (fun _ h => TwoZoneReach.root h) p hp))
                    dsimp only; by_cases hi2 : ins = 2#32
                    · rw [ite_eq_left hi2]
                      refine sfStrict_dec_core_spec hm3 fun _ H4 m4 hle34 hm4 => ?_
                      have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
                        hle03.trans (hle34.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc
                          hle03 fun _ hp => TwoZoneReach.root hp))
                      exact sfStrict_setErr_ext_spec (Q := fun () m => Q (0#64, ()) m) hm4
                        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H5 m5 he45 hm5 =>
                          hQ 0#64 H5 m5 (hle04.trans (he45.1.to_on.anti
                            (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc hle04
                              fun _ hp => TwoZoneReach.root hp)))
                            (by rw [ite_eq_left rfl]; exact hm5) fun h => absurd rfl h
                    · rw [ite_eq_right hi2]
                      have hresReach : sfRcReach cfg H2 (rcAdd1 R res) res :=
                        TwoZoneReach.root (by
                          unfold rcSupp rcFull rcAdd1; rw [ite_eq_left rfl]; omega)
                      have hresLive3 : LiveExprIn H3 res (dvVal.instantiateLParamsPure cvLps us) :=
                        liveExprIn_mono_on hle23 (heapClosed_reach H2 _) hresReach hresLive
                      exact hQ res H3 m3 hle03 (by rw [ite_eq_right hr0]; exact hm3) fun _ =>
                        ⟨dvVal.instantiateLParamsPure cvLps us, hresLive3, hlcInst,
                         fun e' Aty htr heT =>
                           let ⟨r', _, hcohR, hrTr, hdef⟩ :=
                             lkUnfoldConst_isDefEqCastB hMeta hfind hlenEq htr heT
                           ⟨r', hcohR, hrTr, hdef⟩⟩
                by_cases hFast : dvVal.structHasLevelParam = false ∨ cvLps = [] ∨ us = []
                · rcases hm1 with ⟨⟨hFr1, dyn1, cs1, R_pin1, ngPfx1, ngIdx1, pfxNm1, hdisj1, hSt1,
                    hcs1, hfl1, hcompat1, hndV1, hch1, hlp1, hrlp1, hng1, hmem1⟩, hp1⟩
                  have hM1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn1.head ⋆ R1) m1 := by
                    unfold lkTypeCheckerMem lkLocalCtxMem at hmem1; exact ⟨_, by fperm hmem1⟩
                  let F1 : Mem 64 → Prop :=
                    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn1.head dyn1.numIdx cfg.base.pool
                      cfg.base.defSafety dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err
                      dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn cfg.base.hooks cfg.base.natMax ⋆
                    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
                    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
                    lkNameGenMem (cfg.base.st + 24#64) ngPfx1 ngIdx1 ⋆
                    cs1.mem cfg.base.st ⋆
                    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
                    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
                  refine Or.inr ⟨H, allocMapUnion cs1.bufLive Fr.tcFr.allocs, dvVal, cvLps, us, F1,
                    hFast, hdvBvr, hSt1.2.2.2.2.2.1, hval, hcvLps, hus,
                    by dsimp only [F1]; fperm hmem1, fun m2 hm2 => ?_⟩
                  obtain ⟨hle2, hwfI, hndI, htcI, hmpzI, hmpzBI, hcs0I⟩ :=
                    mv_heapState_incAtN valp hSt1.1 hSt1.2.1 hSt1.2.2.1 hSt1.2.2.2.1
                      hSt1.2.2.2.2.1 hSt1.2.2.2.2.2.1
                  have hinstId : dvVal.instantiateLParamsPure cvLps us = dvVal :=
                    instantiateLParamsPure_shortCircuit dvVal cvLps us hFast
                  have hvalNe : valp ≠ 0#64 := (liveExpr_ptr_props hval).1
                  have hvalLiveAt := liveExprIn_liveObjAtH hval
                  have hsum :
                      (fun p => (rcUnit dyn1.head p + sfTcCachesMapRc cs1 p + R_pin1 p +
                          rcUnit ngPfx1 p) + rcFull cfg.R_env (rcAdd1 R valp) p) =
                      rcAdd1 (fun p => (rcUnit dyn1.head p + sfTcCachesMapRc cs1 p + R_pin1 p +
                          rcUnit ngPfx1 p) + rcFull cfg.R_env R p) valp := by
                    funext p; simp only [rcFull, rcAdd1]; omega
                  have hRlive2 : ∀ p, rcSupp (fun q => (rcUnit dyn1.head q +
                      sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
                      rcFull cfg.R_env (rcAdd1 R valp) q) p →
                      LkLiveObjAtH (H.incAtN valp 1) p := fun p hp' => by
                    rw [hsum] at hp'; unfold rcSupp rcAdd1 at hp'
                    by_cases hpv : p = valp
                    · subst hpv; exact lkLiveObjAtH_mono_on hle2 trivial hvalLiveAt
                    · rw [ite_eq_right hpv, Nat.add_zero] at hp'
                      exact lkLiveObjAtH_mono_on hle2 trivial (hSt1.2.2.2.2.2.2.2 p hp')
                  have hSt2 : LkAlgRcState cfg.base.M (H.incAtN valp 1)
                      (fun p => (rcUnit dyn1.head p + sfTcCachesMapRc cs1 p + R_pin1 p +
                        rcUnit ngPfx1 p) + rcFull cfg.R_env (rcAdd1 R valp) p) :=
                    ⟨hwfI, hndI, htcI, hmpzI, hmpzBI, hcs0I,
                     hsum ▸ lkRcInv_inc hSt1.2.2.2.2.2.2.1 valp, hRlive2⟩
                  have hcs2 := sfUnifiedCachesWf_mono_on hSt1.2.1
                    (fun q hq => hSt1.2.2.2.2.2.2.2 q (by
                      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
                    hle2.to_on hcs1
                  have hRpinEnv1 : ∀ q, rcSupp (fun r => R_pin1 r + cfg.R_env r) q →
                      LkLiveObjAtH H q := fun q hq =>
                    hSt1.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢
                                             unfold rcFull; omega)
                  have hm2Inv : SfStrictTcInvHAt cfg Ψ fvSt (H.incAtN valp 1) (rcAdd1 R valp)
                      Fr Δ lps k m2 :=
                    sfModeV_repack_mono_cs hFr1 hdisj1 hle2 hSt1.2.1 hSt2 hRpinEnv1 hcs2 hfl1
                      hcompat1 hndV1 hch1 hlp1 hrlp1 hng1 hp1 hM1
                      (by dsimp only [F1] at hm2; fperm hm2)
                  exact hAfterInst valp (H.incAtN valp 1) m2 hle2
                    (by rw [ite_eq_right hvalNe]; exact hm2Inv)
                    fun _ => by rw [hinstId]; exact liveExprIn_mono hle2 hval
                · have hHasLP : dvVal.structHasLevelParam = true := by
                    cases hlp0 : dvVal.structHasLevelParam with
                    | true => rfl | false => exact absurd (Or.inl hlp0) hFast
                  have hcvNe : cvLps ≠ [] := fun h => hFast (Or.inr (Or.inl h))
                  have husNe : us ≠ [] := fun h => hFast (Or.inr (Or.inr h))
                  exact Or.inl (hPoly fvSt H R Fr Δ lps k valp clp usp dvVal cvLps us m1 _
                    hHasLP hcvNe husNe ⟨nm, _, hfind, rfl, rfl⟩ hval hcvLps hus hm1 hAfterInst)
          · rw [ite_eq_right hsc]
            have husNil : us = [] := by
              cases us with
              | nil => rfl
              | cons _ _ =>
                rcases hus with ⟨_, _, huc, _, _⟩
                exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
            refine hValSpec (LkHeapLe.refl H) hinv ?_
            have hvalNe : valp ≠ 0#64 := (liveExpr_ptr_props hval).1
            refine sfStrict_lk_inc_spec hm0 (liveExprIn_liveObjAtH hval) fun m1 he1 hm1Inv => ?_
            have hcvNil : cvLps = [] := by
              cases cvLps with | nil => rfl | cons _ _ => subst husNil; simp at hlenEq
            have hinstId : dvVal.instantiateLParamsPure [] [] = dvVal := by
              unfold LkExpr.instantiateLParamsPure; simp
            subst husNil; subst hcvNil
            have hlcVal : UnivTcFullCicBase.lkExprLC dvVal := by
              have hfd : lkenv.findDefn? nm = some ⟨⟨cvNm, [], cvTy⟩, dvVal, dvHints,
                  dvSafe, dvAll⟩ := by unfold LkEnv.findDefn?; rw [hfind]
              obtain ⟨_, _, _, htr0, _⟩ :=
                hMeta.trEnv.defns_tr nm _ hfd (hMeta.safe_defns nm _ hfd)
              have h0 : dvVal.structLooseBVarRange ≤ 0 := mv_trExprS_bvar_le htr0
              unfold UnivTcFullCicBase.lkExprLC; omega
            exact hQ valp (H.incAtN valp 1) m1 he1.1.to_on
              (by rw [ite_eq_right hvalNe]; exact hm1Inv) fun _ =>
              ⟨dvVal, liveExprIn_mono he1.1 hval, hlcVal, fun e' Aty htr heT => by
                have ⟨r', _, hcohR, hrTr, hdef⟩ :=
                  lkUnfoldConst_isDefEqCastB hMeta hfind hlenEq htr heT
                rw [hinstId] at hcohR hrTr
                exact ⟨r', hcohR, hrTr, hdef⟩⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfModeV_headPin_of_headEq
#assert_std3 sfModeV_repack_mono_cs
#assert_std3 sfModeV_dec_scalar1_spec
#assert_std3 sfModeV_allocMapUnion_insert_right
#assert_std3 sfModeV_lkMkAppSpine_inj
#assert_std3 sfModeV_denVOfHC_appSpine_parts
#assert_std3 sfModeV_liveExpr_appSpine_reach
#assert_std3 sfModeV_unfoldCore_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfoldCore
