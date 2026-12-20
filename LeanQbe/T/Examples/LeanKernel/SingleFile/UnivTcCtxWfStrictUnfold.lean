/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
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
# Wave-E6 `CtxWfCastB` Strict Bridge: `lk_tc_unfold_definition` from `SfUnifiedCicMetaWf`
(`SingleFile/UnivTcCtxWfStrictUnfold`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) `CtxWfCastB`-guarded discharge
of real compiled `lk_tc_unfold_definition` & Plain `lk_sf_tc_unfold_definition` directly on
`SfStrictCtxWfInvHAt` inside `sfFullCompiledTcEnv Ψ` from **`SfUnifiedCicMetaWf`** (**ZERO**
unguarded `nat_succ_arg_ty` — uses `lkUnfoldConst_isDefEqCastB_wf` &
`lkUnfoldAppSpine_isDefEqCastB_wf` directly!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictUnfold

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (sameRegionsGeom_refl)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData (instantiateLParamsPure_shortCircuit)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf lkHeapTcWf_incAtN lkObjCsSzWf_incAtN lkLiveObjAt_ne_of_fresh
   lkHeapTcWf_of_fresh_insert)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcDyn SfTcCaches SfCacheSlot lkEnvLiveMemVer)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_unpack_mh lkDecExtCoreSpec lkTwoZoneExt_dec_nonfree_step
   lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
  (lkExprMkAppData_eq_app_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (isTaggedScalar_false_and1 liveCtor_objTag liveCtor_ctorGet liveExpr_objTag_ctor
   liveExpr_ptr_props liveExpr_appSpine liveExpr_appSpine_nonApp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState (sfu_syncEnv_spec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
  (lkExprMapInsertRcLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp rcSupp_sub_add1 heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_inc lkExtFramed_union)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3 (SfStrictPolyInstBridge)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfStrictUnfold leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)

private theorem sfuw_headPin_of_headEq {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Fr : SfAssemblyFrame}
    {dyn : SfTcDyn} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m)
    (hM1 : ∃ R2, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R2) m') :
    ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' := by
  intro h hh
  obtain ⟨R0, hR0⟩ := hp h hh; obtain ⟨R1, hR1⟩ := hM0
  have hEq : h = dyn.head := Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))
  rw [hEq]; exact hM1

private theorem sfuw_repack_mono_cs {InBound bud env oc lkenv v okV}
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
    sfuw_headPin_of_headEq hp hM0 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv
                                      exact ⟨_, by fperm hmEnv⟩)⟩

private theorem sfuw_dec_scalar1_spec {InBound bud env oc lkenv v okV}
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
    sfuw_headPin_of_headEq hp hM0 (by dsimp only [Frest] at hm'
                                      unfold lkTypeCheckerMem lkLocalCtxMem at hm'
                                      exact ⟨_, by fperm hm'⟩)⟩

private theorem sfuw_allocMapUnion_insert_right {B A : AllocMap} {p : BitVec 64} {c : Nat}
    (hNone : allocMapUnion B A p = none) :
    (∀ q, B q = none ∨ A q = none) →
    (∀ q, B q = none ∨ (A.insert p c) q = none) ∧
    allocMapUnion B (A.insert p c) = (allocMapUnion B A).insert p c := by
  have hBp : B p = none := by
    cases h : B p with
    | none => rfl
    | some _ => unfold allocMapUnion at hNone; rw [h] at hNone; cases hNone
  intro hdisj; constructor
  · intro q; by_cases hqp : q = p
    · subst hqp; exact Or.inl hBp
    · rw [AllocMap.insert_ne _ hqp]; exact hdisj q
  · funext q; unfold allocMapUnion
    by_cases hqp : q = p
    · subst hqp; rw [hBp, AllocMap.insert_self, AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]

private theorem sfuw_liveList_to_chainAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} {α : Type}
    {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty P xs p →
      lkListChainAt xs.length p m
  | [], _, h => by rw [h]; rfl
  | _ :: tl, _, ⟨_, tp, hc, _, htl⟩ => by
    obtain ⟨F, hcell⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact ⟨hc.2.1, tp, F, hcell, sfuw_liveList_to_chainAt hinv htl⟩

private theorem sfuw_lkMkAppSpine_inj : ∀ (a b : LkExpr) (xs ys : List LkExpr),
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

private theorem sfuw_denVOfHC_appSpine_parts {InBound bud env oc lkenv lps v Δ} :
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

private theorem sfuw_liveExpr_appSpine_reach {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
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

private theorem sfuw_vLCtxLookupBVar_lt :
    ∀ (es : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr),
      vLCtxLookupBVar es i = some e' → i < es.length := by
  intro es; induction es with
  | nil => intro i e' h; simp [vLCtxLookupBVar] at h
  | cons hd tl ih =>
    rcases hd with ⟨_, d⟩; intro i e' h; cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j =>
      cases d with
      | vlam _ | vlet _ _ =>
        simp only [vLCtxLookupBVar] at h
        cases h0 : vLCtxLookupBVar tl j with
        | none => simp [h0] at h
        | some v => exact Nat.succ_lt_succ (ih j v h0)

private theorem sfuw_trExprS_bvar_le {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ e e' → e.structLooseBVarRange ≤ Δ.entries.length := by
  intro Δ e e' h; induction h with
  | bvar hl =>
    have hlt := sfuw_vLCtxLookupBVar_lt _ _ _ hl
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

private theorem sfuw_structLooseBVarRange_instL (ps : List LkName) (us : List LkLevel) :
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

private theorem sfuw_heapState_incAtN {M : Nat} {H : LkHeapMap} (x : BitVec 64)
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
  exact ⟨hle, fun p o hp => let ⟨o0, h0, _⟩ := hpayOf p o hp; hwf p o0 h0,
    fun p o hp c hc => let ⟨o0, h0, hpay⟩ := hpayOf p o hp
      lkLiveObjAtH_mono_on hle trivial (hnd p o0 h0 c (hpay ▸ hc)),
    lkHeapTcWf_incAtN htc x 1,
    fun p o a s d ls c hp hpay =>
      let ⟨o0, h0, hpeq⟩ := hpayOf p o hp; hmpz p o0 a s d ls c h0 (hpeq ▸ hpay),
    fun p o a s d ls c hp hpay =>
      let ⟨o0, h0, hpeq⟩ := hpayOf p o hp; hmpzB p o0 a s d ls c h0 (hpeq ▸ hpay),
    lkObjCsSzWf_incAtN hcs0 x 1⟩

private theorem sfuw_unfoldCore_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k e eE m}
    {Q : Post t1}
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv)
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
  have hinv := hm.to_sfUnifiedInvAt.to_liveHeapInv
  have hwfH := hm.to_sfUnifiedInvAt.to_heapWf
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
        refine ⟨us.length, sfuw_liveList_to_chainAt hinv hus, ?_⟩
        obtain ⟨Fc1, hFc1⟩ := liveCtor_field_cell64 hinv hcic (i := 0) (by simp)
        obtain ⟨Fc2, hFc2⟩ := liveCtor_field_cell64 hinv hdvc (i := 0) (by simp)
        obtain ⟨Fc3, hFc3⟩ := liveCtor_field_cell64 hinv hcvc (i := 1) (by simp)
        refine ⟨dvp, cvp, clp, cvLps.length, Fc1, Fc2, Fc3, hFc1, hFc2, hFc3,
          sfuw_liveList_to_chainAt hinv hcvLps, ?_⟩; dsimp only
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
                have hinv1 := hm1.to_sfUnifiedInvAt.to_liveHeapInv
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
                      have h0 : dvVal.structLooseBVarRange ≤ 0 := sfuw_trExprS_bvar_le htr0
                      unfold UnivTcFullCicBase.lkExprLC
                      rw [sfuw_structLooseBVarRange_instL]; omega
                    have hEntryOk : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v
                        fvSt H2 .unfold e res :=
                      ⟨.const nm us, dvVal.instantiateLParamsPure cvLps us,
                        liveExprIn_mono hle2 heOrig, hresLive, hlcInst,
                        fun Δ' e'' A' _ _ htr' heT' =>
                          let ⟨r', _, hcohR, hrTr, hdef⟩ :=
                            lkUnfoldConst_isDefEqCastB_wf hMeta hfind hlenEq htr' heT'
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
                             lkUnfoldConst_isDefEqCastB_wf hMeta hfind hlenEq htr heT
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
                    sfuw_heapState_incAtN valp hSt1.1 hSt1.2.1 hSt1.2.2.1 hSt1.2.2.2.1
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
                    sfuw_repack_mono_cs hFr1 hdisj1 hle2 hSt1.2.1 hSt2 hRpinEnv1 hcs2 hfl1 hcompat1
                      hndV1 hch1 hlp1 hrlp1 hng1 hp1 hM1 (by dsimp only [F1] at hm2; fperm hm2)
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
              have h0 : dvVal.structLooseBVarRange ≤ 0 := sfuw_trExprS_bvar_le htr0
              unfold UnivTcFullCicBase.lkExprLC; omega
            exact hQ valp (H.incAtN valp 1) m1 he1.1.to_on
              (by rw [ite_eq_right hvalNe]; exact hm1Inv) fun _ =>
              ⟨dvVal, liveExprIn_mono he1.1 hval, hlcVal, fun e' Aty htr heT => by
                have ⟨r', _, hcohR, hrTr, hdef⟩ :=
                  lkUnfoldConst_isDefEqCastB_wf hMeta hfind hlenEq htr heT
                rw [hinstId] at hcohR hrTr
                exact ⟨r', hcohR, hrTr, hdef⟩⟩

private theorem sfuw_applyRevArgs_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt Δ lps k}
    {raw : BitVec 64} {Fr' : SfAssemblyFrame} {R : BitVec 64 → Nat}
    (revP : List (BitVec 64)) (revE : List LkExpr) (hlen : revP.length = revE.length)
    (hArrInF : ∀ m, Fr'.tcFr.mem m → ∃ Fr0, (array64 raw revP ⋆ Fr0) m) :
    ∀ (rem : Nat) (_hrem : rem ≤ revP.length) (H : LkHeapMap) (cur : BitVec 64) (curE : LkExpr)
      (m : Mem 64) (Q : Post t1),
      SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R cur) Fr' Δ lps k m →
      LiveExprIn H cur curE →
      (∀ i (hi : i < revP.length) (hi' : i < revE.length),
        LiveExprIn H (revP[i]'hi) (revE[i]'hi') ∧ sfRcReach cfg H R (revP[i]'hi)) →
      (∀ out H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if out = 0#64 then R else rcAdd1 R out) Fr' Δ lps k m' →
        (out ≠ 0#64 → LiveExprIn H' out (lkMkAppSpine curE (revE.take rem).reverse)) →
        Q (out, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.base.rt raw rem cur Q m := by
  intro rem; induction rem with
  | zero =>
    intro _ H cur curE m Q hm hcur _ hQ
    have hcurNe : cur ≠ 0#64 := (liveExpr_ptr_props hcur).1
    exact hQ cur H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_right hcurNe]; exact hm)
      fun _ => by simpa [lkMkAppSpine] using hcur
  | succ r ih =>
    intro hrem H cur curE m Q hm hcur hArgs hQ
    have hrLt : r < revP.length := by omega
    have hrLtE : r < revE.length := by omega
    let arg := revP[r]'hrLt; let argE := revE[r]'hrLtE
    have hargLive : LiveExprIn H arg argE := (hArgs r hrLt hrLtE).1
    have hspArr : ∃ Fsp, (array64 raw revP ⋆ Fsp) m := by
      rcases hm with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
      obtain ⟨mF, mR, hu, hd, hF, hR⟩ := sep_iff.mp (by fperm hmem : (Fr'.tcFr.mem ⋆ _) m)
      obtain ⟨Fr0, hA⟩ := hArrInF mF hF
      exact ⟨Fr0 ⋆ Eq mR, by have h := sep_iff.mpr ⟨mF, mR, hu, hd, hA, rfl⟩; fperm h⟩
    obtain ⟨Fsp, hsp⟩ := hspArr
    rw [array64_focus raw revP hrLt, Nat.mul_comm 8 r] at hsp
    refine ⟨arg, _, by fperm hsp, ?_⟩
    refine sfStrict_lk_inc_spec hm (liveExprIn_liveObjAtH hargLive) fun m1 he1 hm1 => ?_
    let H1 := H.incAtN arg 1; have hle1 := he1.1
    have hinv1 := hm1.to_sfUnifiedInvAt.to_liveHeapInv
    obtain ⟨fHdr, Rf, hmF⟩ := lkLiveHeapInv_extract_expr_data hinv1 (liveExprIn_mono hle1 hcur)
    obtain ⟨aHdr, Ra, hmA⟩ := lkLiveHeapInv_extract_expr_data hinv1 (liveExprIn_mono hle1 hargLive)
    rcases hm1 with ⟨⟨hFr1, dyn1, cs1, R_pin1, ngPfx1, ngIdx1, pfxNm1, hdisj1, hSt1, hcs1, hfl1,
      hcompat1, hndV1, hch1, hlp1, hrlp1, hng1, hmem1⟩, hp1⟩
    have hM1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn1.head ⋆ R1) m1 := by
      unfold lkTypeCheckerMem lkLocalCtxMem at hmem1; exact ⟨_, by fperm hmem1⟩
    let Frest1 : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn1.head dyn1.numIdx cfg.base.pool
        cfg.base.defSafety dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err dyn1.pad dyn1.d1
        dyn1.d2 dyn1.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx1 ngIdx1 ⋆
      cs1.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H1 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr'.tcFr.mem
    obtain ⟨regs1, live1, rm1, R1, hmU1, _, hKeep1, hIns1⟩ :=
      lkTwoZoneExt_unpack_mh (by dsimp only [Frest1]; fperm hmem1 :
        (LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty
          (allocMapUnion cs1.bufLive Fr'.tcFr.allocs) ⋆ Frest1) m1)
    have hfpRc0 : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) := by
      rcases hm with ⟨⟨_, _, _, _, _, _, _, _, hSt0, _⟩, _⟩
      have h := liveFootprint_reach hSt0.2.1 (R := rcSupp (rcFull cfg.R_env R)) fun q hq =>
        hSt0.2.2.2.2.2.2.2 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢
                                 unfold rcAdd1; omega)
      exact ⟨h.2, h.1⟩
    refine ⟨fHdr, aHdr, curE.data, argE.data, regs1, live1, rm1, R1, ⟨Rf, hmF⟩, ⟨Ra, hmA⟩, hmU1,
      fun m1' _ hm1' => ?_,
      fun nxt m2 ⟨regs2, cap2, hgeom2, hnx0, hnxAl, hnxNs, h32le, hcapAc2, hnone2, hm2⟩ => ?_⟩
    · have hm1Ext := hKeep1 regs1 m1' (sameRegionsGeom_refl regs1) hm1'
      have hswap : rcAdd1 (rcAdd1 R cur) arg = rcAdd1 (rcAdd1 R arg) cur := by
        funext q; unfold rcAdd1; omega
      have hInv1' : SfStrictTcInvHAt cfg Ψ fvSt H1 (rcAdd1 (rcAdd1 R arg) cur) Fr' Δ lps k m1' :=
        ⟨⟨hFr1, dyn1, cs1, R_pin1, ngPfx1, ngIdx1, pfxNm1, hdisj1, hswap ▸ hSt1, hcs1, hfl1,
          hcompat1, hndV1, hch1, hlp1, hrlp1, hng1, by dsimp only [Frest1] at hm1Ext; fperm hm1Ext⟩,
         sfuw_headPin_of_headEq hp1 hM1 (by dsimp only [Frest1] at hm1Ext
                                            unfold lkTypeCheckerMem lkLocalCtxMem at hm1Ext
                                            exact ⟨_, by fperm hm1Ext⟩)⟩
      refine sfStrict_dec_core_spec hInv1' fun _ H2 m2 hle12 hm2 => ?_
      have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
        hle1.to_on.trans (hle12.anti fun p hp =>
          heapReach_mono_root (fun q hq => by
            unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega) p
            (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle1.to_on
              (fun _ h => TwoZoneReach.root h) p hp))
      refine sfStrict_dec_core_spec hm2 fun _ H3 m3 hle23 hm3 => ?_
      have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
        hle02.trans (hle23.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle02
          fun _ hp => TwoZoneReach.root hp))
      exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hm3) fun h => absurd rfl h
    · dsimp only; rw [ite_eq_right hnx0]
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 5 2 8, cap := cap2
          pay := .ctor [cur, arg] (scalarToBytes i64 (LkExpr.app curE argE).data) }
      have hcapLe2 : cap2 ≤ 2 ^ 64 := by rw [hcapAc2]; decide
      have hwfP : eo.pay.Wf eo.hdr cap2 := by
        dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
        exact ⟨by decide, by simp, by simp,
          by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe2⟩
      have hm2' : (MultiHeapInv cfg.base.rt regs2 (live1.insert nxt cap2) ⋆
          lkRtMetaMem cfg.base.rt
            { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr nxt eo.hdr ⋆ eo.pay.atPtr nxt cap2 ⋆ R1) m2 := by
        dsimp only [eo, LkObjPayload.atPtr]
        rw [array64_cons, array64_cons, array64_nil, sep_emp,
          show nxt + 8#64 + 8 = nxt + 16#64 by rw [BitVec.add_assoc]; rfl]
        simp only [List.length_cons, List.length_nil, scalarToBytes_length]
        rw [← lkExprMkAppData_eq_app_data curE argE]
        change (MultiHeapInv cfg.base.rt regs2 (live1.insert nxt cap2) ⋆
          lkRtMetaMem cfg.base.rt
            { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr nxt (lkMkCtorHdr 5 2 8) ⋆
          ((cell64 (nxt + 8#64) cur ⋆ cell64 (nxt + 16#64) arg) ⋆
           cell64 (nxt + 24#64) (lkExprMkAppData curE.data argE.data) ⋆
           region (nxt + 32#64) (cap2 - 32)) ⋆ R1) m2
        fperm hm2
      obtain ⟨hH1nxNone, hm2Ext⟩ := hIns1 nxt cap2 regs2 m2 eo.hdr eo.pay hgeom2 hnx0 hnxAl hnxNs
        (by dsimp only [eo, lkMkCtorHdr]; decide) hnone2 hwfP rfl hm2'
      let H2 := H1.insert nxt eo
      have hle12 : H1 ⊆_heap H2 := lkHeapLe_of_alloc (obj := eo) hH1nxNone
      have hle02 : H ⊆_heap H2 := hle1.trans hle12
      have hcurLive1 := liveExprIn_mono hle1 hcur
      have hargLive1 := liveExprIn_mono hle1 hargLive
      have hwf2 : LkHeapWf H2 := fun q o hq => by
        by_cases hqn : q = nxt
        · subst hqn; exact ⟨hnx0, hnxNs⟩
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact hSt1.1 q o hq
      have hnd2 : LkHeapNoDanglingH H2 := fun q o hq c hc => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rcases hc with rfl | rfl
          · exact lkLiveObjAtH_mono_on hle12 trivial (liveExprIn_liveObjAtH hcurLive1)
          · exact lkLiveObjAtH_mono_on hle12 trivial (liveExprIn_liveObjAtH hargLive1)
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact lkLiveObjAtH_mono_on hle12 trivial (hSt1.2.1 q o hq c hc)
      have htc2 : LkHeapTcWf cfg.base.M H2 := by
        refine lkHeapTcWf_of_fresh_insert hSt1.2.2.1 hH1nxNone hnx0 hnxNs
          (fun _ _ _ _ _ h => by cases h) (fun c hc => ?_) (fun ex hex => ?_)
        · simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact liveExprIn_liveObjAtH hcurLive1
          · exact liveExprIn_liveObjAtH hargLive1
        · have htag5 : ∀ t objs sc, LkTwoZoneCtor H2 LkPersistMap.empty nxt t objs sc → t = 5 :=
            fun _ _ _ ⟨_, _, h⟩ => by
              rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp', _⟩
              · simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
                rw [← htg]; rfl
              · cases hp'
          cases ex with
          | app f a =>
            rcases hex with ⟨fp, ap, hcApp, hf, ha⟩
            rcases hcApp with ⟨_, _, ⟨o, ho, _, _, hp'⟩ | ⟨_, hp', _⟩⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              dsimp only [eo] at hp'; injection hp' with hOb _; injection hOb with h1 htl
              injection htl with h2; subst h1; subst h2
              have hfEq := liveExprIn_func hwf2 hf (liveExprIn_mono hle02 hcur)
              have haEq := liveExprIn_func hwf2 ha (liveExprIn_mono hle02 hargLive)
              rw [hfEq, haEq]
              exact ⟨Nat.zero_le _, ⟨(hSt1.2.2.1.2.2 cur curE hcurLive1).2,
                (hSt1.2.2.1.2.2 arg argE hargLive1).2⟩⟩
            · cases hp'
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
          | mdata _ _ =>
            rcases hex with ⟨_, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
          | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
            rcases hex with ⟨_, _, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
          | letE _ _ _ _ _ =>
            rcases hex with ⟨_, _, _, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
      have hmpz2 : UnivTcWhnfDeepWpBase.LkHeapMpzWf H2 := fun q o a s d ls c hq hpay => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; cases hpay
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact hSt1.2.2.2.1 q o a s d ls c hq hpay
      have hmpzB2 : LkHeapMpzBoundWf H2 := fun q o a s d ls c hq hpay => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; cases hpay
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact hSt1.2.2.2.2.1 q o a s d ls c hq hpay
      have hcs02 : ∀ q o, H2 q = some o → LkObjCsSzWf o := fun q o hq => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; intro objs sc hpay; cases hpay; dsimp only [eo, lkMkCtorHdr]
          simp only [List.length_cons, List.length_nil, scalarToBytes_length]
          exact ⟨by decide, by rw [hcapAc2]; decide⟩
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact hSt1.2.2.2.2.2.1 q o hq
      let R_tot : BitVec 64 → Nat :=
        fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
          rcFull cfg.R_env R q
      have hsum1 :
          (fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
            rcFull cfg.R_env (rcAdd1 (rcAdd1 R cur) arg) q) = rcAdd1 (rcAdd1 R_tot cur) arg := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      have hsum2 :
          (fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
            rcFull cfg.R_env (rcAdd1 R nxt) q) = rcAdd1 R_tot nxt := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      obtain ⟨addrs1, hacc1⟩ := hSt1.2.2.2.2.2.2.1
      have hRtotLive1 : ∀ q, rcSupp R_tot q → LkLiveObjAtH H1 q := fun q hq =>
        hSt1.2.2.2.2.2.2.2 q (hsum1.symm ▸ rcSupp_sub_add1 (rcAdd1 R_tot cur) arg q
          (rcSupp_sub_add1 R_tot cur q hq))
      have hcurNeNx : cur ≠ nxt :=
        lkLiveObjAt_ne_of_fresh hH1nxNone hnx0 hnxNs (liveExprIn_liveObjAtH hcurLive1)
      have hargNeNx : arg ≠ nxt :=
        lkLiveObjAt_ne_of_fresh hH1nxNone hnx0 hnxNs (liveExprIn_liveObjAtH hargLive1)
      have hrc2 : LkRcInv H2 (rcAdd1 R_tot nxt) :=
        ⟨nxt :: addrs1, lkRcAcc_alloc_steal2 (hsum1 ▸ hacc1) hSt1.2.1 hRtotLive1 hnx0 hnxNs
          hH1nxNone rfl rfl hcurNeNx hargNeNx⟩
      have hRlive2 : ∀ q, rcSupp (rcAdd1 R_tot nxt) q → LkLiveObjAtH H2 q := fun q hq => by
        unfold rcSupp rcAdd1 at hq; by_cases hqn : q = nxt
        · subst hqn; exact Or.inr (Or.inr ⟨eo, by simp [H2, LkHeapMap.insert]⟩)
        · rw [ite_eq_right hqn, Nat.add_zero] at hq
          exact lkLiveObjAtH_mono_on hle12 trivial (hRtotLive1 q hq)
      have hSt2 : LkAlgRcState cfg.base.M H2
          (fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q + rcUnit ngPfx1 q) +
            rcFull cfg.R_env (rcAdd1 R nxt) q) :=
        ⟨hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02, hsum2.symm ▸ hrc2, hsum2.symm ▸ hRlive2⟩
      have hcs2 := sfUnifiedCachesWf_mono_on hSt1.2.1
        (fun q hq => hRtotLive1 q (by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega))
        hle12.to_on hcs1
      have hRpinEnv1 : ∀ q, rcSupp (fun r => R_pin1 r + cfg.R_env r) q → LkLiveObjAtH H1 q :=
        fun q hq => hRtotLive1 q (by
          unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega)
      have hm2Inv : SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R nxt) Fr' Δ lps k m2 :=
        sfuw_repack_mono_cs hFr1 hdisj1 hle12 hSt1.2.1 hSt2 hRpinEnv1 hcs2 hfl1 hcompat1 hndV1
          hch1 hlp1 hrlp1 hng1 hp1 hM1 (by dsimp only [Frest1] at hm2Ext; fperm hm2Ext)
      have hnxtLive : LiveExprIn H2 nxt (.app curE argE) :=
        ⟨cur, arg,
         ⟨hnx0, hnxNs, Or.inl ⟨eo, by simp [H2, LkHeapMap.insert],
            by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩,
         liveExprIn_mono hle02 hcur, liveExprIn_mono hle02 hargLive⟩
      have hArgs2 : ∀ i (hi : i < revP.length) (hi' : i < revE.length),
          LiveExprIn H2 (revP[i]'hi) (revE[i]'hi') ∧ sfRcReach cfg H2 R (revP[i]'hi) :=
        fun i hi hi' =>
          ⟨liveExprIn_mono hle02 (hArgs i hi hi').1,
           UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle02.to_on
             (fun _ h => TwoZoneReach.root h) _ (hArgs i hi hi').2⟩
      refine ih (by omega) H2 nxt (.app curE argE) m2 Q hm2Inv hnxtLive hArgs2
        fun out H3 m3 hle23 hm3 hout => ?_
      have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
        hle02.to_on.trans (hle23.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0
          hle02.to_on fun _ hp => TwoZoneReach.root hp))
      exact hQ out H3 m3 hle03 hm3 fun ho0 => by
        have htk : (revE.take (r + 1)).reverse = argE :: (revE.take r).reverse := by
          rw [List.take_succ_eq_append_getElem hrLtE, List.reverse_append]; simp [argE]
        rw [htk]; simpa [lkMkAppSpine] using hout ho0

private theorem sfuw_unfoldAppSpine_afterCore_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt}
    {H0 H2 : LkHeapMap} {R : BitVec 64 → Nat} {Fr : SfAssemblyFrame}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {e f : BitVec 64} {eE fnE fE : LkExpr}
    {e' Aty : VExpr} {revE : List LkExpr} {m2 : Mem 64} {Q : Post t1}
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    (hnd0 : LkHeapNoDanglingH H0)
    (hRlive0 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H0 p)
    (hm2 : SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R f) Fr Δ lps k m2)
    (hle02 : LkHeapLeOn (sfRcReach cfg H0 R) H0 H2)
    (he2 : LiveExprIn H2 e eE) (heReach2 : sfRcReach cfg H2 R e)
    (hfLive : LiveExprIn H2 f fE) (hlcF : UnivTcFullCicBase.lkExprLC fE)
    (hna : ∀ x y, fnE ≠ .app x y) (hspEq : eE = lkMkAppSpine fnE revE.reverse)
    (hrevSmall : revE.length < 2 ^ 64)
    (hargsOk : ∀ a ∈ revE, UnivTcFullCicBase.lkExprLC a ∧
      TrExprCohSub InBound bud env oc lkenv lps v Δ a)
    (htr : TrExprS env lkenv lps Δ eE e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hfSem : ∀ fn0' B, TrExprS env lkenv lps Δ fnE fn0' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx fn0' B →
      ∃ fn1', TrExprCohSub InBound bud env oc lkenv lps v Δ fE ∧
        TrExprS env lkenv lps Δ fE fn1' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx fn0' fn1' B)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H0 R) H0 H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt) Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
      if ret = 0#64 then
        lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
        lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
        lkCps lkDecExtCoreSpec (cfg.base.rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
      else
        lkCps (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (cfg.base.rt, f, data, sz, ())
          (fun (out, ()) m5 =>
            if out = 0#64 then
              lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
            else
              lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
    lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
      if n = 0#64 then cont 0#64 0#64 e m3
      else lkCps lkTcU64VecAllocSpec (cfg.base.rt, 0#64, n, ()) (fun (raw, ()) m4 =>
        if raw = 0#64 then cont 0#64 0#64 0#64 m4
        else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
          cont raw n hd m5) m4) m3) m2 := by
  intro cont
  have hfpRc0 : UnivTcWhnfDeepWpBase.LiveFootprint H0 (sfRcReach cfg H0 R) :=
    let h := liveFootprint_reach hnd0 hRlive0; ⟨h.2, h.1⟩
  have lift02 : ∀ {H3}, LkHeapLeOn (sfRcReach cfg H2 R) H2 H3 →
      LkHeapLeOn (sfRcReach cfg H0 R) H0 H3 := fun hle23 =>
    hle02.trans (hle23.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle02
      fun _ hp => TwoZoneReach.root hp))
  have hOomCont : ∀ m3, SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R f) Fr Δ lps k m3 →
      cont 0#64 0#64 0#64 m3 := by
    intro m3 hm3; dsimp only [cont]; rw [ite_eq_left rfl]
    refine sfStrict_setErr_ext_spec hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun H3 m4 he23 hm4 => ?_
    dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    refine sfStrict_dec_core_spec hm4 fun _ H4 m5 hle34 hm5 => ?_
    exact hQ 0#64 H4 m5 (lift02 (he23.1.to_on.trans (hle34.anti fun p hp => by
      have hfp2 : UnivTcWhnfDeepWpBase.LiveFootprint H2 (sfRcReach cfg H2 R) := by
        rcases hm2 with ⟨⟨_, _, _, _, _, _, _, _, hSt2, _⟩, _⟩
        have h := liveFootprint_reach hSt2.2.1 (R := rcSupp (rcFull cfg.R_env R)) fun q hq =>
          hSt2.2.2.2.2.2.2.2 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢
                                   unfold rcAdd1; omega)
        exact ⟨h.2, h.1⟩
      exact UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfp2 he23.1.to_on
        (fun _ h => TwoZoneReach.root h) p hp)))
      (by rw [ite_eq_left rfl]; exact hm5) fun h => absurd rfl h
  obtain ⟨_, fn2, revP2, revE2, hna2, _, hlen2, _, hspEq2, hspMem2, _⟩ :=
    liveExpr_appSpine hm2.to_sfUnifiedInvAt.to_liveHeapInv he2
  have hfnEq := sfuw_lkMkAppSpine_inj fn2 fnE revE2 revE hna2 hna (hspEq2.symm.trans hspEq)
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
    have hfNe : f ≠ 0#64 := (liveExpr_ptr_props hfLive).1
    rw [ite_eq_right hfNe]; dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    refine sfuw_dec_scalar1_spec hm2 fun _ m3 hm3 =>
      hQ f H2 m3 hle02 (by rw [ite_eq_right hfNe]; exact hm3) fun _ => ?_
    have htrFn : TrExprS env lkenv lps Δ fnE e' := by
      have heq : eE = fnE := by simpa [hrevNil, lkMkAppSpine] using hspEq
      rw [← heq]; exact htr
    obtain ⟨r', hcohR, hrTr, hdef⟩ := hfSem e' Aty htrFn heT
    exact ⟨r', ⟨fE, hfLive, hlcF, hcohR, hrTr⟩, hdef⟩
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
      have hnPos : 0 < revP2.length := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [h0])
      rcases hm2 with ⟨⟨hFr2, dyn2, cs2, R_pin2, ngPfx2, ngIdx2, pfxNm2, hdisj2, hSt2, hcs2, hfl2,
        hcompat2, hndV2, hch2, hlp2, hrlp2, hng2, hmem2⟩, hp2⟩
      have hM2 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn2.head ⋆ R1) m2 := by
        unfold lkTypeCheckerMem lkLocalCtxMem at hmem2; exact ⟨_, by fperm hmem2⟩
      let Fr2 : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn2.head dyn2.numIdx cfg.base.pool
          cfg.base.defSafety dyn2.er dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad
          dyn2.d1 dyn2.d2 dyn2.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx2 ngIdx2 ⋆
        cs2.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H2 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
      refine lkTwoZoneExt_malloc_buf (F := Fr2) (by dsimp only [Fr2]; fperm hmem2)
        fun raw m3 hres => ?_
      rcases hres with ⟨rfl, hm3⟩ |
        ⟨capRaw, hrawNe, _, hszLe, _, h16, _, hfitRaw, hrawNone, _, hm3⟩
      · dsimp only; rw [ite_eq_left rfl]
        exact hOomCont m3 ⟨⟨hFr2, dyn2, cs2, R_pin2, ngPfx2, ngIdx2, pfxNm2, hdisj2, hSt2, hcs2,
          hfl2, hcompat2, hndV2, hch2, hlp2, hrlp2, hng2, by dsimp only [Fr2] at hm3; fperm hm3⟩,
          sfuw_headPin_of_headEq hp2 hM2 (by dsimp only [Fr2] at hm3
                                             unfold lkTypeCheckerMem lkLocalCtxMem at hm3
                                             exact ⟨_, by fperm hm3⟩)⟩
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
        have hinvSp : LkLiveHeapInv cfg.base.rt H2 mSp :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hmSp) hSt2.2.2.2.2.2.1
        obtain ⟨hdS, fnS, revPS, revES, hnaS, hhdS, hlenS, hargsS, hspEqS, _, hrevSp⟩ :=
          sfuw_liveExpr_appSpine_reach hinvSp (heapClosed_reach H2 _) heReach2 he2
        have hfnEqS := sfuw_lkMkAppSpine_inj fnS fnE revES revE hnaS hna (hspEqS.symm.trans hspEq)
        have hlenPS : revPS.length = revP2.length := by
          rw [hlenS, hfnEqS.2, ← hfnEq.2, hlen2]
        refine ⟨hdS, revPS, old, mSp, fun _ => True,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, hlenPS],
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; exact holdLen,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega,
          hrevSp, trivial, sep_iff.mpr ⟨mArr, mSp, hu3, hd3, hmArr, rfl⟩, fun m4 hm4 => ?_⟩
        dsimp only [cont]; rw [ite_eq_right (liveExpr_ptr_props hhdS).1]
        let Fr' : SfAssemblyFrame :=
          ⟨⟨Fr.tcFr.allocs.insert raw capRaw,
            array64 raw revPS ⋆
            region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
            Fr.tcFr.mem⟩,
           Fr.headPin⟩
        have hArrMem : ∀ mA, array64 raw revPS mA → raw ∈ mA := by
          cases hrv : revPS with
          | nil => rw [hrv] at hlenPS; simp at hlenPS; omega
          | cons x xs =>
            intro mA hmA; rw [array64_cons] at hmA
            exact sep_mem_of_left hmA fun _ => cell64_mem_base
        have hFr' : LkExtFramed Fr'.tcFr.allocs Fr'.tcFr.mem :=
          lkExtFramed_insert (fun _ h => sep_mem_of_left h hArrMem) hFr2
        obtain ⟨hdisj', hUnionEq⟩ := sfuw_allocMapUnion_insert_right (c := capRaw) hrawNone hdisj2
        have hm4Inv : SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R f) Fr' Δ lps k m4 := by
          have h1 := sep_mono (fun _ hx => by subst hx; exact hmSp)
            (by fperm hm4 : (Eq mSp ⋆ array64 raw revPS) m4)
          refine ⟨⟨hFr', dyn2, cs2, R_pin2, ngPfx2, ngIdx2, pfxNm2, hdisj', hSt2, hcs2, hfl2,
            hcompat2, hndV2, hch2, hlp2, hrlp2, hng2, ?_⟩,
            sfuw_headPin_of_headEq hp2 hM2 (by dsimp only [Fr2] at h1
                                               unfold lkTypeCheckerMem lkLocalCtxMem at h1
                                               exact ⟨_, by fperm h1⟩)⟩
          dsimp only [Fr'] at *; rw [hUnionEq]; dsimp only [Fr2] at h1; rw [hlenPS]; fperm h1
        dsimp only [lkCps, lkApplyRevArgsLiveSpec]
        refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, ← hlenPS]
        refine sfuw_applyRevArgs_spec (Fr' := Fr') (R := R) revPS revES hlenS
          (fun _ hF => ⟨region (raw + BitVec.ofNat 64 (8 * revPS.length))
              (capRaw - 8 * revPS.length) ⋆ Fr.tcFr.mem,
            by dsimp only [Fr'] at hF; fperm hF⟩)
          revPS.length (Nat.le_refl _) H2 f fE m4 _ hm4Inv hfLive hargsS
          fun out H3 m5 hle23 hm5 hout => ?_
        have finishFree : ∀ (retV : BitVec 64) (H4 : LkHeapMap) (mF : Mem 64),
            LkHeapLeOn (sfRcReach cfg H0 R) H0 H4 →
            SfStrictTcInvHAt cfg Ψ fvSt H4
              (if retV = 0#64 then R else rcAdd1 R retV) Fr' Δ lps k mF →
            (retV ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H4 Δ retV r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
            lkCps lkTcU64VecFreeSpec (cfg.base.rt, raw, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m8 => Q (retV, ()) m8)) mF := by
          intro retV H4 mF hle04 hmF hRetSem
          dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_right hrawNe]
          rcases hmF with ⟨⟨_, dyn4, cs4, R_pin4, ngPfx4, ngIdx4, pfxNm4, hdisj4, hSt4, hcs4,
            hfl4, hcompat4, hndV4, hch4, hlp4, hrlp4, hng4, hmem4⟩, hp4⟩
          have hM4 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn4.head ⋆ R1) mF := by
            unfold lkTypeCheckerMem lkLocalCtxMem at hmem4; exact ⟨_, by fperm hmem4⟩
          have hcs4Raw : cs4.bufLive raw = none :=
            (hdisj4 raw).elim id fun hA' => by simp [Fr'] at hA'
          have hRawNoneA : Fr.tcFr.allocs raw = none := by
            unfold allocMapUnion at hrawNone
            cases hcb : cs2.bufLive raw with
            | none => rw [hcb] at hrawNone; exact hrawNone
            | some _ => rw [hcb] at hrawNone; cases hrawNone
          have hU4None : allocMapUnion cs4.bufLive Fr.tcFr.allocs raw = none := by
            unfold allocMapUnion; rw [hcs4Raw]; exact hRawNoneA
          have hdisj4A : ∀ q, cs4.bufLive q = none ∨ Fr.tcFr.allocs q = none := fun q => by
            by_cases hqr : q = raw
            · subst hqr; exact Or.inl hcs4Raw
            · have hq4 := hdisj4 q; dsimp only [Fr'] at hq4; rwa [AllocMap.insert_ne _ hqr] at hq4
          have hU4Eq : allocMapUnion cs4.bufLive Fr'.tcFr.allocs =
              (allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw :=
            (sfuw_allocMapUnion_insert_right (c := capRaw) hU4None hdisj4A).2
          have hErase4 : ((allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw).erase raw =
              allocMapUnion cs4.bufLive Fr.tcFr.allocs := by
            funext q; by_cases hq : q = raw
            · subst hq; simp [AllocMap.erase, hU4None]
            · simp [AllocMap.erase, AllocMap.insert, hq]
          let FrF : Mem 64 → Prop :=
            lkTypeCheckerMem cfg.base.tc cfg.base.st dyn4.head dyn4.numIdx cfg.base.pool
              cfg.base.defSafety dyn4.er dyn4.lpP dyn4.recD dyn4.maxRecD dyn4.fl dyn4.err dyn4.pad
              dyn4.d1 dyn4.d2 dyn4.dn cfg.base.hooks cfg.base.natMax ⋆
            cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
            cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
            lkNameGenMem (cfg.base.st + 24#64) ngPfx4 ngIdx4 ⋆
            cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
            lkEnvLiveMemVerCov H4 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            SfUnifiedHooksMem cfg Ψ ⋆ (cs4.mem cfg.base.st ⋆ Fr.tcFr.mem)
          have hmFReg : (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
              ((allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
              region raw capRaw ⋆ FrF) mF := by
            rw [hU4Eq] at hmem4
            have hA := sep_mono (fun _ ha => array64_to_region (by rw [hlenPS]; omega) ha)
              (by dsimp only [Fr', FrF] at hmem4 ⊢; fperm hmem4 : (array64 raw revPS ⋆
                (region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
                 (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
                    ((allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ FrF))) mF)
            have hMrg : ((region raw (8 * revPS.length) ⋆
                region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length)) ⋆
                (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
                  ((allocMapUnion cs4.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ FrF)) mF := by
              fperm hA
            rw [region_merge_eq (a := raw) (n1 := 8 * revPS.length)
              (n2 := capRaw - 8 * revPS.length) (n := capRaw)
              (by rw [hlenPS]; omega) (by omega)] at hMrg
            fperm hMrg
          refine lkTwoZoneExt_free_buf hrawNe (by omega) (AllocMap.insert_self _ _ _)
            (by rw [hErase4]
                exact lkExtFramed_sep_right
                  (lkExtFramed_union (sfUnifiedCachesWf_extFramed hcs4) hFr2))
            hmFReg fun m6 hm6 => ?_
          rw [hErase4] at hm6
          have hm6Inv : SfStrictTcInvHAt cfg Ψ fvSt H4
              (if retV = 0#64 then R else rcAdd1 R retV) Fr Δ lps k m6 :=
            ⟨⟨hFr2, dyn4, cs4, R_pin4, ngPfx4, ngIdx4, pfxNm4, hdisj4A, hSt4, hcs4, hfl4,
              hcompat4, hndV4, hch4, hlp4, hrlp4, hng4, by dsimp only [FrF] at hm6; fperm hm6⟩,
             sfuw_headPin_of_headEq hp4 hM4 (by dsimp only [FrF] at hm6
                                                unfold lkTypeCheckerMem lkLocalCtxMem at hm6
                                                exact ⟨_, by fperm hm6⟩)⟩
          exact sfuw_dec_scalar1_spec hm6Inv fun _ m7 hm7 => hQ retV H4 m7 hle04 hm7 hRetSem
        dsimp only; by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0]; rw [ite_eq_left ho0] at hm5
          refine sfStrict_setErr_ext_spec hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun H4 m5' he34 hm5' =>
              finishFree 0#64 H4 m5'
                (lift02 (hle23.trans (he34.1.to_on.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
                  (let h := liveFootprint_reach hSt2.2.1 (R := rcSupp (rcFull cfg.R_env R))
                    fun q hq =>
                      hSt2.2.2.2.2.2.2.2 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢
                                               unfold rcAdd1; omega)
                   ⟨h.2, h.1⟩)
                  hle23 fun _ h => TwoZoneReach.root h))))
                (by rw [ite_eq_left rfl]; exact hm5') fun h => absurd rfl h
        · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hm5
          refine finishFree out H3 m5 (lift02 hle23) (by rw [ite_eq_right ho0]; exact hm5)
            fun _ => ?_
          have houtL : LiveExprIn H3 out (lkMkAppSpine fE revE.reverse) := by
            have h1 := hout ho0
            rw [List.take_of_length_le (by rw [hlenS]; exact Nat.le_refl _), hfnEqS.2] at h1
            exact h1
          obtain ⟨r', hlcSp, hcohSp, hrTr, hdef⟩ := lkUnfoldAppSpine_isDefEqCastB_wf hMeta
            (fun fn0' B htrF hFT =>
              let ⟨fn1', hcoh1, htr1, hdef1⟩ := hfSem fn0' B htrF hFT
              ⟨fn1', hlcF, hcoh1, htr1, hdef1⟩)
            revE hargsOk (by rw [← hspEq]; exact htr) heT
          exact ⟨r', ⟨lkMkAppSpine fE revE.reverse, houtL, hlcSp, hcohSp, hrTr⟩, hdef⟩

public section

/-! ## 1. Self-Closed `sfCtxWf_unfoldDef_plain_sound` & `sfCtxWf_unfoldDef_sound` -/

/-- **Boundary 12/16 (`sfCtxWf_unfoldDef_plain_sound`, SELF-CLOSED `SfStrictCtxWfInvHAt`!):**
Real compiled `lk_tc_unfold_definition` directly in `sfFullCompiledTcEnv Ψ` from
**`SfUnifiedCicMetaWf`** (**ZERO** unguarded `nat_succ_arg_ty`!). -/
theorem sfCtxWf_unfoldDef_plain_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k e e' Aty m}
    {Q : Post t1} (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    (hm : SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (heReach : sfRcReach cfg H R e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfStrictPolyInstBridge cfg Ψ)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt) Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let eE := hd.choose
  obtain ⟨he, hlcE, hcohE, htr⟩ := hd.choose_spec
  change LiveExprIn H e eE at he
  change UnivTcFullCicBase.lkExprLC eE at hlcE
  change TrExprCohSub InBound bud env oc lkenv lps v Δ eE at hcohE
  change TrExprS env lkenv lps Δ eE e' at htr
  have hnd0 : LkHeapNoDanglingH H := hm.1.to_invH.to_noDangling
  have hRlive0 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H p := by
    rcases hm.1 with ⟨⟨_, _, _, _, _, _, _, _, hSt, _⟩, _⟩
    exact fun p hp => hSt.2.2.2.2.2.2.2 p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)
  have hinv := hm.1.to_sfUnifiedInvAt.to_liveHeapInv
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hUnfoldPlainRc
  dsimp only [SfUnifiedUnfoldDefPlainSpec, lkTcUnfoldDefinitionLiveSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ _ _ _ => ?_; dsimp only
  by_cases ht5 : t = 5#32
  · rw [ite_eq_left ht5]
    obtain ⟨hd1, fnE, revP1, revE, hna1, hhd1, _, _, hspEq, hspMem1, _⟩ :=
      liveExpr_appSpine hinv he
    have hspB := hSpineSmall fnE revE.reverse hspEq
    have hrevSmall : revE.length < 2 ^ 64 := by simpa [List.length_reverse] using hspB.1
    have hargsOk := (sfuw_denVOfHC_appSpine_parts revE (hspEq ▸ hlcE) (hspEq ▸ hcohE)).2.2
    refine ⟨hd1, _, hspMem1, ?_⟩; dsimp only [lkCps]
    refine sfuw_unfoldCore_spec hMeta hm.1 hhd1 ⟨hSmall, hspB.2⟩ hBvr hPoly
      fun f H2 m2 hle12 hm2 hf => ?_
    dsimp only; by_cases hf0 : f = 0#64
    · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm2
      exact hQ 0#64 H2 m2 hle12 (by rw [ite_eq_left rfl]; exact .of_strict hm2)
        fun h => absurd rfl h
    · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm2
      obtain ⟨fE, hfLive, hlcF, hfSem⟩ := hf hf0
      have hfpRc0 : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) :=
        let h := liveFootprint_reach hnd0 hRlive0; ⟨h.2, h.1⟩
      have he2 : LiveExprIn H2 e eE := liveExprIn_mono_on hle12 (heapClosed_reach H _) heReach he
      have heReach2 : sfRcReach cfg H2 R e :=
        UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle12
          (fun _ hp => TwoZoneReach.root hp) e heReach
      have ⟨R2p, hR2p⟩ : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ R0) m2 := by
        rcases hm2 with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem2⟩, _⟩
        exact ⟨_, by unfold lkTypeCheckerMem at hmem2; fperm hmem2⟩
      exact ⟨cfg.base.st, cfg.base.rt, R2p, hR2p,
        sfuw_unfoldAppSpine_afterCore_spec hMeta hnd0 hRlive0 hm2 hle12 he2 heReach2
          hfLive hlcF hna1 hspEq hrevSmall hargsOk htr heT hfSem
          (fun nxt H' m' hle hm' hres => hQ nxt H' m' hle (.of_strict hm') hres)⟩
  · rw [ite_eq_right ht5]
    have hsp0 := hSpineSmall eE [] (by rfl)
    exact sfuw_unfoldCore_spec hMeta hm.1 he ⟨hSmall, hsp0.2⟩ hBvr hPoly
      fun res H2 m2 hle12 hm2 hres => hQ res H2 m2 hle12 (.of_strict hm2) fun hr0 => by
        obtain ⟨rE, hrL, hlcR, hdef⟩ := hres hr0
        obtain ⟨r', hcohR, hrTr, hEq⟩ := hdef e' Aty htr heT
        exact ⟨r', ⟨rE, hrL, hlcR, hcohR, hrTr⟩, hEq⟩

/-- **Boundary 12/16 (`sfCtxWf_unfoldDef_sound`, SELF-CLOSED `SfStrictCtxWfInvHAt`!):**
Discharges `lk_tc_unfold_definition` unconditionally AND Plain `lk_sf_tc_unfold_definition`
(`cfg.base.hooks = 0#64`) directly in `sfFullCompiledTcEnv Ψ` from **`SfUnifiedCicMetaWf`**
(**ZERO** unguarded `nat_succ_arg_ty`!). -/
theorem sfCtxWf_unfoldDef_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k e e' Aty m}
    {Q : Post t1} (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    (hm : SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (heReach : sfRcReach cfg H R e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfStrictPolyInstBridge cfg Ψ)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt) Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    (cfg.base.hooks = 0#64 →
      sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) := by
  refine ⟨sfCtxWf_unfoldDef_plain_sound hMeta hm heReach hd heT hSmall hSpineSmall hBvr hPoly hQ,
    fun hh0 => ?_⟩
  let eE := hd.choose
  obtain ⟨he, hlcE, hcohE, htr⟩ := hd.choose_spec
  change LiveExprIn H e eE at he
  change UnivTcFullCicBase.lkExprLC eE at hlcE
  change TrExprCohSub InBound bud env oc lkenv lps v Δ eE at hcohE
  change TrExprS env lkenv lps Δ eE e' at htr
  have hnd0 : LkHeapNoDanglingH H := hm.1.to_invH.to_noDangling
  have hRlive0 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H p := by
    rcases hm.1 with ⟨⟨_, _, _, _, _, _, _, _, hSt, _⟩, _⟩
    exact fun p hp => hSt.2.2.2.2.2.2.2 p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)
  have hinv := hm.1.to_sfUnifiedInvAt.to_liveHeapInv
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hSfUnfoldRc
  have ⟨R0p, hR0p⟩ : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ R0) m := by
    rcases hm.1 with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩, _⟩
    exact ⟨_, by unfold lkTypeCheckerMem at hmem0; fperm hmem0⟩
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.hooks, R0p, hR0p, ?_⟩
  rw [ite_eq_left hh0]
  refine liveExpr_objTag_ctor hinv he fun t _ _ _ _ _ => ?_; dsimp only
  by_cases ht5 : t = 5#32
  · rw [ite_eq_left ht5]
    obtain ⟨hd1, fnE, revP1, revE, hna1, hhd1, _, _, hspEq, hspMem1, _⟩ :=
      liveExpr_appSpine hinv he
    have hspB := hSpineSmall fnE revE.reverse hspEq
    have hrevSmall : revE.length < 2 ^ 64 := by simpa [List.length_reverse] using hspB.1
    have hargsOk := (sfuw_denVOfHC_appSpine_parts revE (hspEq ▸ hlcE) (hspEq ▸ hcohE)).2.2
    have ⟨R1p, hR1p⟩ : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ R0) m := by
      rcases hm.1 with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩, _⟩
      exact ⟨_, by unfold lkTypeCheckerMem at hmem1; fperm hmem1⟩
    refine ⟨cfg.base.st, cfg.base.rt, R1p, hR1p, hd1, _, hspMem1, ?_⟩; dsimp only [lkCps]
    refine sfuw_unfoldCore_spec hMeta hm.1 hhd1 ⟨hSmall, hspB.2⟩ hBvr hPoly
      fun f H2 m2 hle12 hm2 hf => ?_
    dsimp only; by_cases hf0 : f = 0#64
    · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm2
      exact hQ 0#64 H2 m2 hle12 (by rw [ite_eq_left rfl]; exact .of_strict hm2)
        fun h => absurd rfl h
    · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm2
      obtain ⟨fE, hfLive, hlcF, hfSem⟩ := hf hf0
      have hfpRc0 : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) :=
        let h := liveFootprint_reach hnd0 hRlive0; ⟨h.2, h.1⟩
      have he2 : LiveExprIn H2 e eE := liveExprIn_mono_on hle12 (heapClosed_reach H _) heReach he
      have heReach2 : sfRcReach cfg H2 R e :=
        UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc0 hle12
          (fun _ hp => TwoZoneReach.root hp) e heReach
      exact sfuw_unfoldAppSpine_afterCore_spec hMeta hnd0 hRlive0 hm2 hle12 he2 heReach2
        hfLive hlcF hna1 hspEq hrevSmall hargsOk htr heT hfSem
        (fun nxt H' m' hle hm' hres => hQ nxt H' m' hle (.of_strict hm') hres)
  · rw [ite_eq_right ht5]
    have hsp0 := hSpineSmall eE [] (by rfl)
    exact sfuw_unfoldCore_spec hMeta hm.1 he ⟨hSmall, hsp0.2⟩ hBvr hPoly
      fun res H2 m2 hle12 hm2 hres => hQ res H2 m2 hle12 (.of_strict hm2) fun hr0 => by
        obtain ⟨rE, hrL, hlcR, hdef⟩ := hres hr0
        obtain ⟨r', hcohR, hrTr, hEq⟩ := hdef e' Aty htr heT
        exact ⟨r', ⟨rE, hrL, hlcR, hcohR, hrTr⟩, hEq⟩

end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCtxWf_unfoldDef_plain_sound
#assert_std3 sfCtxWf_unfoldDef_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictUnfold
