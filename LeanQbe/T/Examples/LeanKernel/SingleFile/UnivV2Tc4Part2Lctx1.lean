/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 9: Semantic LocalCtx Read & Validate Ops
(`SingleFile/UnivV2Tc4Part2Lctx1`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `v2Sem_lctxFindDeclFvar_spec` & `v2Sem_lctxFindDeclFvar_ok`: exact-RC + full 19-rule semantic
   `lk_lctx_find_decl_fvar` on `v2TcSemInvB` (via `liveVLCtxChainWfCastB_to_chainAt`), returning
   exact `vLCtxLookupFVar Δ.entries id = some e'`, `TrExprS`, `HasTypeCastB`, `u.eval v ≤ 8`,
   `HasTypeCastB ... ty' (.sort u)`, `lk_ctor_get(d, 3)` type cell, and `hdr.tag = 1#8` let value!
2. `v2Sem_lctxIsLetFvar_ok`: exact-RC `lk_lctx_is_let_fvar` on `v2TcSemInvB`.
3. `v2Sem_lctxWhnfFvar_ok`: exact-RC + full semantic `lk_lctx_whnf_fvar` on `v2TcSemInvB`,
   unfolding let-bound fvars into `LiveExprIn H' r valE ∧ lkExprLC valE ∧ TrExprS ... Δ valE e'`.
4. `v2Sem_lctxValidateFvars_ok`: exact-RC `lk_lctx_validate_fvars` on `v2TcSemInvB` (`m' = m`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.LocalCtxProofs
open TypeChecker.EngineProofs TypeChecker.EngineWpState TypeChecker.EngineWpState2
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64 liveNameIn_to_lkNameMemAt
  lkNameMemAt_det_of_wf lkNatPairCompat_of_liveHeapInv lkLctxIsLetFvarSpec lkLctxGetLetValueSpec
  lkLctxWhnfFvarSpec)
open UnivTcCicEnvWpState (liveExpr_ptr_props)
open UnivTcCicUnifiedWpBase (LiveVLCtxChainWfCastB)
open UnivTcCicUnifiedWpState (liveVLCtxChainWfCastB_to_chainAt)
open UnivTcFullCicBase (lkExprLC TrExprCohSub)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp)
open UnivTcDefEqDeltaWpBase (LkHeapExt liveExprIn_liveObjAtH LkLiveObjAtH)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcTotalTermBase (ObjVecTok)
open UnivTcTotalTermEnv (msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_full)
open UnivMpzBoundLePart2Bind (msReach_objVec_array64 msReach_lctxFindDeclFvar_spec)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv_algLctx)
open UnivV2Tc4DischargeInv
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Lctx1 leaked arch imports: {arch.toList}"

private theorem lctx1_chain_mask_rev {bud env lkenv lps v H head es}
    (h : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v (lkHeapMaskTwoZone H) head es) :
    LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v H head es := by
  induction es generalizing head with
  | nil => exact h
  | cons entry rest ih =>
    rcases entry with ⟨fv?, decl⟩
    cases decl with
    | vlam ty' =>
      rcases h with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
        hc, hdc, hi, hfid, hun, htyE, hfv, htyBvr, htyCoh, htyTr, hBu, htySort, hrest⟩
      exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
        lkTwoZoneCtor_mask_iff.mp hc, lkTwoZoneCtor_mask_iff.mp hdc,
        liveNatIn_mask_iff.mp hi, liveNameIn_mask_iff.mp hfid, liveNameIn_mask_iff.mp hun,
        liveExprIn_mask_iff.mp htyE, hfv, htyBvr, htyCoh, htyTr, hBu, htySort, ih hrest⟩
    | vlet ty' val' =>
      rcases h with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
        hc, hdc, hi, hfid, hun, htyE, hvalE, hfv, htyBvr, hvalBvr, htyCoh, hvalCoh, htyTr, hvalTr,
        hBu, htySort, hvalT, hrest⟩
      exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
        lkTwoZoneCtor_mask_iff.mp hc, lkTwoZoneCtor_mask_iff.mp hdc,
        liveNatIn_mask_iff.mp hi, liveNameIn_mask_iff.mp hfid, liveNameIn_mask_iff.mp hun,
        liveExprIn_mask_iff.mp htyE, liveExprIn_mask_iff.mp hvalE, hfv, htyBvr, hvalBvr, htyCoh,
        hvalCoh, htyTr, hvalTr, hBu, htySort, hvalT, ih hrest⟩

public section

/-- Core exact-RC + full 19-rule semantic `lkLctxFindDeclFvarSpec` over `v2TcSemInvB`! -/
theorem v2Sem_lctxFindDeclFvar_spec {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k e eE m} {Q : Post [i64]}
    (hcl : env.Closed)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ d,
      (d ≠ 0#64 → ∃ (id : LkName) (hdr : LeanObjHdr) (typ : BitVec 64) (tyE : LkExpr)
        (e' ty' : VExpr) (u : VLevel),
        eE = .fvar id ∧ isTaggedScalar d = false ∧
        (∃ R0, (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R0) m) ∧
        (∃ R0, (cell64 (d + 32#64) typ ⋆ R0) m) ∧
        LiveExprIn H typ tyE ∧ lkExprLC tyE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tyE ∧
        vLCtxLookupFVar Δ.entries id = some e' ∧
        TrExprS env cfg.lkenv lps Δ tyE ty' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' ty' ∧
        u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx ty' (.sort u) ∧
        (hdr.tag = 1#8 → ∃ (valp : BitVec 64) (valE : LkExpr),
          (∃ R0, (cell64 (d + 40#64) valp ⋆ R0) m) ∧ LiveExprIn H valp valE ∧
          lkExprLC valE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ valE ∧
          TrExprS env cfg.lkenv lps Δ valE e')) → Q (d, ()) m) :
    lkLctxFindDeclFvarSpec (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    _, _, hndV, _, hchSem, _, _, _, _⟩
  have hinvR : LkLiveHeapInv cfg.rt H_real m :=
    UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv hmem hcsSz
  have hinvSub : LkLiveHeapInv cfg.rt H_sub m :=
    UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hinvR hSub.1
  have hwfSub : LkHeapWf H_sub := lkHeapStrictSub_wf hSub hwf
  have heSub : LiveExprIn H_sub e eE := liveExprIn_mask_iff.mp (hH ▸ he)
  have heP := liveExpr_ptr_props heSub
  dsimp only [lkLctxFindDeclFvarSpec]
  have hnotBad : ¬ (cfg.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true) := by
    intro h; rcases h with h0 | h1 | h2
    · exact cfg.tc8Ne h0
    · exact heP.1 h1
    · rw [heP.2.1] at h2; cases h2
  rw [ite_eq_right hnotBad]
  cases eE with
  | fvar id =>
    rcases heSub with ⟨fidp, hc, hfid⟩
    obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinvSub hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hdr, _, by fperm hmE, ?_⟩
    rw [ite_eq_right (by rw [htag1]; decide)]
    obtain ⟨F1, hfidCell⟩ := liveCtor_field_cell64 hinvSub hc (i := 0) (by simp)
    refine ⟨fidp, F1, hfidCell, ?_⟩
    have hfidNe : fidp ≠ 0#64 := by
      cases id with
      | anonymous => rw [hfid]; decide
      | str _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
      | num _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
    dsimp only [lkLctxFindDeclSpec]
    rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hfidNe)]
    have hchSub := lctx1_chain_mask_rev hchSem
    obtain ⟨nds, hchainAt, _, hsem⟩ := liveVLCtxChainWfCastB_to_chainAt hinvSub hcl
      (fun h => False.elim h) hndV hchSub
    have hlcMem : ∃ Rctx,
        (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
      unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
    obtain ⟨Rctx, hRctx⟩ := hlcMem
    refine ⟨LiveNatIn H_sub, id, dyn.head, dyn.numIdx, cfg.pool, nds, Rctx,
      lkNatPairCompat_of_liveHeapInv hinvSub hSub.2.1, lkNameMemAt_det_of_wf hwfSub,
      liveNameIn_to_lkNameMemAt hinvSub hfid, hRctx, hchainAt, ?_⟩
    refine hQ (lkLctxChainLookup id.hash id nds) fun hne => ?_
    obtain ⟨dhdr, typ, tyE, e', ty', u, hdNs, hdHdr, hdTyp, htyLive, htyBvr, htyCoh, hlu,
      htyTr, heT, hBu, htySort, hlet⟩ := hsem id _ rfl hne
    exact ⟨id, dhdr, typ, tyE, e', ty', u, rfl, hdNs, hdHdr, hdTyp,
      hH ▸ liveExprIn_mask_iff.mpr htyLive, htyBvr, htyCoh [] (by simpa using hndV),
      hlu, htyTr, heT, hBu, htySort, fun ht1 =>
        let ⟨vp, vE, hmV, hvE, hvB, hvCoh, hvT⟩ := hlet ht1
        ⟨vp, vE, hmV, hH ▸ liveExprIn_mask_iff.mpr hvE, hvB,
          hvCoh [] (by simpa using hndV), hvT⟩⟩
  | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    have hct : ∃ tag objs sc, tag ≠ 1 ∧ LkTwoZoneCtor H_sub LkPersistMap.empty e tag objs sc := by
      first
      | (rcases heSub with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases heSub with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases heSub with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases heSub with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
    obtain ⟨tag, objs, sc, ht1, hc⟩ := hct
    obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinvSub hc
    have hne1 : hdr.tag ≠ 1#8 := fun h => ht1 (by rw [← htag, h]; rfl)
    exact ⟨hdr, _, by fperm hmE, by rw [ite_eq_left hne1]; exact hQ 0#64 fun h => absurd rfl h⟩

/-- Exact-RC + full 19-rule semantic `lk_lctx_find_decl_fvar` on `v2TcSemInvB`! -/
theorem v2Sem_lctxFindDeclFvar_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (hcl : env.Closed)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ d,
      (d ≠ 0#64 → ∃ (id : LkName) (hdr : LeanObjHdr) (typ : BitVec 64) (tyE : LkExpr)
        (e' ty' : VExpr) (u : VLevel),
        eE = .fvar id ∧ isTaggedScalar d = false ∧
        (∃ R0, (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R0) m) ∧
        (∃ R0, (cell64 (d + 32#64) typ ⋆ R0) m) ∧
        LiveExprIn H typ tyE ∧ lkExprLC tyE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ tyE ∧
        vLCtxLookupFVar Δ.entries id = some e' ∧
        TrExprS env cfg.lkenv lps Δ tyE ty' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' ty' ∧
        u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx ty' (.sort u)) → Q (d, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_find_decl_fvar" [i64, i64] [i64]
      (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hFindFvar _ _ _ _
    (v2Sem_lctxFindDeclFvar_spec hcl hm he fun d hd => hQ d fun hd0 =>
      let ⟨id, hdr, typ, tyE, e', ty', u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩ :=
        hd hd0
      ⟨id, hdr, typ, tyE, e', ty', u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩)

/-- Exact-RC `lk_lctx_is_let_fvar` on `v2TcSemInvB` (`m' = m`). -/
theorem v2Sem_lctxIsLetFvar_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hcl : env.Closed)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_is_let_fvar" [i64, i64] [i32]
      (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hIsLet
  dsimp only [lkLctxIsLetFvarSpec]
  refine v2Sem_lctxFindDeclFvar_spec hcl hm he fun d hd => ?_; dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]; exact hQ 0#32
  · rw [ite_eq_right hd0]
    obtain ⟨_, hdr, _, _, _, _, _, _, hdNs, ⟨Rh, hmH⟩, _⟩ := hd hd0
    dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
    exact ⟨hdr, Rh, hmH, hQ _⟩

/-- Exact-RC + full 19-rule semantic `lk_lctx_whnf_fvar` on `v2TcSemInvB`! -/
theorem v2Sem_lctxWhnfFvar_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (hcl : env.Closed)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → ∃ (id : LkName) (valE : LkExpr) (e' : VExpr),
        eE = .fvar id ∧ vLCtxLookupFVar Δ.entries id = some e' ∧
        LiveExprIn H' r valE ∧ lkExprLC valE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ valE ∧
        TrExprS env cfg.lkenv lps Δ valE e') →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_whnf_fvar" [i64, i64] [i64]
      (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hWhnfFvar
  dsimp only [lkLctxWhnfFvarSpec, lkLctxGetLetValueSpec]
  refine v2Sem_lctxFindDeclFvar_spec hcl hm he fun d hfd => ?_; dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]
    exact hQ 0#64 H m (LkHeapExt.refl H) (fun _ => by rw [ite_eq_left rfl]; exact hm)
      fun h => absurd rfl h
  · rw [ite_eq_right hd0]
    obtain ⟨id, hdr, _, _, e', _, _, rfl, hdNs, ⟨Rh, hmH⟩, _, _, _, _, hlu, _, _, _, _, hlet⟩ :=
      hfd hd0
    dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
    refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht1 : hdr.tag.setWidth 32 ≠ 1#32
    · rw [ite_eq_left ht1]
      exact hQ 0#64 H m (LkHeapExt.refl H) (fun _ => by rw [ite_eq_left rfl]; exact hm)
        fun h => absurd rfl h
    · rw [ite_eq_right ht1]
      have htag1 : hdr.tag = 1#8 := by
        have h := Decidable.of_not_not ht1
        have htn := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 32)] at htn
        exact BitVec.eq_of_toNat_eq htn
      obtain ⟨valp, valE, ⟨Rv, hmV⟩, hvalLive, hvalLC, hvalCoh, hvalTr⟩ := hlet htag1
      have hoff : d + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) = d + 40#64 := by
        rw [BitVec.add_assoc]; rfl
      refine ⟨valp, Rv, by rw [hoff]; exact hmV, ?_⟩; dsimp only
      by_cases hv0 : valp = 0#64
      · rw [ite_eq_left hv0]
        exact hQ 0#64 H m (LkHeapExt.refl H) (fun _ => by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
      · rw [ite_eq_right hv0]
        -- Call `v2Sem_inc_ok` directly on `valp` via `lkIncSpec`:
        rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
          ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
          hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive,
          hcsWf, hfl, herr0, _, _, _, hlen, hch, hlp, hng, hngIdx, hmem,
          hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
        let R_loc := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
        have hSt0 : LkAlgHeapInvLe cfg.M H_real (fun p => R_loc p + rcFull cfg.R_env R p) :=
          v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
        have hpayWf0 := v2Sem_twoZoneExt_payWf hmem
        have hvalSub : LiveExprIn H_sub valp valE := liveExprIn_mask_iff.mp (hH ▸ hvalLive)
        have hvalR : LkLiveObjAtH H_real valp :=
          liveExprIn_liveObjAtH (liveExprIn_mono (lkHeapStrictSub_le hSub) hvalSub)
        refine lkAlgLe_inc hSt0 hvalR hmem fun m' hle hRc' hm' => ?_
        have hEq : (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R valp) q) =
            rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) valp := by
          funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega
        have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN valp 1)
            (rcSupp (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) valp)) :=
          v2Sem_mpzOnReach_incAtN hSub hwf hpayWf0 hmpzLe (liveExprIn_liveObjAtH hvalSub)
        let H_sub' := lkHeapUnionReach H_sub (H_real.incAtN valp 1)
          (rcSupp (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) valp))
        have hSub' := lkHeapUnionReach_strictSub hSub hnd hRc'.1 hle hB'
        have hextH : LkHeapExt H (lkHeapMaskTwoZone H_sub') := by
          rw [hH]; exact lkHeapExt_mask (lkHeapUnionReach_ext hSub
            (UnivTcDefEqDeltaWpRc.lkHeapExt_of_incAtN H_real valp))
        exact hQ valp (lkHeapMaskTwoZone H_sub') m' hextH (fun hD' => by
          rw [ite_eq_right hv0]
          exact v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC
            hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3
            hsem4 hsem5 hsem6 hsem7 hsem8 hsem9 hle.to_on (hEq.symm ▸ hRc') (hEq.symm ▸ hSub') hm'
            hD')
          fun _ => ⟨id, valE, e', rfl, hlu, liveExprIn_mono hextH.1 hvalLive, hvalLC, hvalCoh,
            hvalTr⟩

/-- Exact-RC `lk_lctx_validate_fvars` on `v2TcSemInvB` (`m' = m`). -/
theorem v2Sem_lctxValidateFvars_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A_base F_base A F Δ k data sz cap capB ptrs m} {Q : Post [i32]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
      (cfg.tc + 8#64, sz, data, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algLctx Ψ).2.2.1
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  dsimp only [lkLctxValidateFvarsSpec]
  rw [ite_eq_right cfg.tc8Ne]
  by_cases hsz0 : sz = 0#64
  · rw [ite_eq_left hsz0]; exact hQ 1#32
  · rw [ite_eq_right hsz0]
    by_cases hd0 : data = 0#64
    · rw [ite_eq_left hd0]; exact hQ 0#32
    · rw [ite_eq_right hd0]
      obtain ⟨Rarr, hRarr⟩ := msReach_objVec_array64 htok hm0 hd0
      have hlen : ptrs.length = sz.toNat := htok.1.symm
      have hfit : ptrs.length * 8 < 2 ^ 64 := by
        have := htok.2.1; have := htok.2.2.1; omega
      refine ⟨ptrs, Rarr, hlen, hfit, hRarr, ?_⟩
      suffices ∀ (xs : List (BitVec 64)),
          (∀ p ∈ xs, ∃ eE, LiveExprIn H0 p eE) →
          lkLctxValidateFvarsList (cfg.tc + 8#64) xs m Q from
        this ptrs fun p hp =>
          let ⟨eE, he⟩ := hptrs p hp; ⟨eE, liveExprIn_mask_iff.mp (hH0 ▸ he)⟩
      intro xs; induction xs with
      | nil => intro _; exact hQ 1#32
      | cons a rest ih =>
        intro hall
        obtain ⟨aE, haE⟩ := hall a List.mem_cons_self
        dsimp only [lkLctxValidateFvarsList, lkCps]
        refine msReach_lctxFindDeclFvar_spec hm0 haE fun dp _ => ?_
        by_cases hdp : dp = 0#64
        · rw [ite_eq_left hdp]; exact hQ 0#32
        · rw [ite_eq_right hdp]
          exact ih fun q hq => hall q (List.mem_cons_of_mem _ hq)

end

#assert_std3 v2Sem_lctxFindDeclFvar_spec
#assert_std3 v2Sem_lctxFindDeclFvar_ok
#assert_std3 v2Sem_lctxIsLetFvar_ok
#assert_std3 v2Sem_lctxWhnfFvar_ok
#assert_std3 v2Sem_lctxValidateFvars_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1
