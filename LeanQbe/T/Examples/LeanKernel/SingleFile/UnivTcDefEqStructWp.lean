/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# First Half of `TcLowerDefEqInv` Backed by `UnivHeapDen` (`SingleFile/UnivTcDefEqStructWp`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-B Worker `SF-2c` completion of the
**FIRST HALF** (`8/13` fields, zero gap with `SF-2d`'s `5/13` fields) of
`TypeChecker/EngineWpFullCic3.TcLowerDefEqInv`:
- Re-exports `TcLowerDefEqStructPart`, `TcDefEqStructLower`, `tcLowerDefEqSf2cFields`,
  `tcLowerDefEqSf2dFields`, `tcLowerDefEq_partition_complete`, and Fields 3, 4, 5 (framed +
  verbatim unframed), and 7 from `UnivTcDefEqStructWpCore`, plus the concrete `UnivHeapDen` +
  compiled-C0 bridges (`mkTcDefEqStructLower_of_univHeap`), formal obstructions #4–#5, and
  constructive non-vacuity proofs from `UnivTcDefEqStructWpInst`.
- Proves Fields 6 (`eta_expand_iota_realizes`), 8 (`try_eta_struct_realizes` — BOTH the
  saturated zero-extra-hypothesis theorem `tryEtaStruct_saturated_realizes` AND the full
  obstruction-backed `tryEtaStruct_framed_realizes`), and 2 (`is_unit_like_loop_realizes`, with
  ZERO `r = x ∨ k' < k1` fuel strengthening on `lk_tc_whnf`, using `PiSpineBound` +
  `WhnfPiExposed`).
- Assembles all `8/8` `SF-2c` fields in `mkTcLowerDefEqStructPart` and genuinely instantiates
  `mkTcLowerDefEqStructPart_of_univHeapDen` via `mkTcDefEqStructLower_of_univHeap` (discharging
  Field 1 `denE_func` + 9 lower-layer extern fields from 8 compiled C0 specs on
  `LkLiveHeapInvCoreFramed`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructWp leaked arch imports: {arch.toList}"

local macro "ecallS" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

private theorem lkExprLC_foldl_fvars {e : LkExpr} (hlc : lkExprLC e) :
    ∀ (fids : List LkName), lkExprLC ((fids.map LkExpr.fvar).foldl .app e) := by
  intro fids; induction fids generalizing e with
  | nil => exact hlc
  | cons fid rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (by dsimp only [lkExprLC, LkExpr.structLooseBVarRange] at hlc ⊢; rw [hlc]; rfl)

private theorem objVecFrame_fit {frBase fr : TcFrame} {d cap : BitVec 64} {xs : List (BitVec 64)}
    (hof : objVecFrame frBase d cap xs fr) : 8 * xs.length < 2 ^ 64 := by
  dsimp only [objVecFrame] at hof
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0] at hof; rcases hof with ⟨rfl, _, _⟩; decide
  · rw [ite_eq_right hd0] at hof; rcases hof with ⟨_, capB, h1, h2, h3, _⟩; omega

private theorem liveObj_of_fvar_vec {env lkenv tc rt st pool envP inv den sden Γext}
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {ptrs : List (BitVec 64)} {fids : List LkName} (hlen : ptrs.length = fids.length)
    (hden : ∀ (j : Nat) (hj : j < ptrs.length), den.expr ptrs[j] (.fvar (fids[j]'(by omega)))) :
    ∀ p ∈ ptrs, sden.liveObj p := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  exact hl.liveObj_of_expr _ _ (hden j hj)

public section

/-! ### Field 6 (`eta_expand_iota_realizes`) -/

/-- **Field 6 (`etaExpandIota_framed_realizes`):** walks `leanTcEtaExpandIotaReduceRecSpec` /
`leanTcEtaRecBody` / `leanTcEtaRecLoop` / `leanTcEtaRecClean` (`EngineWpDefEq.lean:1427-1527`),
tracking exact `VLCtxPushFVars` for `lk_lctx_mk_lambda` and proving backward $\eta$-closure over
`VExpr.lams` via `vExpr_eta_step` + `vExpr_apps_bvars_step`! -/
theorem etaExpandIota_framed_realizes {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k Δ lps e e' A m Q} (hinv : inv fr Δ lps k m)
    (hde : denVOfLc env lkenv lps den.expr Δ e e') (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hInfer : ∀ {fr' Δ' x xE m' Q'}, inv fr' Δ' lps k m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ' true xE →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ' xE r ∧
          ∀ rE, den.expr r rE → lkExprLC rE) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnf : ∀ {fr' Δ' x x' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' T →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOfLc env lkenv lps den.expr Δ' r r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hRec : ∀ {fr' Δ' x x' T cr' cp' m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' T →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOfLc env lkenv lps den.expr Δ' r r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_inductive_reduce_rec" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok hv r err m', inv fr Δ lps k m' →
      (ok = true → hv = true → ∃ r', denVOfLc env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    leanTcEtaExpandIotaReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hde with ⟨eE, hdE, hlcE, htrE⟩
  dsimp only [leanTcEtaExpandIotaReduceRecSpec]
  obtain ⟨⟨Rst, hst⟩, _⟩ := hl.inv_ptrs fr Δ lps k m hinv
  refine ⟨st, Rst, hst, ?_⟩
  refine fCollectAppArgs hext hl hinv hdE
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine fFail hext hl hm1 fun ec m2 hm2 => ?_
      ecallS hext hl.u64VecFree_ok fr fr Δ lps k 0#64 [] m2 _
        (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm2 fun m3 hm3 =>
          hQ false false 0#64 ec m3 hm3 fun hc => by cases hc)
    fun sData sSz sFn sFnE sArgEs sPtrs fr1 m1 hsFn0 _ _ hdSFn _ _ _ _ hufS hm1 => ?_
  rw [ite_eq_right hsFn0]
  have hFreeS : ∀ res m', inv fr1 Δ lps k m' →
      (res.1 = true → res.2.1 = true → ∃ r', denVOfLc env lkenv lps den.expr Δ res.2.2.1 r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m'' => Q res m'') m' := by
    intro ⟨ok, hv, r, err, ⟨⟩⟩ m' hm' hres
    ecallS hext hl.u64VecFree_ok fr fr1 Δ lps k sData sPtrs m' _ hufS hm' fun m2' hm2' =>
      hQ ok hv r err m2' hm2' hres
  ecallS hext hl.tag_expr_ok fr1 Δ lps k sFn sFnE m1 _ hm1 hdSFn fun m2 hm2 => ?_; dsimp only
  by_cases hft : lkExprCtorTag sFnE ≠ 4#32
  · rw [ite_eq_left hft]; exact hFreeS _ m2 hm2 fun _ hc => by cases hc
  rw [ite_eq_right hft]
  have hsC : ∃ fnNmN ls, sFnE = .const fnNmN ls := by
    cases sFnE <;> simp [lkExprCtorTag] at hft; exact ⟨_, _, rfl⟩
  obtain ⟨fnNmN, ls, rfl⟩ := hsC
  ecallS hext hl.ctorGet_ok fr1 Δ lps k sFn (.const fnNmN ls) 0#32 m2 _ hm2 hdSFn (Or.inl rfl)
    fun fnNm m3 hm3 _ _ _ _ _ _ _ _ hfnNm _ => ?_
  refine fTcFindCinfo hext hl hm3 (hfnNm rfl _ _ rfl) fun ci m4 hm4 hci => ?_
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact fFail hext hl hm4 fun ec m5 hm5 => hFreeS _ m5 hm5 fun hc => by cases hc
  rw [ite_eq_right hci0]
  obtain ⟨cval, _, hsdCi⟩ := hci hci0
  ecallS hext hl.cinfoIsRec_ok fr1 Δ lps k ci cval m4 _ hm4 hsdCi fun isRec m5 hm5 hisRec => ?_
  dsimp only
  by_cases hrec0 : isRec = 0#32
  · rw [ite_eq_left hrec0]; exact hFreeS _ m5 hm5 fun _ hc => by cases hc
  rw [ite_eq_right hrec0]
  obtain ⟨rvV, rfl⟩ := hisRec.mp hrec0
  ecallS hext hl.cinfoVal_ok fr1 Δ lps k ci (.recInfo rvV) m5 _ hm5 hsdCi
    fun rv m6 hm6 _ _ hrv => ?_
  have hsdRv := hrv rvV rfl
  ecallS hext hl.recMajIdx_ok fr1 Δ lps k rv rvV m6 _ hm6 hsdRv fun majIdx m7 hm7 => ?_; dsimp only
  by_cases hbad : majIdx.ult sSz = true ∨ majIdx = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hbad]; exact hFreeS _ m7 hm7 fun _ hc => by cases hc
  rw [ite_eq_right hbad]
  have hBody : ∀ mB, inv fr1 Δ lps k mB →
      leanTcEtaRecBody Γc rt tc st e sData sSz majIdx Q mB := by
    intro mB hmB; dsimp only [leanTcEtaRecBody]
    have hwf0 := hl.inv_ctx_wf fr1 Δ lps k mB hmB
    refine cCall_intro (hInfer hmB hdE hlcE (fun _ => ⟨e', A, htrE, heT⟩)
      fun rawTy0 m8 hm8 hinf => ?_)
    refine fAdoptTcRes hext hl hm8
      (fun h0 => let ⟨⟨_, _, _, _, hd, _⟩, _⟩ := hinf h0; hl.liveObj_of_expr _ _ hd)
      (fun ec m9 hm9 => hFreeS _ m9 hm9 fun hc => by cases hc) fun hty0 => ?_
    obtain ⟨⟨ty0E, e0', ty0', u0, hdTy0, _, htrE0, htrTy0, he0T, hty0Sort⟩, hlcTy0⟩ := hinf hty0
    have heTy0 : env.HasType lps.length Δ.toVCtx e' ty0' :=
      (hm.tr_defeq hwf0 hdE htrE0 htrE he0T).refl_r
    refine cCall_intro (hWhnf hm8 ⟨ty0E, hdTy0, hlcTy0 ty0E hdTy0, htrTy0⟩ hty0Sort
      fun rawTy m9 hm9 hwh => ?_)
    refine fAdoptTcRes hext hl hm9
      (fun h0 => let ⟨_, ⟨_, hd, _, _⟩, _⟩ := hwh h0; hl.liveObj_of_expr _ _ hd)
      (fun ec m10 hm10 => by
        ecallS hext hl.dec_ok fr1 Δ lps k rawTy0 m10 _ hm10 (hl.liveObj_of_expr _ _ hdTy0)
          fun _ m11 hm11 => hFreeS _ m11 hm11 fun hc => by cases hc) fun hty => ?_
    obtain ⟨sTy0', ⟨sTy0E, hdSTy0, hlcSTy0, htrSTy0⟩, hwh0⟩ := hwh hty
    obtain ⟨sh, sn, Rl, hshLive, hml, hrest⟩ := hl.inv_lctx_save fr1 Δ lps k m9 hm9
    refine ⟨sh, sn, Rl, hml, ?_⟩
    ecallS hext hl.inc_ok fr1 Δ lps k sh m9 _ hm9 hshLive fun m10 hm10 => ?_
    let nExps : BitVec 64 := (majIdx - sSz) + 1#64
    have hClean : ∀ stC fd fs cap ptrs frC ΔC res m',
        sden.liveObj stC → (∀ p ∈ ptrs, sden.liveObj p) →
        objVecFrame fr1 fd cap ptrs frC → fs.toNat = ptrs.length → inv frC ΔC lps k m' →
        (res.1 = true → res.2.1 = true → ∃ r', denVOfLc env lkenv lps den.expr Δ res.2.2.1 r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) →
        leanTcEtaRecClean Γc rt tc sh sn sData rawTy0 stC fd fs Q res m' := by
      intro stC fd fs cap ptrs frC ΔC ⟨ok, hv, r, err, ⟨⟩⟩ m' hstLive hptrsLive hof hfs hm' hres
      dsimp only [leanTcEtaRecClean]
      ecallS hext hl.objVecFree_ok fr1 frC ΔC lps k fd cap fs ptrs m' _ hof hfs hptrsLive hm'
        fun m1' hm1' => fScopedLctxExit hext hl hrest hm1' fun m2' hm2' => by
          ecallS hext hl.dec_ok fr1 Δ lps k stC m2' _ hm2' hstLive fun _ m3' hm3' => ?_
          ecallS hext hl.dec_ok fr1 Δ lps k rawTy0 m3' _ hm3' (hl.liveObj_of_expr _ _ hdTy0)
            fun _ m4' hm4' => hFreeS (ok, hv, r, err, ()) m4' hm4' hres
    have hloop : ∀ (rem : Nat) (sType fvData fvSz fvCap i : BitVec 64)
        (ptrs : List (BitVec 64)) (fids : List LkName) (doms : List VExpr)
        (frC : TcFrame) (ΔC : VLCtx) (sTypeE : LkExpr) (sType' : VExpr) (wC : VLevel) (mC : Mem 64),
        i.toNat + rem = nExps.toNat →
        objVecFrame fr1 fvData fvCap ptrs frC → fvSz.toNat = ptrs.length →
        ptrs.length = i.toNat → ∀ (hlen : ptrs.length = fids.length),
        (∀ (j : Nat) (hj : j < ptrs.length), den.expr ptrs[j] (.fvar (fids[j]'(by omega)))) →
        VLCtxPushFVars Δ fids doms ΔC → inv frC ΔC lps k mC →
        den.expr sType sTypeE → lkExprLC sTypeE → TrExprS env lkenv lps ΔC sTypeE sType' →
        env.HasType lps.length ΔC.toVCtx sType' (.sort wC) →
        TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app eE)
          (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) →
        env.HasType lps.length ΔC.toVCtx
          (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) sType' →
        (∀ r', env.IsDefEq lps.length ΔC.toVCtx
            (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) r' sType' →
          env.IsDefEq lps.length Δ.toVCtx e' (VExpr.lams doms r') A) →
        leanTcEtaRecLoop Γc rt tc st e sh sn sData rawTy0 nExps Q (rem + 1)
          sType fvData fvSz fvCap i mC := by
      intro rem; induction rem with
      | zero =>
        intro sType fvData fvSz fvCap i ptrs fids doms frC ΔC sTypeE sType' _ mC hrem hof hfs hpi
          hlen hdenF hpush hmC hdST _ _ _ htrApp hAppT kBack
        have hstLive := hl.liveObj_of_expr _ _ hdST
        have hptrsLive := liveObj_of_fvar_vec hl hlen hdenF
        dsimp only [leanTcEtaRecLoop]
        have hge : i.ult nExps = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
        rw [ite_eq_right (by rw [hge]; decide)]
        ecallS hext hl.inc_ok frC ΔC lps k e mC _ hmC (hl.liveObj_of_expr _ _ hdE)
          fun m1' hm1' => ?_
        have hlenM : ptrs.length = (fids.map LkExpr.fvar).length := by simp [hlen]
        have hdenM : ∀ (j : Nat) (hj : j < ptrs.length),
            den.expr ptrs[j] ((fids.map LkExpr.fvar)[j]'(by omega)) := fun j hj => by
          simpa only [List.getElem_map] using hdenF j hj
        ecallS hext hl.mkAppSlice_ok fr1 frC ΔC lps k e eE fvData fvCap fvSz ptrs
          (fids.map LkExpr.fvar) m1' _ hof hm1' hdE hfs hlenM hdenM fun appRaw m2' hm2' happ => ?_
        refine fAdoptExpr hext hl hm2'
          (fun ec m3' hm3' => hClean sType fvData fvSz fvCap ptrs frC ΔC _ m3' hstLive hptrsLive
            hof hfs hm3' fun hc => by cases hc) fun happ0 => ?_
        have happLive := hl.liveObj_of_expr _ _ (happ happ0)
        refine cCall_intro (hRec hm2' ⟨_, happ happ0, lkExprLC_foldl_fvars hlcE fids, htrApp⟩
          hAppT fun recRaw m3' hm3' hrec => ?_)
        refine fAdoptTcOptRes hext hl hm3'
          (fun h0 => let ⟨_, ⟨_, hd, _, _⟩, _⟩ := hrec h0; hl.liveObj_of_expr _ _ hd)
          (fun ec m4' hm4' => by
            ecallS hext hl.dec_ok frC ΔC lps k appRaw m4' _ hm4' happLive fun _ m5' hm5' =>
              hClean sType fvData fvSz fvCap ptrs frC ΔC _ m5' hstLive hptrsLive hof hfs hm5'
                fun hc => by cases hc)
          (by
            ecallS hext hl.dec_ok frC ΔC lps k appRaw m3' _ hm3' happLive fun _ m4' hm4' =>
              hClean sType fvData fvSz fvCap ptrs frC ΔC _ m4' hstLive hptrsLive hof hfs hm4'
                fun _ hc => by cases hc)
          fun hrec0 => ?_
        obtain ⟨r', ⟨rE, hdrE, hlcR, htrR⟩, hrecEq⟩ := hrec hrec0
        have hrecLive := hl.liveObj_of_expr _ _ hdrE
        dsimp only [mTcLctxMkLambda]
        ecallS hext hl.lctxMkLambda_ok fr1 frC Δ ΔC lps k fvSz fvData fvCap ptrs fids doms recRaw
          rE r' m3' _ hof hm3' hfs hlen hdenF hpush hdrE hlcR htrR fun lam m4' hm4' hlam => ?_
        dsimp only; by_cases hlam0 : lam = 0#64
        · rw [ite_eq_left hlam0]
          ecallS hext hl.lctxValidateFvars_ok fr1 frC ΔC lps k fvSz fvData fvCap ptrs m4' _ hof hfs
            hm4' fun ok m5' hm5' => ?_; dsimp only
          by_cases hok0 : ok = 0#32
          · rw [ite_eq_left hok0]
            refine fFail hext hl hm5' fun ec m6' hm6' => ?_
            ecallS hext hl.dec_ok frC ΔC lps k recRaw m6' _ hm6' hrecLive fun _ m7' hm7' => ?_
            ecallS hext hl.dec_ok frC ΔC lps k appRaw m7' _ hm7' happLive fun _ m8' hm8' =>
              hClean sType fvData fvSz fvCap ptrs frC ΔC _ m8' hstLive hptrsLive hof hfs hm8'
                fun hc => by cases hc
          · rw [ite_eq_right hok0]
            refine fFail hext hl hm5' fun ec m6' hm6' => ?_
            ecallS hext hl.dec_ok frC ΔC lps k recRaw m6' _ hm6' hrecLive fun _ m7' hm7' => ?_
            ecallS hext hl.dec_ok frC ΔC lps k appRaw m7' _ hm7' happLive fun _ m8' hm8' =>
              hClean sType fvData fvSz fvCap ptrs frC ΔC _ m8' hstLive hptrsLive hof hfs hm8'
                fun hc => by cases hc
        · rw [ite_eq_right hlam0]
          ecallS hext hl.dec_ok frC ΔC lps k recRaw m4' _ hm4' hrecLive fun _ m5' hm5' => ?_
          ecallS hext hl.dec_ok frC ΔC lps k appRaw m5' _ hm5' happLive fun _ m6' hm6' =>
            hClean sType fvData fvSz fvCap ptrs frC ΔC (true, true, lam, 0#32, ()) m6' hstLive
              hptrsLive hof hfs hm6' fun _ _ => ⟨VExpr.lams doms r', hlam hlam0, kBack r' hrecEq⟩
      | succ rem' ih =>
        intro sType fvData fvSz fvCap i ptrs fids doms frC ΔC sTypeE sType' _ mC hrem hof hfs hpi
          hlen hdenF hpush hmC hdST hlcST htrST hSTSort htrApp hAppT kBack
        have hstLive := hl.liveObj_of_expr _ _ hdST
        have hptrsLive := liveObj_of_fvar_vec hl hlen hdenF
        dsimp only [leanTcEtaRecLoop]
        have hlt : i.ult nExps = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
        rw [ite_eq_left hlt]
        ecallS hext hl.tag_expr_ok frC ΔC lps k sType sTypeE mC _ hmC hdST fun m1' hm1' => ?_
        dsimp only; by_cases hpi7 : lkExprCtorTag sTypeE ≠ 7#32
        · rw [ite_eq_left hpi7]
          exact hClean sType fvData fvSz fvCap ptrs frC ΔC _ m1' hstLive hptrsLive hof hfs hm1'
            fun _ hc => by cases hc
        rw [ite_eq_right hpi7]
        have hsPi : ∃ bnE bdE bbE biE, sTypeE = .forallE bnE bdE bbE biE := by
          cases sTypeE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hsPi
        cases htrST with | @forallE _ _ _ _ _ domV codV htrBd htrBb =>
        have hwfC := hl.inv_ctx_wf frC ΔC lps k m1' hm1'
        obtain ⟨uD, wCod, hDomT, hCodT⟩ := hm.forallE_inv hwfC hSTSort
        obtain ⟨hlcBd, hbvBb0⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcST; exact hlcST)
        have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
        ecallS hext hl.ctorGet_ok frC ΔC lps k sType _ 0#32 m1' _ hm1' hdST (Or.inl rfl)
          fun bn m2' hm2' _ _ _ _ _ hbn _ _ _ _ => ?_
        ecallS hext hl.ctorGet_ok frC ΔC lps k sType _ 1#32 m2' _ hm2' hdST (Or.inr (Or.inl rfl))
          fun bd m3' hm3' _ _ _ _ _ _ hbd _ _ _ => ?_
        ecallS hext hl.binderInfo_ok frC ΔC lps k sType _ m3' _ hm3' hdST trivial
          fun bi m4' hm4' _ _ => ?_
        ecallS hext hl.mkCdeclFresh_ok frC ΔC lps k bn bnE bd bi bdE domV uD m4' _ hm4'
          (hbn rfl _ _ _ _ rfl) (hbd rfl _ _ _ _ rfl) hlcBd htrBd hDomT fun fvRaw m5' hfv => ?_
        rcases hfv with ⟨rfl, hm5'⟩ | ⟨hfv0, fid, hfresh, hdenFv, hm5'⟩
        · refine fAdoptExpr hext hl hm5'
            (fun ec mE hmE => hClean sType fvData fvSz fvCap ptrs frC ΔC _ mE hstLive hptrsLive
              hof hfs hmE fun hc => by cases hc) fun hc => absurd rfl hc
        · let ΔNext := ΔC.pushLam (some fid) domV
          have hfvLive := hl.liveObj_of_expr _ _ hdenFv
          have hptrsLive' : ∀ p ∈ ptrs ++ [fvRaw], sden.liveObj p := by
            intro p hp; rcases List.mem_append.mp hp with h1 | h2
            · exact hptrsLive p h1
            · rw [List.mem_singleton.mp h2]; exact hfvLive
          refine fAdoptExpr hext hl hm5'
            (fun ec mE hmE => hClean sType fvData fvSz fvCap ptrs frC ΔNext _ mE hstLive hptrsLive
              hof hfs hmE fun hc => by cases hc) fun _ => ?_
          refine fObjVecPush hext hl hof hfs hfvLive hm5'
            (fun fd' fs' fc' fr' mP hof' hfs' hmP => by
              rw [ite_eq_left rfl]
              exact fFail hext hl hmP fun ec mP1 hmP1 =>
                hClean sType fd' fs' fc' ptrs fr' ΔNext _ mP1 hstLive hptrsLive hof' hfs' hmP1
                  fun hc => by cases hc)
            fun fd' fs' fc' fr' mP hof' hfs' hmP => ?_
          rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          ecallS hext hl.ctorGet_ok fr' ΔNext lps k sType _ 2#32 mP _ hmP hdST (Or.inr (Or.inr rfl))
            fun bb mP1 hmP1 _ _ _ _ _ _ _ hbb _ _ => ?_
          have hfitP := objVecFrame_fit hof'
          have hfsSub : (fs' - 1#64).toNat = ptrs.length := by
            rw [BitVec.toNat_sub, hfs', show (1#64 : BitVec 64).toNat = 1 from rfl]
            have : ptrs.length + 1 < 2 ^ 64 := by simp at hfitP; omega
            omega
          refine fRd64FromObjVec hl hof' hmP1 (by simp [hfsSub]) hfitP ?_
          have hlastFv : (ptrs ++ [fvRaw])[(fs' - 1#64).toNat]'(by simp [hfsSub]) = fvRaw := by
            simp [hfsSub]
          rw [hlastFv]
          ecallS hext hl.inst1_ok fr' ΔNext lps k bb fvRaw bbE (.fvar fid) mP1 _ hmP1
            (hbb rfl _ _ _ _ rfl) hdenFv fun instRaw mP2 hmP2 hinst => ?_
          refine fAdoptExpr hext hl hmP2
            (fun ec mE hmE => hClean sType fd' fs' fc' (ptrs ++ [fvRaw]) fr' ΔNext _ mE hstLive
              hptrsLive' hof' (by simp [hfs']) hmE fun hc => by cases hc) fun hinst0 => ?_
          have hinstLive := hl.liveObj_of_expr _ _ (hinst hinst0)
          have htrInst := trExprS_open_fvar hfresh hbvBb htrBb
          have hlcInst : lkExprLC (bbE.instantiatePure 0 [.fvar fid] false) :=
            Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb)
          refine cCall_intro (hWhnf hmP2 ⟨_, hinst hinst0, hlcInst, htrInst⟩ hCodT
            fun nxtRaw mP3 hmP3 hwhN => ?_)
          refine fAdoptTcRes hext hl hmP3
            (fun h0 => let ⟨_, ⟨_, hd, _, _⟩, _⟩ := hwhN h0; hl.liveObj_of_expr _ _ hd)
            (fun ec mE hmE => by
              ecallS hext hl.dec_ok fr' ΔNext lps k instRaw mE _ hmE hinstLive fun _ mE1 hmE1 =>
                hClean sType fd' fs' fc' (ptrs ++ [fvRaw]) fr' ΔNext _ mE1 hstLive hptrsLive' hof'
                  (by simp [hfs']) hmE1 fun hc => by cases hc) fun hnxt0 => ?_
          obtain ⟨nxt', ⟨nxtE, hdNxt, hlcNxt, htrNxt⟩, hwhEq⟩ := hwhN hnxt0
          ecallS hext hl.dec_ok fr' ΔNext lps k sType mP3 _ hmP3 hstLive fun _ mP4 hmP4 => ?_
          ecallS hext hl.dec_ok fr' ΔNext lps k instRaw mP4 _ hmP4 hinstLive fun _ mP5 hmP5 => ?_
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hlen' : (ptrs ++ [fvRaw]).length = (fids ++ [fid]).length := by simp [hlen]
          have hdenF' : ∀ (j : Nat) (hj : j < (ptrs ++ [fvRaw]).length),
              den.expr (ptrs ++ [fvRaw])[j] (.fvar ((fids ++ [fid])[j]'(by omega))) := by
            intro j hj
            have hle : j < ptrs.length ∨ j = ptrs.length := by simp at hj; omega
            rcases hle with hlt' | rfl
            · rw [List.getElem_append_left hlt', List.getElem_append_left (by omega)]
              exact hdenF j hlt'
            · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              have h2 : (fids ++ [fid])[ptrs.length]'(by omega) = fid := by
                simp only [hlen, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem_cons_zero]
              rw [h2]; exact hdenFv
          have htrAppN :
              TrExprS env lkenv lps ΔNext (((fids ++ [fid]).map LkExpr.fvar).foldl .app eE)
              (VExpr.apps (e'.liftN (i + 1#64).toNat 0) (VExpr.bvars (i + 1#64).toNat 0)) := by
            rw [hi1, ← vExpr_apps_bvars_step e' i.toNat]
            simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact .app (trExprS_pushLam_of_lc hm.closed (lkExprLC_foldl_fvars hlcE fids)
              (fun _ h => Option.some.inj h ▸ hfresh) htrApp)
              (.fvar (by simp [ΔNext, VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]))
          have hAppTN : env.HasType lps.length ΔNext.toVCtx
              (VExpr.apps (e'.liftN (i + 1#64).toNat 0) (VExpr.bvars (i + 1#64).toNat 0)) nxt' := by
            rw [hi1, ← vExpr_apps_bvars_step e' i.toNat]
            exact .defeq hwhEq (vExpr_app_bvar0_hasType hm.closed hAppT)
          exact ih nxtRaw fd' fs' fc' (i + 1#64) (ptrs ++ [fvRaw]) (fids ++ [fid]) (doms ++ [domV])
            fr' ΔNext nxtE nxt' wCod mP5 (by omega) hof' (by simp [hfs']) (by simp [hi1, hpi])
            hlen' hdenF' (.snoc hpush hfresh) hmP5 hdNxt hlcNxt
            htrNxt hwhEq.refl_r htrAppN hAppTN fun r' hr' => by
              rw [hi1, ← vExpr_apps_bvars_step e' i.toNat] at hr'
              rw [VExpr.lams_append]
              exact kBack (.lam domV r') (vExpr_eta_step hAppT hDomT (.defeq hwhEq.symm hr'))
    exact ⟨nExps.toNat + 1, hloop nExps.toNat rawTy 0#64 0#64 0#64 0#64 [] [] [] fr1 Δ sTy0E sTy0'
      u0 m10 (by simp) (by dsimp [objVecFrame]; exact ⟨rfl, rfl, rfl⟩) rfl rfl rfl
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) .nil hm10 hdSTy0 hlcSTy0 htrSTy0 hwh0.refl_r
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using htrE)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using (.defeq hwh0 heTy0))
      fun r' hr' => by
        simpa [VExpr.lams] using hm.defeq_cast_v hwf0
          (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using hr') heT⟩
  ecallS hext hl.recIsK_ok fr1 Δ lps k rv rvV m7 _ hm7 hsdRv fun isK m8 hm8 => ?_; dsimp only
  by_cases hik : isK ≠ 0#32
  · rw [ite_eq_left hik]; exact hBody m8 hm8
  rw [ite_eq_right hik]
  ecallS hext hl.recMajInd_ok fr1 Δ lps k rv rvV m8 _ hm8 hsdRv
    fun majInd m9 hm9 ⟨majNmN, hmajNm⟩ => ?_
  refine fTcHasEta hext hl hm9 hmajNm
    (fun ec m10 hm10 => hFreeS _ m10 hm10 fun hc => by cases hc) fun hasE m10 hm10 _ => ?_
  cases hasE
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFreeS _ m10 hm10 fun _ hc => by cases hc
  · simp only [↓reduceIte]; exact hBody m10 hm10

/-! ### Field 8 (`try_eta_struct_realizes` — Saturated & Full Obstruction-Backed) -/

private theorem tryEtaStruct_post_framed {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k lps sh sn indNm nparams rawTt sTyC ownT ownS} {Δ ΔC : VLCtx}
    {ctorNmN : LkName} {cvV : LkConstructorVal} {ls : List LkLevel}
    {ownTE ownSE : LkExpr} {allArgs : List LkExpr} {t' s' A ownT' ownS' sTy' : VExpr}
    {m' : Mem 64} {Q : Post tExpB}
    (hfindS : lkenv.find? ctorNmN = some (.ctorInfo cvV))
    (hIndEta : ∃ iv, lkenv.find? cvV.induct = some (.inductInfo iv) ∧ iv.hasEta = true)
    (hindNm : den.name indNm cvV.induct) (hnpEq : nparams.toNat = cvV.numParams)
    (hClean : ∀ sTy0 oT oS Δ0 res m0,
      sden.liveObj sTy0 → sden.liveObj oT → sden.liveObj oS → inv fr Δ0 lps k m0 →
      (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      leanTcEtaStructClean Γc rt tc sh sn rawTt sTy0 oT oS Q res m0)
    (hDefEq : ∀ {fr' Δ' a b a' b' T m0 Q'}, inv fr' Δ' lps k m0 →
      denVOfLc env lkenv lps den.expr Δ' a a' → denVOfLc env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m0 Q' (fun _ _ _ _ => False))
    (hsTyL : sden.liveObj sTyC) (hm' : inv fr ΔC lps k m')
    (hdOT : den.expr ownT ownTE) (hlcOT : lkExprLC ownTE)
    (htrOT : TrExprS env lkenv lps ΔC ownTE ownT')
    (hdOS : den.expr ownS ownSE) (hlcOS : lkExprLC ownSE)
    (htrOS : TrExprS env lkenv lps ΔC ownSE ownS')
    (hOSApp : ownSE = allArgs.foldl .app (.const ctorNmN ls))
    (hAllLen : allArgs.length = cvV.numParams + cvV.numFields)
    (hOTT : env.HasType lps.length ΔC.toVCtx ownT' sTy')
    (hOST : env.HasType lps.length ΔC.toVCtx ownS' sTy')
    (kBack : env.IsDefEq lps.length ΔC.toVCtx ownT' ownS' sTy' →
      env.IsDefEq lps.length Δ.toVCtx t' s' A) :
    leanTcEtaStructPost Γc rt tc sh sn indNm nparams rawTt sTyC ownT ownS Q m' := by
  have hownTL := hl.liveObj_of_expr _ _ hdOT
  have hownSL := hl.liveObj_of_expr _ _ hdOS
  dsimp only [leanTcEtaStructPost]
  refine fCollectAppArgs hext hl hm' hdOS
    (fun m1' hm1' => by
      rw [ite_eq_left rfl]
      refine fFail hext hl hm1' fun ec m2' hm2' => ?_
      ecallS hext hl.u64VecFree_ok fr fr ΔC lps k 0#64 [] m2' _
        (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm2' fun m3' hm3' =>
          hClean sTyC ownT ownS ΔC _ m3' hsTyL hownTL hownSL hm3' fun hc => by cases hc)
    fun sData sSz sHd sHdE argEs sPtrs fr1 m1' hsHd0 hOSApp2 hnoAppH _ hsSzLen hsPtrsLen hfitS
      hsPtrsDen hufS hm1' => ?_
  rw [ite_eq_right hsHd0]
  have hCleanP : ∀ res m'', inv fr1 ΔC lps k m'' →
      (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
        (leanTcEtaStructClean Γc rt tc sh sn rawTt sTyC ownT ownS Q res) m'' := by
    intro res m'' hm'' hres
    ecallS hext hl.u64VecFree_ok fr fr1 ΔC lps k sData sPtrs m'' _ hufS hm'' fun m2'' hm2'' =>
      hClean sTyC ownT ownS ΔC res m2'' hsTyL hownTL hownSL hm2'' hres
  have hnoC : ∀ x y, LkExpr.const ctorNmN ls ≠ .app x y := fun _ _ h => by cases h
  obtain ⟨_, hArgEq⟩ := foldl_app_unique hnoC hnoAppH (hOSApp.symm.trans hOSApp2)
  subst hArgEq
  let params := allArgs.take cvV.numParams
  let fields := allArgs.drop cvV.numParams
  have hSplit : allArgs = params ++ fields := (List.take_append_drop cvV.numParams allArgs).symm
  have hPLen : params.length = cvV.numParams := by simp [params]; omega
  have hFLen : fields.length = cvV.numFields := by simp [fields]; omega
  have hwfC := hl.inv_ctx_wf fr1 ΔC lps k m1' hm1'
  have hOSAppS : ownSE = (params ++ fields).foldl .app (.const ctorNmN ls) := by
    rw [← hSplit]; exact hOSApp
  obtain ⟨_, hlcAll⟩ := lkExprLC_foldl_app (hOSApp ▸ hlcOS)
  obtain ⟨sFn', argVs, hVLen, hAppsEq, _, htrArgs⟩ := trExprS_foldl_app_inv (hOSApp ▸ htrOS)
  obtain ⟨_, hArgTypes⟩ := apps_hasType_inv hm hwfC (hAppsEq ▸ hOST)
  have hfloop : ∀ (rem : Nat) (i : BitVec 64) (mF : Mem 64)
      (_ : nparams.toNat ≤ i.toNat) (hi : i.toNat + rem = sSz.toNat), inv fr1 ΔC lps k mF →
      (∀ (j : Nat) (hj : j < i.toNat - nparams.toNat),
        ∃ pr' f' Tj, TrExprS env lkenv lps ΔC (.proj cvV.induct j ownTE) pr' ∧
          TrExprS env lkenv lps ΔC (fields[j]'(by omega)) f' ∧
          env.IsDefEq lps.length ΔC.toVCtx pr' f' Tj) →
      leanTcEtaStructFieldLoop Γc rt tc indNm nparams sData sSz ownT
        (fun res => cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
          (leanTcEtaStructClean Γc rt tc sh sn rawTt sTyC ownT ownS Q res))
        (rem + 1) i mF := by
    intro rem; induction rem with
    | zero =>
      intro i mF hle hi hmF hDone
      dsimp only [leanTcEtaStructFieldLoop]
      have hge : i.ult sSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hge]; decide)]
      refine hCleanP (true, true, 0#32, ()) mF hmF fun _ _ => kBack ?_
      exact hm.struct_eta_defeq hwfC hfindS rfl hIndEta htrOT htrOS hOSAppS hPLen hFLen hOTT hOST
        fun j hj => hDone j (by omega)
    | succ rem' ih =>
      intro i mF hle hi hmF hDone
      dsimp only [leanTcEtaStructFieldLoop]
      have hlt : i.ult sSz = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
      rw [ite_eq_left hlt]
      have hjNat : (i - nparams).toNat = i.toNat - nparams.toNat := by
        rw [BitVec.toNat_sub]; omega
      have hjLt : i.toNat - nparams.toNat < fields.length := by omega
      ecallS hext hl.inc_ok fr1 ΔC lps k indNm mF _ hmF (hl.liveObj_of_name _ _ hindNm)
        fun mF1 hmF1 => ?_
      ecallS hext hl.box_ok fr1 ΔC lps k (i - nparams) mF1 _ hmF1 (by omega)
        fun bx mF2 hmF2 hbx => ?_
      ecallS hext hl.inc_ok fr1 ΔC lps k ownT mF2 _ hmF2 hownTL fun mF3 hmF3 => ?_
      ecallS hext hl.mkProj_ok fr1 ΔC lps k indNm bx ownT cvV.induct (i - nparams).toNat ownTE
        mF3 _ hmF3 hindNm hbx hdOT fun prRaw mF4 hmF4 hpr => ?_
      refine fAdoptExpr hext hl hmF4
        (fun ec mE hmE => hCleanP _ mE hmE fun hc => by cases hc) fun hpr0 => ?_
      have hprLive := hl.liveObj_of_expr _ _ (hpr hpr0)
      refine fRd64FromU64Vec hl hufS hmF4 (by omega) (by omega) ?_
      obtain ⟨pr', Tj, htrPr, hPrT⟩ := hm.struct_eta_proj_typed hwfC hfindS rfl hIndEta htrOT
        htrOS hOSAppS hPLen hFLen hOTT hOST (i.toNat - nparams.toNat) hjLt
      have hiAll : i.toNat < allArgs.length := by omega
      obtain ⟨fv, hfv, htrArgI⟩ := htrArgs i.toNat hiAll
      obtain ⟨_, _, _, hArgIT⟩ := hArgTypes i.toNat (by omega)
      have hfvEq : fv = argVs[i.toNat]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at hfv; exact (Option.some.inj hfv).symm
      subst hfvEq
      have hlcPr : lkExprLC (.proj cvV.induct (i - nparams).toNat ownTE) := hlcOT
      have hFieldEq : allArgs[i.toNat] = fields[i.toNat - nparams.toNat]'hjLt := by
        simp only [fields, List.getElem_drop]; congr 1; omega
      refine cCall_intro (hDefEq hmF4 ⟨_, hpr hpr0, hlcPr, by rwa [hjNat]⟩
        ⟨allArgs[i.toNat], hsPtrsDen i.toNat hiAll, hlcAll _ (List.getElem_mem hiAll), htrArgI⟩
        hPrT ⟨_, hArgIT⟩ fun okF eqF errF mF5 hmF5 hEqF => ?_)
      dsimp only; cases okF
      · simp only [↓reduceIte]
        ecallS hext hl.dec_ok fr1 ΔC lps k prRaw mF5 _ hmF5 hprLive fun _ mF6 hmF6 =>
          hCleanP _ mF6 hmF6 fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases eqF
      · simp only [↓reduceIte]
        ecallS hext hl.dec_ok fr1 ΔC lps k prRaw mF5 _ hmF5 hprLive fun _ mF6 hmF6 =>
          hCleanP _ mF6 hmF6 fun _ hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]
      ecallS hext hl.dec_ok fr1 ΔC lps k prRaw mF5 _ hmF5 hprLive fun _ mF6 hmF6 => ?_
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ih (i + 1#64) mF6 (by omega) (by omega) hmF6 fun j hj => by
        by_cases hltj : j < i.toNat - nparams.toNat
        · exact hDone j hltj
        · have hjeq : j = i.toNat - nparams.toNat := by omega
          subst hjeq
          exact ⟨pr', argVs[i.toNat]'(by omega), Tj, htrPr, hFieldEq ▸ htrArgI, hEqF rfl rfl⟩
  exact ⟨cvV.numFields + 1, hfloop cvV.numFields nparams m1' (Nat.le_refl _) (by omega) hm1'
    fun _ hj => by omega⟩

private theorem tryEtaStruct_core_aux {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {Pinf : LkExpr → LkExpr → Prop}
    {fr k Δ lps t s t' s' A m Q} (hinv : inv fr Δ lps k m)
    (hdt : denVOfLc env lkenv lps den.expr Δ t t')
    (hds : denVOfLc env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hUnder : ∀ sE ctorNm cv ls (args : List LkExpr) rE, den.expr s sE →
      sE = args.foldl .app (.const ctorNm ls) →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
      args.length < cv.numParams + cv.numFields →
      Pinf sE rE → args.length + lkPiArity rE = cv.numParams + cv.numFields)
    (hInfer : ∀ {fr' Δ' x xE m' Q'}, inv fr' Δ' lps k m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ' true xE →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ' xE r ∧
          (∀ rE, den.expr r rE → lkExprLC rE ∧ Pinf xE rE)) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : ∀ {fr' Δ' a b a' b' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' a a' → denVOfLc env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hdt with ⟨tE, hdT, hlcT, htrT⟩
  rcases hds with ⟨sE, hdS, hlcS, htrS⟩
  obtain ⟨Ts, hsTs⟩ := hsT
  dsimp only [leanTcTryEtaStructCoreSpec]
  ecallS hext hl.getAppFn_ok fr Δ lps k s sE m _ hinv hdS
    fun sf m1 hm1 ⟨sfE, sArgs, hsEq, hnoAppS, hdSf⟩ => ?_
  ecallS hext hl.tag_expr_ok fr Δ lps k sf sfE m1 _ hm1 hdSf fun m2 hm2 => ?_; dsimp only
  by_cases hsft : lkExprCtorTag sfE ≠ 4#32
  · rw [ite_eq_left hsft]; exact hQ true false 0#32 m2 hm2 fun _ hc => by cases hc
  rw [ite_eq_right hsft]
  have hsConst : ∃ ctorNmN ls, sfE = .const ctorNmN ls := by
    cases sfE <;> simp [lkExprCtorTag] at hsft; exact ⟨_, _, rfl⟩
  obtain ⟨ctorNmN, ls, rfl⟩ := hsConst
  obtain ⟨⟨Rst, hst⟩, _⟩ := hl.inv_ptrs fr Δ lps k m2 hm2
  refine ⟨st, Rst, hst, ?_⟩
  ecallS hext hl.ctorGet_ok fr Δ lps k sf (.const ctorNmN ls) 0#32 m2 _ hm2 hdSf (Or.inl rfl)
    fun sfNm m3 hm3 _ _ _ _ _ _ _ _ hsfNm _ => ?_
  refine fTcFindCinfo hext hl hm3 (hsfNm rfl _ _ rfl) fun sfInfo m4 hm4 hsfInfo => ?_
  by_cases hci0 : sfInfo = 0#64
  · rw [ite_eq_left hci0]
    exact fFail hext hl hm4 fun ec m5 hm5 => hQ false false ec m5 hm5 fun hc => by cases hc
  rw [ite_eq_right hci0]
  obtain ⟨cvalS, hfindS, hsdS⟩ := hsfInfo hci0
  ecallS hext hl.cinfoIsCtor_ok fr Δ lps k sfInfo cvalS m4 _ hm4 hsdS fun isC m5 hm5 hisC => ?_
  dsimp only
  by_cases hc0 : isC = 0#32
  · rw [ite_eq_left hc0]; exact hQ true false 0#32 m5 hm5 fun _ hc => by cases hc
  rw [ite_eq_right hc0]
  obtain ⟨cvV, rfl⟩ := hisC.mp hc0
  ecallS hext hl.cinfoVal_ok fr Δ lps k sfInfo (.ctorInfo cvV) m5 _ hm5 hsdS
    fun cv m6 hm6 _ hcv _ => ?_
  have hsdCv := hcv cvV rfl
  ecallS hext hl.ctorInduct_ok fr Δ lps k cv cvV m6 _ hm6 hsdCv fun indNm m7 hm7 hindNm => ?_
  refine fTcHasEta hext hl hm7 hindNm
    (fun ec m8 hm8 => hQ false false ec m8 hm8 fun hc => by cases hc)
    fun hasE m8 hm8 hhasE => ?_
  cases hasE
  · simp only [↓reduceIte]; exact hQ true false 0#32 m8 hm8 fun _ hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hIndEta := hhasE rfl
  have hwf0 := hl.inv_ctx_wf fr Δ lps k m8 hm8
  refine cCall_intro (hInfer hm8 hdT hlcT (fun _ => ⟨t', A, htrT, htT⟩)
    fun rawTt m9 hm9 hinfT => ?_)
  refine fAdoptTcRes hext hl hm9
    (fun h0 => let ⟨⟨_, _, _, _, hd, _⟩, _⟩ := hinfT h0; hl.liveObj_of_expr _ _ hd)
    (fun ec m10 hm10 => hQ false false ec m10 hm10 fun hc => by cases hc) fun htt0 => ?_
  obtain ⟨⟨tTyE, t0', tTy', ut0, hdTTy, _, htrT0, htrTTy, ht0T, htTySort⟩, hlcTTy⟩ := hinfT htt0
  have htTyLive := hl.liveObj_of_expr _ _ hdTTy
  have htTTy : env.HasType lps.length Δ.toVCtx t' tTy' :=
    (hm.tr_defeq hwf0 hdT htrT0 htrT ht0T).refl_r
  refine cCall_intro (hInfer hm9 hdS hlcS (fun _ => ⟨s', Ts, htrS, hsTs⟩)
    fun rawSt m10 hm10 hinfS => ?_)
  refine fAdoptTcRes hext hl hm10
    (fun h0 => let ⟨⟨_, _, _, _, hd, _⟩, _⟩ := hinfS h0; hl.liveObj_of_expr _ _ hd)
    (fun ec m11 hm11 => by
      ecallS hext hl.dec_ok fr Δ lps k rawTt m11 _ hm11 htTyLive fun _ m12 hm12 =>
        hQ false false ec m12 hm12 fun hc => by cases hc) fun hst0 => ?_
  obtain ⟨⟨sTy0E, s0', sTy0', us0, hdSTy0, _, htrS0, htrSTy0, hs0T, hsTy0Sort⟩, hlcSTy0⟩ :=
    hinfS hst0
  have hsTy0Live := hl.liveObj_of_expr _ _ hdSTy0
  have hsSTy0 : env.HasType lps.length Δ.toVCtx s' sTy0' :=
    (hm.tr_defeq hwf0 hdS htrS0 htrS hs0T).refl_r
  obtain ⟨hArgsLe, hSumBound⟩ :=
    hm.hasEta_ctor_arity_bound hwf0 hfindS hIndEta (hsEq ▸ htrS) hsSTy0
  refine cCall_intro (hDefEq hm10 ⟨tTyE, hdTTy, (hlcTTy tTyE hdTTy).1, htrTTy⟩
    ⟨sTy0E, hdSTy0, (hlcSTy0 sTy0E hdSTy0).1, htrSTy0⟩ htTySort ⟨.sort us0, hsTy0Sort⟩
    fun okT eqT errT m11 hm11 hTyEq => ?_)
  dsimp only; cases okT
  · simp only [↓reduceIte]
    ecallS hext hl.dec_ok fr Δ lps k rawSt m11 _ hm11 hsTy0Live fun _ m12 hm12 => ?_
    ecallS hext hl.dec_ok fr Δ lps k rawTt m12 _ hm12 htTyLive fun _ m13 hm13 =>
      hQ false false errT m13 hm13 fun hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]; cases eqT
  · simp only [↓reduceIte]
    ecallS hext hl.dec_ok fr Δ lps k rawSt m11 _ hm11 hsTy0Live fun _ m12 hm12 => ?_
    ecallS hext hl.dec_ok fr Δ lps k rawTt m12 _ hm12 htTyLive fun _ m13 hm13 =>
      hQ true false 0#32 m13 hm13 fun _ hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]
  have htSTy0 : env.HasType lps.length Δ.toVCtx t' sTy0' := .defeq (hTyEq rfl rfl) htTTy
  obtain ⟨sh, sn, Rl, hshLive, hml, hrest⟩ := hl.inv_lctx_save fr Δ lps k m11 hm11
  refine ⟨sh, sn, Rl, hml, ?_⟩
  ecallS hext hl.inc_ok fr Δ lps k sh m11 _ hm11 hshLive fun m12 hm12 => ?_
  ecallS hext hl.ctorNparams_ok fr Δ lps k cv cvV m12 _ hm12 hsdCv fun npRaw m13 hm13 hnp => ?_
  ecallS hext hl.natToU64Sat_ok fr Δ lps k npRaw cvV.numParams m13 _ hm13 hnp
    fun nparams m14 hm14 hnpNat => ?_
  ecallS hext hl.ctorNfields_ok fr Δ lps k cv cvV m14 _ hm14 hsdCv fun nfRaw m15 hm15 hnf => ?_
  ecallS hext hl.natToU64Sat_ok fr Δ lps k nfRaw cvV.numFields m15 _ hm15 hnf
    fun nfields m16 hm16 hnfNat => ?_
  have hnpEq : nparams.toNat = cvV.numParams := by omega
  have hnfEq : nfields.toNat = cvV.numFields := by omega
  ecallS hext hl.inc_ok fr Δ lps k t m16 _ hm16 (hl.liveObj_of_expr _ _ hdT) fun m17 hm17 => ?_
  ecallS hext hl.inc_ok fr Δ lps k s m17 _ hm17 (hl.liveObj_of_expr _ _ hdS) fun m18 hm18 => ?_
  ecallS hext hl.getAppNumArgs_ok fr Δ lps k s sE m18 _ hm18 hdS
    fun nArgs m19 hm19 ⟨fnE2, args2, hsEq2, hnoApp2, hnArgsLen, _⟩ => ?_; dsimp only
  have hArgsEq : sArgs = args2 := by
    have hnoC : ∀ x y, LkExpr.const ctorNmN ls ≠ .app x y := fun _ _ h => by cases h
    exact (foldl_app_unique hnoC hnoApp2 (hsEq.symm.trans hsEq2)).2
  have hsumNat : (nparams + nfields).toNat = cvV.numParams + cvV.numFields := by
    rw [BitVec.toNat_add, hnpEq, hnfEq, Nat.mod_eq_of_lt hSumBound]
  have hClean : ∀ sTyC ownT ownS ΔC res m',
      sden.liveObj sTyC → sden.liveObj ownT → sden.liveObj ownS → inv fr ΔC lps k m' →
      (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      leanTcEtaStructClean Γc rt tc sh sn rawTt sTyC ownT ownS Q res m' := by
    intro sTyC ownT ownS ΔC ⟨ok, eq, err, ⟨⟩⟩ m' hsTyL hownTL hownSL hm' hres
    dsimp only [leanTcEtaStructClean]
    ecallS hext hl.dec_ok fr ΔC lps k ownS m' _ hm' hownSL fun _ m1' hm1' => ?_
    ecallS hext hl.dec_ok fr ΔC lps k ownT m1' _ hm1' hownTL fun _ m2' hm2' =>
      fScopedLctxExit hext hl hrest hm2' fun m3' hm3' => by
        ecallS hext hl.dec_ok fr Δ lps k sTyC m3' _ hm3' hsTyL fun _ m4' hm4' => ?_
        ecallS hext hl.dec_ok fr Δ lps k rawTt m4' _ hm4' htTyLive fun _ m5' hm5' =>
          hQ ok eq err m5' hm5' hres
  have hPost : ∀ sTyC ownT ownS ΔC (ownTE ownSE : LkExpr) (allArgs : List LkExpr)
      (ownT' ownS' sTy' : VExpr) m',
      sden.liveObj sTyC → inv fr ΔC lps k m' → den.expr ownT ownTE → lkExprLC ownTE →
      TrExprS env lkenv lps ΔC ownTE ownT' → den.expr ownS ownSE → lkExprLC ownSE →
      TrExprS env lkenv lps ΔC ownSE ownS' →
      ownSE = allArgs.foldl .app (.const ctorNmN ls) →
      allArgs.length = cvV.numParams + cvV.numFields →
      env.HasType lps.length ΔC.toVCtx ownT' sTy' →
      env.HasType lps.length ΔC.toVCtx ownS' sTy' →
      (env.IsDefEq lps.length ΔC.toVCtx ownT' ownS' sTy' →
        env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      leanTcEtaStructPost Γc rt tc sh sn indNm nparams rawTt sTyC ownT ownS Q m' :=
    fun _ _ _ _ _ _ _ _ _ _ _ =>
      tryEtaStruct_post_framed hm hl hext hfindS hIndEta hindNm hnpEq hClean hDefEq
  by_cases hneed : nArgs.ult (nparams + nfields) = true
  · rw [ite_eq_left hneed]
    have hltUnder : sArgs.length < cvV.numParams + cvV.numFields := by
      simp only [BitVec.ult, decide_eq_true_eq] at hneed; rw [hArgsEq]; omega
    have hArity0 : sArgs.length + lkPiArity sTy0E = cvV.numParams + cvV.numFields :=
      hUnder sE ctorNmN cvV ls sArgs sTy0E hdS hsEq hfindS hIndEta hltUnder
        (hlcSTy0 sTy0E hdSTy0).2
    have hploop : ∀ (rem : Nat) (sTy fd fs fc : BitVec 64)
        (ptrs : List (BitVec 64)) (fids : List LkName) (frC : TcFrame) (ΔC : VLCtx)
        (sTyE : LkExpr) (sTy' : VExpr) (wC : VLevel) (mP : Mem 64),
        lkPiArity sTyE = rem →
        objVecFrame fr fd fc ptrs frC → fs.toNat = ptrs.length →
        ∀ (hlen : ptrs.length = fids.length),
        (∀ (j : Nat) (hj : j < ptrs.length), den.expr ptrs[j] (.fvar (fids[j]'(by omega)))) →
        inv frC ΔC lps k mP → den.expr sTy sTyE → lkExprLC sTyE →
        TrExprS env lkenv lps ΔC sTyE sTy' → env.HasType lps.length ΔC.toVCtx sTy' (.sort wC) →
        TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app tE)
          (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)) →
        TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app sE)
          (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) →
        env.HasType lps.length ΔC.toVCtx
          (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
        env.HasType lps.length ΔC.toVCtx
          (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
        sArgs.length + fids.length + rem = cvV.numParams + cvV.numFields →
        (env.IsDefEq lps.length ΔC.toVCtx
            (VExpr.apps (t'.liftN fids.length 0) (VExpr.bvars fids.length 0))
            (VExpr.apps (s'.liftN fids.length 0) (VExpr.bvars fids.length 0)) sTy' →
          env.IsDefEq lps.length Δ.toVCtx t' s' A) →
        leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams rawTt t s Q (rem + 1)
          sTy fd fs fc mP := by
      intro rem; induction rem with
      | zero =>
        intro sTy fd fs fc ptrs fids frC ΔC sTyE sTy' _ mP har hof hfs hlen hdenF hmP hdST _ _ _
          htrTC htrSC hTT hST hsum kBack
        have hsTyL := hl.liveObj_of_expr _ _ hdST
        have hptrsLive := liveObj_of_fvar_vec hl hlen hdenF
        dsimp only [leanTcEtaStructPiLoop]
        ecallS hext hl.tag_expr_ok frC ΔC lps k sTy sTyE mP _ hmP hdST
          fun m1' hm1' => ?_; dsimp only
        have hnotPi : ¬ (lkExprCtorTag sTyE = 7#32) := by
          cases sTyE <;> simp [lkExprCtorTag, lkPiArity] at har ⊢
        rw [ite_eq_right hnotPi]
        have hlenM : ptrs.length = (fids.map LkExpr.fvar).length := by simp [hlen]
        have hdenM : ∀ (j : Nat) (hj : j < ptrs.length),
            den.expr ptrs[j] ((fids.map LkExpr.fvar)[j]'(by omega)) := fun j hj => by
          simpa only [List.getElem_map] using hdenF j hj
        ecallS hext hl.mkAppSlice_ok fr frC ΔC lps k t tE fd fc fs ptrs (fids.map LkExpr.fvar)
          m1' _ hof hm1' hdT hfs hlenM hdenM fun ntRaw m2' hm2' hnt => ?_
        refine fAdoptExpr hext hl hm2'
          (fun ec mE hmE => by
            ecallS hext hl.objVecFree_ok fr frC ΔC lps k fd fc fs ptrs mE _ hof hfs hptrsLive hmE
              fun mE1 hmE1 => hClean sTy 1#64 s ΔC _ mE1 hsTyL hl.liveObj_one
                (hl.liveObj_of_expr _ _ hdS) hmE1 fun hc => by cases hc) fun hnt0 => ?_
        have hntL := hl.liveObj_of_expr _ _ (hnt hnt0)
        ecallS hext hl.dec_ok frC ΔC lps k 1#64 m2' _ hm2' hl.liveObj_one fun _ m3' hm3' => ?_
        ecallS hext hl.mkAppSlice_ok fr frC ΔC lps k s sE fd fc fs ptrs (fids.map LkExpr.fvar)
          m3' _ hof hm3' hdS hfs hlenM hdenM fun nsRaw m4' hm4' hns => ?_
        refine fAdoptExpr hext hl hm4'
          (fun ec mE hmE => by
            ecallS hext hl.objVecFree_ok fr frC ΔC lps k fd fc fs ptrs mE _ hof hfs hptrsLive hmE
              fun mE1 hmE1 => hClean sTy ntRaw 1#64 ΔC _ mE1 hsTyL hntL hl.liveObj_one hmE1
                fun hc => by cases hc) fun hns0 => ?_
        ecallS hext hl.dec_ok frC ΔC lps k 1#64 m4' _ hm4' hl.liveObj_one fun _ m5' hm5' => ?_
        ecallS hext hl.objVecFree_ok fr frC ΔC lps k fd fc fs ptrs m5' _ hof hfs hptrsLive hm5'
          fun m6' hm6' => ?_
        have hnsApp : (fids.map LkExpr.fvar).foldl .app sE =
            (sArgs ++ fids.map LkExpr.fvar).foldl .app (.const ctorNmN ls) := by
          rw [hsEq, List.foldl_append]
        exact hPost sTy ntRaw nsRaw ΔC _ _ (sArgs ++ fids.map LkExpr.fvar) _ _ sTy' m6' hsTyL hm6'
          (hnt hnt0) (lkExprLC_foldl_fvars hlcT fids) htrTC (hns hns0)
          (lkExprLC_foldl_fvars hlcS fids) htrSC hnsApp (by simp; omega) hTT hST kBack
      | succ rem' ih =>
        intro sTy fd fs fc ptrs fids frC ΔC sTyE sTy' _ mP har hof hfs hlen hdenF hmP hdST hlcST
          htrST hSTSort htrTC htrSC hTT hST hsum kBack
        have hsTyL := hl.liveObj_of_expr _ _ hdST
        have hptrsLive := liveObj_of_fvar_vec hl hlen hdenF
        dsimp only [leanTcEtaStructPiLoop]
        have hsPi : ∃ bnE bdE bbE biE, sTyE = .forallE bnE bdE bbE biE := by
          cases sTyE <;> simp [lkPiArity] at har; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hsPi
        have harB : lkPiArity bbE = rem' := by dsimp [lkPiArity] at har; omega
        ecallS hext hl.tag_expr_ok frC ΔC lps k sTy _ mP _ hmP hdST fun m1' hm1' => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        cases htrST with | @forallE _ _ _ _ _ domV codV htrBd htrBb =>
        have hwfC := hl.inv_ctx_wf frC ΔC lps k m1' hm1'
        obtain ⟨uD, wCod, hDomT, hCodT⟩ := hm.forallE_inv hwfC hSTSort
        obtain ⟨hlcBd, hbvBb0⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcST; exact hlcST)
        have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
        ecallS hext hl.ctorGet_ok frC ΔC lps k sTy _ 0#32 m1' _ hm1' hdST (Or.inl rfl)
          fun bn m2' hm2' _ _ _ _ _ hbn _ _ _ _ => ?_
        ecallS hext hl.ctorGet_ok frC ΔC lps k sTy _ 1#32 m2' _ hm2' hdST (Or.inr (Or.inl rfl))
          fun bd m3' hm3' _ _ _ _ _ _ hbd _ _ _ => ?_
        ecallS hext hl.binderInfo_ok frC ΔC lps k sTy _ m3' _ hm3' hdST trivial
          fun bi m4' hm4' _ _ => ?_
        ecallS hext hl.mkCdeclFresh_ok frC ΔC lps k bn bnE bd bi bdE domV uD m4' _ hm4'
          (hbn rfl _ _ _ _ rfl) (hbd rfl _ _ _ _ rfl) hlcBd htrBd hDomT fun xRaw m5' hfv => ?_
        rcases hfv with ⟨rfl, hm5'⟩ | ⟨hx0, fid, hfresh, hdenX, hm5'⟩
        · refine fAdoptExpr hext hl hm5'
            (fun ec mE hmE => by
              ecallS hext hl.objVecFree_ok fr frC ΔC lps k fd fc fs ptrs mE _ hof hfs hptrsLive hmE
                fun mE1 hmE1 => hClean sTy t s ΔC _ mE1 hsTyL (hl.liveObj_of_expr _ _ hdT)
                  (hl.liveObj_of_expr _ _ hdS) hmE1 fun hc => by cases hc)
            fun hc => absurd rfl hc
        · let ΔNext := ΔC.pushLam (some fid) domV
          have hxLive := hl.liveObj_of_expr _ _ hdenX
          have hptrsLive' : ∀ p ∈ ptrs ++ [xRaw], sden.liveObj p := by
            intro p hp; rcases List.mem_append.mp hp with h1 | h2
            · exact hptrsLive p h1
            · rw [List.mem_singleton.mp h2]; exact hxLive
          refine fAdoptExpr hext hl hm5'
            (fun ec mE hmE => by
              ecallS hext hl.objVecFree_ok fr frC ΔNext lps k fd fc fs ptrs mE _ hof hfs hptrsLive
                hmE fun mE1 hmE1 => hClean sTy t s ΔNext _ mE1 hsTyL (hl.liveObj_of_expr _ _ hdT)
                  (hl.liveObj_of_expr _ _ hdS) hmE1 fun hc => by cases hc) fun _ => ?_
          refine fObjVecPush hext hl hof hfs hxLive hm5'
            (fun fd' fs' fc' fr' mP' hof' hfs' hmP' => by
              rw [ite_eq_left rfl]
              refine fFail hext hl hmP' fun ec mP1 hmP1 => ?_
              ecallS hext hl.objVecFree_ok fr fr' ΔNext lps k fd' fc' fs' ptrs mP1 _ hof' hfs'
                hptrsLive hmP1 fun mP2 hmP2 => hClean sTy t s ΔNext _ mP2 hsTyL
                  (hl.liveObj_of_expr _ _ hdT) (hl.liveObj_of_expr _ _ hdS) hmP2
                  fun hc => by cases hc)
            fun fd' fs' fc' fr' mP' hof' hfs' hmP' => ?_
          rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          ecallS hext hl.ctorGet_ok fr' ΔNext lps k sTy _ 2#32 mP' _ hmP' hdST (Or.inr (Or.inr rfl))
            fun bb mP1 hmP1 _ _ _ _ _ _ _ hbb _ _ => ?_
          have hfitP := objVecFrame_fit hof'
          have hfsSub : (fs' - 1#64).toNat = ptrs.length := by
            rw [BitVec.toNat_sub, hfs', show (1#64 : BitVec 64).toNat = 1 from rfl]
            have : ptrs.length + 1 < 2 ^ 64 := by simp at hfitP; omega
            omega
          refine fRd64FromObjVec hl hof' hmP1 (by simp [hfsSub]) hfitP ?_
          have hlastX : (ptrs ++ [xRaw])[(fs' - 1#64).toNat]'(by simp [hfsSub]) = xRaw := by
            simp [hfsSub]
          rw [hlastX]
          ecallS hext hl.inst1_ok fr' ΔNext lps k bb xRaw bbE (.fvar fid) mP1 _ hmP1
            (hbb rfl _ _ _ _ rfl) hdenX fun nxtRaw mP2 hmP2 hnxt => ?_
          refine fAdoptExpr hext hl hmP2
            (fun ec mE hmE => by
              ecallS hext hl.objVecFree_ok fr fr' ΔNext lps k fd' fc' fs' (ptrs ++ [xRaw]) mE _
                hof' (by simp [hfs']) hptrsLive' hmE fun mE1 hmE1 =>
                  hClean sTy t s ΔNext _ mE1 hsTyL (hl.liveObj_of_expr _ _ hdT)
                    (hl.liveObj_of_expr _ _ hdS) hmE1 fun hc => by cases hc) fun hnxt0 => ?_
          ecallS hext hl.dec_ok fr' ΔNext lps k sTy mP2 _ hmP2 hsTyL fun _ mP3 hmP3 => ?_
          have hlen' : (ptrs ++ [xRaw]).length = (fids ++ [fid]).length := by simp [hlen]
          have hdenF' : ∀ (j : Nat) (hj : j < (ptrs ++ [xRaw]).length),
              den.expr (ptrs ++ [xRaw])[j] (.fvar ((fids ++ [fid])[j]'(by omega))) := by
            intro j hj
            have hle : j < ptrs.length ∨ j = ptrs.length := by simp at hj; omega
            rcases hle with hlt' | rfl
            · rw [List.getElem_append_left hlt', List.getElem_append_left (by omega)]
              exact hdenF j hlt'
            · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              have h2 : (fids ++ [fid])[ptrs.length]'(by omega) = fid := by
                simp only [hlen, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem_cons_zero]
              rw [h2]; exact hdenX
          have hfl1 : (fids ++ [fid]).length = fids.length + 1 := by simp
          have htrTN : TrExprS env lkenv lps ΔNext (((fids ++ [fid]).map LkExpr.fvar).foldl .app tE)
              (VExpr.apps (t'.liftN (fids ++ [fid]).length 0)
                (VExpr.bvars (fids ++ [fid]).length 0)) := by
            rw [hfl1, ← vExpr_apps_bvars_step t' fids.length]
            simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact .app (trExprS_pushLam_of_lc hm.closed (lkExprLC_foldl_fvars hlcT fids)
              (fun _ h => Option.some.inj h ▸ hfresh) htrTC)
              (.fvar (by simp [ΔNext, VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]))
          have htrSN : TrExprS env lkenv lps ΔNext (((fids ++ [fid]).map LkExpr.fvar).foldl .app sE)
              (VExpr.apps (s'.liftN (fids ++ [fid]).length 0)
                (VExpr.bvars (fids ++ [fid]).length 0)) := by
            rw [hfl1, ← vExpr_apps_bvars_step s' fids.length]
            simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact .app (trExprS_pushLam_of_lc hm.closed (lkExprLC_foldl_fvars hlcS fids)
              (fun _ h => Option.some.inj h ▸ hfresh) htrSC)
              (.fvar (by simp [ΔNext, VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]))
          exact ih nxtRaw fd' fs' fc' (ptrs ++ [xRaw]) (fids ++ [fid]) fr' ΔNext
            (bbE.instantiatePure 0 [.fvar fid] false) codV wCod mP3
            (by rw [lkPiArity_open_fvar]; exact harB) hof' (by simp [hfs']) hlen' hdenF' hmP3
            (hnxt hnxt0) (Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb))
            (trExprS_open_fvar hfresh hbvBb htrBb) hCodT htrTN htrSN
            (by rw [hfl1, ← vExpr_apps_bvars_step t' fids.length]
                exact vExpr_app_bvar0_hasType hm.closed hTT)
            (by rw [hfl1, ← vExpr_apps_bvars_step s' fids.length]
                exact vExpr_app_bvar0_hasType hm.closed hST)
            (by simp; omega) fun heqN => by
              rw [hfl1, ← vExpr_apps_bvars_step t' fids.length,
                ← vExpr_apps_bvars_step s' fids.length] at heqN
              exact kBack (vExpr_eta_symm_step hTT hST hDomT heqN)
    exact ⟨lkPiArity sTy0E + 1, hploop (lkPiArity sTy0E) rawSt 0#64 0#64 0#64 [] [] fr Δ sTy0E sTy0'
      us0 m19 rfl (by dsimp [objVecFrame]; exact ⟨rfl, rfl, rfl⟩) rfl rfl
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) hm19 hdSTy0 (hlcSTy0 sTy0E hdSTy0).1 htrSTy0
      hsTy0Sort (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using htrT)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using htrS)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using htSTy0)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using hsSTy0)
      (by simp [hArity0]) fun heq0 =>
        hm.defeq_cast_v hwf0
          (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using heq0) htT⟩
  · rw [ite_eq_right hneed]
    have hge : (nparams + nfields).toNat ≤ nArgs.toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hneed; omega
    have hsLenEq : sArgs.length = cvV.numParams + cvV.numFields := by
      rw [hArgsEq] at hArgsLe ⊢; omega
    exact hPost rawSt t s Δ tE sE sArgs t' s' sTy0' m19 hsTy0Live hm19 hdT hlcT htrT hdS hlcS htrS
      hsEq hsLenEq htSTy0 hsSTy0 fun heq0 => hm.defeq_cast_v hwf0 heq0 htT

/-- **Field 8 (Saturated — ZERO `hInfer` Strengthening!):**
When `s` is a saturated structure constructor application (`args.length ≥ numParams + numFields`),
proves `leanTcTryEtaStructCoreSpec` using UNMODIFIED `TcInferPost ∧ lkExprLC` with ZERO `lkPiArity`
clause on `hInfer`! -/
theorem tryEtaStruct_saturated_realizes {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k Δ lps t s t' s' A m Q} (hinv : inv fr Δ lps k m)
    (hdt : denVOfLc env lkenv lps den.expr Δ t t')
    (hds : denVOfLc env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hsat : ∀ sE ctorNm cv ls (args : List LkExpr), den.expr s sE →
      sE = args.foldl .app (.const ctorNm ls) →
      lkenv.find? ctorNm = some (.ctorInfo cv) → cv.numParams + cv.numFields ≤ args.length)
    (hInfer : ∀ {fr' Δ' x xE m' Q'}, inv fr' Δ' lps k m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ' true xE →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ' xE r ∧
          ∀ rE, den.expr r rE → lkExprLC rE) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : ∀ {fr' Δ' a b a' b' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' a a' → denVOfLc env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  tryEtaStruct_core_aux (Pinf := fun _ _ => True) hm hl hext hinv hdt hds htT hsT
    (fun sE ctorNm cv ls args _ hdS hEq hcv _ hlt _ =>
      False.elim (by have := hsat sE ctorNm cv ls args hdS hEq hcv; omega))
    (fun hm' hd hlc hpre hcont => hInfer hm' hd hlc hpre fun r m'' hm'' h =>
      hcont r m'' hm'' fun hr0 => let ⟨hp, hl'⟩ := h hr0; ⟨hp, fun rE hr => ⟨hl' rE hr, trivial⟩⟩)
    hDefEq hQ

/-- **Field 8 (`tryEtaStruct_framed_realizes`):** walks `leanTcTryEtaStructCoreSpec` /
`leanTcEtaStructPiLoop` / `leanTcEtaStructPost` / `leanTcEtaStructFieldLoop` /
`leanTcEtaStructClean` (`EngineWpDefEq.lean:1751-1872`), requiring the `lkPiArity` clause ONLY on
strictly under-applied constructors (backed by `obstruct_tryEtaStruct_non_pi_infer`)! -/
theorem tryEtaStruct_framed_realizes {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k Δ lps t s t' s' A m Q} (hinv : inv fr Δ lps k m)
    (hdt : denVOfLc env lkenv lps den.expr Δ t t')
    (hds : denVOfLc env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hInfer : ∀ {fr' Δ' x xE m' Q'}, inv fr' Δ' lps k m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ' true xE →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ' xE r ∧
          (∀ rE, den.expr r rE → lkExprLC rE) ∧
          (∀ ctorNm cv ls (args : List LkExpr), xE = args.foldl .app (.const ctorNm ls) →
            lkenv.find? ctorNm = some (.ctorInfo cv) →
            (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
            args.length < cv.numParams + cv.numFields →
            ∀ rE, den.expr r rE → args.length + lkPiArity rE = cv.numParams + cv.numFields)) →
        Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : ∀ {fr' Δ' a b a' b' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' a a' → denVOfLc env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  tryEtaStruct_core_aux
    (Pinf := fun xE rE => ∀ ctorNm cv ls (args : List LkExpr),
      xE = args.foldl .app (.const ctorNm ls) →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
      args.length < cv.numParams + cv.numFields →
      args.length + lkPiArity rE = cv.numParams + cv.numFields)
    hm hl hext hinv hdt hds htT hsT
    (fun _ ctorNm cv ls args _ _ hEq hcv heta hlt hP => hP ctorNm cv ls args hEq hcv heta hlt)
    (fun hm' hd hlc hpre hcont => hInfer hm' hd hlc hpre fun r m'' hm'' h =>
      hcont r m'' hm'' fun hr0 =>
        let ⟨hp, hl', hpi⟩ := h hr0
        ⟨hp, fun rE hr => ⟨hl' rE hr, fun ctorNm cv ls args h1 h2 h3 h4 =>
          hpi ctorNm cv ls args h1 h2 h3 h4 rE hr⟩⟩)
    hDefEq hQ

/-! ### Field 2 (`is_unit_like_loop_realizes`) -/

private theorem unitFieldLoop_framed {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr1 : TcFrame} {k : Nat} {Δ : VLCtx} {lps : List LkName}
    {sh sn ind aData : BitVec 64} {ty' : VExpr} {Q : Post tExpB}
    (hClean : ∀ ΔC (res : Tup Val tExpB) m', inv fr1 ΔC lps k m' →
      (res.1 = true → res.2.1 = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
      leanTcUnitClean Γc rt tc sh sn ind aData Q res m')
    (hWhnf : ∀ {fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → inv fr' Δ' lps k1 m' →
      denVOfLc env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' A →
      (∀ r m'', inv fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → ∃ rE r', den.expr r rE ∧ lkExprLC rE ∧ TrExprS env lkenv lps Δ' rE r' ∧
          WhnfPiExposed env lps.length Δ'.toVCtx rE r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' A) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hIsProp : ∀ {fr' Δ' k1 x xE m' Q'}, k1 ≤ k → inv fr' Δ' lps k1 m' → den.expr x xE →
      lkExprLC xE → TcInferPre env lkenv lps Δ' true xE →
      (∀ res m'', inv fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, inv fr' Δ' lps k' m'' ∧
          (res = 1#32 → ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
            env.HasType lps.length Δ'.toVCtx x' (.sort .zero))) → Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hUnit : ∀ {fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → inv fr' Δ' lps k' m' →
      denVOfLc env lkenv lps den.expr Δ' ty0 ty0' →
      env.HasType lps.length Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err m'', inv fr' Δ' lps k' m'' →
        (ok = true → res = true → env.IsUnitLike lps.length Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False))
    {R : VLCtx → VExpr → VExpr → Prop}
    (hRbase : ∀ Δf cur' indF', R Δf cur' indF' →
      (∀ A B wP, ¬ env.IsDefEq lps.length Δf.toVCtx cur' (.forallE A B) (.sort wP)) →
      ∃ wF, env.IsDefEq lps.length Δf.toVCtx cur' indF' (.sort wF))
    (hRstep : ∀ Δf A B indF' fid nxt wN, R Δf (.forallE A B) indF' →
      env.IsDefEq lps.length (A :: Δf.toVCtx) B nxt (.sort wN) →
      R (Δf.pushLam (some fid) A) nxt (indF'.liftN 1 0)) :
    ∀ (fuel kC : Nat) (Δf : VLCtx) (cTy : BitVec 64) (cTyE : LkExpr) (cTy' indF' : VExpr)
      (wC : VLevel) (m0 : Mem 64),
      kC < fuel → kC ≤ k → inv fr1 Δf lps kC m0 →
      den.expr cTy cTyE → lkExprLC cTyE → TrExprS env lkenv lps Δf cTyE cTy' →
      WhnfPiExposed env lps.length Δf.toVCtx cTyE cTy' →
      env.HasType lps.length Δf.toVCtx cTy' (.sort wC) → R Δf cTy' indF' →
      (UnitFieldTele env lps.length Δf.toVCtx cTy' indF' → env.IsUnitLike lps.length Δ.toVCtx ty') →
      leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q fuel cTy m0 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hlt; omega
  | succ fuel' ih =>
    intro kC Δf cTy cTyE cTy' indF' wC m0 hlt hkLe hm0 hdC hlcC htrC hExp hCT hR kTele
    have hcTyL := hl.liveObj_of_expr _ _ hdC
    dsimp only [leanTcUnitFieldLoop]
    ecallS hext hl.tag_expr_ok fr1 Δf lps kC cTy cTyE m0 _ hm0 hdC fun m1 hm1 => ?_; dsimp only
    by_cases htag : lkExprCtorTag cTyE ≠ 7#32
    · rw [ite_eq_left htag]
      have hNotPi : ∀ A B wP, ¬ env.IsDefEq lps.length Δf.toVCtx cTy' (.forallE A B) (.sort wP) :=
        fun A B wP h => htag (hExp ⟨A, B, wP, h⟩)
      obtain ⟨wF, hEqF⟩ := hRbase Δf cTy' indF' hR hNotPi
      ecallS hext hl.dec_ok fr1 Δf lps kC cTy m1 _ hm1 hcTyL fun _ m2 hm2 =>
        hClean Δf (true, true, 0#32, ()) m2 (hl.inv_mono hkLe hm2) fun _ _ => kTele (.nil hEqF)
    rw [ite_eq_right htag]
    have hPi : ∃ bnE domE bbE biE, cTyE = .forallE bnE domE bbE biE := by
      cases cTyE <;> simp [lkExprCtorTag] at htag; exact ⟨_, _, _, _, rfl⟩
    obtain ⟨bnE, domE, bbE, biE, rfl⟩ := hPi
    cases htrC with | @forallE _ _ _ _ _ domV codV htrDom htrBb =>
    have hwfF := hl.inv_ctx_wf fr1 Δf lps kC m1 hm1
    obtain ⟨uD, wCod, hDomT, hCodT⟩ := hm.forallE_inv hwfF hCT
    obtain ⟨hlcDom, hbvBb0⟩ := nat_max_eq_zero (by
      dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcC; exact hlcC)
    have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
    ecallS hext hl.ctorGet_ok fr1 Δf lps kC cTy _ 1#32 m1 _ hm1 hdC (Or.inr (Or.inl rfl))
      fun hdDom m2 hm2 _ _ _ _ _ _ hdom _ _ _ => ?_
    have hdomE := hdom rfl _ _ _ _ rfl
    have hFieldStep : ∀ k' mS, k' < kC → inv fr1 Δf lps k' mS →
        env.IsUnitLike lps.length Δf.toVCtx domV →
        leanTcUnitFieldStep Γc rt tc st sh sn ind aData cTy hdDom Q
          (leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q fuel') mS := by
      intro k' mS hk' hmS hDomUnit
      have hk'Le : k' ≤ k := by omega
      dsimp only [leanTcUnitFieldStep]
      ecallS hext hl.ctorGet_ok fr1 Δf lps k' cTy _ 0#32 mS _ hmS hdC (Or.inl rfl)
        fun bn mS1 hmS1 _ _ _ _ _ hbn _ _ _ _ => ?_
      ecallS hext hl.binderInfo_ok fr1 Δf lps k' cTy _ mS1 _ hmS1 hdC trivial
        fun bi mS2 hmS2 _ _ => ?_
      ecallS hext hl.mkCdeclFresh_ok fr1 Δf lps k' bn bnE hdDom bi domE domV uD mS2 _ hmS2
        (hbn rfl _ _ _ _ rfl) hdomE hlcDom htrDom hDomT fun xRaw mS3 hfv => ?_
      rcases hfv with ⟨rfl, hmS3⟩ | ⟨hx0, fid, hfresh, hdenX, hmS3⟩
      · refine fAdoptExpr hext hl hmS3
          (fun ec mE hmE => by
            ecallS hext hl.dec_ok fr1 Δf lps k' cTy mE _ hmE hcTyL fun _ mE1 hmE1 =>
              hClean Δf _ mE1 (hl.inv_mono hk'Le hmE1) fun hc => by cases hc)
          fun hc => absurd rfl hc
      · let ΔNext := Δf.pushLam (some fid) domV
        have hxL := hl.liveObj_of_expr _ _ hdenX
        refine fAdoptExpr hext hl hmS3
          (fun ec mE hmE => by
            ecallS hext hl.dec_ok fr1 ΔNext lps k' cTy mE _ hmE hcTyL fun _ mE1 hmE1 =>
              hClean ΔNext _ mE1 (hl.inv_mono hk'Le hmE1) fun hc => by cases hc) fun _ => ?_
        ecallS hext hl.ctorGet_ok fr1 ΔNext lps k' cTy _ 2#32 mS3 _ hmS3 hdC (Or.inr (Or.inr rfl))
          fun bb mS4 hmS4 _ _ _ _ _ _ _ hbb _ _ => ?_
        ecallS hext hl.inst1_ok fr1 ΔNext lps k' bb xRaw bbE (.fvar fid) mS4 _ hmS4
          (hbb rfl _ _ _ _ rfl) hdenX fun nxt0Raw mS5 hmS5 hnxt0 => ?_
        refine fAdoptExpr hext hl hmS5
          (fun ec mE hmE => by
            ecallS hext hl.dec_ok fr1 ΔNext lps k' xRaw mE _ hmE hxL fun _ mE1 hmE1 => ?_
            ecallS hext hl.dec_ok fr1 ΔNext lps k' cTy mE1 _ hmE1 hcTyL fun _ mE2 hmE2 =>
              hClean ΔNext _ mE2 (hl.inv_mono hk'Le hmE2) fun hc => by cases hc) fun hnxt0Ne => ?_
        have hnxt0L := hl.liveObj_of_expr _ _ (hnxt0 hnxt0Ne)
        have hlc0 : lkExprLC (bbE.instantiatePure 0 [.fvar fid] false) :=
          Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb)
        refine cCall_intro (hWhnf hk'Le hmS5
          ⟨_, hnxt0 hnxt0Ne, hlc0, trExprS_open_fvar hfresh hbvBb htrBb⟩
          hCodT fun nxtRaw mS6 hmS6 hwhN => ?_)
        refine fAdoptTcRes hext hl hmS6
          (fun h0 => let ⟨_, _, hd, _, _, _, _⟩ := hwhN h0; hl.liveObj_of_expr _ _ hd)
          (fun ec mE hmE => by
            ecallS hext hl.dec_ok fr1 ΔNext lps k' nxt0Raw mE _ hmE hnxt0L fun _ mE1 hmE1 => ?_
            ecallS hext hl.dec_ok fr1 ΔNext lps k' xRaw mE1 _ hmE1 hxL fun _ mE2 hmE2 => ?_
            ecallS hext hl.dec_ok fr1 ΔNext lps k' cTy mE2 _ hmE2 hcTyL fun _ mE3 hmE3 =>
              hClean ΔNext _ mE3 (hl.inv_mono hk'Le hmE3) fun hc => by cases hc) fun hnxtNe => ?_
        obtain ⟨nxtE, nxt', hdNxt, hlcNxt, htrNxt, hExpNxt, hwhEq⟩ := hwhN hnxtNe
        ecallS hext hl.dec_ok fr1 ΔNext lps k' cTy mS6 _ hmS6 hcTyL fun _ mS7 hmS7 => ?_
        ecallS hext hl.dec_ok fr1 ΔNext lps k' nxt0Raw mS7 _ hmS7 hnxt0L fun _ mS8 hmS8 => ?_
        ecallS hext hl.dec_ok fr1 ΔNext lps k' xRaw mS8 _ hmS8 hxL fun _ mS9 hmS9 => ?_
        exact ih k' ΔNext nxtRaw nxtE nxt' (indF'.liftN 1 0) wCod mS9 (by omega) hk'Le hmS9 hdNxt
          hlcNxt htrNxt hExpNxt hwhEq.refl_r (hRstep Δf domV codV indF' fid nxt' wCod hR hwhEq)
          fun hTeleN => kTele (.cons hDomT hDomUnit hwhEq hTeleN)
    dsimp only [mTcIsPropCall]
    refine cCall_intro (hIsProp hkLe hm2 hdomE hlcDom (fun _ => ⟨domV, .sort uD, htrDom, hDomT⟩)
      fun res m3 hm3 hisP => ?_); dsimp only
    by_cases hr2 : res = 2#32
    · rw [ite_eq_left hr2]
      refine fErrCode hext hl hm3 fun ec m4 hm4 => ?_
      ecallS hext hl.dec_ok fr1 Δf lps kC cTy m4 _ hm4 hcTyL fun _ m5 hm5 =>
        hClean Δf _ m5 (hl.inv_mono hkLe hm5) fun hc => by cases hc
    rw [ite_eq_right hr2]
    obtain ⟨k', hk', hm3', hProp⟩ := hisP hr2
    by_cases hr1 : res = 1#32
    · rw [decide_eq_true hr1]; simp only [↓reduceIte]
      obtain ⟨x', htrX', hPropX⟩ := hProp hr1
      have hdomProp : env.HasType lps.length Δf.toVCtx domV (.sort .zero) :=
        (hm.tr_defeq_v hwfF htrX' htrDom hPropX).refl_r
      exact hFieldStep k' m3 hk' hm3' (.prop hdomProp)
    · rw [decide_eq_false hr1]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine cCall_intro (hUnit (by omega) hm3' ⟨domE, hdomE, hlcDom, htrDom⟩ hDomT
        fun ok hu err m4 hm4 hU => ?_); dsimp only
      cases ok
      · simp only [↓reduceIte]
        ecallS hext hl.dec_ok fr1 Δf lps k' cTy m4 _ hm4 hcTyL fun _ m5 hm5 =>
          hClean Δf _ m5 (hl.inv_mono (by omega) hm5) fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases hu
      · simp only [↓reduceIte]
        ecallS hext hl.dec_ok fr1 Δf lps k' cTy m4 _ hm4 hcTyL fun _ m5 hm5 =>
          hClean Δf _ m5 (hl.inv_mono (by omega) hm5) fun _ hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact hFieldStep k' m4 hk' hm4 (hU rfl rfl)

/-- **Field 2 (`isUnitLikeLoop_framed_realizes`):** walks `leanTcUnitPiLoop` / `AfterPi` /
`AfterCtors` / `ParamLoop` / `FieldLoop` / `FieldStep` / `Clean` (`EngineWpDefEq2.lean:1358-1484`),
discharging Loop 1 termination purely from `hm.pi_spine_bound` (ZERO `r = x ∨ k' < k1` fuel
strengthening on `lk_tc_whnf`!) and closing Loop 3 via `WhnfPiExposed` (backed by
`obstruct_isUnitLike_non_whnf_returns_true`), `UnitFieldTele`, and `hm.unit_like_struct_sound`! -/
theorem isUnitLikeLoop_framed_realizes {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}
    (hinv : inv fr Δ lps k m)
    (hdInd0 : denVOfLc env lkenv lps den.expr Δ ind0 ind')
    (htyEq : env.IsDefEq lps.length Δ.toVCtx ty' ind' (.sort w))
    (hrest : ∀ fr' Δ' k' m', inv fr' Δ' lps k' m' →
      ∃ cur oldN R', sden.liveObj cur ∧
        (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          inv fr' Δ lps k' m'')
    (hWhnf : ∀ {fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → inv fr' Δ' lps k1 m' →
      denVOfLc env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' A →
      (∀ r m'', inv fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → ∃ rE r', den.expr r rE ∧ lkExprLC rE ∧ TrExprS env lkenv lps Δ' rE r' ∧
          WhnfPiExposed env lps.length Δ'.toVCtx rE r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' A) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hIsProp : ∀ {fr' Δ' k1 x xE m' Q'}, k1 ≤ k → inv fr' Δ' lps k1 m' → den.expr x xE →
      lkExprLC xE → TcInferPre env lkenv lps Δ' true xE →
      (∀ res m'', inv fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, inv fr' Δ' lps k' m'' ∧
          (res = 1#32 → ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
            env.HasType lps.length Δ'.toVCtx x' (.sort .zero))) → Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hUnit : ∀ {fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → inv fr' Δ' lps k' m' →
      denVOfLc env lkenv lps den.expr Δ' ty0 ty0' →
      env.HasType lps.length Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err m'', inv fr' Δ' lps k' m'' →
        (ok = true → res = true → env.IsUnitLike lps.length Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok res err m', inv fr Δ lps k m' →
      (ok = true → res = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') :
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m := by
  rcases hdInd0 with ⟨ind0E, hdI0, hlcI0, htrI0⟩
  have hwf0 := hl.inv_ctx_wf fr Δ lps k m hinv
  obtain ⟨d0, hd0⟩ := hm.pi_spine_bound hwf0 htyEq.refl_r
  have hAfterPi : ∀ ΔC ind indE indC' wC m1, inv fr ΔC lps k m1 →
      den.expr ind indE → lkExprLC indE → TrExprS env lkenv lps ΔC indE indC' →
      env.HasType lps.length ΔC.toVCtx indC' (.sort wC) →
      (env.IsUnitLike lps.length ΔC.toVCtx indC' → env.IsUnitLike lps.length Δ.toVCtx ty') →
      leanTcUnitAfterPi Γc rt tc st pool t sh sn ind Q m1 := by
    intro ΔC ind indE indC' wC m1 hm1 hdI hlcI htrI hIT kBack
    have hindL := hl.liveObj_of_expr _ _ hdI
    dsimp only [leanTcUnitAfterPi]
    refine fCollectAppArgs hext hl hm1 hdI
      (fun m2 hm2 => by
        rw [ite_eq_left rfl]
        refine fFail hext hl hm2 fun ec m3 hm3 => ?_
        dsimp only [leanTcUnitClean]
        ecallS hext hl.u64VecFree_ok fr fr ΔC lps k 0#64 [] m3 _
          (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm3 fun m4 hm4 => ?_
        ecallS hext hl.dec_ok fr ΔC lps k ind m4 _ hm4 hindL fun _ m5 hm5 =>
          fScopedLctxExit hext hl hrest hm5 fun m6 hm6 =>
            hQ false false ec m6 hm6 fun hc => by cases hc)
      fun aData aSz hd hdE params aPtrs fr1 m2 hhd0 hindApp _ hdHd haSzLen haPtrsLen _ haPtrsDen
        hufA hm2 => ?_
    rw [ite_eq_right hhd0]
    have hClean : ∀ Δf (res : Tup Val tExpB) m', inv fr1 Δf lps k m' →
        (res.1 = true → res.2.1 = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
        leanTcUnitClean Γc rt tc sh sn ind aData Q res m' := by
      intro Δf ⟨ok, res, err, ⟨⟩⟩ m' hm' hres
      dsimp only [leanTcUnitClean]
      ecallS hext hl.u64VecFree_ok fr fr1 Δf lps k aData aPtrs m' _ hufA hm' fun m1' hm1' => ?_
      ecallS hext hl.dec_ok fr Δf lps k ind m1' _ hm1' hindL fun _ m2' hm2' =>
        fScopedLctxExit hext hl hrest hm2' fun m3' hm3' => hQ ok res err m3' hm3' hres
    ecallS hext hl.tag_expr_ok fr1 ΔC lps k hd hdE m2 _ hm2 hdHd fun m3 hm3 => ?_; dsimp only
    by_cases hht : lkExprCtorTag hdE ≠ 4#32
    · rw [ite_eq_left hht]; exact hClean ΔC _ m3 hm3 fun _ hc => by cases hc
    rw [ite_eq_right hht]
    have hConst : ∃ indNmN ls, hdE = .const indNmN ls := by
      cases hdE <;> simp [lkExprCtorTag] at hht; exact ⟨_, _, rfl⟩
    obtain ⟨indNmN, ls, rfl⟩ := hConst
    ecallS hext hl.ctorGet_ok fr1 ΔC lps k hd (.const indNmN ls) 0#32 m3 _ hm3 hdHd (Or.inl rfl)
      fun iNm m4 hm4 _ _ _ _ _ _ _ _ hiNm _ => ?_
    refine fTcHasEta hext hl hm4 (hiNm rfl _ _ rfl)
      (fun ec mE hmE => hClean ΔC _ mE hmE fun hc => by cases hc)
      fun hasE m5 hm5 hhasE => ?_
    cases hasE
    · simp only [↓reduceIte]; exact hClean ΔC _ m5 hm5 fun _ hc => by cases hc
    simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨ivV, hivV, hEta⟩ := hhasE rfl
    refine fTcGetCinfo hext hl hm5 (hiNm rfl _ _ rfl)
      (fun ec mE hmE => hClean ΔC _ mE hmE fun hc => by cases hc)
      fun iInfo cvalI m6 hm6 hfindI hsdI => ?_
    ecallS hext hl.cinfoIsInduct_ok fr1 ΔC lps k iInfo cvalI m6 _ hm6 hsdI
      fun isI m7 hm7 hisI => ?_; dsimp only
    by_cases hi0 : isI = 0#32
    · rw [ite_eq_left hi0]; exact hClean ΔC _ m7 hm7 fun _ hc => by cases hc
    rw [ite_eq_right hi0]
    obtain ⟨ivV2, rfl⟩ := hisI.mp hi0
    have hivEq : ivV = ivV2 := by
      have h := hivV.symm.trans hfindI; injection h with h'; injection h'
    subst hivEq
    ecallS hext hl.cinfoVal_ok fr1 ΔC lps k iInfo (.inductInfo ivV) m7 _ hm7 hsdI
      fun iv m8 hm8 hiv _ _ => ?_
    ecallS hext hl.inductCtors_ok fr1 ΔC lps k iv ivV m8 _ hm8 (hiv ivV rfl)
      fun ctors m9 hm9 hdCtors hctors => ?_; dsimp only
    by_cases hctBad : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hctBad]; exact hClean ΔC _ m9 hm9 fun _ hc => by cases hc
    rw [ite_eq_right hctBad]
    have hctNe : ivV.ctors ≠ [] := by
      apply hctors
      · intro h0; exact hctBad (Or.inl h0)
      · exact Decidable.of_not_not fun hne => hctBad (Or.inr hne)
    dsimp only [leanTcUnitAfterCtors]
    ecallS hext hl.listHead_ctor_ok fr1 ΔC lps k ctors ivV.ctors m9 _ hm9 hdCtors hctNe
      fun ctorNm m10 hm10 ⟨c0, hctEq, hdc0⟩ => ?_
    refine fTcFindCinfo hext hl hm10 hdc0 fun ctorCi m11 hm11 hcFound => ?_
    by_cases hci0 : ctorCi = 0#64
    · rw [ite_eq_left hci0]
      exact fFail hext hl hm11 fun ec mE hmE => hClean ΔC _ mE hmE fun hc => by cases hc
    rw [ite_eq_right hci0]
    obtain ⟨cvalC, hfindC, hsdC⟩ := hcFound hci0
    have hwfC := hl.inv_ctx_wf fr1 ΔC lps k m11 hm11
    obtain ⟨cvV, rfl, hcvInd, hparamLen, hstrip⟩ :=
      hm.ctor_field_tele hwfC hivV hEta hctEq hfindC (hindApp ▸ htrI) hIT
    ecallS hext hl.cinfoType_ok fr1 ΔC lps k ctorCi (.ctorInfo cvV) m11 _ hm11 hsdC
      fun cTy0 m12 hm12 hdCTy0 => ?_
    ecallS hext hl.cinfoLparams_ok fr1 ΔC lps k ctorCi (.ctorInfo cvV) m12 _ hm12 hsdC
      fun cLps m13 hm13 hdCLps => ?_
    ecallS hext hl.ctorGet_ok fr1 ΔC lps k hd (.const indNmN ls) 1#32 m13 _ hm13 hdHd (Or.inr rfl)
      fun hLvls m14 hm14 _ _ _ _ _ _ _ _ _ hls => ?_
    ecallS hext hl.instLparams_ok fr1 ΔC lps k cTy0 cvV.toConstantVal.type cLps
      cvV.toConstantVal.levelParams hLvls ls m14 _ hm14 hdCTy0 hdCLps (hls rfl _ _ rfl)
      fun ctRaw m15 hm15 hct => ?_
    refine fAdoptExpr hext hl hm15
      (fun ec mE hmE => hClean ΔC _ mE hmE fun hc => by cases hc) fun hct0 => ?_
    let ctE : LkExpr :=
      cvV.toConstantVal.type.instantiateLParamsPure cvV.toConstantVal.levelParams ls
    have hdCt : den.expr ctRaw ctE := hct hct0
    have hploop : ∀ (rem : Nat) (cTy i : BitVec 64) (cTyE : LkExpr) (mP : Mem 64),
        i.toNat + rem = params.length → inv fr1 ΔC lps k mP → den.expr cTy cTyE →
        (∀ bodyE, stripPiN rem cTyE = some bodyE → stripPiN params.length ctE = some bodyE) →
        leanTcUnitParamLoop Γc rt tc st sh sn ind aData aSz Q (rem + 1) cTy i mP := by
      intro rem; induction rem with
      | zero =>
        intro cTy i cTyE mP hi hmP hdC hst
        have hcTyL := hl.liveObj_of_expr _ _ hdC
        dsimp only [leanTcUnitParamLoop]
        have hge : i.ult aSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
        rw [ite_eq_right (by rw [hge]; decide)]
        ecallS hext hl.instRev_u64Vec_ok fr fr1 ΔC lps k cTy cTyE aSz aData aPtrs params mP _
          hufA hmP hdC (by omega) haPtrsLen (fun j hj => haPtrsDen j (by omega))
          fun cty1Raw mP1 hmP1 hcty1 => ?_
        refine fAdoptExpr hext hl hmP1
          (fun ec mE hmE => by
            ecallS hext hl.dec_ok fr1 ΔC lps k cTy mE _ hmE hcTyL fun _ mE1 hmE1 =>
              hClean ΔC _ mE1 hmE1 fun hc => by cases hc) fun hcty10 => ?_
        ecallS hext hl.dec_ok fr1 ΔC lps k cTy mP1 _ hmP1 hcTyL fun _ mP2 hmP2 => ?_
        obtain ⟨cty1', w1, R, hlc1, htr1, hExp1, hT1, hR0, hRbase, hRstep⟩ :=
          hstrip cTyE (hst cTyE rfl)
        exact ⟨k + 1, unitFieldLoop_framed hm hl hext hClean hWhnf hIsProp hUnit hRbase hRstep
          (k + 1) k ΔC cty1Raw (cTyE.instantiatePure 0 params true) cty1' indC' w1 mP2
          (Nat.lt_succ_self _) (Nat.le_refl _) hmP2 (hcty1 hcty10) hlc1 htr1 hExp1 hT1 hR0
          fun hTele => kBack (hm.unit_like_struct_sound hwfC hivV hEta hctEq hfindC hcvInd
            hparamLen (hparamLen ▸ hst cTyE rfl) (hindApp ▸ htrI) htr1 hIT hTele)⟩
      | succ rem' ih =>
        intro cTy i cTyE mP hi hmP hdC hst
        have hcTyL := hl.liveObj_of_expr _ _ hdC
        dsimp only [leanTcUnitParamLoop]
        have hlt : i.ult aSz = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
        rw [ite_eq_left hlt]
        ecallS hext hl.tag_expr_ok fr1 ΔC lps k cTy cTyE mP _ hmP hdC
          fun mP1 hmP1 => ?_; dsimp only
        by_cases hpi7 : lkExprCtorTag cTyE ≠ 7#32
        · rw [ite_eq_left hpi7]
          ecallS hext hl.dec_ok fr1 ΔC lps k cTy mP1 _ hmP1 hcTyL fun _ mP2 hmP2 =>
            hClean ΔC _ mP2 hmP2 fun _ hc => by cases hc
        rw [ite_eq_right hpi7]
        have hPi : ∃ bnE bdE bbE biE, cTyE = .forallE bnE bdE bbE biE := by
          cases cTyE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hPi
        ecallS hext hl.ctorGet_ok fr1 ΔC lps k cTy _ 2#32 mP1 _ hmP1 hdC (Or.inr (Or.inr rfl))
          fun bb mP2 hmP2 _ _ _ _ _ _ _ hbb _ _ => ?_
        have hbbE := hbb rfl _ _ _ _ rfl
        ecallS hext hl.inc_ok fr1 ΔC lps k bb mP2 _ hmP2 (hl.liveObj_of_expr _ _ hbbE)
          fun mP3 hmP3 => ?_
        ecallS hext hl.dec_ok fr1 ΔC lps k cTy mP3 _ hmP3 hcTyL fun _ mP4 hmP4 => ?_
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact ih bb (i + 1#64) bbE mP4 (by omega) hmP4 hbbE
          fun b hb => hst b (by dsimp [stripPiN]; exact hb)
    exact ⟨params.length + 1, hploop params.length ctRaw 0#64 ctE m15 (by simp) hm15 hdCt
      fun _ h => h⟩
  have hpiLoop : ∀ (d : Nat) (ΔC : VLCtx) (ind : BitVec 64) (indE : LkExpr) (indC' : VExpr)
      (wC : VLevel) (mC : Mem 64),
      PiSpineBound env lps.length d ΔC.toVCtx indC' → inv fr ΔC lps k mC →
      den.expr ind indE → lkExprLC indE → TrExprS env lkenv lps ΔC indE indC' →
      env.HasType lps.length ΔC.toVCtx indC' (.sort wC) →
      (env.IsUnitLike lps.length ΔC.toVCtx indC' → env.IsUnitLike lps.length Δ.toVCtx ty') →
      leanTcUnitPiLoop Γc rt tc st pool t sh sn Q (d + 1) ind mC := by
    intro d; induction d with
    | zero =>
      intro ΔC ind indE indC' wC mC hbd hmC hdI hlcI htrI hIT kBack
      dsimp only [leanTcUnitPiLoop]
      ecallS hext hl.tag_expr_ok fr ΔC lps k ind indE mC _ hmC hdI fun m1 hm1 => ?_; dsimp only
      by_cases hpi7 : lkExprCtorTag indE = 7#32
      · have hPi : ∃ bnE bdE bbE biE, indE = .forallE bnE bdE bbE biE := by
          cases indE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hPi
        cases htrI with | @forallE _ _ _ _ _ domV codV _ _ =>
        exact False.elim (hbd domV codV wC hIT)
      · rw [ite_eq_right hpi7]
        exact hAfterPi ΔC ind indE indC' wC m1 hm1 hdI hlcI htrI hIT kBack
    | succ d' ih =>
      intro ΔC ind indE indC' wC mC hsp hmC hdI hlcI htrI hIT kBack
      have hindL := hl.liveObj_of_expr _ _ hdI
      dsimp only [leanTcUnitPiLoop]
      ecallS hext hl.tag_expr_ok fr ΔC lps k ind indE mC _ hmC hdI fun m1 hm1 => ?_; dsimp only
      by_cases hpi7 : lkExprCtorTag indE = 7#32
      · rw [ite_eq_left hpi7]
        have hPi : ∃ bnE bdE bbE biE, indE = .forallE bnE bdE bbE biE := by
          cases indE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hPi
        cases htrI with | @forallE _ _ _ _ _ domV codV htrBd htrBb =>
        have hwfC := hl.inv_ctx_wf fr ΔC lps k m1 hm1
        obtain ⟨uD, wCod, hDomT, hCodT⟩ := hm.forallE_inv hwfC hIT
        obtain ⟨hlcBd, hbvBb0⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcI; exact hlcI)
        have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
        have hCl0 : ∀ Δ' ec m', inv fr Δ' lps k m' →
            cDec Γc rt ind (mScopedLctxExit Γc rt tc sh sn
              (fun m'' => Q (false, false, ec, ()) m'')) m' := by
          intro Δ' ec m' hm'
          ecallS hext hl.dec_ok fr Δ' lps k ind m' _ hm' hindL fun _ m1' hm1' =>
            fScopedLctxExit hext hl hrest hm1' fun m2' hm2' =>
              hQ false false ec m2' hm2' fun hc => by cases hc
        ecallS hext hl.ctorGet_ok fr ΔC lps k ind _ 0#32 m1 _ hm1 hdI (Or.inl rfl)
          fun bn m2 hm2 _ _ _ _ _ hbn _ _ _ _ => ?_
        ecallS hext hl.ctorGet_ok fr ΔC lps k ind _ 1#32 m2 _ hm2 hdI (Or.inr (Or.inl rfl))
          fun bd m3 hm3 _ _ _ _ _ _ hbd _ _ _ => ?_
        ecallS hext hl.binderInfo_ok fr ΔC lps k ind _ m3 _ hm3 hdI trivial fun bi m4 hm4 _ _ => ?_
        ecallS hext hl.mkCdeclFresh_ok fr ΔC lps k bn bnE bd bi bdE domV uD m4 _ hm4
          (hbn rfl _ _ _ _ rfl) (hbd rfl _ _ _ _ rfl) hlcBd htrBd hDomT fun xRaw m5 hfv => ?_
        rcases hfv with ⟨rfl, hm5⟩ | ⟨hx0, fid, hfresh, hdenX, hm5⟩
        · refine fAdoptExpr hext hl hm5 (fun ec mE hmE => hCl0 ΔC ec mE hmE) fun hc => absurd rfl hc
        · let ΔNext := ΔC.pushLam (some fid) domV
          have hxL := hl.liveObj_of_expr _ _ hdenX
          refine fAdoptExpr hext hl hm5 (fun ec mE hmE => hCl0 ΔNext ec mE hmE) fun _ => ?_
          ecallS hext hl.ctorGet_ok fr ΔNext lps k ind _ 2#32 m5 _ hm5 hdI (Or.inr (Or.inr rfl))
            fun bb m6 hm6 _ _ _ _ _ _ _ hbb _ _ => ?_
          ecallS hext hl.inst1_ok fr ΔNext lps k bb xRaw bbE (.fvar fid) m6 _ hm6
            (hbb rfl _ _ _ _ rfl) hdenX fun nxt0Raw m7 hm7 hnxt0 => ?_
          refine fAdoptExpr hext hl hm7
            (fun ec mE hmE => by
              ecallS hext hl.dec_ok fr ΔNext lps k xRaw mE _ hmE hxL fun _ mE1 hmE1 =>
                hCl0 ΔNext ec mE1 hmE1) fun hnxt0Ne => ?_
          have hnxt0L := hl.liveObj_of_expr _ _ (hnxt0 hnxt0Ne)
          have hlc0 : lkExprLC (bbE.instantiatePure 0 [.fvar fid] false) :=
            Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb)
          refine cCall_intro (hWhnf (Nat.le_refl k) hm7
            ⟨_, hnxt0 hnxt0Ne, hlc0, trExprS_open_fvar hfresh hbvBb htrBb⟩ hCodT
            fun nxtRaw m8 hm8 hwhN => ?_)
          refine fAdoptTcRes hext hl hm8
            (fun h0 => let ⟨_, _, hd, _, _, _, _⟩ := hwhN h0; hl.liveObj_of_expr _ _ hd)
            (fun ec mE hmE => by
              ecallS hext hl.dec_ok fr ΔNext lps k nxt0Raw mE _ hmE hnxt0L fun _ mE1 hmE1 => ?_
              ecallS hext hl.dec_ok fr ΔNext lps k xRaw mE1 _ hmE1 hxL fun _ mE2 hmE2 =>
                hCl0 ΔNext ec mE2 hmE2) fun hnxtNe => ?_
          obtain ⟨nxtE, nxt', hdNxt, hlcNxt, htrNxt, _, hwhEq⟩ := hwhN hnxtNe
          ecallS hext hl.dec_ok fr ΔNext lps k ind m8 _ hm8 hindL fun _ m9 hm9 => ?_
          ecallS hext hl.dec_ok fr ΔNext lps k nxt0Raw m9 _ hm9 hnxt0L fun _ m10 hm10 => ?_
          ecallS hext hl.dec_ok fr ΔNext lps k xRaw m10 _ hm10 hxL fun _ m11 hm11 => ?_
          exact ih ΔNext nxtRaw nxtE nxt' wCod m11 (hsp domV codV wC hIT nxt' wCod hwhEq)
            hm11 hdNxt hlcNxt htrNxt hwhEq.refl_r fun huN =>
              kBack (.forallE hDomT (.conv hwhEq.symm huN))
      · rw [ite_eq_right hpi7]
        exact hAfterPi ΔC ind indE indC' wC m1 hm1 hdI hlcI htrI hIT kBack
  exact ⟨d0 + 1, hpiLoop d0 Δ ind0 ind0E ind' w m hd0 hinv hdI0 hlcI0 htrI0 htyEq.refl_r
    fun hu => .conv htyEq.symm hu⟩

/-! ## 4. Master `SF-2c` Assembly & Genuine `UnivHeapDen` + Compiled-C0 Instantiation -/

/-- **Master `SF-2c` Theorem (`mkTcLowerDefEqStructPart`):** constructs ALL `8/8` fields of
`TcLowerDefEqStructPart` (the entire first half of `EngineWpFullCic3.TcLowerDefEqInv` before
`lazy_delta*`) from concrete lower-layer `TcDefEqStructLower` + `TcDefEqMeta` hypotheses! -/
theorem mkTcLowerDefEqStructPart {env lkenv tc rt st pool envP inv den sden Γext}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext) :
    TcLowerDefEqStructPart env lkenv tc rt st pool inv den sden Γext where
  denE_func := hl.denE_func
  is_unit_like_loop_realizes := fun hext => isUnitLikeLoop_framed_realizes hm hl hext
  is_def_eq_binding_realizes := fun hext => isDefEqBinding_framed_realizes hm hl hext
  is_def_eq_app_realizes := fun hext => isDefEqApp_framed_realizes hm hl hext
  is_def_eq_args_realizes := fun hext => isDefEqArgs_framed_realizes hm hl hext
  eta_expand_iota_realizes := fun hext => etaExpandIota_framed_realizes hm hl hext
  try_eta_exp_realizes := fun hext => tryEtaExp_framed_realizes hm hl hext
  try_eta_struct_realizes := fun hext => tryEtaStruct_framed_realizes hm hl hext

/-- **Genuine `UnivHeapDen` + Compiled-C0 Assembly (`mkTcLowerDefEqStructPart_of_univHeapDen`):**
Instantiates `TcLowerDefEqStructPart` directly on `den := (lkConcreteHeapDen rt).toTcDenUnion Reach`
and `sden := toTcStructDenUnion Reach` via `mkTcDefEqStructLower_of_univHeap`, discharging Field 1
(`denE_func`) AND 9 lower-layer extern fields directly from 8 compiled C0 specs (`lkObjTagSpec`,
`lkCtorGetSpec`, `lkTcVecNextCapSpec`, `lkTcU64VecAllocSpec` fresh + grow, `lkTcU64VecFillFwdSpec`,
`lkTcU64VecFreeSpec`, `lkTcObjVecFreeSpec`, `lkTcMkAppSliceSpec`) on `LkLiveHeapInvCoreFramed`! -/
theorem mkTcLowerDefEqStructPart_of_univHeapDen {env lkenv tc rt st pool envP}
    {Reach : LkHeapMap → Prop}
    {inv : TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop} {Γext : Env}
    (hdir : ∀ H1 H2, Reach H1 → Reach H2 →
      ∃ H3, LkHeapWf H3 ∧ LkHeapLe H1 H3 ∧ LkHeapLe H2 H3)
    (hwfReach : ∀ H, Reach H → LkHeapWf H)
    (hInvHeap : ∀ {fr Δ lps k m}, inv fr Δ lps k m →
      ∃ H Core, Reach H ∧
        (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m ∧
        (∀ fr' H' m', Reach H' →
          (LkLiveHeapInvCoreFramed rt H' fr'.allocs ⋆ (fr'.mem ⋆ Core)) m' →
          inv fr' Δ lps k m') ∧
        (∀ p e, ((lkConcreteHeapDen rt).toTcDenUnion Reach).expr p e → LiveExprIn H p e))
    (hTagC0 : ∀ xs m Q X, lkObjTagSpec xs m Q X → Γext "lk_obj_tag" t1 [i32] xs m Q X)
    (hGetC0 : ∀ xs m Q X, lkCtorGetSpec xs m Q X → Γext "lk_ctor_get" [i64, i32] t1 xs m Q X)
    (hNextCapC0 : ∀ xs m Q X, lkTcVecNextCapSpec xs m Q X →
      Γext "lk_tc_vec_next_cap" t2 t1 xs m Q X)
    (hAllocC0 : ∀ xs m Q X, lkTcU64VecAllocSpec xs m Q X →
      Γext "lk_tc_u64_vec_alloc" t3 t1 xs m Q X)
    (hFillC0 : ∀ xs m Q X, lkTcU64VecFillFwdSpec xs m Q X →
      Γext "lk_tc_u64_vec_fill_fwd" t3 t1 xs m Q X)
    (hFreeU64C0 : ∀ xs m Q X, lkTcU64VecFreeSpec xs m Q X →
      Γext "lk_tc_u64_vec_free" t2 [] xs m Q X)
    (hFreeObjC0 : ∀ xs m Q X, lkTcObjVecFreeSpec xs m Q X →
      Γext "lk_tc_obj_vec_free" t3 [] xs m Q X)
    (hMkAppSliceC0 : ∀ xs m Q X, lkTcMkAppSliceSpec xs m Q X →
      Γext "lk_tc_mk_app_slice" t5 t1 xs m Q X)
    (hDecC0 : ∀ {fr : TcFrame} {H Core m v k}, Reach H → (toTcStructDenUnion Reach).liveObj v →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ r H' m', Reach H' → (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' →
        k r m') → lkDecCoreSpec (rt, v, ()) m k (fun _ _ _ _ => False))
    (hIncC0 : ∀ {fr : TcFrame} {H Core m a aE k}, Reach H → LiveExprIn H a aE →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ H' m', Reach H' → LkHeapLe H H' →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k () m') →
      lkIncSpec (a, ()) m k (fun _ _ _ _ => False))
    (hMkAppC0 : ∀ {fr : TcFrame} {H Core m f a fE aE k}, Reach H → LiveExprIn H f fE →
      LiveExprIn H a aE → (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ r H' m', Reach H' → LkHeapLe H H' → (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k (r, ()) m') →
      lkExprMkAppSpec (rt, f, a, ()) m k (fun _ _ _ _ => False))
    (hm : TcDefEqMeta env lkenv ((lkConcreteHeapDen rt).toTcDenUnion Reach).expr)
    (hex : UnivHeapTcExtraExterns env lkenv tc rt st pool envP Reach inv Γext) :
    TcLowerDefEqStructPart env lkenv tc rt st pool inv
      ((lkConcreteHeapDen rt).toTcDenUnion Reach) (toTcStructDenUnion Reach) Γext :=
  mkTcLowerDefEqStructPart hm
    (mkTcDefEqStructLower_of_univHeap hdir hwfReach hInvHeap hTagC0 hGetC0 hNextCapC0 hAllocC0
      hFillC0 hFreeU64C0 hFreeObjC0 hMkAppSliceC0 hDecC0 hIncC0 hMkAppC0 hex)

/-- **Joint Non-Vacuity (`nonvacuity_tcLowerDefEqStructPart_of_empty_cic`):**
On `(VEnv.empty, ({} : LkEnv))`, ALL inductive/structure-$\eta$ fields of `TcDefEqMeta` hold
unconditionally (vacuously on `{}`), and combining standard textbook CIC metatheory of `VEnv.empty`
with the constructive finite-`Mem 64` witness `nonvacuity_tcDefEqStructLower` yields a concrete
inhabitant of `TcLowerDefEqStructPart` together with a live state `inv TcFrame.empty ... m0`! -/
theorem nonvacuity_tcLowerDefEqStructPart_of_empty_cic
    (huniq : ∀ {U Γ e T1 T2}, VEnv.empty.CtxWF U Γ →
      VEnv.empty.HasType U Γ e T1 → VEnv.empty.HasType U Γ e T2 →
      ∃ u, VEnv.empty.IsDefEq U Γ T1 T2 (.sort u))
    (happ : ∀ {U Γ f a T}, VEnv.empty.CtxWF U Γ → VEnv.empty.HasType U Γ (.app f a) T →
      ∃ A B, VEnv.empty.HasType U Γ f (.forallE A B) ∧ VEnv.empty.HasType U Γ a A)
    (hlam : ∀ {U Γ A b T}, VEnv.empty.CtxWF U Γ → VEnv.empty.HasType U Γ (.lam A b) T →
      ∃ u B, VEnv.empty.HasType U Γ A (.sort u) ∧ VEnv.empty.HasType U (A :: Γ) b B)
    (hpi : ∀ {U Γ A B T}, VEnv.empty.CtxWF U Γ → VEnv.empty.HasType U Γ (.forallE A B) T →
      ∃ u v, VEnv.empty.HasType U Γ A (.sort u) ∧ VEnv.empty.HasType U (A :: Γ) B (.sort v))
    (hconst : ∀ {U Γ c ls T}, VEnv.empty.CtxWF U Γ → VEnv.empty.HasType U Γ (.const c ls) T →
      ∃ ci, VEnv.empty.constants c = some ci ∧ ls.length = ci.uvars ∧ (∀ l ∈ ls, l.WF U))
    (htr : ∀ {lps Δ e e1 e2 T}, VEnv.empty.CtxWF lps.length Δ.toVCtx →
      TrExprS VEnv.empty ({} : LkEnv) lps Δ e e1 → TrExprS VEnv.empty ({} : LkEnv) lps Δ e e2 →
      VEnv.empty.HasType lps.length Δ.toVCtx e1 T → VEnv.empty.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    (hstr : ∀ {lps Δ A e e' T}, VEnv.empty.CtxWF lps.length (A :: Δ.toVCtx) → lkExprLC e →
      TrExprS VEnv.empty ({} : LkEnv) lps (Δ.pushLam none A) e e' →
      VEnv.empty.HasType lps.length (A :: Δ.toVCtx) e' T →
      ∃ e0' T0, TrExprS VEnv.empty ({} : LkEnv) lps Δ e e0' ∧
        VEnv.empty.HasType lps.length Δ.toVCtx e0' T0 ∧
        VEnv.empty.IsDefEq lps.length (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T)
    (hspine : ∀ {U Γ T w}, VEnv.empty.CtxWF U Γ → VEnv.empty.HasType U Γ T (.sort w) →
      ∃ d : Nat, PiSpineBound VEnv.empty U d Γ T) :
    ∃ (tc rt st pool : BitVec 64)
      (inv : TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (den : TcDen) (sden : TcStructDen) (Γext : Env) (m0 : Mem 64),
      TcLowerDefEqStructPart VEnv.empty ({} : LkEnv) tc rt st pool inv den sden Γext ∧
      inv TcFrame.empty ⟨[]⟩ [] 0 m0 := by
  have hmEmpty : ∀ denE, TcDefEqMeta VEnv.empty ({} : LkEnv) denE := fun denE =>
    { toTcEnvMeta := TcEnvMeta.of_type_uniq
        ⟨fun _ _ h => (by cases h), fun _ h => False.elim h⟩ huniq
        (fun hwf h => let ⟨uA, _, hA, _⟩ := hpi hwf h; ⟨uA, hA⟩) htr
    , app_inv := happ
    , lam_inv := hlam
    , forallE_inv := hpi
    , const_inv := hconst
    , struct_eta_defeq := fun _ h => by simp [LkEnv.find?] at h
    , struct_eta_proj_typed := fun _ h => by simp [LkEnv.find?] at h
    , hasEta_ctor_arity_bound := fun _ h => by simp [LkEnv.find?] at h
    , unit_like_struct_sound := fun _ h => by simp [LkEnv.find?] at h
    , ctor_field_tele := fun _ h => by simp [LkEnv.find?] at h
    , defeq_cast_v := fun hwf hd ht => let ⟨_, hT⟩ := huniq hwf hd.refl_l ht; .defeq hT hd
    , tr_defeq_v := htr
    , strengthen_lc := hstr
    , pi_spine_bound := hspine }
  obtain ⟨tc, rt, st, pool, envP, inv, den, sden, Γext, m0, hl, hm0⟩ :=
    nonvacuity_tcDefEqStructLower VEnv.empty ({} : LkEnv)
  exact ⟨tc, rt, st, pool, inv, den, sden, Γext, m0,
    mkTcLowerDefEqStructPart (hmEmpty den.expr) hl, hm0⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 etaExpandIota_framed_realizes
#assert_std3 tryEtaStruct_saturated_realizes
#assert_std3 tryEtaStruct_framed_realizes
#assert_std3 isUnitLikeLoop_framed_realizes
#assert_std3 mkTcLowerDefEqStructPart
#assert_std3 mkTcLowerDefEqStructPart_of_univHeapDen
#assert_std3 nonvacuity_tcLowerDefEqStructPart_of_empty_cic

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWp
