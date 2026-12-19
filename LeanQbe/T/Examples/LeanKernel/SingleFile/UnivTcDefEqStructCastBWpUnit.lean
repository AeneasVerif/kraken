/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D 19-Rule `IsDefEqCastB` Structural `DefEq` WPs — Part 4 (`UnivTcDefEqStructCastBWpUnit`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-D Worker `SF-D5a` direct 19-rule
`IsDefEqCastB` realizations for Field `1` (`is_unit_like_loop`) of `SF-C2`'s
`UnivTcFullCicCic3.TcLowerDefEqInvH` (polymorphic `Frame : Type`, heap-indexed `BorrowStepH` /
`FreshOwnedH` / `FreshOwnedBagH` / `LkLctxScopeExtH`, `PiSpineBoundCastB`, `WhnfPiExposedCastB`,
`UnitFieldTeleCastB`, `IsUnitLikeCastB`, `TcCastMeta`, ZERO static `den_2c` freeze!):

- **`isUnitLikeLoop_castB_realizes`**: full 19-rule `IsDefEqCastB` realization covering arbitrary
  `hasEta = true` unit-like structures via `WhnfPiExposedCastB` + `S t` + `UnitFieldTeleCastB` +
  `hm.unit_like_struct_sound`,
- **`isUnitLikeLoop_castB_verbatim_noEta`**: 100% verbatim discharge of
  `UnivTcFullCicCic3.TcLowerDefEqInvH.is_unit_like_loop_realizes` (ZERO `WhnfPiExposedCastB` and
  ZERO `S t`!) on any `lkenv` without `hasEta = true` inductives!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpUnit

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding LkLiveObjAtH lkLiveObjAtH_one lkLiveObjAtH_of_expr lkLiveObjAtH_of_name
    lkLiveObjAtH_mono_on lkLiveObjAtH_mono SameAppHeadH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructCastBWpUnit leaked arch imports: {arch.toList}"

local macro "ecallU1" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

private theorem reach_of_root_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop} {r q : BitVec 64}
    (hclS : HeapClosed H S) (hSr : S r) (hle : LkHeapLeOn S H H')
    (hrq : HeapReach H (fun p => p = r) q) : HeapReach H' (fun p => p = r) q := by
  induction hrq with
  | root h => exact TwoZoneReach.root h
  | @step p0 _ hr hch ih =>
    have hSp : S p0 := by
      clear ih hch
      induction hr with
      | root h => rw [h]; exact hSr
      | step _ hch' ih' => exact hclS _ _ ih' hch'
    exact TwoZoneReach.step ih (twoZoneEdge_mono_on_c hle hSp hch)

private theorem reach_to_closed {H : LkHeapMap} {S : BitVec 64 → Prop} {r q : BitVec 64}
    (hcl : HeapClosed H S) (hSr : S r) (hrq : HeapReach H (fun p => p = r) q) : S q := by
  induction hrq with
  | root h => rw [h]; exact hSr
  | step _ hch ih => exact hcl _ _ ih hch

/-! ## 1. Field 1 (`isUnitLikeLoop_castB_realizes` & `noEta` Verbatim Wrapper) -/

private theorem unitFieldLoop_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H0 : LkHeapMap} {S : BitVec 64 → Prop} {Fr1 : Frame} {k : Nat} {Δ : VLCtx}
    {lps : List LkName} {sh sn ind aData : BitVec 64} {ty' : VExpr} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S)
    (hClean : ∀ Hx curX ΔC (res : Tup Val tExpB) m',
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔC) →
      LctxHeadTrack invH tc Hx ΔC lps curX →
      FreshOwnedBagH H0 Hx S [ind, curX] → invH Hx Fr1 ΔC lps k m' →
      (res.1 = true → res.2.1 = true →
        IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      leanTcUnitClean Γc rt tc sh sn ind aData Q res m')
    (hWhnf : ∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ rE r', LiveExprIn H'' r rE ∧ lkExprLC rE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ' rE ∧
            TrExprS env lkenv lps Δ' rE r' ∧
            WhnfPiExposedCastB InBound bud env oc lps.length v Δ'.toVCtx rE r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hIsProp : ∀ {H' S' Fr' Δ' k1 x xE m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → LiveExprIn H' x xE → lkExprLC xE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE ∨
        ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, invH H'' Fr' Δ' lps k' m'' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' (.sort .zero))) →
        Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hUnit : ∀ {H' S' Fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → invH H' Fr' Δ' lps k' m' →
      LiveFootprint H' S' → S' ty0 → denVOfHC InBound bud env oc lkenv lps v H' Δ' ty0 ty0' →
      InBound (w0.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k' m'' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False))
    {R : VLCtx → VExpr → VExpr → Prop}
    (hRbase : ∀ Δf cur' indF', R Δf cur' indF' →
      (∀ A B wP,
        ¬ IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx cur' (.forallE A B) (.sort wP)) →
      ∃ wF, InBound (wF.eval v) ∧
        IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx cur' indF' (.sort wF))
    (hRstep : ∀ Δf A B indF' fid nxt wN, R Δf (.forallE A B) indF' →
      InBound (wN.eval v) →
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δf.toVCtx) B nxt (.sort wN) →
      R (Δf.pushLam (some fid) A) nxt (indF'.liftN 1 0)) :
    ∀ (fuel kC : Nat) (Hc : LkHeapMap) (cur : BitVec 64) (Δf : VLCtx) (cTy : BitVec 64)
      (cTyE : LkExpr) (cTy' indF' : VExpr) (wC : VLevel) (m0 : Mem 64),
      kC < fuel → kC ≤ k → (∃ lf ld, VLCtxPushFVars Δ lf ld Δf) →
      LctxHeadTrack invH tc Hc Δf lps cur →
      FreshOwnedBagH H0 Hc S [cTy, ind, cur] → LkLiveObjAtH Hc ind →
      invH Hc Fr1 Δf lps kC m0 → LiveExprIn Hc cTy cTyE → lkExprLC cTyE →
      TrExprS env lkenv lps Δf cTyE cTy' →
      WhnfPiExposedCastB InBound bud env oc lps.length v Δf.toVCtx cTyE cTy' →
      InBound (wC.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δf.toVCtx cTy' (.sort wC) → R Δf cTy' indF' →
      (UnitFieldTeleCastB InBound bud env oc lps.length v Δf.toVCtx cTy' indF' →
        IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q fuel cTy m0 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hlt; omega
  | succ fuel' ih =>
    intro kC Hc cur Δf cTy cTyE cTy' indF' wC m0 hlt hkLe hpush htrCur hbag hindL hm0 hdC hlcC
      htrC hExp hBwC hCT hR kTele
    have hfpC := liveFootprint_mono_on hfp0 hbag.1
    have hliveIS : ∀ y ∈ [ind, cur], LkLiveObjAtH Hc y := fun y hy => by
      rcases List.mem_cons.mp hy with h | h1
      · rw [h]; exact hindL
      · rw [List.mem_singleton.mp h1]; exact lctxHeadTrack_live htrCur
    dsimp only [leanTcUnitFieldLoop]
    ecallU1 hext hl.tag_expr_ok Hc Fr1 Δf lps kC cTy cTyE m0 _ hm0 hdC fun m1 hm1 => ?_; dsimp only
    by_cases htag : lkExprCtorTag cTyE ≠ 7#32
    · rw [ite_eq_left htag]
      have hNotPi : ∀ A B wP,
          ¬ IsDefEqCastB InBound bud env oc lps.length v Δf.toVCtx cTy' (.forallE A B) (.sort wP) :=
        fun A B wP h => htag (hExp ⟨A, B, wP, h⟩)
      obtain ⟨wF, hBwF, hEqF⟩ := hRbase Δf cTy' indF' hR hNotPi
      exact fDecBagHeadCastB hext hl hfp0 hbag hliveIS hm1 fun H1 m2 hle1 hbag1 hm2 =>
        hClean H1 cur Δf (true, true, 0#32, ()) m2 hpush
          (lctxHeadTrack_mono_on htrCur (heapClosed_reach Hc _)
            (TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle1)
          hbag1 (hl.inv_mono hkLe hm2) fun _ _ => kTele (.nil hBwF hEqF)
    rw [ite_eq_right htag]
    have hPi : ∃ bnE domE bbE biE, cTyE = .forallE bnE domE bbE biE := by
      cases cTyE <;> simp [lkExprCtorTag] at htag; exact ⟨_, _, _, _, rfl⟩
    obtain ⟨bnE, domE, bbE, biE, rfl⟩ := hPi
    cases htrC with | @forallE _ _ _ _ _ domV codV htrDom htrBb =>
    obtain ⟨uD, hBuD, hDomT⟩ := hm.metaCast.pi_inv hCT
    obtain ⟨wCod, hBwCod, hCodT⟩ := hm.metaCast.pi_inv_cod hCT
    obtain ⟨hlcDom, hbvBb0⟩ := nat_max_eq_zero (by
      dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcC; exact hlcC)
    have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
    let Sc := HeapReach Hc (fun p => S p ∨ p = cTy ∨ p = ind ∨ p = cur)
    have hfpSc : LiveFootprint Hc Sc :=
      liveFootprint_reach (hl.inv_noDangling hm1) fun p hp =>
        hp.elim (hfpC.2 p) fun h => h.elim (· ▸ liveExprIn_liveObjAtH hdC)
          fun h1 => h1.elim (· ▸ hindL) (· ▸ lctxHeadTrack_live htrCur)
    have hSSc : ∀ p, S p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hScCur : Sc cur := TwoZoneReach.root (Or.inr (Or.inr (Or.inr rfl)))
    have hOwnSc : ∀ y ∈ [cTy, ind, cur], Sc y := fun y hy => by
      rcases List.mem_cons.mp hy with h | h1
      · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
      · rcases List.mem_cons.mp h1 with h | h2
        · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl)))
        · rw [List.mem_singleton.mp h2]; exact hScCur
    ecallU1 hext hl.ctorGet_ok Hc Fr1 Δf lps kC cTy _ 1#32 m1 _ hm1 hdC (Or.inr (Or.inl rfl))
      fun hdDom m2 hm2 hclDom _ _ _ _ _ _ hdom _ _ _ => ?_
    have hdomE := hdom rfl _ _ _ _ rfl
    have hScDom : Sc hdDom := hclDom Sc hfpSc.1 (TwoZoneReach.root (Or.inr (Or.inl rfl)))
    have hFieldStep : ∀ H1 k' mS, k' < kC → BorrowStepH Sc Hc H1 →
        invH H1 Fr1 Δf lps k' mS → IsUnitLikeCastB InBound bud env oc lps.length v Δf.toVCtx domV →
        leanTcUnitFieldStep Γc rt tc st sh sn ind aData cTy hdDom Q
          (leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q fuel') mS := by
      intro H1 k' mS hk' hbrC1 hmS hDomUnit
      have hk'Le : k' ≤ k := by omega
      have hbag1 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbag hbrC1
      have hfpSc1 := liveFootprint_mono_on hfpSc hbrC1.1
      have htrCur1 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC1.1
      have hdC1 := liveExprIn_mono_on hbrC1.1 hfpSc.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdC
      have hdomE1 := liveExprIn_mono_on hbrC1.1 hfpSc.1 hScDom hdomE
      dsimp only [leanTcUnitFieldStep]
      ecallU1 hext hl.ctorGet_ok H1 Fr1 Δf lps k' cTy _ 0#32 mS _ hmS hdC1 (Or.inl rfl)
        fun bn mS1 hmS1 _ _ _ _ _ _ hbn _ _ _ _ => ?_
      ecallU1 hext hl.binderInfo_ok H1 Fr1 Δf lps k' cTy _ mS1 _ hmS1 hdC1 trivial
        fun bi mS2 hmS2 _ _ => ?_
      ecallU1 hext hl.mkCdeclFresh_ok H1 Sc Fr1 Δf lps k' cur bn bnE hdDom bi domE domV uD mS2 _
        hmS2 (lctxHeadTrack_cell hl hmS2 htrCur1) hfpSc1 hScCur (hbn rfl _ _ _ _ rfl) hdomE1 hlcDom
        htrDom hBuD hDomT fun xRaw H2 mS3 hbr12 hfv => ?_
      have hfpSc2 := liveFootprint_mono_on hfpSc1 hbr12.1
      rcases hfv with ⟨rfl, hmS3⟩ | ⟨hx0, hfrX, cur', Rcur', fid, hcellCur', hliveCur', _,
          hfreshCur', hExtCur', hfresh, hdenX, hmS3⟩
      · refine fAdoptExprCastB hext hl hmS3 hfpSc2
          (fun ec H3 mE hbr23 hmE => by
            have hbr13 := borrowStepH_trans hbr12 hbr23
            have hbag3 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbag1 hbr13
            have hfpSc3 := liveFootprint_mono_on hfpSc1 hbr13.1
            have htrCur3 := lctxHeadTrack_mono_on htrCur1 hfpSc1.1 hScCur hbr13.1
            exact fDecBagHeadCastB hext hl hfp0 hbag3
              (fun y hy => hfpSc3.2 y (hOwnSc y (List.mem_cons_of_mem _ hy))) hmE
              fun H4 mE1 hle34 hbag4 hmE1 =>
                hClean H4 cur Δf _ mE1 hpush
                  (lctxHeadTrack_mono_on htrCur3 (heapClosed_reach H3 _)
                    (TwoZoneReach.root (Or.inr ⟨cur,
                      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle34)
                  hbag4 (hl.inv_mono hk'Le hmE1) fun hc => by cases hc)
          fun hc => absurd rfl hc
      · let ΔNext := Δf.pushLam (some fid) domV
        have hpushN : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔNext :=
          let ⟨lf, ld, hp⟩ := hpush; ⟨lf ++ [fid], ld ++ [domV], .snoc hp hfresh⟩
        have hbag2 : FreshOwnedBagH H0 H2 S [xRaw, cTy, ind, cur'] :=
          freshOwnedBagH_push_lctx_mid (l1 := [cTy, ind]) (l2 := []) hSSc hOwnSc hbag1 hfrX
            hfreshCur' hExtCur'
        have htrCur2 := lctxHeadTrack_init hmS3 hcellCur' hliveCur'
        dsimp only [mAdoptExpr]; rw [ite_eq_right hx0]
        have hdC2 := liveExprIn_mono_on hbr12.1 hfpSc1.1
          (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdC1
        ecallU1 hext hl.ctorGet_ok H2 Fr1 ΔNext lps k' cTy _ 2#32 mS3 _ hmS3 hdC2
          (Or.inr (Or.inr rfl)) fun bb mS4 hmS4 _ _ _ _ _ _ _ _ hbb _ _ => ?_
        let S2 := HeapReach H2 (fun p => Sc p ∨ p = xRaw ∨ p = cur')
        have hfpS2 : LiveFootprint H2 S2 :=
          liveFootprint_reach (hl.inv_noDangling hmS4) fun p hp =>
            hp.elim (hfpSc2.2 p) fun h => h.elim (· ▸ liveExprIn_liveObjAtH hdenX) (· ▸ hliveCur')
        have hScS2 : ∀ p, Sc p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hSS2 : ∀ p, S p → S2 p := fun p hp => hScS2 p (hSSc p hp)
        have hS2Cur' : S2 cur' := TwoZoneReach.root (Or.inr (Or.inr rfl))
        have hOwnS2 : ∀ y ∈ [xRaw, cTy, ind, cur'], S2 y := fun y hy => by
          rcases List.mem_cons.mp hy with h | h1
          · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · rcases List.mem_cons.mp h1 with h | h2
            · rw [h]; exact hScS2 cTy (TwoZoneReach.root (Or.inr (Or.inl rfl)))
            · rcases List.mem_cons.mp h2 with h | h3
              · rw [h]; exact hScS2 ind (TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl))))
              · rw [List.mem_singleton.mp h3]; exact hS2Cur'
        ecallU1 hext hl.inst1_ok H2 S2 Fr1 ΔNext lps k' bb xRaw bbE (.fvar fid) mS4 _ hmS4 hfpS2
          (hbb rfl _ _ _ _ rfl) hdenX fun nxt0Raw H3 mS5 hbr23 hmS5 hnxt0 => ?_
        have hfpS3 := liveFootprint_mono_on hfpS2 hbr23.1
        refine fAdoptExprCastB hext hl hmS5 hfpS3
          (fun ec H4 mE hbr34 hmE => by
            have hbr24 := borrowStepH_trans hbr23 hbr34
            have hbag4 := freshOwnedBagH_comp_borrow hSS2 hOwnS2 hbag2 hbr24
            have hfpS4 := liveFootprint_mono_on hfpS2 hbr24.1
            have htrCur4 := lctxHeadTrack_mono_on htrCur2 hfpS2.1 hS2Cur' hbr24.1
            have hlive4 : ∀ y ∈ [cTy, ind, cur'], LkLiveObjAtH H4 y :=
              fun y hy => hfpS4.2 y (hOwnS2 y (List.mem_cons_of_mem _ hy))
            refine fDecBagHeadCastB hext hl hfp0 hbag4 hlive4 hmE fun H5 mE1 hle45 hbag5 hmE1 =>
              have htrCur5 := lctxHeadTrack_mono_on htrCur4 (heapClosed_reach H4 _)
                (TwoZoneReach.root (Or.inr ⟨cur',
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle45
              fDecBagHeadCastB hext hl hfp0 hbag5
                (fun y hy => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag4.1)
                  (hl.inv_noDangling hmE) hlive4 hle45 (List.mem_cons_of_mem _ hy))
                hmE1 fun H6 mE2 hle56 hbag6 hmE2 =>
                hClean H6 cur' ΔNext _ mE2 hpushN
                  (lctxHeadTrack_mono_on htrCur5 (heapClosed_reach H5 _)
                    (TwoZoneReach.root (Or.inr ⟨cur',
                      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle56)
                  hbag6 (hl.inv_mono hk'Le hmE2) fun hc => by cases hc)
          fun hnxt0Ne => ?_
        obtain ⟨hfrNxt0, hdenNxt0⟩ := hnxt0 hnxt0Ne
        have hbag3 := freshOwnedBagH_push_fresh hSS2 hOwnS2 hbag2 hfrNxt0
        have htrCur3 := lctxHeadTrack_mono_on htrCur2 hfpS2.1 hS2Cur' hbr23.1
        let S3 := HeapReach H3 (fun p => S2 p ∨ p = nxt0Raw)
        have hfpS3' : LiveFootprint H3 S3 :=
          liveFootprint_reach (hl.inv_noDangling hmS5) fun p hp =>
            hp.elim (hfpS3.2 p) (· ▸ liveExprIn_liveObjAtH hdenNxt0)
        have hS2S3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hSS3 : ∀ p, S p → S3 p := fun p hp => hS2S3 p (hSS2 p hp)
        have hOwnS3 : ∀ y ∈ [nxt0Raw, xRaw, cTy, ind, cur'], S3 y := fun y hy => by
          rcases List.mem_cons.mp hy with h | h1
          · rw [h]; exact TwoZoneReach.root (Or.inr rfl)
          · exact hS2S3 y (hOwnS2 y h1)
        have hlc0 : lkExprLC (bbE.instantiatePure 0 [.fvar fid] false) :=
          Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb)
        refine cCall_intro (hWhnf hk'Le hmS5 hfpS3' (TwoZoneReach.root (Or.inr rfl))
          ⟨_, hdenNxt0, hlc0, hm.cohSub _, trExprS_open_fvar hfresh hbvBb htrBb⟩ hCodT
          fun nxtRaw H4 mS6 hbr34 hmS6 hwhN => ?_)
        refine fAdoptTcResCastB hext hl hfpS3' hbr34 hmS6 (fun h0 => (hwhN h0).1)
          (fun ec H5 mE hbr35 hmE => by
            have hbag5 := freshOwnedBagH_comp_borrow hSS3 hOwnS3 hbag3 hbr35
            have hfpS5 := liveFootprint_mono_on hfpS3' hbr35.1
            have htrCur5 := lctxHeadTrack_mono_on htrCur3 hfpS3'.1 (hS2S3 cur' hS2Cur') hbr35.1
            have hlive5 : ∀ y ∈ [xRaw, cTy, ind, cur'], LkLiveObjAtH H5 y :=
              fun y hy => hfpS5.2 y (hS2S3 y (hOwnS2 y hy))
            refine fDecBagHeadCastB hext hl hfp0 hbag5 hlive5 hmE fun H6 mE1 hle56 hbag6 hmE1 => ?_
            have hlive6 : ∀ y ∈ [cTy, ind, cur'], LkLiveObjAtH H6 y := fun y hy =>
              liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5.1) (hl.inv_noDangling hmE)
                hlive5 hle56 (List.mem_cons_of_mem _ hy)
            have htrCur6 := lctxHeadTrack_mono_on htrCur5 (heapClosed_reach H5 _)
              (TwoZoneReach.root (Or.inr ⟨cur', List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hle56
            refine fDecBagHeadCastB hext hl hfp0 hbag6 hlive6 hmE1 fun H7 mE2 hle67 hbag7 hmE2 =>
              have htrCur7 := lctxHeadTrack_mono_on htrCur6 (heapClosed_reach H6 _)
                (TwoZoneReach.root (Or.inr ⟨cur',
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle67
              fDecBagHeadCastB hext hl hfp0 hbag7
                (fun y hy => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag6.1)
                  (hl.inv_noDangling hmE1) hlive6 hle67 (List.mem_cons_of_mem _ hy))
                hmE2 fun H8 mE3 hle78 hbag8 hmE3 =>
                hClean H8 cur' ΔNext _ mE3 hpushN
                  (lctxHeadTrack_mono_on htrCur7 (heapClosed_reach H7 _)
                    (TwoZoneReach.root (Or.inr ⟨cur',
                      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle78)
                  hbag8 (hl.inv_mono hk'Le hmE3) fun hc => by cases hc)
          fun hnxtNe => ?_
        obtain ⟨hfrNxt, nxtE, nxt', hdNxt, hlcNxt, _, htrNxt, hExpNxt, hwhEq⟩ := hwhN hnxtNe
        have hbag4 := freshOwnedBagH_push_fresh hSS3 hOwnS3 hbag3 hfrNxt
        have hfpS4 := liveFootprint_mono_on hfpS3' hbr34.1
        have htrCur4 := lctxHeadTrack_mono_on htrCur3 hfpS3'.1 (hS2S3 cur' hS2Cur') hbr34.1
        have hbag4' : FreshOwnedBagH H0 H4 S [cTy, nxt0Raw, xRaw, nxtRaw, ind, cur'] :=
          freshOwnedBagH_perm (by
            have h1 : [nxtRaw, nxt0Raw, xRaw, cTy, ind, cur'].Perm
                [cTy, nxt0Raw, xRaw, nxtRaw, ind, cur'] := by
              have hA := List.Perm.swap nxt0Raw nxtRaw [xRaw, cTy, ind, cur']
              have hB := List.Perm.cons nxt0Raw (List.Perm.swap xRaw nxtRaw [cTy, ind, cur'])
              have hC :=
                List.Perm.cons nxt0Raw (List.Perm.cons xRaw (List.Perm.swap cTy nxtRaw [ind, cur']))
              have hD := List.Perm.cons nxt0Raw (List.Perm.swap cTy xRaw [nxtRaw, ind, cur'])
              have hE := List.Perm.swap cTy nxt0Raw [xRaw, nxtRaw, ind, cur']
              exact hA.trans (hB.trans (hC.trans (hD.trans hE)))
            exact h1) hbag4
        have hlive4 : ∀ y ∈ [nxt0Raw, xRaw, nxtRaw, ind, cur'], LkLiveObjAtH H4 y := fun y hy => by
          rcases List.mem_cons.mp hy with h | h1
          · rw [h]; exact hfpS4.2 nxt0Raw (TwoZoneReach.root (Or.inr rfl))
          · rcases List.mem_cons.mp h1 with h | h2
            · rw [h]; exact hfpS4.2 xRaw (hS2S3 xRaw (TwoZoneReach.root (Or.inr (Or.inl rfl))))
            · rcases List.mem_cons.mp h2 with h | h3
              · rw [h]; exact liveExprIn_liveObjAtH hdNxt
              · rcases List.mem_cons.mp h3 with h | h4
                · rw [h]; exact hfpS4.2 ind
                    (hS2S3 ind (hScS2 ind (TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl))))))
                · rw [List.mem_singleton.mp h4]; exact hfpS4.2 cur' (hS2S3 cur' hS2Cur')
        refine fDecBagHeadCastB hext hl hfp0 hbag4' hlive4 hmS6 fun H5 mS7 hle45 hbag5 hmS7 => ?_
        have hlive5 : ∀ y ∈ [xRaw, nxtRaw, ind, cur'], LkLiveObjAtH H5 y := fun y hy =>
          liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag4'.1) (hl.inv_noDangling hmS6)
            hlive4 hle45 (List.mem_cons_of_mem _ hy)
        have htrCur5 := lctxHeadTrack_mono_on htrCur4 (heapClosed_reach H4 _)
          (TwoZoneReach.root (Or.inr ⟨cur', List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl⟩)) hle45
        refine fDecBagHeadCastB hext hl hfp0 hbag5 hlive5 hmS7 fun H6 mS8 hle56 hbag6 hmS8 => ?_
        have hlive6 : ∀ y ∈ [nxtRaw, ind, cur'], LkLiveObjAtH H6 y := fun y hy =>
          liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5.1) (hl.inv_noDangling hmS7)
            hlive5 hle56 (List.mem_cons_of_mem _ hy)
        have htrCur6 := lctxHeadTrack_mono_on htrCur5 (heapClosed_reach H5 _)
          (TwoZoneReach.root (Or.inr ⟨cur', List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hle56
        refine fDecBagHeadCastB hext hl hfp0 hbag6 hlive6 hmS8 fun H7 mS9 hle67 hbag7 hmS9 => ?_
        have htrCur7 := lctxHeadTrack_mono_on htrCur6 (heapClosed_reach H6 _)
          (TwoZoneReach.root (Or.inr ⟨cur',
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle67
        have hdNxt5 := liveExprIn_of_reach_mem hle45
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdNxt
        have hdNxt6 :=
          liveExprIn_of_reach_mem hle56 (List.mem_cons_of_mem _ List.mem_cons_self) hdNxt5
        have hdNxt7 := liveExprIn_of_reach_mem hle67 List.mem_cons_self hdNxt6
        have hind7 := liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag6.1)
          (hl.inv_noDangling hmS8) hlive6 hle67 (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ih k' H7 cur' ΔNext nxtRaw nxtE nxt' (indF'.liftN 1 0) wCod mS9 (by omega) hk'Le
          hpushN
          htrCur7 hbag7 hind7 hmS9 hdNxt7 hlcNxt htrNxt hExpNxt hBwCod (IsDefEqCastB.refl_r hwhEq)
          (hRstep Δf domV codV indF' fid nxt' wCod hR hBwCod hwhEq)
          fun hTeleN => kTele (.cons hBuD hDomT hDomUnit hBwCod hwhEq hTeleN)
    dsimp only [mTcIsPropCall]
    have hPreDom : TcInferPreCastB InBound bud env oc lkenv lps v Δf true domE ∨
        ∃ uE u', lkStripMData domE = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
      by_cases hmd : ∃ uE u', lkStripMData domE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
      · exact Or.inr hmd
      · exact Or.inl ⟨(fun hc => by cases hc), fun _ => ⟨⟨domV, .sort uD, htrDom, hDomT⟩,
          fun uE u' h1 h2 => absurd ⟨uE, u', h1, h2⟩ hmd⟩⟩
    refine cCall_intro (hIsProp hkLe hm2 hfpSc hScDom hdomE hlcDom hPreDom
      fun res H1 m3 hbrC1 hm3 hisP => ?_); dsimp only
    have hfpSc1 := liveFootprint_mono_on hfpSc hbrC1.1
    by_cases hr2 : res = 2#32
    · rw [ite_eq_left hr2]
      refine fErrCodeCastB hext hl hm3 hfpSc1 fun ec H2 m4 hbr12 hm4 => ?_
      have hbrC2 := borrowStepH_trans hbrC1 hbr12
      have hbag2 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbag hbrC2
      have hfpSc2 := liveFootprint_mono_on hfpSc hbrC2.1
      have htrCur2 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC2.1
      exact fDecBagHeadCastB hext hl hfp0 hbag2
        (fun y hy => hfpSc2.2 y (hOwnSc y (List.mem_cons_of_mem _ hy))) hm4
        fun H3 m5 hle23 hbag3 hm5 =>
          hClean H3 cur Δf _ m5 hpush
            (lctxHeadTrack_mono_on htrCur2 (heapClosed_reach H2 _)
              (TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
              hle23)
            hbag3 (hl.inv_mono hkLe hm5) fun hc => by cases hc
    rw [ite_eq_right hr2]
    obtain ⟨k', hk', hm3', hProp⟩ := hisP hr2
    by_cases hr1 : res = 1#32
    · rw [decide_eq_true hr1]; simp only [↓reduceIte]
      obtain ⟨_, x', htrX', hPropX⟩ := hProp hr1
      have hdomProp : HasTypeCastB InBound bud env oc lps.length v Δf.toVCtx domV (.sort .zero) :=
        IsDefEqCastB.refl_r (hm.tr_defeq_same htrX' htrDom hPropX)
      exact hFieldStep H1 k' m3 hk' hbrC1 hm3' (.prop hdomProp)
    · rw [decide_eq_false hr1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hdomE1 := liveExprIn_mono_on hbrC1.1 hfpSc.1 hScDom hdomE
      refine cCall_intro (hUnit (by omega) hm3' hfpSc1 hScDom
        ⟨domE, hdomE1, hlcDom, hm.cohSub _, htrDom⟩ hBuD hDomT
        fun ok hu err H2 m4 hbr12 hm4 hU => ?_); dsimp only
      have hbrC2 := borrowStepH_trans hbrC1 hbr12
      have hbag2 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbag hbrC2
      have hfpSc2 := liveFootprint_mono_on hfpSc hbrC2.1
      have htrCur2 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC2.1
      cases ok
      · simp only [↓reduceIte]
        exact fDecBagHeadCastB hext hl hfp0 hbag2
          (fun y hy => hfpSc2.2 y (hOwnSc y (List.mem_cons_of_mem _ hy))) hm4
          fun H3 m5 hle23 hbag3 hm5 =>
            hClean H3 cur Δf _ m5 hpush
              (lctxHeadTrack_mono_on htrCur2 (heapClosed_reach H2 _)
                (TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
                hle23)
              hbag3 (hl.inv_mono (by omega) hm5) fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases hu
      · simp only [↓reduceIte]
        exact fDecBagHeadCastB hext hl hfp0 hbag2
          (fun y hy => hfpSc2.2 y (hOwnSc y (List.mem_cons_of_mem _ hy))) hm4
          fun H3 m5 hle23 hbag3 hm5 =>
            hClean H3 cur Δf _ m5 hpush
              (lctxHeadTrack_mono_on htrCur2 (heapClosed_reach H2 _)
                (TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
                hle23)
              hbag3 (hl.inv_mono (by omega) hm5) fun _ hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact hFieldStep H2 k' m4 hk' hbrC2 hm4 (hU rfl rfl)

private theorem unitAfterPi_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    {Pwhnf : VLCtx → LkExpr → VExpr → Prop}
    {H0 Hc : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {k : Nat} {Δ ΔC : VLCtx}
    {lps : List LkName} {t sh sn cur ind : BitVec 64} {indE : LkExpr} {ty' indC' : VExpr}
    {wC : VLevel} {m1 : Mem 64} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S) (hSsh : S sh)
    (hHasEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = true →
      (∀ Δ' rE r', Pwhnf Δ' rE r' →
        WhnfPiExposedCastB InBound bud env oc lps.length v Δ'.toVCtx rE r') ∧ S t)
    (hrest2 : ∀ H' S' Δ1 k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      invH H' Fr Δ1 lps k' m' →
      ∃ cur0 oldN R', (cell64 (tc + 8#64) cur0 ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          invH H' Fr Δ lps k' m'')
    (hWhnf : ∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ rE r', LiveExprIn H'' r rE ∧ lkExprLC rE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ' rE ∧
            TrExprS env lkenv lps Δ' rE r' ∧ Pwhnf Δ' rE r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hIsProp : ∀ {H' S' Fr' Δ' k1 x xE m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → LiveExprIn H' x xE → lkExprLC xE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE ∨
        ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, invH H'' Fr' Δ' lps k' m'' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' (.sort .zero))) →
        Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hUnit : ∀ {H' S' Fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → invH H' Fr' Δ' lps k' m' →
      LiveFootprint H' S' → S' ty0 → denVOfHC InBound bud env oc lkenv lps v H' Δ' ty0 ty0' →
      InBound (w0.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k' m'' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m')
    (hpush : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔC)
    (htrCur : LctxHeadTrack invH tc Hc ΔC lps cur)
    (hbagC : FreshOwnedBagH H0 Hc S [ind, cur])
    (hm1 : invH Hc Fr ΔC lps k m1) (hdI : LiveExprIn Hc ind indE)
    (htrI : TrExprS env lkenv lps ΔC indE indC')
    (hBwC : InBound (wC.eval v))
    (hIT : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx indC' (.sort wC))
    (kBack : IsUnitLikeCastB InBound bud env oc lps.length v ΔC.toVCtx indC' →
      IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') :
    leanTcUnitAfterPi Γc rt tc st pool t sh sn ind Q m1 := by
  have hfpC := liveFootprint_mono_on hfp0 hbagC.1
  let Sc := HeapReach Hc (fun p => S p ∨ p = ind ∨ p = cur)
  have hfpSc : LiveFootprint Hc Sc :=
    liveFootprint_reach (hl.inv_noDangling hm1) fun p hp =>
      hp.elim (hfpC.2 p) fun h =>
        h.elim (· ▸ liveExprIn_liveObjAtH hdI) (· ▸ lctxHeadTrack_live htrCur)
  have hSSc : ∀ p, S p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hScCur : Sc cur := TwoZoneReach.root (Or.inr (Or.inr rfl))
  have hOwnSc : ∀ y ∈ [ind, cur], Sc y := fun y hy => by
    rcases List.mem_cons.mp hy with h | h1
    · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · rw [List.mem_singleton.mp h1]; exact hScCur
  dsimp only [leanTcUnitAfterPi]
  refine fCollectAppArgsCastB hext hl hm1 hdI
    (fun m2 hm2 => by
      rw [ite_eq_left rfl]
      refine fFailCastB hext hl hm2 hfpSc (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m3 hbr1 hm3 => ?_
      dsimp only [leanTcUnitClean]
      ecallU1 hext hl.u64VecFree_ok H1 Fr Fr ΔC lps k 0#64 [] m3 _ (u64VecFrameF_nil fops Fr) hm3
        fun m4 hm4 => ?_
      have hbag1 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbr1
      have htr1 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbr1.1
      refine fDecBagHeadCastB hext hl hfp0 hbag1
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact lctxHeadTrack_live htr1) hm4
        fun H2 m5 hle12 hbag2 hm5 =>
          fScopedLctxExitBagCastB hext hl hfp0 hfp0 hSsh hbag2.1
            (lctxHeadTrack_mono_on htr1 (heapClosed_reach H1 _)
              (TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)) hle12)
            hbag2 (fun _ h => by cases h) hm5 hrest2 fun H3 m6 _ hbag3 hm6 =>
              hQ false false ec H3 m6 (freshOwnedBagH_to_borrow hbag3) hm6 fun hc => by cases hc)
    fun aData aSz hd hdE params aPtrs Fr1 m2 hhd0 hindApp _ hdHd haSzLen haPtrsLen _ haPtrsDen
      hclInd hufA hm2 => ?_
  rw [ite_eq_right hhd0]
  have hClean : ∀ Hx curX Δf (res : Tup Val tExpB) m',
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δf) →
      LctxHeadTrack invH tc Hx Δf lps curX →
      FreshOwnedBagH H0 Hx S [ind, curX] → invH Hx Fr1 Δf lps k m' →
      (res.1 = true → res.2.1 = true →
        IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      leanTcUnitClean Γc rt tc sh sn ind aData Q res m' := by
    intro Hx curX Δf ⟨ok, res, err, ⟨⟩⟩ m' _ htrX hbagX hm' hres
    dsimp only [leanTcUnitClean]
    ecallU1 hext hl.u64VecFree_ok Hx Fr Fr1 Δf lps k aData aPtrs m' _ hufA hm' fun m1' hm1' => ?_
    exact fDecBagHeadCastB hext hl hfp0 hbagX
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact lctxHeadTrack_live htrX) hm1'
      fun Hy m2' hleXY hbagY hm2' =>
        fScopedLctxExitBagCastB hext hl hfp0 hfp0 hSsh hbagY.1
          (lctxHeadTrack_mono_on htrX (heapClosed_reach Hx _)
            (TwoZoneReach.root (Or.inr ⟨curX, List.mem_cons_self, rfl⟩)) hleXY)
          hbagY (fun _ h => by cases h) hm2' hrest2 fun Hz m3' _ hbagZ hm3' =>
            hQ ok res err Hz m3' (freshOwnedBagH_to_borrow hbagZ) hm3' hres
  ecallU1 hext hl.tag_expr_ok Hc Fr1 ΔC lps k hd hdE m2 _ hm2 hdHd fun m3 hm3 => ?_; dsimp only
  by_cases hht : lkExprCtorTag hdE ≠ 4#32
  · rw [ite_eq_left hht]; exact hClean Hc cur ΔC _ m3 hpush htrCur hbagC hm3 fun _ hc => by cases hc
  rw [ite_eq_right hht]
  have hConst : ∃ indNmN ls, hdE = .const indNmN ls := by
    cases hdE <;> simp [lkExprCtorTag] at hht; exact ⟨_, _, rfl⟩
  obtain ⟨indNmN, ls, rfl⟩ := hConst
  ecallU1 hext hl.ctorGet_ok Hc Fr1 ΔC lps k hd (.const indNmN ls) 0#32 m3 _ hm3 hdHd (Or.inl rfl)
    fun iNm m4 hm4 hclInm _ _ _ _ _ _ _ _ hiNm _ => ?_
  have hScHd : Sc hd := (hclInd Sc hfpSc.1 (TwoZoneReach.root (Or.inr (Or.inl rfl)))).1
  have hScInm : Sc iNm := hclInm Sc hfpSc.1 hScHd
  refine fTcHasEtaCastB hext hl hm4 hfpSc hScInm (hiNm rfl _ _ rfl) henv0
    (fun ec H1 mE hbr1 hmE =>
      hClean H1 cur ΔC _ mE hpush (lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbr1.1)
        (freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbr1) hmE
        fun hc => by cases hc)
    fun hasE H1 m5 hbrC1 hm5 hhasE => ?_
  have hbag1 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbrC1
  have hfpSc1 := liveFootprint_mono_on hfpSc hbrC1.1
  have htr1 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC1.1
  cases hasE
  · simp only [↓reduceIte]; exact hClean H1 cur ΔC _ m5 hpush htr1 hbag1 hm5 fun _ hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]
  obtain ⟨ivV, hivV, hEta⟩ := hhasE rfl
  obtain ⟨hExpW, hSt⟩ := hHasEta indNmN ivV hivV hEta
  have hiNm1 := liveNameIn_mono_on hbrC1.1 hfpSc.1 hScInm (hiNm rfl _ _ rfl)
  refine fTcGetCinfoCastB hext hl hm5 hfpSc1 hScInm hiNm1 henv0
    (fun ec H2 mE hbr12 hmE =>
      hClean H2 cur ΔC _ mE hpush (lctxHeadTrack_mono_on htr1 hfpSc1.1 hScCur hbr12.1)
        (freshOwnedBagH_comp_borrow hSSc hOwnSc hbag1 hbr12) hmE
        fun hc => by cases hc)
    fun iInfo cvalI H2 m6 hbr12 hm6 hfindI hsdI => ?_
  have hbrC2 := borrowStepH_trans hbrC1 hbr12
  have hbag2 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbrC2
  have hfpSc2 := liveFootprint_mono_on hfpSc hbrC2.1
  have htr2 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC2.1
  ecallU1 hext hl.cinfoIsInduct_ok H2 Fr1 ΔC lps k iInfo cvalI m6 _ hm6 hsdI
    fun isI m7 hm7 hisI => ?_; dsimp only
  by_cases hi0 : isI = 0#32
  · rw [ite_eq_left hi0]; exact hClean H2 cur ΔC _ m7 hpush htr2 hbag2 hm7 fun _ hc => by cases hc
  rw [ite_eq_right hi0]
  obtain ⟨ivV2, rfl⟩ := hisI.mp hi0
  have hivEq : ivV = ivV2 := by
    have h := hivV.symm.trans hfindI; injection h with h'; injection h'
  subst hivEq
  ecallU1 hext hl.cinfoVal_ok H2 Fr1 ΔC lps k iInfo (.inductInfo ivV) m7 _ hm7 hsdI
    fun iv m8 hm8 hiv _ _ => ?_
  ecallU1 hext hl.inductCtors_ok H2 Fr1 ΔC lps k iv ivV m8 _ hm8 (hiv ivV rfl)
    fun ctors m9 hm9 hdCtors hctors => ?_; dsimp only
  by_cases hctBad : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hctBad]
    exact hClean H2 cur ΔC _ m9 hpush htr2 hbag2 hm9 fun _ hc => by cases hc
  rw [ite_eq_right hctBad]
  have hctNe : ivV.ctors ≠ [] := by
    apply hctors
    · intro h0; exact hctBad (Or.inl h0)
    · exact Decidable.of_not_not fun hne => hctBad (Or.inr hne)
  dsimp only [leanTcUnitAfterCtors]
  ecallU1 hext hl.listHead_ctor_ok H2 Fr1 ΔC lps k ctors ivV.ctors m9 _ hm9 hdCtors hctNe
    fun ctorNm m10 hm10 ⟨c0, hctEq, hdc0⟩ => ?_
  let Sct := HeapReach H2 (fun p => Sc p ∨ p = ctorNm)
  have hfpSct : LiveFootprint H2 Sct :=
    liveFootprint_reach (hl.inv_noDangling hm10) fun p hp =>
      hp.elim (hfpSc2.2 p) (· ▸ liveNameIn_liveObjAtH_c hdc0)
  have hScSct : ∀ p, Sc p → Sct p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSSct : ∀ p, S p → Sct p := fun p hp => hScSct p (hSSc p hp)
  refine fTcFindCinfoCastB hext hl hm10 hfpSct hdc0 henv0 fun ctorCi H3 m11 hbr23 hm11 hcFound => ?_
  have hfpSct3 := liveFootprint_mono_on hfpSct hbr23.1
  have hbrC3 : BorrowStepH Sc Hc H3 := borrowStepH_trans hbrC2 (borrowStepH_anti hScSct hbr23)
  have hbag3 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbrC3
  have htr3 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC3.1
  by_cases hci0 : ctorCi = 0#64
  · rw [ite_eq_left hci0]
    exact fFailCastB hext hl hm11 hfpSct3 (hfpSct3.2 t (hSSct t hSt)) (Or.inl rfl)
      (hfpSct3.2 ctorNm (TwoZoneReach.root (Or.inr rfl)))
      fun ec H4 mE hbr34 hmE =>
        hClean H4 cur ΔC _ mE hpush
          (lctxHeadTrack_mono_on htr3 hfpSct3.1 (hScSct cur hScCur) hbr34.1)
          (freshOwnedBagH_comp_borrow hSSct
            (fun y hy => hScSct y (hOwnSc y hy)) hbag3 hbr34) hmE fun hc => by cases hc
  rw [ite_eq_right hci0]
  obtain ⟨cvalC, hfindC, hsdC⟩ := hcFound hci0
  obtain ⟨cvV, rfl, hcvInd, hparamLen, hredCty, hlpsLt, hlsLt, hstrip⟩ :=
    hm.ctor_field_tele hivV hEta hctEq hfindC (hindApp ▸ htrI) hBwC hIT
  ecallU1 hext hl.cinfoType_ok H3 Fr1 ΔC lps k ctorCi (.ctorInfo cvV) m11 _ hm11 hsdC
    fun cTy0 m12 hm12 hdCTy0 => ?_
  ecallU1 hext hl.cinfoLparams_ok H3 Fr1 ΔC lps k ctorCi (.ctorInfo cvV) m12 _ hm12 hsdC
    fun cLps m13 hm13 hdCLps => ?_
  have hdHd3 := liveExprIn_mono_on hbrC3.1 hfpSc.1 hScHd hdHd
  ecallU1 hext hl.ctorGet_ok H3 Fr1 ΔC lps k hd (.const indNmN ls) 1#32 m13 _ hm13 hdHd3
    (Or.inr rfl) fun hLvls m14 hm14 _ _ _ _ _ _ _ _ _ _ hls => ?_
  have hfpSc3 := liveFootprint_mono_on hfpSc hbrC3.1
  obtain ⟨hlsDen, hlsDb⟩ := hls rfl _ _ rfl
  ecallU1 hext hl.instLparams_ok H3 Sc Fr1 ΔC lps k cTy0 cvV.toConstantVal.type cLps
    cvV.toConstantVal.levelParams hLvls ls m14 _ hm14 hfpSc3 hdCTy0 hredCty hdCLps hlsDen hlsDb
    hlpsLt hlsLt fun ctRaw H4 m15 hbr34 hm15 hct => ?_
  have hbrC4 := borrowStepH_trans hbrC3 hbr34
  have hfpSc4 := liveFootprint_mono_on hfpSc hbrC4.1
  have htr4 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC4.1
  refine fAdoptExprCastB hext hl hm15 hfpSc4
    (fun ec H5 mE hbr45 hmE =>
      hClean H5 cur ΔC _ mE hpush (lctxHeadTrack_mono_on htr4 hfpSc4.1 hScCur hbr45.1)
        (freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC (borrowStepH_trans hbrC4 hbr45)) hmE
        fun hc => by cases hc)
    fun hct0 => ?_
  let ctE : LkExpr :=
    cvV.toConstantVal.type.instantiateLParamsPure cvV.toConstantVal.levelParams ls
  obtain ⟨hfrCt, hdCt⟩ := hct hct0
  have hbag4 : FreshOwnedBagH H0 H4 S [ctRaw, ind, cur] :=
    freshOwnedBagH_push_fresh hSSc hOwnSc hbag3 hfrCt
  have haPtrs4 :
      ∀ (j : Nat) (hj : j < params.length), LiveExprIn H4 (aPtrs[j]'(by omega)) params[j] :=
    fun j hj => liveExprIn_mono_on hbrC4.1 hfpSc.1
      ((hclInd Sc hfpSc.1 (TwoZoneReach.root (Or.inr (Or.inl rfl)))).2 j hj) (haPtrsDen j hj)
  have hclInd4 : ∀ (j : Nat) (hj : j < params.length),
      HeapReach H4 (fun p => p = ind) (aPtrs[j]'(by omega)) := fun j hj =>
    reach_of_root_mono hfpSc.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hbrC4.1
      ((hclInd (HeapReach Hc (fun p => p = ind)) (heapClosed_reach Hc _) (TwoZoneReach.root rfl)).2
        j hj)
  have hploop : ∀ (rem : Nat) (Hx : LkHeapMap) (cTy i : BitVec 64) (cTyE : LkExpr) (mP : Mem 64),
      i.toNat + rem = params.length → LctxHeadTrack invH tc Hx ΔC lps cur →
      FreshOwnedBagH H0 Hx S [cTy, ind, cur] →
      LkLiveObjAtH Hx ind →
      (∀ (j : Nat) (hj : j < params.length), LiveExprIn Hx (aPtrs[j]'(by omega)) params[j]) →
      (∀ (j : Nat) (hj : j < params.length),
        HeapReach Hx (fun p => p = ind) (aPtrs[j]'(by omega))) →
      invH Hx Fr1 ΔC lps k mP → LiveExprIn Hx cTy cTyE →
      (∀ bodyE, stripPiN rem cTyE = some bodyE → stripPiN params.length ctE = some bodyE) →
      leanTcUnitParamLoop Γc rt tc st sh sn ind aData aSz Q (rem + 1) cTy i mP := by
    intro rem; induction rem with
    | zero =>
      intro Hx cTy i cTyE mP hi htrX hbagX hindX haDenX hclX hmP hdC hst
      have hfpX := liveFootprint_mono_on hfp0 hbagX.1
      let Sx := HeapReach Hx (fun p => S p ∨ p = cTy ∨ p = ind ∨ p = cur)
      have hfpSx : LiveFootprint Hx Sx :=
        liveFootprint_reach (hl.inv_noDangling hmP) fun p hp =>
          hp.elim (hfpX.2 p) fun h => h.elim (· ▸ liveExprIn_liveObjAtH hdC)
            fun h1 => h1.elim (· ▸ hindX) (· ▸ lctxHeadTrack_live htrX)
      have hSSx : ∀ p, S p → Sx p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSxCur : Sx cur := TwoZoneReach.root (Or.inr (Or.inr (Or.inr rfl)))
      have hOwnSx : ∀ y ∈ [cTy, ind, cur], Sx y := fun y hy => by
        rcases List.mem_cons.mp hy with h | h1
        · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
        · rcases List.mem_cons.mp h1 with h | h2
          · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl)))
          · rw [List.mem_singleton.mp h2]; exact hSxCur
      dsimp only [leanTcUnitParamLoop]
      have hge : i.ult aSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hge]; decide)]
      ecallU1 hext hl.instRev_u64Vec_ok Hx Sx Fr Fr1 ΔC lps k cTy cTyE aSz aData aPtrs params mP _
        hufA hmP hfpSx hdC (by omega) haPtrsLen (fun j hj => haDenX j (by omega))
        fun cty1Raw H5 mP1 hbrX5 hmP1 hcty1 => ?_
      have hfpSx5 := liveFootprint_mono_on hfpSx hbrX5.1
      refine fAdoptExprCastB hext hl hmP1 hfpSx5
        (fun ec H6 mE hbr56 hmE => by
          have hbrX6 := borrowStepH_trans hbrX5 hbr56
          have hbag6 := freshOwnedBagH_comp_borrow hSSx hOwnSx hbagX hbrX6
          have hfpSx6 := liveFootprint_mono_on hfpSx hbrX6.1
          have htr6 := lctxHeadTrack_mono_on htrX hfpSx.1 hSxCur hbrX6.1
          exact fDecBagHeadCastB hext hl hfp0 hbag6
            (fun y hy => hfpSx6.2 y (hOwnSx y (List.mem_cons_of_mem _ hy))) hmE
            fun H7 mE1 hle67 hbag7 hmE1 =>
              hClean H7 cur ΔC _ mE1 hpush
                (lctxHeadTrack_mono_on htr6 (heapClosed_reach H6 _)
                  (TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
                  hle67)
                hbag7 hmE1 fun hc => by cases hc)
        fun hcty10 => ?_
      obtain ⟨hfr1, hdCty1⟩ := hcty1 hcty10
      have hbag5 := freshOwnedBagH_push_fresh hSSx hOwnSx hbagX hfr1
      have htr5 := lctxHeadTrack_mono_on htrX hfpSx.1 hSxCur hbrX5.1
      have hbag5' : FreshOwnedBagH H0 H5 S [cTy, cty1Raw, ind, cur] :=
        freshOwnedBagH_perm (List.Perm.swap _ _ _) hbag5
      have hlive5 : ∀ y ∈ [cty1Raw, ind, cur], LkLiveObjAtH H5 y := fun y hy => by
        rcases List.mem_cons.mp hy with h | h1
        · rw [h]; exact liveExprIn_liveObjAtH hdCty1
        · rcases List.mem_cons.mp h1 with h | h2
          · rw [h]; exact hfpSx5.2 ind (TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl))))
          · rw [List.mem_singleton.mp h2]; exact hfpSx5.2 cur hSxCur
      refine fDecBagHeadCastB hext hl hfp0 hbag5' hlive5 hmP1 fun H6 mP2 hle56 hbag6 hmP2 => ?_
      have htr6 := lctxHeadTrack_mono_on htr5 (heapClosed_reach H5 _)
        (TwoZoneReach.root (Or.inr ⟨cur,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle56
      have hdCty16 := liveExprIn_of_reach_mem hle56 List.mem_cons_self hdCty1
      have hind6 := liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5'.1)
        (hl.inv_noDangling hmP1) hlive5 hle56 (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨cty1', w1, R, hlc1, htr1, hExp1, hBw1, hT1, hR0, hRbase, hRstep⟩ :=
        hstrip cTyE (hst cTyE rfl)
      have hWhnfExp : ∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
          LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
          HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
          (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
            (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
              ∃ rE r', LiveExprIn H'' r rE ∧ lkExprLC rE ∧
                TrExprCohSub InBound bud env oc lkenv lps v Δ' rE ∧
                TrExprS env lkenv lps Δ' rE r' ∧
                WhnfPiExposedCastB InBound bud env oc lps.length v Δ'.toVCtx rE r' ∧
                IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
            Q' (r, ()) m'') →
          Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False) :=
        fun hk1 hm' hfp' hSx' hdx' hxT' hcont => hWhnf hk1 hm' hfp' hSx' hdx' hxT'
          fun r H'' m'' hbr'' hm'' hr => hcont r H'' m'' hbr'' hm'' fun hr0 =>
            let ⟨hfr, rE, r', hdr, hlc, hcoh, htr, hPw, hdeq⟩ := hr hr0
            ⟨hfr, rE, r', hdr, hlc, hcoh, htr, hExpW _ rE r' hPw, hdeq⟩
      exact ⟨k + 1, unitFieldLoop_castB hm hl hext hfp0 hClean hWhnfExp hIsProp hUnit hRbase
        hRstep (k + 1) k H6 cur ΔC cty1Raw (cTyE.instantiatePure 0 params true) cty1' indC' w1 mP2
        (Nat.lt_succ_self _) (Nat.le_refl _) hpush htr6 hbag6 hind6 hmP2 hdCty16 hlc1 htr1 hExp1
        hBw1 hT1 hR0 fun hTele => kBack (hm.unit_like_struct_sound hivV hEta hctEq hfindC hcvInd
          hparamLen (hparamLen ▸ hst cTyE rfl) (hindApp ▸ htrI) htr1 hBwC hIT hTele)⟩
    | succ rem' ih =>
      intro Hx cTy i cTyE mP hi htrX hbagX hindX haDenX hclX hmP hdC hst
      have hfpX := liveFootprint_mono_on hfp0 hbagX.1
      have hliveIS : ∀ y ∈ [ind, cur], LkLiveObjAtH Hx y := fun y hy => by
        rcases List.mem_cons.mp hy with h | h1
        · rw [h]; exact hindX
        · rw [List.mem_singleton.mp h1]; exact lctxHeadTrack_live htrX
      dsimp only [leanTcUnitParamLoop]
      have hlt : i.ult aSz = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
      rw [ite_eq_left hlt]
      ecallU1 hext hl.tag_expr_ok Hx Fr1 ΔC lps k cTy cTyE mP _ hmP hdC fun mP1 hmP1 => ?_
      dsimp only
      by_cases hpi7 : lkExprCtorTag cTyE ≠ 7#32
      · rw [ite_eq_left hpi7]
        exact fDecBagHeadCastB hext hl hfp0 hbagX hliveIS hmP1 fun H5 mP2 hle5 hbag5 hmP2 =>
          hClean H5 cur ΔC _ mP2 hpush
            (lctxHeadTrack_mono_on htrX (heapClosed_reach Hx _)
              (TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
              hle5)
            hbag5 hmP2 fun _ hc => by cases hc
      rw [ite_eq_right hpi7]
      have hPi : ∃ bnE bdE bbE biE, cTyE = .forallE bnE bdE bbE biE := by
        cases cTyE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
      obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hPi
      ecallU1 hext hl.ctorGet_ok Hx Fr1 ΔC lps k cTy _ 2#32 mP1 _ hmP1 hdC (Or.inr (Or.inr rfl))
        fun bb mP2 hmP2 hclBb _ _ _ _ _ _ _ hbb _ _ => ?_
      have hbbE := hbb rfl _ _ _ _ rfl
      let Sx := HeapReach Hx (fun p => S p ∨ p = cTy ∨ p = ind ∨ p = cur)
      have hfpSx : LiveFootprint Hx Sx :=
        liveFootprint_reach (hl.inv_noDangling hmP2) fun p hp =>
          hp.elim (hfpX.2 p) fun h => h.elim (· ▸ liveExprIn_liveObjAtH hdC)
            fun h1 => h1.elim (· ▸ hindX) (· ▸ lctxHeadTrack_live htrX)
      have hSSx : ∀ p, S p → Sx p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSxCur : Sx cur := TwoZoneReach.root (Or.inr (Or.inr (Or.inr rfl)))
      have hOwnSx : ∀ y ∈ [cTy, ind, cur], Sx y := fun y hy => by
        rcases List.mem_cons.mp hy with h | h1
        · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
        · rcases List.mem_cons.mp h1 with h | h2
          · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl)))
          · rw [List.mem_singleton.mp h2]; exact hSxCur
      have hSxBb : Sx bb := hclBb Sx hfpSx.1 (TwoZoneReach.root (Or.inr (Or.inl rfl)))
      ecallU1 hext hl.inc_ok Hx Sx Fr1 ΔC lps k bb mP2 _ hmP2 hfpSx (liveExprIn_liveObjAtH hbbE)
        fun H5 mP3 hbrX5 hfrBb hmP3 => ?_
      have hbag5 := freshOwnedBagH_push_fresh hSSx hOwnSx hbagX hfrBb
      have htr5 := lctxHeadTrack_mono_on htrX hfpSx.1 hSxCur hbrX5.1
      have hbag5' : FreshOwnedBagH H0 H5 S [cTy, bb, ind, cur] :=
        freshOwnedBagH_perm (List.Perm.swap _ _ _) hbag5
      have hfpSx5 := liveFootprint_mono_on hfpSx hbrX5.1
      have hbbE5 : LiveExprIn H5 bb bbE := liveExprIn_mono_on hbrX5.1 hfpSx.1 hSxBb hbbE
      have hlive5 : ∀ y ∈ [bb, ind, cur], LkLiveObjAtH H5 y := fun y hy => by
        rcases List.mem_cons.mp hy with h | h1
        · rw [h]; exact liveExprIn_liveObjAtH hbbE5
        · rcases List.mem_cons.mp h1 with h | h2
          · rw [h]; exact hfpSx5.2 ind (TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl))))
          · rw [List.mem_singleton.mp h2]; exact hfpSx5.2 cur hSxCur
      refine fDecBagHeadCastB hext hl hfp0 hbag5' hlive5 hmP3 fun H6 mP4 hle56 hbag6 hmP4 => ?_
      have htr6 := lctxHeadTrack_mono_on htr5 (heapClosed_reach H5 _)
        (TwoZoneReach.root (Or.inr ⟨cur,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle56
      have hbb6 := liveExprIn_of_reach_mem hle56 List.mem_cons_self hbbE5
      have hind6 := liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5'.1)
        (hl.inv_noDangling hmP3) hlive5 hle56 (List.mem_cons_of_mem _ List.mem_cons_self)
      have hcl6 : ∀ (j : Nat) (hj : j < params.length),
          HeapReach H6 (fun p => p = ind) (aPtrs[j]'(by omega)) := fun j hj => by
        have hr5 := reach_of_root_mono hfpSx.1 (TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl))))
          hbrX5.1 (hclX j hj)
        exact reach_of_root_mono (heapClosed_reach H5 _)
          (TwoZoneReach.root
            (Or.inr ⟨ind, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle56 hr5
      have haDen6 : ∀ (j : Nat) (hj : j < params.length),
          LiveExprIn H6 (aPtrs[j]'(by omega)) params[j] := fun j hj => by
        have hSxj : Sx (aPtrs[j]'(by omega)) :=
          reach_to_closed hfpSx.1 (TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl)))) (hclX j hj)
        have hd5 := liveExprIn_mono_on hbrX5.1 hfpSx.1 hSxj (haDenX j hj)
        have hr5 := reach_of_root_mono hfpSx.1 (TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl))))
          hbrX5.1 (hclX j hj)
        have hR5 : HeapReach H5 (fun p => S p ∨ ∃ y ∈ [bb, ind, cur], p = y)
            (aPtrs[j]'(by omega)) :=
          heapReach_mono_root (fun p hp => by
            rw [hp]; exact Or.inr ⟨ind, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩) hr5
        exact liveExprIn_mono_on hle56 (heapClosed_reach H5 _) hR5 hd5
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ih H6 bb (i + 1#64) bbE mP4 (by omega) htr6 hbag6 hind6 haDen6 hcl6 hmP4 hbb6
        fun b hb => hst b (by dsimp [stripPiN]; exact hb)
  exact ⟨params.length + 1, hploop params.length H4 ctRaw 0#64 ctE m15 (by simp) htr4 hbag4
    (hfpSc4.2 ind (TwoZoneReach.root (Or.inr (Or.inl rfl)))) haPtrs4 hclInd4 hm15 hdCt fun _ h => h⟩

private theorem isUnitLikeLoop_core_aux_castB {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    {Pwhnf : VLCtx → LkExpr → VExpr → Prop}
    {H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S) (hSsh : S sh)
    (hfrSh : FreshOwnedH H0 H1 S sh) (hfrInd : FreshOwnedH H1 H2 S ind0)
    (hinv : invH H2 Fr Δ lps k m) (hdInd0 : denVOfHC InBound bud env oc lkenv lps v H2 Δ ind0 ind')
    (hBw : InBound (w.eval v))
    (htyEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' ind' (.sort w))
    (hHasEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = true →
      (∀ Δ' rE r', Pwhnf Δ' rE r' →
        WhnfPiExposedCastB InBound bud env oc lps.length v Δ'.toVCtx rE r') ∧ S t)
    (hrestL :
      (∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m''))
    (hWhnf : ∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ rE r', LiveExprIn H'' r rE ∧ lkExprLC rE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ' rE ∧
            TrExprS env lkenv lps Δ' rE r' ∧ Pwhnf Δ' rE r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hIsProp : ∀ {H' S' Fr' Δ' k1 x xE m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → LiveExprIn H' x xE → lkExprLC xE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE ∨
        ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, invH H'' Fr' Δ' lps k' m'' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' (.sort .zero))) →
        Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hUnit : ∀ {H' S' Fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → invH H' Fr' Δ' lps k' m' →
      LiveFootprint H' S' → S' ty0 → denVOfHC InBound bud env oc lkenv lps v H' Δ' ty0 ty0' →
      InBound (w0.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k' m'' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') :
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m := by
  rcases hdInd0 with ⟨ind0E, hdI0, hlcI0, _, htrI0⟩
  obtain ⟨d0, hd0⟩ := hm.pi_spine_bound hBw (IsDefEqCastB.refl_r htyEq)
  have hbagInit : FreshOwnedBagH H0 H2 S [ind0, sh] :=
    freshOwnedBagH_push_fresh (fun _ h => h)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hSsh)
      (freshOwnedBagH_of_fresh hfrSh) hfrInd
  have htrInit : LctxHeadTrack invH tc H2 Δ lps sh := by
    have hle02 := LkHeapLeOn.trans hfrSh.1.1 hfrInd.1.1
    obtain ⟨_, _, _, hcells0, _, hrest0⟩ := hrestL.1 H2 S k m hfp0 hSsh hle02 hinv
    exact lctxHeadTrack_of_restore ((liveFootprint_mono_on hfp0 hle02).2 sh hSsh) hcells0 hrest0
  have hpiLoop : ∀ (d : Nat) (Hc : LkHeapMap) (cur : BitVec 64) (ΔC : VLCtx) (ind : BitVec 64)
      (indE : LkExpr) (indC' : VExpr) (wC : VLevel) (mC : Mem 64),
      PiSpineBoundCastB InBound bud env oc lps.length v d ΔC.toVCtx indC' →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔC) → LctxHeadTrack invH tc Hc ΔC lps cur →
      FreshOwnedBagH H0 Hc S [ind, cur] →
      invH Hc Fr ΔC lps k mC → LiveExprIn Hc ind indE → lkExprLC indE →
      TrExprS env lkenv lps ΔC indE indC' → InBound (wC.eval v) →
      HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx indC' (.sort wC) →
      (IsUnitLikeCastB InBound bud env oc lps.length v ΔC.toVCtx indC' →
        IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      leanTcUnitPiLoop Γc rt tc st pool t sh sn Q (d + 1) ind mC := by
    intro d; induction d with
    | zero =>
      intro Hc cur ΔC ind indE indC' wC mC hbd hpush htrCur hbagC hmC hdI _ htrI hBwC hIT kBack
      dsimp only [leanTcUnitPiLoop]
      ecallU1 hext hl.tag_expr_ok Hc Fr ΔC lps k ind indE mC _ hmC hdI fun m1 hm1 => ?_; dsimp only
      by_cases hpi7 : lkExprCtorTag indE = 7#32
      · have hPi : ∃ bnE bdE bbE biE, indE = .forallE bnE bdE bbE biE := by
          cases indE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hPi
        cases htrI with | @forallE _ _ _ _ _ domV codV _ _ =>
        exact False.elim (hbd domV codV wC hIT)
      · rw [ite_eq_right hpi7]
        exact unitAfterPi_castB hm hl hext henv0 hfp0 hSsh hHasEta hrestL.2 hWhnf hIsProp
          hUnit hQ hpush htrCur hbagC hm1 hdI htrI hBwC hIT kBack
    | succ d' ih =>
      intro Hc cur ΔC ind indE indC' wC mC hsp hpush htrCur hbagC hmC hdI hlcI htrI hBwC hIT kBack
      dsimp only [leanTcUnitPiLoop]
      ecallU1 hext hl.tag_expr_ok Hc Fr ΔC lps k ind indE mC _ hmC hdI fun m1 hm1 => ?_; dsimp only
      by_cases hpi7 : lkExprCtorTag indE = 7#32
      · rw [ite_eq_left hpi7]
        have hPi : ∃ bnE bdE bbE biE, indE = .forallE bnE bdE bbE biE := by
          cases indE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hPi
        cases htrI with | @forallE _ _ _ _ _ domV codV htrBd htrBb =>
        obtain ⟨uD, hBuD, hDomT⟩ := hm.metaCast.pi_inv hIT
        obtain ⟨wCod, hBwCod, hCodT⟩ := hm.metaCast.pi_inv_cod hIT
        obtain ⟨hlcBd, hbvBb0⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcI; exact hlcI)
        have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
        have hfpC := liveFootprint_mono_on hfp0 hbagC.1
        let Sc := HeapReach Hc (fun p => S p ∨ p = ind ∨ p = cur)
        have hfpSc : LiveFootprint Hc Sc :=
          liveFootprint_reach (hl.inv_noDangling hm1) fun p hp =>
            hp.elim (hfpC.2 p) fun h =>
              h.elim (· ▸ liveExprIn_liveObjAtH hdI) (· ▸ lctxHeadTrack_live htrCur)
        have hSSc : ∀ p, S p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hScCur : Sc cur := TwoZoneReach.root (Or.inr (Or.inr rfl))
        have hOwnSc : ∀ y ∈ [ind, cur], Sc y := fun y hy => by
          rcases List.mem_cons.mp hy with h | h1
          · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · rw [List.mem_singleton.mp h1]; exact hScCur
        have hCl0 : ∀ Hx curX Δ' ec m', (∃ lf ld, VLCtxPushFVars Δ lf ld Δ') →
            LctxHeadTrack invH tc Hx Δ' lps curX →
            FreshOwnedBagH H0 Hx S [ind, curX] → invH Hx Fr Δ' lps k m' →
            cDec Γc rt ind (mScopedLctxExit Γc rt tc sh sn
              (fun m'' => Q (false, false, ec, ()) m'')) m' := by
          intro Hx curX Δ' ec m' _ htrX hbagX hm'
          exact fDecBagHeadCastB hext hl hfp0 hbagX
            (fun y hy => by rw [List.mem_singleton.mp hy]; exact lctxHeadTrack_live htrX) hm'
            fun Hy m1' hleXY hbagY hm1' =>
              fScopedLctxExitBagCastB hext hl hfp0 hfp0 hSsh hbagY.1
                (lctxHeadTrack_mono_on htrX (heapClosed_reach Hx _)
                  (TwoZoneReach.root (Or.inr ⟨curX, List.mem_cons_self, rfl⟩)) hleXY)
                hbagY (fun _ h => by cases h) hm1' hrestL.2 fun Hz m2' _ hbagZ hm2' =>
                  hQ false false ec Hz m2' (freshOwnedBagH_to_borrow hbagZ) hm2'
                    fun hc => by cases hc
        ecallU1 hext hl.ctorGet_ok Hc Fr ΔC lps k ind _ 0#32 m1 _ hm1 hdI (Or.inl rfl)
          fun bn m2 hm2 _ _ _ _ _ _ hbn _ _ _ _ => ?_
        ecallU1 hext hl.ctorGet_ok Hc Fr ΔC lps k ind _ 1#32 m2 _ hm2 hdI (Or.inr (Or.inl rfl))
          fun bd m3 hm3 _ _ _ _ _ _ _ hbd _ _ _ => ?_
        ecallU1 hext hl.binderInfo_ok Hc Fr ΔC lps k ind _ m3 _ hm3 hdI trivial
          fun bi m4 hm4 _ _ => ?_
        ecallU1 hext hl.mkCdeclFresh_ok Hc Sc Fr ΔC lps k cur bn bnE bd bi bdE domV uD m4 _ hm4
          (lctxHeadTrack_cell hl hm4 htrCur) hfpSc hScCur
          (hbn rfl _ _ _ _ rfl) (hbd rfl _ _ _ _ rfl) hlcBd htrBd hBuD hDomT
          fun xRaw H3 m5 hbrC3 hfv => ?_
        have hfpSc3 := liveFootprint_mono_on hfpSc hbrC3.1
        rcases hfv with ⟨rfl, hm5⟩ | ⟨hx0, hfrX, cur', Rcur', fid, hcellCur', hliveCur', _,
            hfreshCur', hExtCur', hfresh, hdenX, hm5⟩
        · refine fAdoptExprCastB hext hl hm5 hfpSc3
            (fun ec H4 mE hbr34 hmE =>
              have hbrC4 := borrowStepH_trans hbrC3 hbr34
              hCl0 H4 cur ΔC ec mE hpush (lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC4.1)
                (freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbrC4) hmE)
            fun hc => absurd rfl hc
        · let ΔNext := ΔC.pushLam (some fid) domV
          have hpushN : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔNext :=
            let ⟨lf, ld, hp⟩ := hpush; ⟨lf ++ [fid], ld ++ [domV], .snoc hp hfresh⟩
          have hbag3 : FreshOwnedBagH H0 H3 S [xRaw, ind, cur'] :=
            freshOwnedBagH_push_lctx_mid (l1 := [ind]) (l2 := []) hSSc hOwnSc hbagC hfrX
              hfreshCur' hExtCur'
          have htr3 := lctxHeadTrack_init hm5 hcellCur' hliveCur'
          dsimp only [mAdoptExpr]; rw [ite_eq_right hx0]
          have hdI3 := liveExprIn_mono_on hbrC3.1 hfpSc.1
            (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdI
          ecallU1 hext hl.ctorGet_ok H3 Fr ΔNext lps k ind _ 2#32 m5 _ hm5 hdI3
            (Or.inr (Or.inr rfl))
            fun bb m6 hm6 _ _ _ _ _ _ _ _ hbb _ _ => ?_
          let S3 := HeapReach H3 (fun p => Sc p ∨ p = xRaw ∨ p = cur')
          have hfpS3 : LiveFootprint H3 S3 :=
            liveFootprint_reach (hl.inv_noDangling hm6) fun p hp =>
              hp.elim (hfpSc3.2 p) fun h =>
                h.elim (· ▸ liveExprIn_liveObjAtH hdenX) (· ▸ hliveCur')
          have hScS3 : ∀ p, Sc p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hSS3 : ∀ p, S p → S3 p := fun p hp => hScS3 p (hSSc p hp)
          have hS3Cur' : S3 cur' := TwoZoneReach.root (Or.inr (Or.inr rfl))
          have hOwnS3 : ∀ y ∈ [xRaw, ind, cur'], S3 y := fun y hy => by
            rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact hScS3 ind (TwoZoneReach.root (Or.inr (Or.inl rfl)))
              · rw [List.mem_singleton.mp h2]; exact hS3Cur'
          ecallU1 hext hl.inst1_ok H3 S3 Fr ΔNext lps k bb xRaw bbE (.fvar fid) m6 _ hm6 hfpS3
            (hbb rfl _ _ _ _ rfl) hdenX fun nxt0Raw H4 m7 hbr34 hm7 hnxt0 => ?_
          have hfpS4 := liveFootprint_mono_on hfpS3 hbr34.1
          refine fAdoptExprCastB hext hl hm7 hfpS4
            (fun ec H5 mE hbr45 hmE => by
              have hbr35 := borrowStepH_trans hbr34 hbr45
              have hbag5 := freshOwnedBagH_comp_borrow hSS3 hOwnS3 hbag3 hbr35
              have hfpS5 := liveFootprint_mono_on hfpS3 hbr35.1
              have htr5 := lctxHeadTrack_mono_on htr3 hfpS3.1 hS3Cur' hbr35.1
              exact fDecBagHeadCastB hext hl hfp0 hbag5
                (fun y hy => hfpS5.2 y (hOwnS3 y (List.mem_cons_of_mem _ hy))) hmE
                fun H6 mE1 hle56 hbag6 hmE1 =>
                hCl0 H6 cur' ΔNext ec mE1 hpushN
                  (lctxHeadTrack_mono_on htr5 (heapClosed_reach H5 _)
                    (TwoZoneReach.root (Or.inr ⟨cur',
                      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle56)
                  hbag6 hmE1)
            fun hnxt0Ne => ?_
          obtain ⟨hfrNxt0, hdenNxt0⟩ := hnxt0 hnxt0Ne
          have hbag4 := freshOwnedBagH_push_fresh hSS3 hOwnS3 hbag3 hfrNxt0
          have htr4 := lctxHeadTrack_mono_on htr3 hfpS3.1 hS3Cur' hbr34.1
          let S4 := HeapReach H4 (fun p => S3 p ∨ p = nxt0Raw)
          have hfpS4' : LiveFootprint H4 S4 :=
            liveFootprint_reach (hl.inv_noDangling hm7) fun p hp =>
              hp.elim (hfpS4.2 p) (· ▸ liveExprIn_liveObjAtH hdenNxt0)
          have hS3S4 : ∀ p, S3 p → S4 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hSS4 : ∀ p, S p → S4 p := fun p hp => hS3S4 p (hSS3 p hp)
          have hOwnS4 : ∀ y ∈ [nxt0Raw, xRaw, ind, cur'], S4 y := fun y hy => by
            rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact TwoZoneReach.root (Or.inr rfl)
            · exact hS3S4 y (hOwnS3 y h1)
          have hlc0 : lkExprLC (bbE.instantiatePure 0 [.fvar fid] false) :=
            Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb)
          refine cCall_intro (hWhnf (Nat.le_refl k) hm7 hfpS4' (TwoZoneReach.root (Or.inr rfl))
            ⟨_, hdenNxt0, hlc0, hm.cohSub _, trExprS_open_fvar hfresh hbvBb htrBb⟩ hCodT
            fun nxtRaw H5 m8 hbr45 hm8 hwhN => ?_)
          refine fAdoptTcResCastB hext hl hfpS4' hbr45 hm8 (fun h0 => (hwhN h0).1)
            (fun ec H6 mE hbr46 hmE => by
              have hbag6 := freshOwnedBagH_comp_borrow hSS4 hOwnS4 hbag4 hbr46
              have hfpS6 := liveFootprint_mono_on hfpS4' hbr46.1
              have htr6 := lctxHeadTrack_mono_on htr4 hfpS4'.1 (hS3S4 cur' hS3Cur') hbr46.1
              have hlive6 : ∀ y ∈ [xRaw, ind, cur'], LkLiveObjAtH H6 y :=
                fun y hy => hfpS6.2 y (hS3S4 y (hOwnS3 y hy))
              refine fDecBagHeadCastB hext hl hfp0 hbag6 hlive6 hmE fun H7 mE1 hle67 hbag7 hmE1 =>
                have htr7 := lctxHeadTrack_mono_on htr6 (heapClosed_reach H6 _)
                  (TwoZoneReach.root (Or.inr ⟨cur',
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle67
                fDecBagHeadCastB hext hl hfp0 hbag7
                  (fun y hy => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag6.1)
                    (hl.inv_noDangling hmE) hlive6 hle67 (List.mem_cons_of_mem _ hy))
                  hmE1 fun H8 mE2 hle78 hbag8 hmE2 =>
                  hCl0 H8 cur' ΔNext ec mE2 hpushN
                    (lctxHeadTrack_mono_on htr7 (heapClosed_reach H7 _)
                      (TwoZoneReach.root (Or.inr ⟨cur',
                        List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle78)
                    hbag8 hmE2)
            fun hnxtNe => ?_
          obtain ⟨hfrNxt, nxtE, nxt', hdNxt, hlcNxt, _, htrNxt, _, hwhEq⟩ := hwhN hnxtNe
          have hbag5 := freshOwnedBagH_push_fresh hSS4 hOwnS4 hbag4 hfrNxt
          have hfpS5 := liveFootprint_mono_on hfpS4' hbr45.1
          have htr5 := lctxHeadTrack_mono_on htr4 hfpS4'.1 (hS3S4 cur' hS3Cur') hbr45.1
          have hbag5' : FreshOwnedBagH H0 H5 S [ind, nxt0Raw, xRaw, nxtRaw, cur'] :=
            freshOwnedBagH_perm (by
              have hA := List.Perm.swap nxt0Raw nxtRaw [xRaw, ind, cur']
              have hB := List.Perm.cons nxt0Raw (List.Perm.swap xRaw nxtRaw [ind, cur'])
              have hC :=
                List.Perm.cons nxt0Raw (List.Perm.cons xRaw (List.Perm.swap ind nxtRaw [cur']))
              have hD := List.Perm.cons nxt0Raw (List.Perm.swap ind xRaw [nxtRaw, cur'])
              have hE := List.Perm.swap ind nxt0Raw [xRaw, nxtRaw, cur']
              exact hA.trans (hB.trans (hC.trans (hD.trans hE)))) hbag5
          have hlive5 : ∀ y ∈ [nxt0Raw, xRaw, nxtRaw, cur'], LkLiveObjAtH H5 y := fun y hy => by
            rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact hfpS5.2 nxt0Raw (TwoZoneReach.root (Or.inr rfl))
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact hfpS5.2 xRaw (hS3S4 xRaw (TwoZoneReach.root (Or.inr (Or.inl rfl))))
              · rcases List.mem_cons.mp h2 with h | h3
                · rw [h]; exact liveExprIn_liveObjAtH hdNxt
                · rw [List.mem_singleton.mp h3]; exact hfpS5.2 cur' (hS3S4 cur' hS3Cur')
          refine fDecBagHeadCastB hext hl hfp0 hbag5' hlive5 hm8 fun H6 m9 hle56 hbag6 hm9 => ?_
          have hlive6 : ∀ y ∈ [xRaw, nxtRaw, cur'], LkLiveObjAtH H6 y := fun y hy =>
            liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5'.1) (hl.inv_noDangling hm8)
              hlive5 hle56 (List.mem_cons_of_mem _ hy)
          have htr6 := lctxHeadTrack_mono_on htr5 (heapClosed_reach H5 _)
            (TwoZoneReach.root (Or.inr ⟨cur', List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hle56
          refine fDecBagHeadCastB hext hl hfp0 hbag6 hlive6 hm9 fun H7 m10 hle67 hbag7 hm10 => ?_
          have hlive7 : ∀ y ∈ [nxtRaw, cur'], LkLiveObjAtH H7 y := fun y hy =>
            liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag6.1) (hl.inv_noDangling hm9)
              hlive6 hle67 (List.mem_cons_of_mem _ hy)
          have htr7 := lctxHeadTrack_mono_on htr6 (heapClosed_reach H6 _)
            (TwoZoneReach.root (Or.inr ⟨cur',
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle67
          refine fDecBagHeadCastB hext hl hfp0 hbag7 hlive7 hm10 fun H8 m11 hle78 hbag8 hm11 => ?_
          have htr8 := lctxHeadTrack_mono_on htr7 (heapClosed_reach H7 _)
            (TwoZoneReach.root (Or.inr ⟨cur', List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
            hle78
          have hdNxt6 := liveExprIn_of_reach_mem hle56
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdNxt
          have hdNxt7 :=
            liveExprIn_of_reach_mem hle67 (List.mem_cons_of_mem _ List.mem_cons_self) hdNxt6
          have hdNxt8 := liveExprIn_of_reach_mem hle78 List.mem_cons_self hdNxt7
          exact ih H8 cur' ΔNext nxtRaw nxtE nxt' wCod m11 (hsp domV codV wC hIT nxt' wCod hwhEq)
            hpushN htr8 hbag8 hm11 hdNxt8 hlcNxt htrNxt hBwCod (IsDefEqCastB.refl_r hwhEq)
            fun huN => kBack (.forallE hBuD hDomT (.conv hBwCod (.symm hwhEq) huN))
      · rw [ite_eq_right hpi7]
        exact unitAfterPi_castB hm hl hext henv0 hfp0 hSsh hHasEta hrestL.2 hWhnf hIsProp
          hUnit hQ hpush htrCur hbagC hm1 hdI htrI hBwC hIT kBack
  exact ⟨d0 + 1, hpiLoop d0 H2 sh Δ ind0 ind0E ind' w m hd0 ⟨[], [], .nil⟩ htrInit hbagInit hinv
    hdI0 hlcI0 htrI0 hBw (IsDefEqCastB.refl_r htyEq) fun hu => .conv hBw (.symm htyEq) hu⟩

public section

/-- **Field 1 (`isUnitLikeLoop_castB_realizes`):** full 19-rule `IsDefEqCastB` realization of
`leanTcUnitPiLoop` covering arbitrary `hasEta = true` unit-like structures via `PiSpineBoundCastB`,
`WhnfPiExposedCastB`, `UnitFieldTeleCastB`, `IsUnitLikeCastB`, `FreshOwnedBagH`, `LkLctxScopeExtH`,
and `S t` (matching `rank7_isUnitLikeH`!)! -/
theorem isUnitLikeLoop_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    {H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S) (hSsh : S sh) (hSt : S t)
    (hfrSh : FreshOwnedH H0 H1 S sh) (hfrInd : FreshOwnedH H1 H2 S ind0)
    (hinv : invH H2 Fr Δ lps k m) (hdInd0 : denVOfHC InBound bud env oc lkenv lps v H2 Δ ind0 ind')
    (hBw : InBound (w.eval v))
    (htyEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' ind' (.sort w))
    (hrestL :
      (∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m''))
    (hWhnf : ∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ rE r', LiveExprIn H'' r rE ∧ lkExprLC rE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ' rE ∧
            TrExprS env lkenv lps Δ' rE r' ∧
            WhnfPiExposedCastB InBound bud env oc lps.length v Δ'.toVCtx rE r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hIsProp : ∀ {H' S' Fr' Δ' k1 x xE m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → LiveExprIn H' x xE → lkExprLC xE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE ∨
        ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, invH H'' Fr' Δ' lps k' m'' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' (.sort .zero))) →
        Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hUnit : ∀ {H' S' Fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → invH H' Fr' Δ' lps k' m' →
      LiveFootprint H' S' → S' ty0 → denVOfHC InBound bud env oc lkenv lps v H' Δ' ty0 ty0' →
      InBound (w0.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k' m'' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') :
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m :=
  isUnitLikeLoop_core_aux_castB
    (Pwhnf := fun Δ' rE r' => WhnfPiExposedCastB InBound bud env oc lps.length v Δ'.toVCtx rE r')
    hm hl hext henv0 hfp0 hSsh hfrSh hfrInd hinv hdInd0 hBw htyEq
    (fun _ _ _ _ => ⟨fun _ _ _ h => h, hSt⟩) hrestL hWhnf hIsProp hUnit hQ

/-- **Field 1 Verbatim on Any `noEta` Environment (`isUnitLikeLoop_castB_verbatim_noEta`):**
100% verbatim discharge of `UnivTcFullCicCic3.TcLowerDefEqInvH.is_unit_like_loop_realizes`
(ZERO `WhnfPiExposedCastB` strengthening and ZERO `S t`!) on any `lkenv` without `hasEta = true`
inductives! -/
theorem isUnitLikeLoop_castB_verbatim_noEta {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    {H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S) (hSsh : S sh)
    (hfrSh : FreshOwnedH H0 H1 S sh) (hfrInd : FreshOwnedH H1 H2 S ind0)
    (hinv : invH H2 Fr Δ lps k m) (hdInd0 : denVOfHC InBound bud env oc lkenv lps v H2 Δ ind0 ind')
    (hBw : InBound (w.eval v))
    (htyEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' ind' (.sort w))
    (hrestL :
      (∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m''))
    (hWhnf : ∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H'' Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hIsProp : ∀ {H' S' Fr' Δ' k1 x xE m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → LiveExprIn H' x xE → lkExprLC xE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE ∨
        ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, invH H'' Fr' Δ' lps k' m'' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' (.sort .zero))) →
        Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hUnit : ∀ {H' S' Fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → invH H' Fr' Δ' lps k' m' →
      LiveFootprint H' S' → S' ty0 → denVOfHC InBound bud env oc lkenv lps v H' Δ' ty0 ty0' →
      InBound (w0.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k' m'' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') :
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m :=
  isUnitLikeLoop_core_aux_castB (Pwhnf := fun _ _ _ => True) hm hl hext henv0 hfp0 hSsh hfrSh
    hfrInd hinv hdInd0 hBw htyEq
    (fun _ _ hfind heta => by rw [hnoEta _ _ hfind] at heta; cases heta) hrestL
    (fun hk1 hm' hfp' hSx' hdx' hxT' hcont => hWhnf hk1 hm' hfp' hSx' hdx' hxT'
      fun r H'' m'' hbr'' hm'' hr => hcont r H'' m'' hbr'' hm'' fun hr0 =>
        let ⟨hfr, r', ⟨rE, hdr, hlc, hcoh, htr⟩, hdeq⟩ := hr hr0
        ⟨hfr, rE, r', hdr, hlc, hcoh, htr, trivial, hdeq⟩)
    hIsProp hUnit hQ

end

/-! ## 2. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 isUnitLikeLoop_castB_realizes
#assert_std3 isUnitLikeLoop_castB_verbatim_noEta

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpUnit
