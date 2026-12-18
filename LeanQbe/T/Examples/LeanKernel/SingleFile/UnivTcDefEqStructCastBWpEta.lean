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
# Wave-D 19-Rule `IsDefEqCastB` Structural `DefEq` WPs — Part 2 (`UnivTcDefEqStructCastBWpEta`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-D Worker `SF-D5a` direct 19-rule
`IsDefEqCastB` realizations for Fields `6` & `7` of `SF-C2`'s `UnivTcFullCicCic3.TcLowerDefEqInvH`
(polymorphic `Frame : Type`, heap-indexed `BorrowStepH` / `FreshOwnedH` / `FreshOwnedBagH` /
`ConsumingStepListH` / `LkLctxScopeExtH`, symmetric `TcDefEqPairCastB`, `TcCastMeta`, ZERO static
`den_2c` freeze!):

1. **Field 6 (`etaExpandIota_castB_realizes` + `etaExpandIota_sort_castB_realizes`):**
   - 100% verbatim discharge of `TcLowerDefEqInvH.eta_expand_iota_realizes` returning
     `FreshOwnedH H H' S r`,
   - Bare-`.sort uE` companion returning `hv = false` with ZERO `InBound`!
2. **Field 7 (`tryEtaExp_castB_realizes` + `tryEtaExp_castB_verbatim_top` +
   `tryEtaExp_castB_verbatim_inBound`):**
   - Full 19-rule `IsDefEqCastB` realization with `hInferSort`, `hWhnfSort`, AND `hEtaSort`
     (handling top-boundary `Sort 8` on BOTH sides via symmetric `TcDefEqPairCastB`),
   - 100% verbatim `TcLowerDefEqInvH.try_eta_exp_realizes` at `InBound := fun _ => True` AND at
     any `InBound` when `sE` is not top-boundary `Sort`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpEta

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
    throwError "SingleFile.UnivTcDefEqStructCastBWpEta leaked arch imports: {arch.toList}"

local macro "ecallE" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

/-! ## 1. Field 6 (`etaExpandIota_castB_realizes` & Bare-`.sort` Companion) -/

private theorem etaRecBase_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H H4 Hc : LkHeapMap} {S : BitVec 64 → Prop} {Fr1 FrC : Frame} {k : Nat}
    {Δ ΔC : VLCtx} {lps : List LkName}
    {e sh sn cur sData rawTy0 nExps sType fvData fvSz fvCap i : BitVec 64}
    {ptrs : List (BitVec 64)} {fids : List LkName} {doms : List VExpr}
    {eE ty0E sTypeE : LkExpr} {e' A sType' : VExpr} {mC : Mem 64} {Q : Post tExpOE}
    (hS : LiveFootprint H S) (hSe : S e) (hdE : LiveExprIn H e eE) (hlcE : lkExprLC eE)
    (hfpSave : LiveFootprint H4 (HeapReach H4 (fun p => S p ∨ p = sh)))
    (hge : i.ult nExps = false)
    (hof : objVecFrameF fops Fr1 fvData fvCap ptrs FrC) (hfs : fvSz.toNat = ptrs.length)
    (hlen : ptrs.length = fids.length)
    (hdenF : ∀ (j : Nat) (hj : j < ptrs.length), LiveExprIn Hc ptrs[j] (.fvar (fids[j]'(by omega))))
    (hpush : VLCtxPushFVars Δ fids doms ΔC)
    (hleSave : LkHeapLeOn (HeapReach H4 (fun p => S p ∨ p = sh)) H4 Hc)
    (htrCur : LctxHeadTrack invH tc Hc ΔC lps cur)
    (hcurSh : HeapReach Hc (fun p => p = cur) sh)
    (hbagC : FreshOwnedBagH H Hc S (ptrs ++ [cur, sType, rawTy0]))
    (hmC : invH Hc FrC ΔC lps k mC) (hty0C : LiveExprIn Hc rawTy0 ty0E)
    (hdST : LiveExprIn Hc sType sTypeE)
    (htrApp : TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app eE)
      (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)))
    (hAppT : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
      (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) sType')
    (kBack : ∀ r', IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx
        (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) r' sType' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (VExpr.lams doms r') A)
    (hRec : ∀ {H0 S0 Fr0 Δ' x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ' lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_inductive_reduce_rec" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hClean : ∀ Hx curX stC fd fs cap (ptrs optLam : List (BitVec 64))
        (fids : List LkName) (doms : List VExpr) FrX ΔX stCE (res : Tup Val tExpOE) m',
        LiveExprIn Hx stC stCE → LiveExprIn Hx rawTy0 ty0E →
        (∀ p ∈ ptrs, LkLiveObjAtH Hx p) →
        (∀ l ∈ optLam, ∃ lE, LiveExprIn Hx l lE) →
        (res.1 = true → res.2.1 = true → optLam = [res.2.2.1] ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v Hx Δ res.2.2.1 r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        objVecFrameF fops Fr1 fd cap ptrs FrX → fs.toNat = ptrs.length →
        VLCtxPushFVars Δ fids doms ΔX →
        LkHeapLeOn (HeapReach H4 (fun p => S p ∨ p = sh)) H4 Hx →
        LctxHeadTrack invH tc Hx ΔX lps curX →
        HeapReach Hx (fun p => p = curX) sh →
        FreshOwnedBagH H Hx S (ptrs ++ curX :: stC :: rawTy0 :: optLam) →
        invH Hx FrX ΔX lps k m' →
        leanTcEtaRecClean Γc rt tc sh sn sData rawTy0 stC fd fs Q res m') :
    leanTcEtaRecLoop Γc rt tc st e sh sn sData rawTy0 nExps Q 1 sType fvData fvSz fvCap i mC := by
  have hptrsLive : ∀ p ∈ ptrs, LkLiveObjAtH Hc p := fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp; exact liveExprIn_liveObjAtH (hdenF j hj)
  have hfpC := liveFootprint_mono_on hS hbagC.1
  let Sc := HeapReach Hc (fun p => S p ∨ ∃ y ∈ cur :: (ptrs ++ [sType, rawTy0]), p = y)
  have hfpSc : LiveFootprint Hc Sc :=
    liveFootprint_reach (hl.inv_noDangling hmC) fun p hp =>
      hp.elim (hfpC.2 p) fun ⟨y, hy, hpy⟩ => by
        rw [hpy]; rcases List.mem_cons.mp hy with h | hy1
        · rw [h]; exact lctxHeadTrack_live htrCur
        · rcases List.mem_append.mp hy1 with h1 | h2
          · exact hptrsLive y h1
          · rcases List.mem_cons.mp h2 with hyEq | h3
            · rw [hyEq]; exact liveExprIn_liveObjAtH hdST
            · rw [List.mem_singleton.mp h3]; exact liveExprIn_liveObjAtH hty0C
  have hSSc : ∀ p, S p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hScCur : Sc cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
  have hOwnSc : ∀ y ∈ ptrs ++ [cur, sType, rawTy0], Sc y := fun y hy => by
    rcases List.mem_append.mp hy with h1 | h2
    · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ h1), rfl⟩)
    · rcases List.mem_cons.mp h2 with hyEq | h3
      · rw [hyEq]; exact hScCur
      · exact TwoZoneReach.root
          (Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_append_right _ h3), rfl⟩)
  dsimp only [leanTcEtaRecLoop]; rw [ite_eq_right (by rw [hge]; decide)]
  have hdEC := liveExprIn_mono_on hbagC.1 hS.1 hSe hdE
  ecallE hext hl.inc_ok Hc Sc FrC ΔC lps k e mC _ hmC hfpSc (liveExprIn_liveObjAtH hdEC)
    fun H1' m1' hbrC1 hfrE hm1' => ?_
  have hbag1' := freshOwnedBagH_push_fresh hSSc hOwnSc hbagC hfrE
  have hfpSc1 := liveFootprint_mono_on hfpSc hbrC1.1
  have hdE1' := liveExprIn_mono_on hbrC1.1 hfpSc.1 (hSSc e hSe) hdEC
  have hlenM : ptrs.length = (fids.map LkExpr.fvar).length := by simp [hlen]
  have hdenF1' : ∀ (j : Nat) (hj : j < ptrs.length),
      LiveExprIn H1' ptrs[j] (.fvar (fids[j]'(by omega))) := fun j hj =>
    liveExprIn_mono_on hbrC1.1 hfpSc.1
      (TwoZoneReach.root (Or.inr ⟨_, List.mem_cons_of_mem _
        (List.mem_append_left _ (List.getElem_mem hj)), rfl⟩))
      (hdenF j hj)
  have hdenM : ∀ (j : Nat) (hj : j < ptrs.length),
      LiveExprIn H1' ptrs[j] ((fids.map LkExpr.fvar)[j]'(by omega)) := fun j hj => by
    simpa only [List.getElem_map] using hdenF1' j hj
  have hSafeE : LkHandlesSafe H1' Sc [e] := by
    have hbag1P : FreshOwnedBagH H H1' S ([e] ++ (cur :: (ptrs ++ [sType, rawTy0]))) :=
      freshOwnedBagH_perm (.cons e (by
        have h1 : (ptrs ++ [cur, sType, rawTy0]).Perm (cur :: (ptrs ++ [sType, rawTy0])) := by
          simp
        exact h1)) hbag1'
    exact freshOwnedBagH_to_handlesSafe hS (hl.inv_noDangling hm1') (listBagSub_refl _)
      (fun y hy => hfpSc1.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)))
      (heapReach_eq_of_leOn hfpSc hbrC1.1 (fun _ => Iff.rfl)) hbag1P
  ecallE hext hl.mkAppSlice_ok H1' Sc Fr1 FrC ΔC lps k e eE fvData fvCap fvSz ptrs
    (fids.map LkExpr.fvar) m1' _ hof hm1' hfpSc1 hdE1' hfs hlenM hdenM hSafeE
    fun appRaw H2' m2' hcons2 hm2' happ => ?_
  have hleC2 : LkHeapLeOn Sc Hc H2' := LkHeapLeOn.trans hbrC1.1 hcons2.1
  have hfpSc2 := liveFootprint_mono_on hfpSc hleC2
  have ⟨hbag2Drop, hbag2Ok⟩ := freshOwnedBagH_consuming hSSc hOwnSc hbag1' hcons2
  refine fAdoptExprCastB hext hl hm2' hfpSc2
    (fun ec H3' m3' hbr23 hm3' => by
      have hleC3 := LkHeapLeOn.trans hleC2 hbr23.1
      have hfpSc3 := liveFootprint_mono_on hfpSc hleC3
      exact hClean H3' cur sType fvData fvSz fvCap ptrs [] fids doms FrC ΔC sTypeE _ m3'
        (liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
          List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
        (liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
          List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C)
        (fun p hp => hfpSc3.2 p (TwoZoneReach.root (Or.inr ⟨p,
          List.mem_cons_of_mem _ (List.mem_append_left _ hp), rfl⟩)))
        (fun _ h => by cases h) (fun hc => by cases hc) hof hfs hpush
        (heapLeOn_save_of_cur hfpSave hleSave hcurSh hSSc hScCur hfpSc.1 hleC3)
        (lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hleC3)
        (heapReach_root_mono hfpSc.1 hScCur hleC3 hcurSh)
        (freshOwnedBagH_comp_borrow hSSc hOwnSc hbag2Drop hbr23) hm3')
    fun happ0 => ?_
  have hdenApp := happ happ0; have hbag2' := hbag2Ok happ0
  let S2' := HeapReach H2' (fun p => Sc p ∨ p = appRaw)
  have hfpS2' : LiveFootprint H2' S2' :=
    liveFootprint_reach (hl.inv_noDangling hm2') fun p hp =>
      hp.elim (hfpSc2.2 p) (· ▸ liveExprIn_liveObjAtH hdenApp)
  have hScS2' : ∀ p, Sc p → S2' p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSS2' : ∀ p, S p → S2' p := fun p hp => hScS2' p (hSSc p hp)
  have hOwnS2' : ∀ y ∈ appRaw :: (ptrs ++ [cur, sType, rawTy0]), S2' y := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact TwoZoneReach.root (Or.inr rfl)
    · exact hScS2' y (hOwnSc y hy')
  refine cCall_intro (hRec hm2' hfpS2' (TwoZoneReach.root (Or.inr rfl))
    ⟨_, hdenApp, lkExprLC_foldl_fvars_c hlcE fids, hm.cohSub _, htrApp⟩ hAppT
    fun recRaw H3' m3' hbr23 hm3' hrec => ?_)
  have hdropAppClean : ∀ Hx mX res, BorrowStepH S2' H2' Hx → invH Hx FrC ΔC lps k mX →
      (res.1 = true → res.2.1 = true → False) →
      cDec Γc rt appRaw (leanTcEtaRecClean Γc rt tc sh sn sData rawTy0 sType fvData fvSz Q
        res) mX := fun Hx mX res hbr2x hmX hfalse => by
    have hbagX := freshOwnedBagH_comp_borrow hSS2' hOwnS2' hbag2' hbr2x
    have hfpX := liveFootprint_mono_on hfpS2' hbr2x.1
    have hliveX : ∀ y ∈ ptrs ++ [cur, sType, rawTy0], LkLiveObjAtH Hx y :=
      fun y hy => hfpX.2 y (hScS2' y (hOwnSc y hy))
    have hleCX := LkHeapLeOn.trans hleC2 (LkHeapLeOn.anti hScS2' hbr2x.1)
    have hleSaveX := heapLeOn_save_of_cur hfpSave hleSave hcurSh hSSc hScCur hfpSc.1 hleCX
    have htrX := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hleCX
    have hcsX := heapReach_root_mono hfpSc.1 hScCur hleCX hcurSh
    refine fDecBagHeadCastB hext hl hS hbagX hliveX hmX fun Hy mY hleXY hbagY hmY =>
      have hCurXIn : HeapReach Hx (fun p => S p ∨ ∃ y ∈ ptrs ++ [cur, sType, rawTy0], p = y) cur :=
        TwoZoneReach.root (Or.inr ⟨cur, List.mem_append_right _ List.mem_cons_self, rfl⟩)
      hClean Hy cur sType fvData fvSz fvCap ptrs [] fids doms FrC ΔC sTypeE res mY
        (liveExprIn_of_reach_mem hleXY
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (liveExprIn_mono_on hleCX hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST))
        (liveExprIn_of_reach_mem hleXY
          (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
          (liveExprIn_mono_on hleCX hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C))
        (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hS hbagX.1)
          (hl.inv_noDangling hmX) hliveX hleXY (List.mem_append_left _ hp))
        (fun _ h => by cases h) (fun h1 h2 => False.elim (hfalse h1 h2))
        hof hfs hpush
        (heapLeOn_save_of_cur
          (S2 := HeapReach Hx (fun p => S p ∨ ∃ y ∈ ptrs ++ [cur, sType, rawTy0], p = y))
          hfpSave hleSaveX hcsX (fun _ hp => TwoZoneReach.root (Or.inl hp))
          hCurXIn (heapClosed_reach Hx _) hleXY)
        (lctxHeadTrack_mono_on htrX (heapClosed_reach Hx _) hCurXIn hleXY)
        (heapReach_root_mono (heapClosed_reach Hx _) hCurXIn hleXY hcsX) hbagY hmY
  refine fAdoptTcOptResCastB hext hl hfpS2' hbr23 hm3' (fun h0 => (hrec h0).1)
    (fun ec H4' m4' hbr24 hm4' => hdropAppClean H4' m4' (false, false, 0#64, ec, ())
      hbr24 hm4' fun hc => by cases hc)
    (hdropAppClean H3' m3' (true, false, 0#64, 0#32, ()) hbr23 hm3' fun _ hc => by cases hc)
    fun hrec0 => ?_
  obtain ⟨hfrRec, r', ⟨rE, hdrE, hlcR, hcohR, htrR⟩, hrecEq⟩ := hrec hrec0
  have hbag3' := freshOwnedBagH_push_fresh hSS2' hOwnS2' hbag2' hfrRec
  have hfpS3' := liveFootprint_mono_on hfpS2' hbr23.1
  let S3' := HeapReach H3' (fun p => S2' p ∨ p = recRaw)
  have hfpS3 : LiveFootprint H3' S3' :=
    liveFootprint_reach (hl.inv_noDangling hm3') fun p hp =>
      hp.elim (hfpS3'.2 p) (· ▸ liveExprIn_liveObjAtH hdrE)
  have hS2S3' : ∀ p, S2' p → S3' p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSS3' : ∀ p, S p → S3' p := fun p hp => hS2S3' p (hSS2' p hp)
  have hOwnS3' : ∀ y ∈ recRaw :: appRaw :: (ptrs ++ [cur, sType, rawTy0]), S3' y := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact TwoZoneReach.root (Or.inr rfl)
    · exact hS2S3' y (hOwnS2' y hy')
  have hleC3 : LkHeapLeOn Sc Hc H3' := LkHeapLeOn.trans hleC2 (LkHeapLeOn.anti hScS2' hbr23.1)
  have hdenF3' : ∀ (j : Nat) (hj : j < ptrs.length),
      LiveExprIn H3' ptrs[j] (.fvar (fids[j]'(by omega))) := fun j hj =>
    liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hj)), rfl⟩)) (hdenF j hj)
  dsimp only [mTcLctxMkLambda]
  ecallE hext hl.lctxMkLambda_ok H3' S3' Fr1 FrC Δ ΔC lps k fvSz fvData fvCap ptrs fids doms
    recRaw rE r' m3' _ hof hm3' hfpS3 hfs hlen hdenF3' hpush hdrE hlcR hcohR htrR
    fun lam H4' m4' hbr34 hm4' hlam => ?_
  have hfpS4' := liveFootprint_mono_on hfpS3 hbr34.1
  have hdropRecAppErr : ∀ Hx mX ec, BorrowStepH S3' H3' Hx → invH Hx FrC ΔC lps k mX →
      cDec Γc rt recRaw (cDec Γc rt appRaw
        (leanTcEtaRecClean Γc rt tc sh sn sData rawTy0 sType fvData fvSz Q
          (false, false, 0#64, ec, ()))) mX := fun Hx mX ec hbr3x hmX => by
    have hbagX := freshOwnedBagH_comp_borrow hSS3' hOwnS3' hbag3' hbr3x
    have hfpX := liveFootprint_mono_on hfpS3 hbr3x.1
    have hliveX1 : ∀ y ∈ appRaw :: (ptrs ++ [cur, sType, rawTy0]), LkLiveObjAtH Hx y :=
      fun y hy => hfpX.2 y (hS2S3' y (hOwnS2' y hy))
    refine fDecBagHeadCastB hext hl hS hbagX hliveX1 hmX fun Hy mY hleXY hbagY hmY => ?_
    have hliveY : ∀ y ∈ ptrs ++ [cur, sType, rawTy0], LkLiveObjAtH Hy y := fun y hy =>
      liveObj_of_reach_mem (liveFootprint_mono_on hS hbagX.1) (hl.inv_noDangling hmX)
        hliveX1 hleXY (List.mem_cons_of_mem _ hy)
    refine fDecBagHeadCastB hext hl hS hbagY hliveY hmY fun Hz mZ hleYZ hbagZ hmZ => ?_
    have hleCX := LkHeapLeOn.trans hleC3
      (LkHeapLeOn.anti (fun p hp => hS2S3' p (hScS2' p hp)) hbr3x.1)
    have hleSaveX := heapLeOn_save_of_cur hfpSave hleSave hcurSh hSSc hScCur hfpSc.1 hleCX
    have htrX := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hleCX
    have hcsX := heapReach_root_mono hfpSc.1 hScCur hleCX hcurSh
    have hCurXIn : HeapReach Hx
        (fun p => S p ∨ ∃ y ∈ appRaw :: (ptrs ++ [cur, sType, rawTy0]), p = y) cur :=
      TwoZoneReach.root (Or.inr ⟨cur,
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)
    have hleSaveY := heapLeOn_save_of_cur
      (S2 := HeapReach Hx (fun p => S p ∨ ∃ y ∈ appRaw :: (ptrs ++ [cur, sType, rawTy0]), p = y))
      hfpSave hleSaveX hcsX
      (fun _ hp => TwoZoneReach.root (Or.inl hp)) hCurXIn (heapClosed_reach Hx _) hleXY
    have htrY := lctxHeadTrack_mono_on htrX (heapClosed_reach Hx _) hCurXIn hleXY
    have hcsY := heapReach_root_mono (heapClosed_reach Hx _) hCurXIn hleXY hcsX
    have hCurYIn : HeapReach Hy (fun p => S p ∨ ∃ y ∈ ptrs ++ [cur, sType, rawTy0], p = y) cur :=
      TwoZoneReach.root (Or.inr ⟨cur, List.mem_append_right _ List.mem_cons_self, rfl⟩)
    have hleSaveZ := heapLeOn_save_of_cur
      (S2 := HeapReach Hy (fun p => S p ∨ ∃ y ∈ ptrs ++ [cur, sType, rawTy0], p = y))
      hfpSave hleSaveY hcsY
      (fun _ hp => TwoZoneReach.root (Or.inl hp)) hCurYIn (heapClosed_reach Hy _) hleYZ
    have htrZ := lctxHeadTrack_mono_on htrY (heapClosed_reach Hy _) hCurYIn hleYZ
    have hcsZ := heapReach_root_mono (heapClosed_reach Hy _) hCurYIn hleYZ hcsY
    have hstY := liveExprIn_of_reach_mem hleXY
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (liveExprIn_mono_on hleCX hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
    have htyY := liveExprIn_of_reach_mem hleXY
      (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (liveExprIn_mono_on hleCX hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
        List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C)
    exact hClean Hz cur sType fvData fvSz fvCap ptrs [] fids doms FrC ΔC sTypeE _ mZ
      (liveExprIn_of_reach_mem hleYZ
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hstY)
      (liveExprIn_of_reach_mem hleYZ
        (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) htyY)
      (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hS hbagY.1)
        (hl.inv_noDangling hmY) hliveY hleYZ (List.mem_append_left _ hp))
      (fun _ h => by cases h) (fun hc => by cases hc) hof hfs hpush hleSaveZ htrZ hcsZ hbagZ hmZ
  dsimp only; by_cases hlam0 : lam = 0#64
  · rw [ite_eq_left hlam0]
    have hfvLive4' :
        ∀ (i : Nat) (hi : i < ptrs.length), ∃ fid, LiveExprIn H4' ptrs[i] (.fvar fid) :=
      fun i hi => ⟨fids[i]'(by omega), liveExprIn_mono_on hbr34.1 hfpS3.1
        (hS2S3' _ (hScS2' _ (TwoZoneReach.root (Or.inr ⟨_,
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hi)), rfl⟩))))
        (hdenF3' i hi)⟩
    ecallE hext hl.lctxValidateFvars_ok H4' Fr1 FrC ΔC lps k fvSz fvData fvCap ptrs m4' _
      hof hfs hfvLive4' hm4' fun ok m5' hm5' => ?_; dsimp only
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0]
      exact fFailCastB hext hl hm5' hfpS4' (hfpS4'.2 recRaw (TwoZoneReach.root (Or.inr rfl)))
        (Or.inl rfl) (Or.inl rfl)
        fun ec H5' m6' hbr45 hm6' => hdropRecAppErr H5' m6' ec (borrowStepH_trans hbr34 hbr45) hm6'
    · rw [ite_eq_right hok0]
      exact fFailCastB hext hl hm5' hfpS4' (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H5' m6' hbr45 hm6' => hdropRecAppErr H5' m6' ec (borrowStepH_trans hbr34 hbr45) hm6'
  · rw [ite_eq_right hlam0]
    obtain ⟨hfrLam, hdenLam⟩ := hlam hlam0
    have hbag4 := freshOwnedBagH_push_fresh hSS3' hOwnS3' hbag3' hfrLam
    have hbag4' : FreshOwnedBagH H H4' S
        (recRaw :: appRaw :: (ptrs ++ cur :: sType :: rawTy0 :: [lam])) :=
      freshOwnedBagH_perm (by
        have h1 : (lam :: recRaw :: appRaw :: (ptrs ++ [cur, sType, rawTy0])).Perm
            (recRaw :: appRaw :: lam :: (ptrs ++ [cur, sType, rawTy0])) :=
          (List.Perm.swap _ _ _).trans (.cons recRaw (List.Perm.swap _ _ _))
        have h2 : (lam :: (ptrs ++ [cur, sType, rawTy0])).Perm
            (ptrs ++ cur :: sType :: rawTy0 :: [lam]) := by
          have hA := (List.perm_append_singleton lam (ptrs ++ [cur, sType, rawTy0])).symm
          simpa [List.append_assoc] using hA
        exact h1.trans (.cons recRaw (.cons appRaw h2))) hbag4
    have hlive4 : ∀ y ∈ appRaw :: (ptrs ++ cur :: sType :: rawTy0 :: [lam]),
        LkLiveObjAtH H4' y := fun y hy => by
      rcases List.mem_cons.mp hy with hyEq | hy1
      · rw [hyEq]; exact hfpS4'.2 appRaw (hS2S3' appRaw (TwoZoneReach.root (Or.inr rfl)))
      · rcases List.mem_append.mp hy1 with h1 | h2
        · exact hfpS4'.2 y (hS2S3' y (hScS2' y (TwoZoneReach.root
            (Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ h1), rfl⟩))))
        · rcases List.mem_cons.mp h2 with hyEq | h3
          · rw [hyEq]; exact hfpS4'.2 cur (hS2S3' cur (hScS2' cur hScCur))
          · rcases List.mem_cons.mp h3 with hyEq | h4
            · rw [hyEq]; exact hfpS4'.2 sType (hS2S3' sType (hScS2' sType (TwoZoneReach.root
                (Or.inr ⟨sType, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),
                  rfl⟩))))
            · rcases List.mem_cons.mp h4 with hyEq | h5
              · rw [hyEq]; exact hfpS4'.2 rawTy0 (hS2S3' rawTy0 (hScS2' rawTy0
                  (TwoZoneReach.root (Or.inr ⟨rawTy0,
                    List.mem_cons_of_mem _ (List.mem_append_right _
                      (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩))))
              · rw [List.mem_singleton.mp h5]; exact denVOfHC_liveObjAtH hdenLam
    refine fDecBagHeadCastB hext hl hS hbag4' hlive4 hm4' fun H5' m5' hle45 hbag5 hm5' => ?_
    have hlive5 : ∀ y ∈ ptrs ++ cur :: sType :: rawTy0 :: [lam], LkLiveObjAtH H5' y :=
      fun y hy => liveObj_of_reach_mem (liveFootprint_mono_on hS hbag4'.1)
        (hl.inv_noDangling hm4') hlive4 hle45 (List.mem_cons_of_mem _ hy)
    refine fDecBagHeadCastB hext hl hS hbag5 hlive5 hm5' fun H6' m6' hle56 hbag6 hm6' => ?_
    have hleC4 := LkHeapLeOn.trans hleC3
      (LkHeapLeOn.anti (fun p hp => hS2S3' p (hScS2' p hp)) hbr34.1)
    have hleSave4 := heapLeOn_save_of_cur hfpSave hleSave hcurSh hSSc hScCur hfpSc.1 hleC4
    have htr4 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hleC4
    have hcs4 := heapReach_root_mono hfpSc.1 hScCur hleC4 hcurSh
    have hCur4In : HeapReach H4'
        (fun p => S p ∨ ∃ y ∈ appRaw :: (ptrs ++ cur :: sType :: rawTy0 :: [lam]), p = y) cur :=
      TwoZoneReach.root (Or.inr ⟨cur,
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)
    have hleSave5 := heapLeOn_save_of_cur
      (S2 := HeapReach H4'
        (fun p => S p ∨ ∃ y ∈ appRaw :: (ptrs ++ cur :: sType :: rawTy0 :: [lam]), p = y))
      hfpSave hleSave4 hcs4
      (fun _ hp => TwoZoneReach.root (Or.inl hp)) hCur4In (heapClosed_reach H4' _) hle45
    have htr5 := lctxHeadTrack_mono_on htr4 (heapClosed_reach H4' _) hCur4In hle45
    have hcs5 := heapReach_root_mono (heapClosed_reach H4' _) hCur4In hle45 hcs4
    have hCur5In : HeapReach H5'
        (fun p => S p ∨ ∃ y ∈ ptrs ++ cur :: sType :: rawTy0 :: [lam], p = y) cur :=
      TwoZoneReach.root (Or.inr ⟨cur, List.mem_append_right _ List.mem_cons_self, rfl⟩)
    have hleSave6 := heapLeOn_save_of_cur
      (S2 := HeapReach H5' (fun p => S p ∨ ∃ y ∈ ptrs ++ cur :: sType :: rawTy0 :: [lam], p = y))
      hfpSave hleSave5 hcs5
      (fun _ hp => TwoZoneReach.root (Or.inl hp)) hCur5In (heapClosed_reach H5' _) hle56
    have htr6 := lctxHeadTrack_mono_on htr5 (heapClosed_reach H5' _) hCur5In hle56
    have hcs6 := heapReach_root_mono (heapClosed_reach H5' _) hCur5In hle56 hcs5
    obtain ⟨lamE, hdLam, hlcLam, hcohLam, htrLam⟩ := hdenLam
    have hdLam5 := liveExprIn_of_reach_mem hle45
      (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))) hdLam
    have hdLam6 := liveExprIn_of_reach_mem hle56
      (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hdLam5
    have hst5 := liveExprIn_of_reach_mem hle45
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (liveExprIn_mono_on hleC4 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
    have hty5 := liveExprIn_of_reach_mem hle45
      (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (liveExprIn_mono_on hleC4 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
        List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C)
    exact hClean H6' cur sType fvData fvSz fvCap ptrs [lam] fids doms FrC ΔC sTypeE
      (true, true, lam, 0#32, ()) m6'
      (liveExprIn_of_reach_mem hle56
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hst5)
      (liveExprIn_of_reach_mem hle56
        (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) hty5)
      (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hS hbag5.1)
        (hl.inv_noDangling hm5') hlive5 hle56 (List.mem_append_left _ hp))
      (fun l hl => by rw [List.mem_singleton.mp hl]; exact ⟨lamE, hdLam6⟩)
      (fun _ _ => ⟨rfl, VExpr.lams doms r', ⟨lamE, hdLam6, hlcLam, hcohLam, htrLam⟩,
        kBack r' hrecEq⟩)
      hof hfs hpush hleSave6 htr6 hcs6 hbag6 hm6'

private theorem lctxSaveStep_reach_e {Frame : Type}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {tc : BitVec 64} {Hsave H H' : LkHeapMap} {S1 : BitVec 64 → Prop}
    {Δ : VLCtx} {lps : List LkName} {sh cur : BitVec 64} {ys : List (BitVec 64)}
    (hfpSave : LiveFootprint Hsave (HeapReach Hsave (fun p => S1 p ∨ p = sh)))
    (hleSave : LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave H)
    (htr : LctxHeadTrack invH tc H Δ lps cur) (hcs : HeapReach H (fun p => p = cur) sh)
    (hmem : cur ∈ ys)
    (hle : LkHeapLeOn (HeapReach H (fun p => S1 p ∨ ∃ y ∈ ys, p = y)) H H') :
    LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave H' ∧
    LctxHeadTrack invH tc H' Δ lps cur ∧ HeapReach H' (fun p => p = cur) sh :=
  let hIn : HeapReach H (fun p => S1 p ∨ ∃ y ∈ ys, p = y) cur :=
    TwoZoneReach.root (Or.inr ⟨cur, hmem, rfl⟩)
  ⟨heapLeOn_save_of_cur (S2 := HeapReach H (fun p => S1 p ∨ ∃ y ∈ ys, p = y))
      hfpSave hleSave hcs (fun _ hp => TwoZoneReach.root (Or.inl hp)) hIn
      (heapClosed_reach H _) hle,
   lctxHeadTrack_mono_on htr (heapClosed_reach H _) hIn hle,
   heapReach_root_mono (heapClosed_reach H _) hIn hle hcs⟩

private theorem etaRecStep_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H H4 Hc : LkHeapMap} {S : BitVec 64 → Prop} {Fr1 FrC : Frame} {k rem' : Nat}
    {Δ ΔC : VLCtx} {lps : List LkName}
    {e sh sn cur sData rawTy0 nExps sType fvData fvSz fvCap i : BitVec 64}
    {ptrs : List (BitVec 64)} {fids : List LkName} {doms : List VExpr}
    {eE ty0E sTypeE : LkExpr} {e' A sType' : VExpr} {wC : VLevel} {mC : Mem 64} {Q : Post tExpOE}
    (hS : LiveFootprint H S) (hlcE : lkExprLC eE)
    (hfpSave : LiveFootprint H4 (HeapReach H4 (fun p => S p ∨ p = sh)))
    (hrem : i.toNat + (rem' + 1) = nExps.toNat)
    (hof : objVecFrameF fops Fr1 fvData fvCap ptrs FrC) (hfs : fvSz.toNat = ptrs.length)
    (hpi : ptrs.length = i.toNat) (hlen : ptrs.length = fids.length)
    (hdenF : ∀ (j : Nat) (hj : j < ptrs.length), LiveExprIn Hc ptrs[j] (.fvar (fids[j]'(by omega))))
    (hpush : VLCtxPushFVars Δ fids doms ΔC)
    (hleSave : LkHeapLeOn (HeapReach H4 (fun p => S p ∨ p = sh)) H4 Hc)
    (htrCur : LctxHeadTrack invH tc Hc ΔC lps cur)
    (hcurSh : HeapReach Hc (fun p => p = cur) sh)
    (hbagC : FreshOwnedBagH H Hc S (ptrs ++ [cur, sType, rawTy0]))
    (hmC : invH Hc FrC ΔC lps k mC) (hty0C : LiveExprIn Hc rawTy0 ty0E)
    (hdST : LiveExprIn Hc sType sTypeE) (hlcST : lkExprLC sTypeE)
    (htrST : TrExprS env lkenv lps ΔC sTypeE sType')
    (hSTSort : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx sType' (.sort wC))
    (htrApp : TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app eE)
      (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)))
    (hAppT : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
      (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) sType')
    (kBack : ∀ r', IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx
        (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) r' sType' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (VExpr.lams doms r') A)
    (hWhnf : ∀ {H0 S0 Fr0 Δ' x x' T m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hClean : ∀ Hx curX stC fd fs cap (ptrs optLam : List (BitVec 64))
        (fids : List LkName) (doms : List VExpr) FrX ΔX stCE (res : Tup Val tExpOE) m',
        LiveExprIn Hx stC stCE → LiveExprIn Hx rawTy0 ty0E →
        (∀ p ∈ ptrs, LkLiveObjAtH Hx p) →
        (∀ l ∈ optLam, ∃ lE, LiveExprIn Hx l lE) →
        (res.1 = true → res.2.1 = true → optLam = [res.2.2.1] ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v Hx Δ res.2.2.1 r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        objVecFrameF fops Fr1 fd cap ptrs FrX → fs.toNat = ptrs.length →
        VLCtxPushFVars Δ fids doms ΔX →
        LkHeapLeOn (HeapReach H4 (fun p => S p ∨ p = sh)) H4 Hx →
        LctxHeadTrack invH tc Hx ΔX lps curX →
        HeapReach Hx (fun p => p = curX) sh →
        FreshOwnedBagH H Hx S (ptrs ++ curX :: stC :: rawTy0 :: optLam) →
        invH Hx FrX ΔX lps k m' →
        leanTcEtaRecClean Γc rt tc sh sn sData rawTy0 stC fd fs Q res m')
    (ih : ∀ (Hn : LkHeapMap) (curN sType fvData fvSz fvCap i : BitVec 64)
        (ptrs : List (BitVec 64)) (fids : List LkName) (doms : List VExpr)
        (FrN : Frame) (ΔN : VLCtx) (sTypeE : LkExpr) (sType' : VExpr) (wN : VLevel) (mN : Mem 64),
        i.toNat + rem' = nExps.toNat →
        objVecFrameF fops Fr1 fvData fvCap ptrs FrN → fvSz.toNat = ptrs.length →
        ptrs.length = i.toNat → ∀ (hlen : ptrs.length = fids.length),
        (∀ (j : Nat) (hj : j < ptrs.length), LiveExprIn Hn ptrs[j] (.fvar (fids[j]'(by omega)))) →
        VLCtxPushFVars Δ fids doms ΔN →
        LkHeapLeOn (HeapReach H4 (fun p => S p ∨ p = sh)) H4 Hn →
        LctxHeadTrack invH tc Hn ΔN lps curN →
        HeapReach Hn (fun p => p = curN) sh →
        FreshOwnedBagH H Hn S (ptrs ++ [curN, sType, rawTy0]) →
        invH Hn FrN ΔN lps k mN → LiveExprIn Hn rawTy0 ty0E →
        LiveExprIn Hn sType sTypeE → lkExprLC sTypeE → TrExprS env lkenv lps ΔN sTypeE sType' →
        InBound (wN.eval v) →
        HasTypeCastB InBound bud env oc lps.length v ΔN.toVCtx sType' (.sort wN) →
        TrExprS env lkenv lps ΔN ((fids.map LkExpr.fvar).foldl .app eE)
          (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) →
        HasTypeCastB InBound bud env oc lps.length v ΔN.toVCtx
          (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) sType' →
        (∀ r', IsDefEqCastB InBound bud env oc lps.length v ΔN.toVCtx
            (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) r' sType' →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (VExpr.lams doms r') A) →
        leanTcEtaRecLoop Γc rt tc st e sh sn sData rawTy0 nExps Q (rem' + 1)
          sType fvData fvSz fvCap i mN) :
    leanTcEtaRecLoop Γc rt tc st e sh sn sData rawTy0 nExps Q (rem' + 2)
      sType fvData fvSz fvCap i mC := by
  have hptrsLive : ∀ p ∈ ptrs, LkLiveObjAtH Hc p := fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp; exact liveExprIn_liveObjAtH (hdenF j hj)
  have hfpC := liveFootprint_mono_on hS hbagC.1
  let Sc := HeapReach Hc (fun p => S p ∨ ∃ y ∈ cur :: (ptrs ++ [sType, rawTy0]), p = y)
  have hfpSc : LiveFootprint Hc Sc :=
    liveFootprint_reach (hl.inv_noDangling hmC) fun p hp =>
      hp.elim (hfpC.2 p) fun ⟨y, hy, hpy⟩ => by
        rw [hpy]; rcases List.mem_cons.mp hy with h | hy1
        · rw [h]; exact lctxHeadTrack_live htrCur
        · rcases List.mem_append.mp hy1 with h1 | h2
          · exact hptrsLive y h1
          · rcases List.mem_cons.mp h2 with hyEq | h3
            · rw [hyEq]; exact liveExprIn_liveObjAtH hdST
            · rw [List.mem_singleton.mp h3]; exact liveExprIn_liveObjAtH hty0C
  have hSSc : ∀ p, S p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hScCur : Sc cur := TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)
  have hOwnSc : ∀ y ∈ ptrs ++ [cur, sType, rawTy0], Sc y := fun y hy => by
    rcases List.mem_append.mp hy with h1 | h2
    · exact TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ h1), rfl⟩)
    · rcases List.mem_cons.mp h2 with hyEq | h3
      · rw [hyEq]; exact hScCur
      · exact TwoZoneReach.root
          (Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_append_right _ h3), rfl⟩)
  dsimp only [leanTcEtaRecLoop]
  have hlt : i.ult nExps = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
  rw [ite_eq_left hlt]
  ecallE hext hl.tag_expr_ok Hc FrC ΔC lps k sType sTypeE mC _ hmC hdST fun m1' hm1' => ?_
  dsimp only; by_cases hpi7 : lkExprCtorTag sTypeE ≠ 7#32
  · rw [ite_eq_left hpi7]
    exact hClean Hc cur sType fvData fvSz fvCap ptrs [] fids doms FrC ΔC sTypeE _ m1' hdST hty0C
      hptrsLive (fun _ h => by cases h) (fun _ hc => by cases hc) hof hfs hpush hleSave htrCur
      hcurSh hbagC hm1'
  rw [ite_eq_right hpi7]
  have hsPi : ∃ bnE bdE bbE biE, sTypeE = .forallE bnE bdE bbE biE := by
    cases sTypeE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hsPi
  cases htrST with | @forallE _ _ _ _ _ domV codV htrBd htrBb =>
  obtain ⟨uD, hBuD, hDomT⟩ := hm.metaCast.pi_inv hSTSort
  obtain ⟨wCod, hBwCod, hCodT⟩ := hm.metaCast.pi_inv_cod hSTSort
  obtain ⟨hlcBd, hbvBb0⟩ := nat_max_eq_zero (by
    dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcST; exact hlcST)
  have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
  ecallE hext hl.ctorGet_ok Hc FrC ΔC lps k sType _ 0#32 m1' _ hm1' hdST (Or.inl rfl)
    fun bn m2' hm2' _ _ _ _ _ _ hbn _ _ _ _ => ?_
  ecallE hext hl.ctorGet_ok Hc FrC ΔC lps k sType _ 1#32 m2' _ hm2' hdST (Or.inr (Or.inl rfl))
    fun bd m3' hm3' _ _ _ _ _ _ _ hbd _ _ _ => ?_
  ecallE hext hl.binderInfo_ok Hc FrC ΔC lps k sType _ m3' _ hm3' hdST trivial
    fun bi m4' hm4' _ _ => ?_
  ecallE hext hl.mkCdeclFresh_ok Hc Sc FrC ΔC lps k cur bn bnE bd bi bdE domV uD m4' _ hm4'
    (lctxHeadTrack_cell hl hm4' htrCur) hfpSc hScCur
    (hbn rfl _ _ _ _ rfl) (hbd rfl _ _ _ _ rfl) hlcBd htrBd hBuD hDomT
    fun fvRaw H1' m5' hbrC1 hfv => ?_
  have hfpSc1 := liveFootprint_mono_on hfpSc hbrC1.1
  rcases hfv with ⟨rfl, hm5'⟩ | ⟨hfv0, hfrFv, cur', Rcur', fid, hcellCur', hliveCur', hreachCur',
      hfreshCur', hExtCur', hfresh, hdenFv, hm5'⟩
  · refine fAdoptExprCastB hext hl hm5' hfpSc1
      (fun ec H2' mE hbr12 hmE => by
        have hbrC2 := borrowStepH_trans hbrC1 hbr12
        have hfpSc2 := liveFootprint_mono_on hfpSc hbrC2.1
        exact hClean H2' cur sType fvData fvSz fvCap ptrs [] fids doms FrC ΔC _ _ mE
          (liveExprIn_mono_on hbrC2.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
          (liveExprIn_mono_on hbrC2.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C)
          (fun p hp => hfpSc2.2 p (TwoZoneReach.root (Or.inr ⟨p,
            List.mem_cons_of_mem _ (List.mem_append_left _ hp), rfl⟩)))
          (fun _ h => by cases h) (fun hc => by cases hc) hof hfs hpush
          (heapLeOn_save_of_cur hfpSave hleSave hcurSh hSSc hScCur hfpSc.1 hbrC2.1)
          (lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC2.1)
          (heapReach_root_mono hfpSc.1 hScCur hbrC2.1 hcurSh)
          (freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbrC2) hmE)
      fun hc => absurd rfl hc
  · let ΔNext := ΔC.pushLam (some fid) domV
    have hpushN : VLCtxPushFVars Δ (fids ++ [fid]) (doms ++ [domV]) ΔNext := .snoc hpush hfresh
    have hbag1' : FreshOwnedBagH H H1' S (fvRaw :: (ptrs ++ [cur', sType, rawTy0])) :=
      freshOwnedBagH_push_lctx_mid (l1 := ptrs) (l2 := [sType, rawTy0]) hSSc hOwnSc hbagC hfrFv
        hfreshCur' hExtCur'
    have htr1' := lctxHeadTrack_init hm5' hcellCur' hliveCur'
    have hcs1' : HeapReach H1' (fun p => p = cur') sh :=
      heapReach_root_trans hreachCur' (heapReach_root_mono hfpSc.1 hScCur hbrC1.1 hcurSh)
    have hleSave1' := heapLeOn_save_of_cur hfpSave hleSave hcurSh hSSc hScCur hfpSc.1 hbrC1.1
    dsimp only [mAdoptExpr]; rw [ite_eq_right hfv0]
    have hlive1' : ∀ y ∈ ptrs ++ [cur', sType, rawTy0], LkLiveObjAtH H1' y := fun y hy => by
      rcases List.mem_append.mp hy with h1 | h2
      · exact hfpSc1.2 y (TwoZoneReach.root (Or.inr ⟨y,
          List.mem_cons_of_mem _ (List.mem_append_left _ h1), rfl⟩))
      · rcases List.mem_cons.mp h2 with hyEq | h3
        · rw [hyEq]; exact hliveCur'
        · exact hfpSc1.2 y (TwoZoneReach.root (Or.inr ⟨y,
            List.mem_cons_of_mem _ (List.mem_append_right _ h3), rfl⟩))
    refine fObjVecPushCastB hext hl hS hof hfs hbag1' hlive1' hm5'
      (fun fd' fs' fc' Fr' H2' mP hof' hfs' hle12 hbag2 hmP => by
        rw [ite_eq_left rfl]
        have hfp01 := liveFootprint_mono_on hS hbag1'.1
        have hfp02 := liveFootprint_mono_on hS hbag2.1
        have hlive2 : ∀ y ∈ ptrs ++ [cur', sType, rawTy0], LkLiveObjAtH H2' y :=
          fun y hy => liveObj_of_reach_mem hfp01 (hl.inv_noDangling hm5') hlive1' hle12 hy
        let S2 := HeapReach H2' (fun p => S p ∨ ∃ y ∈ ptrs ++ [cur', sType, rawTy0], p = y)
        have hfpS2 : LiveFootprint H2' S2 :=
          liveFootprint_reach (hl.inv_noDangling hmP) fun p hp =>
            hp.elim (hfp02.2 p) fun ⟨y, hy, hpy⟩ => hpy ▸ hlive2 y hy
        have hCur1Mem : cur' ∈ ptrs ++ [cur', sType, rawTy0] :=
          List.mem_append_right _ List.mem_cons_self
        obtain ⟨hleSave2, htr2, hcs2⟩ :=
          lctxSaveStep_reach_e hfpSave hleSave1' htr1' hcs1' hCur1Mem hle12
        refine fFailCastB hext hl hmP hfpS2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H3' mP1 hbr23 hmP1 => ?_
        have hbag3 := freshOwnedBagH_comp_borrow (fun _ h => TwoZoneReach.root (Or.inl h))
          (fun y hy => TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)) hbag2 hbr23
        have hfpS3 := liveFootprint_mono_on hfpS2 hbr23.1
        obtain ⟨hleSave3, htr3, hcs3⟩ :=
          lctxSaveStep_reach_e hfpSave hleSave2 htr2 hcs2 hCur1Mem hbr23.1
        have hst2 := liveExprIn_of_reach_mem hle12
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (liveExprIn_mono_on hbrC1.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
        have hty2 := liveExprIn_of_reach_mem hle12
          (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
          (liveExprIn_mono_on hbrC1.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C)
        exact hClean H3' cur' sType fd' fs' fc' ptrs [] (fids ++ [fid]) (doms ++ [domV]) Fr' ΔNext
          _ _ mP1
          (liveExprIn_mono_on hbr23.1 hfpS2.1 (TwoZoneReach.root
            (Or.inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩))
            hst2)
          (liveExprIn_mono_on hbr23.1 hfpS2.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty2)
          (fun p hp => hfpS3.2 p (TwoZoneReach.root (Or.inr ⟨p, List.mem_append_left _ hp, rfl⟩)))
          (fun _ h => by cases h) (fun hc => by cases hc) hof' hfs' hpushN hleSave3 htr3 hcs3 hbag3
          hmP1)
      fun fd' fs' fc' Fr' mP hof' hfs' hmP => ?_
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    have hdST1 := liveExprIn_mono_on hbrC1.1 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST
    ecallE hext hl.ctorGet_ok H1' Fr' ΔNext lps k sType _ 2#32 mP _ hmP hdST1
      (Or.inr (Or.inr rfl)) fun bb mP1 hmP1 _ _ _ _ _ _ _ _ hbb _ _ => ?_
    have hfitP := objVecFrameF_fit hof'
    have hfsSub : (fs' - 1#64).toNat = ptrs.length := by
      rw [BitVec.toNat_sub, hfs', show (1#64 : BitVec 64).toNat = 1 from rfl]
      have : ptrs.length + 1 < 2 ^ 64 := by simp at hfitP; omega
      omega
    refine fRd64FromObjVecCastB hl hof' hmP1 (by simp [hfsSub]) hfitP ?_
    have hlastFv : (ptrs ++ [fvRaw])[(fs' - 1#64).toNat]'(by simp [hfsSub]) = fvRaw := by
      simp [hfsSub]
    rw [hlastFv]
    let S1' := HeapReach H1' (fun p => Sc p ∨ p = fvRaw ∨ p = cur')
    have hfpS1' : LiveFootprint H1' S1' :=
      liveFootprint_reach (hl.inv_noDangling hmP1) fun p hp =>
        hp.elim (hfpSc1.2 p) fun h => h.elim (· ▸ liveExprIn_liveObjAtH hdenFv) (· ▸ hliveCur')
    have hScS1' : ∀ p, Sc p → S1' p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hSS1' : ∀ p, S p → S1' p := fun p hp => hScS1' p (hSSc p hp)
    have hS1'Cur' : S1' cur' := TwoZoneReach.root (Or.inr (Or.inr rfl))
    have hbag1P : FreshOwnedBagH H H1' S ((ptrs ++ [fvRaw]) ++ [cur', sType, rawTy0]) :=
      freshOwnedBagH_perm (by
        simpa [List.append_assoc] using
          (List.perm_middle (l₁ := ptrs) (a := fvRaw) (l₂ := [cur', sType, rawTy0])).symm) hbag1'
    have hOwnS1' : ∀ y ∈ (ptrs ++ [fvRaw]) ++ [cur', sType, rawTy0], S1' y := fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with (h1 | h2) | h3
      · exact hScS1' y (hOwnSc y (List.mem_append_left _ h1))
      · rw [List.mem_singleton.mp h2]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
      · rcases List.mem_cons.mp h3 with hyEq | h4
        · rw [hyEq]; exact hS1'Cur'
        · exact hScS1' y (TwoZoneReach.root (Or.inr ⟨y,
            List.mem_cons_of_mem _ (List.mem_append_right _ h4), rfl⟩))
    ecallE hext hl.inst1_ok H1' S1' Fr' ΔNext lps k bb fvRaw bbE (.fvar fid) mP1 _ hmP1
      hfpS1' (hbb rfl _ _ _ _ rfl) hdenFv fun instRaw H2' mP2 hbr12 hmP2 hinst => ?_
    have hfpS2' := liveFootprint_mono_on hfpS1' hbr12.1
    have hleC2 : LkHeapLeOn Sc Hc H2' := LkHeapLeOn.trans hbrC1.1 (LkHeapLeOn.anti hScS1' hbr12.1)
    refine fAdoptExprCastB hext hl hmP2 hfpS2'
      (fun ec H3' mE hbr23 hmE => by
        have hbr13 := borrowStepH_trans hbr12 hbr23
        have hleC3 := LkHeapLeOn.trans hbrC1.1 (LkHeapLeOn.anti hScS1' hbr13.1)
        have hfpS3 := liveFootprint_mono_on hfpS1' hbr13.1
        exact hClean H3' cur' sType fd' fs' fc' (ptrs ++ [fvRaw]) [] (fids ++ [fid])
          (doms ++ [domV]) Fr' ΔNext _ _ mE
          (liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST)
          (liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
            List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C)
          (fun p hp => hfpS3.2 p (hOwnS1' p (List.mem_append_left _ hp)))
          (fun _ h => by cases h) (fun hc => by cases hc) hof' (by simp [hfs']) hpushN
          (heapLeOn_save_of_cur hfpSave hleSave1' hcs1' hSS1' hS1'Cur' hfpS1'.1 hbr13.1)
          (lctxHeadTrack_mono_on htr1' hfpS1'.1 hS1'Cur' hbr13.1)
          (heapReach_root_mono hfpS1'.1 hS1'Cur' hbr13.1 hcs1')
          (freshOwnedBagH_comp_borrow hSS1' hOwnS1' hbag1P hbr13) hmE)
      fun hinst0 => ?_
    obtain ⟨hfrInst, hdenInst⟩ := hinst hinst0
    have hbag2' := freshOwnedBagH_push_fresh hSS1' hOwnS1' hbag1P hfrInst
    have hleSave2' := heapLeOn_save_of_cur hfpSave hleSave1' hcs1' hSS1' hS1'Cur' hfpS1'.1 hbr12.1
    have htr2' := lctxHeadTrack_mono_on htr1' hfpS1'.1 hS1'Cur' hbr12.1
    have hcs2' := heapReach_root_mono hfpS1'.1 hS1'Cur' hbr12.1 hcs1'
    let S2' := HeapReach H2' (fun p => S1' p ∨ p = instRaw)
    have hfpS2 : LiveFootprint H2' S2' :=
      liveFootprint_reach (hl.inv_noDangling hmP2) fun p hp =>
        hp.elim (hfpS2'.2 p) (· ▸ liveExprIn_liveObjAtH hdenInst)
    have hS1S2' : ∀ p, S1' p → S2' p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hSS2' : ∀ p, S p → S2' p := fun p hp => hS1S2' p (hSS1' p hp)
    have hOwnS2' : ∀ y ∈ instRaw :: ((ptrs ++ [fvRaw]) ++ [cur', sType, rawTy0]), S2' y :=
      fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact TwoZoneReach.root (Or.inr rfl)
        · exact hS1S2' y (hOwnS1' y hy')
    have htrInst := trExprS_open_fvar hfresh hbvBb htrBb
    have hlcInst : lkExprLC (bbE.instantiatePure 0 [.fvar fid] false) :=
      Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb)
    refine cCall_intro (hWhnf hmP2 hfpS2 (TwoZoneReach.root (Or.inr rfl))
      ⟨_, hdenInst, hlcInst, hm.cohSub _, htrInst⟩ hCodT fun nxtRaw H3' mP3 hbr23 hmP3 hwhN => ?_)
    refine fAdoptTcResCastB hext hl hfpS2 hbr23 hmP3 (fun h0 => (hwhN h0).1)
      (fun ec H4' mE hbr24 hmE => by
        have hbag4 := freshOwnedBagH_comp_borrow hSS2' hOwnS2' hbag2' hbr24
        have hfpS4 := liveFootprint_mono_on hfpS2 hbr24.1
        have hlive4 : ∀ y ∈ (ptrs ++ [fvRaw]) ++ [cur', sType, rawTy0], LkLiveObjAtH H4' y :=
          fun y hy => hfpS4.2 y (hS1S2' y (hOwnS1' y hy))
        have hleSave4 := heapLeOn_save_of_cur hfpSave hleSave2' hcs2' hSS2' (hS1S2' cur' hS1'Cur')
          hfpS2.1 hbr24.1
        have htr4 := lctxHeadTrack_mono_on htr2' hfpS2.1 (hS1S2' cur' hS1'Cur') hbr24.1
        have hcs4 := heapReach_root_mono hfpS2.1 (hS1S2' cur' hS1'Cur') hbr24.1 hcs2'
        refine fDecBagHeadCastB hext hl hS hbag4 hlive4 hmE fun H5' mE1 hle45 hbag5 hmE1 => ?_
        have hleC4 := LkHeapLeOn.trans hleC2
          (LkHeapLeOn.anti (fun p hp => hS1S2' p (hScS1' p hp)) hbr24.1)
        obtain ⟨hleSave5, htr5, hcs5⟩ := lctxSaveStep_reach_e hfpSave hleSave4 htr4 hcs4
          (List.mem_append_right _ List.mem_cons_self) hle45
        exact hClean H5' cur' sType fd' fs' fc' (ptrs ++ [fvRaw]) [] (fids ++ [fid])
          (doms ++ [domV]) Fr' ΔNext _ _ mE1
          (liveExprIn_of_reach_mem hle45
            (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (liveExprIn_mono_on hleC4 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
              List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hdST))
          (liveExprIn_of_reach_mem hle45
            (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
            (liveExprIn_mono_on hleC4 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
              List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C))
          (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hS hbag4.1)
            (hl.inv_noDangling hmE) hlive4 hle45 (List.mem_append_left _ hp))
          (fun _ h => by cases h) (fun hc => by cases hc) hof' (by simp [hfs']) hpushN
          hleSave5 htr5 hcs5 hbag5 hmE1)
      fun hnxt0 => ?_
    obtain ⟨hfrNxt, nxt', ⟨nxtE, hdNxt, hlcNxt, _, htrNxt⟩, hwhEq⟩ := hwhN hnxt0
    have hbag3 := freshOwnedBagH_push_fresh hSS2' hOwnS2' hbag2' hfrNxt
    have hfpS3 := liveFootprint_mono_on hfpS2 hbr23.1
    have hleSave3 := heapLeOn_save_of_cur hfpSave hleSave2' hcs2' hSS2' (hS1S2' cur' hS1'Cur')
      hfpS2.1 hbr23.1
    have htr3 := lctxHeadTrack_mono_on htr2' hfpS2.1 (hS1S2' cur' hS1'Cur') hbr23.1
    have hcs3 := heapReach_root_mono hfpS2.1 (hS1S2' cur' hS1'Cur') hbr23.1 hcs2'
    have hbag3' : FreshOwnedBagH H H3' S
        (sType :: instRaw :: ((ptrs ++ [fvRaw]) ++ [cur', nxtRaw, rawTy0])) :=
      freshOwnedBagH_perm (by
        have hA : (nxtRaw :: instRaw :: ((ptrs ++ [fvRaw]) ++ [cur', sType, rawTy0])).Perm
            (instRaw :: ((ptrs ++ [fvRaw]) ++ [cur', nxtRaw, sType, rawTy0])) := by
          have := List.perm_middle (l₁ := (ptrs ++ [fvRaw]) ++ [cur']) (a := nxtRaw)
            (l₂ := [sType, rawTy0])
          simpa [List.append_assoc] using (List.Perm.swap _ _ _).trans (.cons instRaw this.symm)
        have hB : (sType :: instRaw :: ((ptrs ++ [fvRaw]) ++ [cur', nxtRaw, rawTy0])).Perm
            (instRaw :: ((ptrs ++ [fvRaw]) ++ [cur', nxtRaw, sType, rawTy0])) := by
          have := List.perm_middle (l₁ := (ptrs ++ [fvRaw]) ++ [cur', nxtRaw]) (a := sType)
            (l₂ := [rawTy0])
          simpa [List.append_assoc] using (List.Perm.swap _ _ _).trans (.cons instRaw this.symm)
        exact hA.trans hB.symm) hbag3
    have hlive3 : ∀ y ∈ instRaw :: ((ptrs ++ [fvRaw]) ++ [cur', nxtRaw, rawTy0]),
        LkLiveObjAtH H3' y := fun y hy => by
      rcases List.mem_cons.mp hy with hyEq | hy1
      · rw [hyEq]; exact hfpS3.2 instRaw (TwoZoneReach.root (Or.inr rfl))
      · rcases List.mem_append.mp hy1 with h1 | h2
        · exact hfpS3.2 y (hS1S2' y (hOwnS1' y (List.mem_append_left _ h1)))
        · rcases List.mem_cons.mp h2 with hyEq | h3
          · rw [hyEq]; exact hfpS3.2 cur' (hS1S2' cur' hS1'Cur')
          · rcases List.mem_cons.mp h3 with hyEq | h4
            · rw [hyEq]; exact liveExprIn_liveObjAtH hdNxt
            · rw [List.mem_singleton.mp h4]
              exact hfpS3.2 rawTy0 (hS1S2' rawTy0 (hScS1' rawTy0 (TwoZoneReach.root (Or.inr ⟨rawTy0,
                List.mem_cons_of_mem _ (List.mem_append_right _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩))))
    refine fDecBagHeadCastB hext hl hS hbag3' hlive3 hmP3 fun H4' mP4 hle34 hbag4 hmP4 => ?_
    have hlive4 : ∀ y ∈ (ptrs ++ [fvRaw]) ++ [cur', nxtRaw, rawTy0], LkLiveObjAtH H4' y :=
      fun y hy => liveObj_of_reach_mem (liveFootprint_mono_on hS hbag3'.1)
        (hl.inv_noDangling hmP3) hlive3 hle34 (List.mem_cons_of_mem _ hy)
    refine fDecBagHeadCastB hext hl hS hbag4 hlive4 hmP4 fun H5' mP5 hle45 hbag5 hmP5 => ?_
    have hleC3 := LkHeapLeOn.trans hleC2
      (LkHeapLeOn.anti (fun p hp => hS1S2' p (hScS1' p hp)) hbr23.1)
    obtain ⟨hleSave4, htr4, hcs4⟩ := lctxSaveStep_reach_e hfpSave hleSave3 htr3 hcs3
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) hle34
    obtain ⟨hleSave5, htr5, hcs5⟩ := lctxSaveStep_reach_e hfpSave hleSave4 htr4 hcs4
      (List.mem_append_right _ List.mem_cons_self) hle45
    have hdNxt4 := liveExprIn_of_reach_mem hle34
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      hdNxt
    have hdNxt5 := liveExprIn_of_reach_mem hle45
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdNxt4
    have hty4 := liveExprIn_of_reach_mem hle34
      (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
        List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hty0C)
    have hty5 := liveExprIn_of_reach_mem hle45
      (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) hty4
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hlen' : (ptrs ++ [fvRaw]).length = (fids ++ [fid]).length := by simp [hlen]
    have hdenF5 : ∀ (j : Nat) (hj : j < (ptrs ++ [fvRaw]).length),
        LiveExprIn H5' (ptrs ++ [fvRaw])[j] (.fvar ((fids ++ [fid])[j]'(by omega))) := by
      intro j hj
      have hle : j < ptrs.length ∨ j = ptrs.length := by simp at hj; omega
      rcases hle with hlt' | rfl
      · rw [List.getElem_append_left hlt', List.getElem_append_left (by omega)]
        have hd3 := liveExprIn_mono_on hleC3 hfpSc.1 (TwoZoneReach.root (Or.inr ⟨_,
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hlt')), rfl⟩))
          (hdenF j hlt')
        have hd4 := liveExprIn_of_reach_mem hle34
          (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_left _ (List.getElem_mem hlt')))) hd3
        exact liveExprIn_of_reach_mem hle45
          (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hlt'))) hd4
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        have h2 : (fids ++ [fid])[ptrs.length]'(by omega) = fid := by
          simp only [hlen, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        rw [h2]
        have hd3 := liveExprIn_mono_on
          (LkHeapLeOn.trans hbr12.1 (LkHeapLeOn.anti hS1S2' hbr23.1)) hfpS1'.1
          (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdenFv
        have hd4 := liveExprIn_of_reach_mem hle34
          (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_right _ List.mem_cons_self))) hd3
        exact liveExprIn_of_reach_mem hle45
          (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) hd4
    have htrAppN : TrExprS env lkenv lps ΔNext (((fids ++ [fid]).map LkExpr.fvar).foldl .app eE)
        (VExpr.apps (e'.liftN (i + 1#64).toNat 0) (VExpr.bvars (i + 1#64).toNat 0)) := by
      rw [hi1, ← vExpr_apps_bvars_step e' i.toNat]
      simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact .app (trExprS_pushLam_of_lc hm.metaCast.closed (lkExprLC_foldl_fvars_c hlcE fids)
        (fun _ h => Option.some.inj h ▸ hfresh) htrApp)
        (.fvar (by simp [ΔNext, VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]))
    have hAppTN : HasTypeCastB InBound bud env oc lps.length v ΔNext.toVCtx
        (VExpr.apps (e'.liftN (i + 1#64).toNat 0) (VExpr.bvars (i + 1#64).toNat 0)) nxt' := by
      rw [hi1, ← vExpr_apps_bvars_step e' i.toNat]
      exact .defeq hBwCod hwhEq
        (vExpr_app_bvar0_hasTypeCastB hm.metaCast.closed hm.curIdx_lt hAppT)
    exact ih H5' cur' nxtRaw fd' fs' fc' (i + 1#64) (ptrs ++ [fvRaw]) (fids ++ [fid])
      (doms ++ [domV]) Fr' ΔNext nxtE nxt' wCod mP5 (by omega) hof' (by simp [hfs'])
      (by simp [hi1, hpi]) hlen' hdenF5 hpushN hleSave5 htr5 hcs5 hbag5 hmP5 hty5 hdNxt5 hlcNxt
      htrNxt hBwCod (IsDefEqCastB.refl_r hwhEq) htrAppN hAppTN fun r' hr' => by
        rw [hi1, ← vExpr_apps_bvars_step e' i.toNat] at hr'
        rw [VExpr.lams_append]
        exact kBack (.lam domV r')
          (vExpr_eta_step_castB hBuD hAppT hDomT (.defeq hBwCod (.symm hwhEq) hr'))

public section

/-- **Field 6 (`etaExpandIota_castB_realizes`):** verbatim 19-rule `IsDefEqCastB` discharge of
`UnivTcFullCicCic3.TcLowerDefEqInvH.eta_expand_iota_realizes` (polymorphic `Frame`,
`FreshOwnedBagH`, `ConsumingStepListH` for `mkAppSlice`, `LkLctxScopeExtH`, `vExpr_eta_step_castB`,
returning `FreshOwnedH H H' S r`)! -/
theorem etaExpandIota_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    {H S Fr k Δ lps e e' A m Q} (hinv : invH H Fr Δ lps k m) (hS : LiveFootprint H S) (hSe : S e)
    (hde : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hInfer : ∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnf : ∀ {H0 S0 Fr0 Δ' x x' T m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hRec : ∀ {H0 S0 Fr0 Δ' x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ' lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_inductive_reduce_rec" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    leanTcEtaExpandIotaReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hde with ⟨eE, hdE, hlcE, _, htrE⟩
  dsimp only [leanTcEtaExpandIotaReduceRecSpec]
  obtain ⟨⟨Rst, hst⟩, _⟩ := hl.inv_ptrs H Fr Δ lps k m hinv
  refine ⟨st, Rst, hst, ?_⟩
  refine fCollectAppArgsCastB hext hl hinv hdE
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine fFailCastB hext hl hm1 hS (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m2 hbr1 hm2 => ?_
      ecallE hext hl.u64VecFree_ok H1 Fr Fr Δ lps k 0#64 [] m2 _ (u64VecFrameF_nil fops Fr) hm2
        fun m3 hm3 => hQ false false 0#64 ec H1 m3 hbr1 hm3 fun hc => by cases hc)
    fun sData sSz sFn sFnE sArgEs sPtrs Fr1 m1 hsFn0 hsEq _ hdSFn _ _ _ _ hclS hufS hm1 => ?_
  rw [ite_eq_right hsFn0]
  have hFreeS : ∀ H' res m', BorrowStepH S H H' → invH H' Fr1 Δ lps k m' →
      (res.1 = true → res.2.1 = true → FreshOwnedH H H' S res.2.2.1 ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ res.2.2.1 r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m'' => Q res m'') m' := by
    intro H' ⟨ok, hv, r, err, ⟨⟩⟩ m' hbr' hm' hres
    ecallE hext hl.u64VecFree_ok H' Fr Fr1 Δ lps k sData sPtrs m' _ hufS hm' fun m2' hm2' =>
      hQ ok hv r err H' m2' hbr' hm2' hres
  ecallE hext hl.tag_expr_ok H Fr1 Δ lps k sFn sFnE m1 _ hm1 hdSFn fun m2 hm2 => ?_; dsimp only
  by_cases hft : lkExprCtorTag sFnE ≠ 4#32
  · rw [ite_eq_left hft]; exact hFreeS H _ m2 (borrowStepH_refl S H) hm2 fun _ hc => by cases hc
  rw [ite_eq_right hft]
  have hsC : ∃ fnNmN ls, sFnE = .const fnNmN ls := by
    cases sFnE <;> simp [lkExprCtorTag] at hft; exact ⟨_, _, rfl⟩
  obtain ⟨fnNmN, ls, rfl⟩ := hsC
  have hnoSortE : ∀ uE, lkStripMData eE ≠ .sort uE := fun uE h => by
    rw [hsEq] at h
    rcases list_snoc_cases sArgEs with rfl | ⟨init, x, rfl, _⟩
    · cases h
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lkStripMData] at h; cases h
  ecallE hext hl.ctorGet_ok H Fr1 Δ lps k sFn (.const fnNmN ls) 0#32 m2 _ hm2 hdSFn (Or.inl rfl)
    fun fnNm m3 hm3 hclFn _ _ _ _ _ _ _ _ hfnNm _ => ?_
  have hSfnNm : S fnNm := hclFn S hS.1 (hclS S hS.1 hSe).1
  refine fTcFindCinfoCastB hext hl hm3 hS (hfnNm rfl _ _ rfl) henv0
    fun ci H1 m4 hbr01 hm4 hci => ?_
  have hfp1 := liveFootprint_mono_on hS hbr01.1
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact fFailCastB hext hl hm4 hfp1 (hfp1.2 e hSe) (Or.inl rfl)
      (liveNameIn_liveObjAtH_c (liveNameIn_mono_on hbr01.1 hS.1 hSfnNm (hfnNm rfl _ _ rfl)))
      fun ec H2 m5 hbr12 hm5 =>
        hFreeS H2 _ m5 (borrowStepH_trans hbr01 hbr12) hm5 fun hc => by cases hc
  rw [ite_eq_right hci0]
  obtain ⟨cval, _, hsdCi⟩ := hci hci0
  ecallE hext hl.cinfoIsRec_ok H1 Fr1 Δ lps k ci cval m4 _ hm4 hsdCi
    fun isRec m5 hm5 hisRec => ?_; dsimp only
  by_cases hrec0 : isRec = 0#32
  · rw [ite_eq_left hrec0]; exact hFreeS H1 _ m5 hbr01 hm5 fun _ hc => by cases hc
  rw [ite_eq_right hrec0]
  obtain ⟨rvV, rfl⟩ := hisRec.mp hrec0
  ecallE hext hl.cinfoVal_ok H1 Fr1 Δ lps k ci (.recInfo rvV) m5 _ hm5 hsdCi
    fun rv m6 hm6 _ _ hrv => ?_
  have hsdRv := hrv rvV rfl
  ecallE hext hl.recMajIdx_ok H1 Fr1 Δ lps k rv rvV m6 _ hm6 hsdRv fun majIdx m7 hm7 => ?_
  dsimp only
  by_cases hbad : majIdx.ult sSz = true ∨ majIdx = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hbad]; exact hFreeS H1 _ m7 hbr01 hm7 fun _ hc => by cases hc
  rw [ite_eq_right hbad]
  have hBody : ∀ H2 mB, BorrowStepH S H H2 → invH H2 Fr1 Δ lps k mB →
      leanTcEtaRecBody Γc rt tc st e sData sSz majIdx Q mB := by
    intro H2 mB hbr02 hmB; dsimp only [leanTcEtaRecBody]
    have hfp2 := liveFootprint_mono_on hS hbr02.1
    have hdE2 := liveExprIn_mono_on hbr02.1 hS.1 hSe hdE
    refine cCall_intro (hInfer hmB hfp2 hSe hdE2 hlcE
      ⟨(fun hc => by cases hc), fun _ =>
        ⟨⟨e', A, htrE, heT⟩, fun uE _ hs => absurd hs (hnoSortE uE)⟩⟩
      fun rawTy0 H3 m8 hbr23 hm8 hinf => ?_)
    refine fAdoptTcResCastB hext hl hfp2 hbr23 hm8 (fun h0 => (hinf h0).1)
      (fun ec H' m9 hbr2' hm9 =>
        hFreeS H' _ m9 (borrowStepH_trans hbr02 hbr2') hm9 fun hc => by cases hc)
      fun hty0 => ?_
    obtain ⟨hfrTy0, ty0E, e0', ty0', u0, hdTy0, hlcTy0, hcohTy0, _, htrE0, htrTy0, he0T, hBu0,
      hty0Sort⟩ := hinf hty0
    have hbag3 : FreshOwnedBagH H H3 S [rawTy0] :=
      freshOwnedBagH_push_fresh (fun _ h => h) (fun _ h => by cases h)
        (freshOwnedBagH_of_borrow hbr02) hfrTy0
    have heTy0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty0' :=
      IsDefEqCastB.refl_r (hm.tr_defeq_same htrE0 htrE he0T)
    let S3 := HeapReach H3 (fun p => S p ∨ p = rawTy0)
    have hfp3 := liveFootprint_mono_on hS hbag3.1
    have hfpS3 : LiveFootprint H3 S3 :=
      liveFootprint_reach (hl.inv_noDangling hm8) fun p hp =>
        hp.elim (hfp3.2 p) (· ▸ liveExprIn_liveObjAtH hdTy0)
    have hSS3 : ∀ p, S p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    refine cCall_intro (hWhnf hm8 hfpS3 (TwoZoneReach.root (Or.inr rfl))
      ⟨ty0E, hdTy0, hlcTy0, hcohTy0, htrTy0⟩ hty0Sort fun rawTy H4 m9 hbr34 hm9 hwh => ?_)
    refine fAdoptTcResCastB hext hl hfpS3 hbr34 hm9 (fun h0 => (hwh h0).1)
      (fun ec H' m10 hbr3' hm10 => by
        have hbag' := freshOwnedBagH_comp_borrow hSS3
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
          hbag3 hbr3'
        exact fDecBagHeadCastB hext hl hS hbag' (fun _ h => by cases h) hm10
          fun H'' m11 _ hbag'' hm11 =>
            hFreeS H'' _ m11 (freshOwnedBagH_to_borrow hbag'') hm11 fun hc => by cases hc)
      fun hty => ?_
    obtain ⟨hfrTy, sTy0', ⟨sTy0E, hdSTy0, hlcSTy0, _, htrSTy0⟩, hwh0⟩ := hwh hty
    have hbag4 : FreshOwnedBagH H H4 S [rawTy, rawTy0] :=
      freshOwnedBagH_push_fresh hSS3
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
        hbag3 hfrTy
    have hdTy04 := liveExprIn_mono_on hbr34.1 hfpS3.1 (TwoZoneReach.root (Or.inr rfl)) hdTy0
    obtain ⟨sh, sn, Rl, hml, hshLive, hrest1, hrest2⟩ := hl.inv_lctx_save H4 Fr1 Δ lps k m9 hm9
    refine ⟨sh, sn, Rl, hml, ?_⟩
    have hfp4 := liveFootprint_mono_on hS hbag4.1
    let Ssave := HeapReach H4 (fun p => S p ∨ p = sh)
    have hfpSave : LiveFootprint H4 Ssave :=
      liveFootprint_reach (hl.inv_noDangling hm9) fun p hp => hp.elim (hfp4.2 p) (· ▸ hshLive)
    have hSSave : ∀ p, S p → Ssave p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hSshSave : Ssave sh := TwoZoneReach.root (Or.inr rfl)
    let S4 := HeapReach H4 (fun p => Ssave p ∨ p = rawTy ∨ p = rawTy0)
    have hfpS4 : LiveFootprint H4 S4 :=
      liveFootprint_reach (hl.inv_noDangling hm9) fun p hp =>
        hp.elim (hfpSave.2 p) (fun h => h.elim (· ▸ liveExprIn_liveObjAtH hdSTy0)
          (· ▸ liveExprIn_liveObjAtH hdTy04))
    have hSaveS4 : ∀ p, Ssave p → S4 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    ecallE hext hl.inc_ok H4 S4 Fr1 Δ lps k sh m9 _ hm9 hfpS4 hshLive
      fun H5 m10 hbr45 hfrSh hm10 => ?_
    have hbag5 : FreshOwnedBagH H H5 S [sh, rawTy, rawTy0] :=
      freshOwnedBagH_push_fresh (fun p hp => hSaveS4 p (hSSave p hp))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · rw [List.mem_singleton.mp hx1]; exact TwoZoneReach.root (Or.inr (Or.inr rfl)))
        hbag4 hfrSh
    have hleSave5 : LkHeapLeOn Ssave H4 H5 := LkHeapLeOn.anti hSaveS4 hbr45.1
    have hdSTy05 := liveExprIn_mono_on hbr45.1 hfpS4.1
      (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdSTy0
    have hdTy05 := liveExprIn_mono_on hbr45.1 hfpS4.1
      (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdTy04
    let nExps : BitVec 64 := (majIdx - sSz) + 1#64
    have hClean : ∀ Hc curC stC fd fs cap (ptrs optLam : List (BitVec 64))
        (fids : List LkName) (doms : List VExpr) FrC ΔC stCE (res : Tup Val tExpOE) m',
        LiveExprIn Hc stC stCE → LiveExprIn Hc rawTy0 ty0E →
        (∀ p ∈ ptrs, LkLiveObjAtH Hc p) →
        (∀ l ∈ optLam, ∃ lE, LiveExprIn Hc l lE) →
        (res.1 = true → res.2.1 = true → optLam = [res.2.2.1] ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v Hc Δ res.2.2.1 r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        objVecFrameF fops Fr1 fd cap ptrs FrC → fs.toNat = ptrs.length →
        VLCtxPushFVars Δ fids doms ΔC → LkHeapLeOn Ssave H4 Hc →
        LctxHeadTrack invH tc Hc ΔC lps curC → HeapReach Hc (fun p => p = curC) sh →
        FreshOwnedBagH H Hc S (ptrs ++ curC :: stC :: rawTy0 :: optLam) →
        invH Hc FrC ΔC lps k m' →
        leanTcEtaRecClean Γc rt tc sh sn sData rawTy0 stC fd fs Q res m' := by
      intro Hc curC stC fd fs cap ptrs optLam fids doms FrC ΔC stCE ⟨ok, hv, r, err, ⟨⟩⟩ m'
        hstE htyE hptrsLive hlamE hres hof hfs _ hleSave htrCur hcurSh hbagC hm'
      dsimp only [leanTcEtaRecClean]
      have hfpC := liveFootprint_mono_on hS hbagC.1
      let Sc := HeapReach Hc (fun p => S p ∨ ∃ y ∈ curC :: stC :: rawTy0 :: optLam, p = y)
      have hfpSc : LiveFootprint Hc Sc :=
        liveFootprint_reach (hl.inv_noDangling hm') fun p hp =>
          hp.elim (hfpC.2 p) fun ⟨y, hy, hpy⟩ => by
            rw [hpy]; rcases List.mem_cons.mp hy with hyEq | hy0
            · rw [hyEq]; exact lctxHeadTrack_live htrCur
            · rcases List.mem_cons.mp hy0 with hyEq | hy1
              · rw [hyEq]; exact liveExprIn_liveObjAtH hstE
              · rcases List.mem_cons.mp hy1 with hyEq | hy2
                · rw [hyEq]; exact liveExprIn_liveObjAtH htyE
                · obtain ⟨_, hl'⟩ := hlamE y hy2; exact liveExprIn_liveObjAtH hl'
      have hSafePtrs : LkHandlesSafe Hc Sc ptrs :=
        freshOwnedBagH_to_handlesSafe hS (hl.inv_noDangling hm') (listBagSub_refl _)
          (fun y hy => hfpSc.2 y (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)))
          (fun _ => Iff.rfl) hbagC
      ecallE hext hl.objVecFree_ok Hc Sc Fr1 FrC ΔC lps k fd cap fs ptrs m' _ hof hfs hfpSc
        (fun j hj => hptrsLive _ (List.getElem_mem hj)) hSafePtrs hm' fun H1' m1' hcons hm1' => ?_
      have hScCurC : Sc curC := TwoZoneReach.root (Or.inr ⟨curC, List.mem_cons_self, rfl⟩)
      have hbag1' := (freshOwnedBagH_consuming
        (fun p hp => TwoZoneReach.root (Or.inl hp))
        (fun x hx => TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩)) hbagC hcons).1
      have hleSave1' : LkHeapLeOn Ssave H4 H1' :=
        heapLeOn_save_of_cur (S2 := Sc) hfpSave hleSave hcurSh
          (fun _ hp => TwoZoneReach.root (Or.inl hp)) hScCurC hfpSc.1 hcons.1
      have htr1' := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCurC hcons.1
      have hst1' := liveExprIn_of_reach_mem hcons.1 (List.mem_cons_of_mem _ List.mem_cons_self) hstE
      have hty1' := liveExprIn_of_reach_mem hcons.1
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) htyE
      have hlamE1' : ∀ l ∈ optLam, ∃ lE, LiveExprIn H1' l lE := fun l hl' =>
        let ⟨lE, hdl⟩ := hlamE l hl'
        ⟨lE, liveExprIn_of_reach_mem hcons.1
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl'))) hdl⟩
      have hrestLive1' : ∀ y ∈ stC :: rawTy0 :: optLam, LkLiveObjAtH H1' y := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact liveExprIn_liveObjAtH hst1'
        · rcases List.mem_cons.mp hy1 with rfl | hy2
          · exact liveExprIn_liveObjAtH hty1'
          · exact let ⟨_, hl'⟩ := hlamE1' y hy2; liveExprIn_liveObjAtH hl'
      refine fScopedLctxExitBagCastB hext hl hS hfpSave hSshSave hleSave1' htr1' hbag1'
        hrestLive1' hm1' hrest2 fun H2' m2' hle12' hbag2' hm2' => ?_
      have hty2' := liveExprIn_of_reach_mem hle12' (List.mem_cons_of_mem _ List.mem_cons_self) hty1'
      have hlamE2' : ∀ l ∈ optLam, ∃ lE, LiveExprIn H2' l lE := fun l hl' =>
        let ⟨lE, hdl⟩ := hlamE1' l hl'
        ⟨lE, liveExprIn_of_reach_mem hle12'
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl')) hdl⟩
      have hlive2' : ∀ y ∈ rawTy0 :: optLam, LkLiveObjAtH H2' y := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact liveExprIn_liveObjAtH hty2'
        · exact let ⟨_, hl'⟩ := hlamE2' y hy1; liveExprIn_liveObjAtH hl'
      refine fDecBagHeadCastB hext hl hS hbag2' hlive2' hm2' fun H3' m3' hle23' hbag3' hm3' => ?_
      have hlamE3' : ∀ l ∈ optLam, ∃ lE, LiveExprIn H3' l lE := fun l hl' =>
        let ⟨lE, hdl⟩ := hlamE2' l hl'
        ⟨lE, liveExprIn_of_reach_mem hle23' (List.mem_cons_of_mem _ hl') hdl⟩
      have hlive3' : ∀ y ∈ optLam, LkLiveObjAtH H3' y := fun y hy =>
        let ⟨_, hl'⟩ := hlamE3' y hy; liveExprIn_liveObjAtH hl'
      refine fDecBagHeadCastB hext hl hS hbag3' hlive3' hm3' fun H4' m4' hle34' hbag4' hm4' => ?_
      refine hFreeS H4' (ok, hv, r, err, ()) m4' (freshOwnedBagH_to_borrow hbag4') hm4'
        fun hok hhv => ?_
      obtain ⟨hoptEq, r', ⟨rE, hdrE, hlcR, hcohR, htrR⟩, hEqR⟩ := hres hok hhv
      subst hoptEq
      have hdr1 := liveExprIn_of_reach_mem hcons.1 (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hdrE
      have hdr2 := liveExprIn_of_reach_mem hle12'
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdr1
      have hdr3 := liveExprIn_of_reach_mem hle23' (List.mem_cons_of_mem _ List.mem_cons_self) hdr2
      have hdr4 := liveExprIn_of_reach_mem hle34' List.mem_cons_self hdr3
      exact ⟨freshOwnedBagH_to_fresh hS (hl.inv_wf hm4') (hl.inv_noDangling hm4') hbag4',
        r', ⟨rE, hdr4, hlcR, hcohR, htrR⟩, hEqR⟩
    have hloop : ∀ (rem : Nat) (Hc : LkHeapMap) (curC sType fvData fvSz fvCap i : BitVec 64)
        (ptrs : List (BitVec 64)) (fids : List LkName) (doms : List VExpr)
        (FrC : Frame) (ΔC : VLCtx) (sTypeE : LkExpr) (sType' : VExpr) (wC : VLevel) (mC : Mem 64),
        i.toNat + rem = nExps.toNat →
        objVecFrameF fops Fr1 fvData fvCap ptrs FrC → fvSz.toNat = ptrs.length →
        ptrs.length = i.toNat → ∀ (hlen : ptrs.length = fids.length),
        (∀ (j : Nat) (hj : j < ptrs.length), LiveExprIn Hc ptrs[j] (.fvar (fids[j]'(by omega)))) →
        VLCtxPushFVars Δ fids doms ΔC → LkHeapLeOn Ssave H4 Hc →
        LctxHeadTrack invH tc Hc ΔC lps curC → HeapReach Hc (fun p => p = curC) sh →
        FreshOwnedBagH H Hc S (ptrs ++ [curC, sType, rawTy0]) →
        invH Hc FrC ΔC lps k mC → LiveExprIn Hc rawTy0 ty0E →
        LiveExprIn Hc sType sTypeE → lkExprLC sTypeE → TrExprS env lkenv lps ΔC sTypeE sType' →
        InBound (wC.eval v) →
        HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx sType' (.sort wC) →
        TrExprS env lkenv lps ΔC ((fids.map LkExpr.fvar).foldl .app eE)
          (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) →
        HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx
          (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) sType' →
        (∀ r', IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx
            (VExpr.apps (e'.liftN i.toNat 0) (VExpr.bvars i.toNat 0)) r' sType' →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (VExpr.lams doms r') A) →
        leanTcEtaRecLoop Γc rt tc st e sh sn sData rawTy0 nExps Q (rem + 1)
          sType fvData fvSz fvCap i mC := by
      intro rem; induction rem with
      | zero =>
        intro Hc curC sType fvData fvSz fvCap i ptrs fids doms FrC ΔC sTypeE sType' _ mC hrem hof
          hfs _ hlen hdenF hpush hleSave htrCur hcurSh hbagC hmC hty0C hdST _ _ _ _ htrApp hAppT
          kBack
        exact etaRecBase_castB hm hl hext hS hSe hdE hlcE hfpSave
          (by simp only [BitVec.ult, decide_eq_false_iff_not]; omega) hof hfs hlen hdenF hpush
          hleSave htrCur hcurSh hbagC hmC hty0C hdST htrApp hAppT kBack hRec hClean
      | succ rem' ih =>
        intro Hc curC sType fvData fvSz fvCap i ptrs fids doms FrC ΔC sTypeE sType' _ mC hrem hof
          hfs hpi hlen hdenF hpush hleSave htrCur hcurSh hbagC hmC hty0C hdST hlcST htrST _ hSTSort
          htrApp hAppT kBack
        exact etaRecStep_castB hm hl hext hS hlcE hfpSave hrem hof hfs hpi hlen hdenF hpush hleSave
          htrCur hcurSh hbagC hmC hty0C hdST hlcST htrST hSTSort htrApp hAppT kBack hWhnf hClean ih
    have htrSh5 : LctxHeadTrack invH tc H5 Δ lps sh :=
      lctxHeadTrack_mono_on
        (lctxHeadTrack_init hm9 (fperm% hml : (cell64 (tc + 8#64) sh ⋆ _) m9) hshLive)
        hfpSave.1 hSshSave hleSave5
    exact ⟨nExps.toNat + 1, hloop nExps.toNat H5 sh rawTy 0#64 0#64 0#64 0#64 [] [] [] Fr1 Δ
      sTy0E sTy0' u0 m10 (by simp) (objVecFrameF_nil fops Fr1) rfl rfl rfl
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) .nil hleSave5 htrSh5 (TwoZoneReach.root rfl)
      hbag5 hm10 hdTy05 hdSTy05 hlcSTy0
      htrSTy0 hBu0 (IsDefEqCastB.refl_r hwh0)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using htrE)
      (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using (.defeq hBu0 hwh0 heTy0))
      fun r' hr' => by
        simpa [VExpr.lams] using hm.metaCast.defeq_cast
          (by simpa [VExpr.liftN_zero, VExpr.bvars, VExpr.apps] using hr') heT⟩
  ecallE hext hl.recIsK_ok H1 Fr1 Δ lps k rv rvV m7 _ hm7 hsdRv fun isK m8 hm8 => ?_; dsimp only
  by_cases hik : isK ≠ 0#32
  · rw [ite_eq_left hik]; exact hBody H1 m8 hbr01 hm8
  rw [ite_eq_right hik]
  ecallE hext hl.recMajInd_ok H1 Fr1 Δ lps k rv rvV m8 _ hm8 hsdRv
    fun majInd m9 hm9 ⟨majNmN, hmajNm⟩ => ?_
  let Smaj := HeapReach H1 (fun p => S p ∨ p = majInd)
  have hfpMaj : LiveFootprint H1 Smaj :=
    liveFootprint_reach (hl.inv_noDangling hm9) fun p hp =>
      hp.elim (hfp1.2 p) (· ▸ liveNameIn_liveObjAtH_c hmajNm)
  refine fTcHasEtaCastB hext hl hm9 hfpMaj (TwoZoneReach.root (Or.inr rfl)) hmajNm henv0
    (fun ec H2 m10 hbr12 hm10 =>
      hFreeS H2 _ m10 (borrowStepH_trans hbr01 (borrowStepH_anti
        (fun _ h => TwoZoneReach.root (Or.inl h)) hbr12)) hm10 fun hc => by cases hc)
    fun hasE H2 m10 hbr12 hm10 _ => ?_
  have hbr02 := borrowStepH_trans hbr01
    (borrowStepH_anti (fun _ h => TwoZoneReach.root (Or.inl h)) hbr12)
  cases hasE
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hFreeS H2 _ m10 hbr02 hm10 fun _ hc => by cases hc
  · simp only [↓reduceIte]; exact hBody H2 m10 hbr02 hm10

/-- **Bare-`.sort` companion to Field 6 (`etaExpandIota_sort_castB_realizes`):** on any `.sort uE`
(including top-boundary `Sort 8` with ZERO `InBound`!), `leanTcEtaExpandIotaReduceRecSpec` exits
at `tag = 3#32 ≠ 4#32` returning `hv = false` (closing `try_eta_exp`'s `Sort 8` fallback gap!). -/
theorem etaExpandIota_sort_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e uE m Q} (hinv : invH H Fr Δ lps k m) (hS : LiveFootprint H S)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → False) → Q (ok, hv, r, err, ()) m') :
    leanTcEtaExpandIotaReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcEtaExpandIotaReduceRecSpec]
  obtain ⟨⟨Rst, hst⟩, _⟩ := hl.inv_ptrs H Fr Δ lps k m hinv
  refine ⟨st, Rst, hst, ?_⟩
  refine fCollectAppArgsCastB hext hl hinv hdE
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine fFailCastB hext hl hm1 hS (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m2 hbr1 hm2 => ?_
      ecallE hext hl.u64VecFree_ok H1 Fr Fr Δ lps k 0#64 [] m2 _ (u64VecFrameF_nil fops Fr) hm2
        fun m3 hm3 => hQ false false 0#64 ec H1 m3 hbr1 hm3 fun hc => by cases hc)
    fun sData _ sFn sFnE args sPtrs Fr1 m1 hsFn0 heEq hnoApp hdSFn _ _ _ _ _ hufS hm1 => ?_
  rw [ite_eq_right hsFn0]
  have hnoS : ∀ x y, LkExpr.sort uE ≠ .app x y := fun _ _ hc => by cases hc
  obtain ⟨hfnEq, _⟩ := foldl_app_unique hnoS hnoApp
    (show ([] : List LkExpr).foldl LkExpr.app (LkExpr.sort uE) =
      args.foldl LkExpr.app sFnE from heEq)
  subst hfnEq
  ecallE hext hl.tag_expr_ok H Fr1 Δ lps k sFn (.sort uE) m1 _ hm1 hdSFn fun m2 hm2 => ?_
  dsimp only [lkExprCtorTag]
  rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
  ecallE hext hl.u64VecFree_ok H Fr Fr1 Δ lps k sData sPtrs m2 _ hufS hm2 fun m3 hm3 =>
    hQ true false 0#64 0#32 H m3 (borrowStepH_refl S H) hm3 fun _ hc => by cases hc

/-! ## 2. Field 7 (`tryEtaExp_castB_realizes` & Verbatim Wrappers) -/

private theorem tryEtaExp_core_aux {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hInfer : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hInferSort : ∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LiveExprIn H0 x xE → lkStripMData xE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfSort : ∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x (.sort uE) →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hEta : ∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hEtaSort : ∀ {uE u' m' Q'}, sE = .sort uE → lkLevelToVLevel lps uE = some u' →
      ¬ InBound (u'.eval v + 1) → invH H Fr Δ lps k m' → LiveExprIn H s (.sort uE) →
      (∀ ok hv r err H1 m'', BorrowStepH S H H1 → invH H1 Fr Δ lps k m'' →
        (ok = true → hv = true → False) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, s, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hFallback : ∀ m0, invH H Fr Δ lps k m0 → leanTcTryEtaExpFallback Γc rt tc t s Q m0 := by
    intro m0 hm0; dsimp only [leanTcTryEtaExpFallback]
    have hRunEtaTyped : ∀ Ts, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' A →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' Ts →
        cCall Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, s, ())
          (fun (ok, hv, ns, err, ()) m1 =>
            if ok = false then Q (false, false, err, ()) m1
            else if hv = true then
              cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, t, ns, ())
                (fun res => cDec Γc rt ns (fun m2 => Q res m2)) m1
            else Q (true, false, 0#32, ()) m1) m0 := fun Ts htA hsT => by
      refine cCall_intro (hEta hm0 hS hSs ⟨sE, hdS, hlcS, hcohS, htrS⟩ hsT
        fun ok hv ns err H1 m1 hbr01 hm1 hns => ?_)
      dsimp only; cases ok
      · simp only [↓reduceIte]; exact hQ false false err H1 m1 hbr01 hm1 fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hQ true false 0#32 H1 m1 hbr01 hm1 fun _ hc => by cases hc
      simp only [↓reduceIte]
      obtain ⟨hfrNs, r', ⟨rE, hdrE, hlcR, hcohR, htrR⟩, hdeqR⟩ := hns rfl rfl
      have hfp1 := liveFootprint_mono_on hS hbr01.1
      let S1 := HeapReach H1 (fun p => S p ∨ p = ns)
      have hfpS1 : LiveFootprint H1 S1 :=
        liveFootprint_reach (hl.inv_noDangling hm1) fun p hp =>
          hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdrE)
      have hSS1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      refine cCall_intro (hDefEq hm1 hfpS1 (hSS1 t hSt) (TwoZoneReach.root (Or.inr rfl))
        (liveExprIn_mono_on hbr01.1 hS.1 hSt hdT) hdrE hlcT hlcR hcohT hcohR htrT htrR
        (tcDefEqPairCastB_of_typed htA (IsDefEqCastB.refl_r hdeqR))
        fun ok2 eq2 err2 H2 m2 hbr12 hm2 htr => ?_)
      have hbag2 := freshOwnedBagH_comp_borrow hSS1
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
        (freshOwnedBagH_of_fresh hfrNs) hbr12
      exact fDecBagHeadCastB hext hl hS hbag2 (fun _ h => by cases h) hm2
        fun H3 m3 _ hbag3 hm3 =>
          hQ ok2 eq2 err2 H3 m3 (freshOwnedBagH_to_borrow hbag3) hm3 fun hok2 heq2 =>
            let htr' := htr hok2 heq2
            .trans htr' (hm.metaCast.defeq_cast (.symm hdeqR) (IsDefEqCastB.refl_r htr'))
    rcases hpair with ⟨htA, hsOr⟩ | ⟨hsA, htOr⟩
    · rcases hsOr with ⟨Ts, hsT⟩ | ⟨uE, u', hsEq, hsV, hlvl⟩
      · exact hRunEtaTyped Ts htA hsT
      · by_cases hBu1 : InBound (u'.eval v + 1)
        · exact hRunEtaTyped (.sort (.succ u')) htA
            (hsV ▸ HasTypeCastB.sort (lkLevelToVLevel_wf hlvl) hBu1)
        · refine cCall_intro (hEtaSort hsEq hlvl hBu1 hm0 (hsEq ▸ hdS)
            fun ok hv ns err H1 m1 hbr01 hm1 hno => ?_)
          dsimp only; cases ok
          · simp only [↓reduceIte]; exact hQ false false err H1 m1 hbr01 hm1 fun hc => by cases hc
          simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hQ true false 0#32 H1 m1 hbr01 hm1 fun _ hc => by cases hc
          exact False.elim (hno rfl rfl)
    · refine cCall_intro (hEta hm0 hS hSs ⟨sE, hdS, hlcS, hcohS, htrS⟩ hsA
        fun ok hv ns err H1 m1 hbr01 hm1 hns => ?_)
      dsimp only; cases ok
      · simp only [↓reduceIte]; exact hQ false false err H1 m1 hbr01 hm1 fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hQ true false 0#32 H1 m1 hbr01 hm1 fun _ hc => by cases hc
      simp only [↓reduceIte]
      obtain ⟨hfrNs, r', ⟨rE, hdrE, hlcR, hcohR, htrR⟩, hdeqR⟩ := hns rfl rfl
      have hfp1 := liveFootprint_mono_on hS hbr01.1
      let S1 := HeapReach H1 (fun p => S p ∨ p = ns)
      have hfpS1 : LiveFootprint H1 S1 :=
        liveFootprint_reach (hl.inv_noDangling hm1) fun p hp =>
          hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdrE)
      have hSS1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      refine cCall_intro (hDefEq hm1 hfpS1 (hSS1 t hSt) (TwoZoneReach.root (Or.inr rfl))
        (liveExprIn_mono_on hbr01.1 hS.1 hSt hdT) hdrE hlcT hlcR hcohT hcohR htrT htrR
        (Or.inr ⟨IsDefEqCastB.refl_r hdeqR, htOr⟩)
        fun ok2 eq2 err2 H2 m2 hbr12 hm2 htr => ?_)
      have hbag2 := freshOwnedBagH_comp_borrow hSS1
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
        (freshOwnedBagH_of_fresh hfrNs) hbr12
      exact fDecBagHeadCastB hext hl hS hbag2 (fun _ h => by cases h) hm2
        fun H3 m3 _ hbag3 hm3 =>
          hQ ok2 eq2 err2 H3 m3 (freshOwnedBagH_to_borrow hbag3) hm3 fun hok2 heq2 =>
            .trans (htr hok2 heq2) (.symm hdeqR)
  dsimp only [leanTcTryEtaExpansionCoreSpec]
  ecallE hext hl.tag_expr_ok H Fr Δ lps k t tE m _ hinv hdT fun m1 hm1 => ?_; dsimp only
  by_cases htt : lkExprCtorTag tE = 6#32
  · rw [ite_eq_left htt]
    ecallE hext hl.tag_expr_ok H Fr Δ lps k s sE m1 _ hm1 hdS fun m2 hm2 => ?_; dsimp only
    by_cases hts : lkExprCtorTag sE = 6#32
    · rw [ite_eq_left hts]; exact hFallback m2 hm2
    rw [ite_eq_right hts]
    have hntS : ∀ uE, tE ≠ .sort uE := fun uE h => by rw [h] at htt; cases htt
    have hSortPath : ∀ (elseK : BitVec 64 → BitVec 64 → Mem 64 → Prop) uE u',
        lkStripMData sE = .sort uE → lkLevelToVLevel lps uE = some u' →
        cCall1 Γc "lk_tc_infer" t2 i64 (tc, s, ()) (fun rawSt0 =>
          mAdoptTcRes Γc rt tc rawSt0 (fun ec m' => Q (false, false, ec, ()) m') fun st0 =>
          cCall1 Γc "lk_tc_whnf" t2 i64 (tc, st0, ()) (fun rawSty =>
            mAdoptTcRes Γc rt tc rawSty
              (fun ec => cDec Γc rt st0 (fun m' => Q (false, false, ec, ()) m'))
              fun sTy => cTag Γc sTy (fun stag m3 =>
                if stag ≠ 7#32 then
                  cDec Γc rt sTy (cDec Γc rt st0 (fun m' => Q (true, false, 0#32, ()) m')) m3
                else elseK sTy st0 m3))) m2 :=
      fun _ uE u' hstrip hlvl => by
        refine cCall_intro (hInferSort hm2 hS hSs hdS hstrip hlvl
          fun rawSt0 H1 m3 hbr01 hm3 hinf => ?_)
        refine fAdoptTcResCastB hext hl hS hbr01 hm3 (fun h0 => (hinf h0).1)
          (fun ec H' m4 hbr0' hm4 => hQ false false ec H' m4 hbr0' hm4 fun hc => by cases hc)
          fun hst0 => ?_
        obtain ⟨hfrSt0, hdSt0⟩ := hinf hst0
        have hbag1 := freshOwnedBagH_of_fresh hfrSt0
        have hfp1 := liveFootprint_mono_on hS hbr01.1
        let S1 := HeapReach H1 (fun p => S p ∨ p = rawSt0)
        have hfpS1 : LiveFootprint H1 S1 :=
          liveFootprint_reach (hl.inv_noDangling hm3) fun p hp =>
            hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdSt0)
        have hSS1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        refine cCall_intro (hWhnfSort hm3 hfpS1 (TwoZoneReach.root (Or.inr rfl)) hdSt0
          fun rawSty H2 m4 hbr12 hm4 hwh => ?_)
        refine fAdoptTcResCastB hext hl hfpS1 hbr12 hm4 (fun h0 => (hwh h0).1)
          (fun ec H' m5 hbr1' hm5 => by
            have hbag' := freshOwnedBagH_comp_borrow hSS1
              (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
              hbag1 hbr1'
            exact fDecBagHeadCastB hext hl hS hbag' (fun _ h => by cases h) hm5
              fun H'' m6 _ hbag'' hm6 =>
                hQ false false ec H'' m6 (freshOwnedBagH_to_borrow hbag'') hm6
                  fun hc => by cases hc)
          fun hsty0 => ?_
        obtain ⟨hfrSty, hdSTy⟩ := hwh hsty0
        have hbag2 : FreshOwnedBagH H H2 S [rawSty, rawSt0] :=
          freshOwnedBagH_push_fresh hSS1
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
            hbag1 hfrSty
        have hliveSt02 : LkLiveObjAtH H2 rawSt0 :=
          (liveFootprint_mono_on hfpS1 hbr12.1).2 rawSt0 (TwoZoneReach.root (Or.inr rfl))
        ecallE hext hl.tag_expr_ok H2 Fr Δ lps k rawSty _ m4 _ hm4 hdSTy fun m5 hm5 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 7#32)]
        refine fDecBagHeadCastB hext hl hS hbag2
          (fun y hy => by rw [List.mem_singleton.mp hy]; exact hliveSt02) hm5
          fun H3 m6 _ hbag3 hm6 =>
            fDecBagHeadCastB hext hl hS hbag3 (fun _ h => by cases h) hm6 fun H4 m7 _ hbag4 hm7 =>
              hQ true false 0#32 H4 m7 (freshOwnedBagH_to_borrow hbag4) hm7 fun _ hc => by cases hc
    rcases tcDefEqPairCastB_cases hm.toTcCastMeta hpair with
      ⟨Tt, htT, hsOr, hcastA⟩ | ⟨uE, _, hEq, _⟩
    · by_cases hms : ∃ uE u', lkStripMData sE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
      · obtain ⟨uE, u', hstrip, hlvl⟩ := hms; exact hSortPath _ uE u' hstrip hlvl
      have hsTyped : ∃ Ts, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' Ts := by
        rcases hsOr with ⟨Ts, hsT⟩ | ⟨uE, u', rfl, rfl, hlvl⟩
        · exact ⟨Ts, hsT⟩
        · exact False.elim (hms ⟨uE, u', rfl, hlvl⟩)
      obtain ⟨Ts, hsT⟩ := hsTyped
      refine cCall_intro (hInfer hm2 hS hSs hdS hlcS
        ⟨(fun hc => by cases hc), fun _ => ⟨⟨s', Ts, htrS, hsT⟩,
          fun uE u' h1 h2 => absurd ⟨uE, u', h1, h2⟩ hms⟩⟩
        fun rawSt0 H1 m3 hbr01 hm3 hinf => ?_)
      refine fAdoptTcResCastB hext hl hS hbr01 hm3 (fun h0 => (hinf h0).1)
        (fun ec H' m4 hbr0' hm4 => hQ false false ec H' m4 hbr0' hm4 fun hc => by cases hc)
        fun hst0 => ?_
      obtain ⟨hfrSt0, st0E, s0', st0', u0, hdSt0, hlcSt0, hcohSt0, _, htrS0, htrSt0, hs0T, hBu0,
        hst0Sort⟩ := hinf hst0
      have hsSt0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' st0' :=
        IsDefEqCastB.refl_r (hm.tr_defeq_same htrS0 htrS hs0T)
      have hbag1 := freshOwnedBagH_of_fresh hfrSt0
      have hfp1 := liveFootprint_mono_on hS hbr01.1
      let S1 := HeapReach H1 (fun p => S p ∨ p = rawSt0)
      have hfpS1 : LiveFootprint H1 S1 :=
        liveFootprint_reach (hl.inv_noDangling hm3) fun p hp =>
          hp.elim (hfp1.2 p) (· ▸ liveExprIn_liveObjAtH hdSt0)
      have hSS1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      refine cCall_intro (hWhnf hm3 hfpS1 (TwoZoneReach.root (Or.inr rfl))
        ⟨st0E, hdSt0, hlcSt0, hcohSt0, htrSt0⟩ hst0Sort fun rawSty H2 m4 hbr12 hm4 hwh => ?_)
      refine fAdoptTcResCastB hext hl hfpS1 hbr12 hm4 (fun h0 => (hwh h0).1)
        (fun ec H' m5 hbr1' hm5 => by
          have hbag' := freshOwnedBagH_comp_borrow hSS1
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
            hbag1 hbr1'
          exact fDecBagHeadCastB hext hl hS hbag' (fun _ h => by cases h) hm5
            fun H'' m6 _ hbag'' hm6 =>
              hQ false false ec H'' m6 (freshOwnedBagH_to_borrow hbag'') hm6
                fun hc => by cases hc)
        fun hsty0 => ?_
      obtain ⟨hfrSty, sTy', ⟨sTyE, hdSTy, hlcSTy, _, htrSTy⟩, hwhEq⟩ := hwh hsty0
      have hbag2 : FreshOwnedBagH H H2 S [rawSty, rawSt0] :=
        freshOwnedBagH_push_fresh hSS1
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
          hbag1 hfrSty
      have hfpS2 := liveFootprint_mono_on hfpS1 hbr12.1
      have hliveSt02 : LkLiveObjAtH H2 rawSt0 := hfpS2.2 rawSt0 (TwoZoneReach.root (Or.inr rfl))
      have hsSTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' sTy' :=
        .defeq hBu0 hwhEq hsSt0
      have hclean2 : ∀ Hx mX res, FreshOwnedBagH H Hx S [rawSty, rawSt0] →
          LkLiveObjAtH Hx rawSt0 → invH Hx Fr Δ lps k mX →
          (res.1 = true → res.2.1 = true →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
          cDec Γc rt rawSty (cDec Γc rt rawSt0 (fun m'' => Q res m'')) mX :=
        fun Hx mX ⟨ok, eq, err, ⟨⟩⟩ hbagX hlvX hmX hres =>
          fDecBagHeadCastB hext hl hS hbagX
            (fun y hy => by rw [List.mem_singleton.mp hy]; exact hlvX)
            hmX fun Hy mY _ hbagY hmY =>
            fDecBagHeadCastB hext hl hS hbagY (fun _ h => by cases h) hmY fun Hz mZ _ hbagZ hmZ =>
              hQ ok eq err Hz mZ (freshOwnedBagH_to_borrow hbagZ) hmZ hres
      ecallE hext hl.tag_expr_ok H2 Fr Δ lps k rawSty sTyE m4 _ hm4 hdSTy fun m5 hm5 => ?_
      dsimp only
      by_cases hpi : lkExprCtorTag sTyE ≠ 7#32
      · rw [ite_eq_left hpi]
        exact hclean2 H2 m5 (true, false, 0#32, ()) hbag2 hliveSt02 hm5 fun _ hc => by cases hc
      rw [ite_eq_right hpi]
      have hsPiE : ∃ bnE bdE bbE biE, sTyE = .forallE bnE bdE bbE biE := by
        cases sTyE <;> simp [lkExprCtorTag] at hpi; exact ⟨_, _, _, _, rfl⟩
      obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hsPiE
      cases htrSTy with | @forallE _ _ _ _ _ A_s B_s htrBd htrBb =>
      obtain ⟨hlcBd, _⟩ := nat_max_eq_zero (by
        dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcSTy; exact hlcSTy)
      obtain ⟨uA, hBuA, hAsSort⟩ := hm.metaCast.pi_inv (IsDefEqCastB.refl_r hwhEq)
      let S2 := HeapReach H2 (fun p => S1 p ∨ p = rawSty)
      have hfpS2' : LiveFootprint H2 S2 :=
        liveFootprint_reach (hl.inv_noDangling hm5) fun p hp =>
          hp.elim (hfpS2.2 p) (· ▸ liveExprIn_liveObjAtH hdSTy)
      have hS1S2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSS2 : ∀ p, S p → S2 p := fun p hp => hS1S2 p (hSS1 p hp)
      have hOwnS2 : ∀ x ∈ [rawSty, rawSt0], S2 x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact TwoZoneReach.root (Or.inr rfl)
        · rw [List.mem_singleton.mp hx1]; exact hS1S2 rawSt0 (TwoZoneReach.root (Or.inr rfl))
      ecallE hext hl.box_ok H2 Fr Δ lps k 0#64 m5 _ hm5 (by decide) fun bx m6 hm6 hbx hbxSc => ?_
      ecallE hext hl.mkBvar_ok H2 S2 Fr Δ lps k bx 0 m6 _ hm6 hfpS2' hbx hbxSc
        fun b0Raw H3 m7 hbr23 hm7 hb0 => ?_
      have hfpS3 := liveFootprint_mono_on hfpS2' hbr23.1
      refine fAdoptExprCastB hext hl hm7 hfpS3
        (fun ec H4 m8 hbr34 hm8 => by
          have hbr24 := borrowStepH_trans hbr23 hbr34
          exact hclean2 H4 m8 (false, false, ec, ())
            (freshOwnedBagH_comp_borrow hSS2 hOwnS2 hbag2 hbr24)
            ((liveFootprint_mono_on hfpS2' hbr24.1).2 rawSt0
              (hS1S2 rawSt0 (TwoZoneReach.root (Or.inr rfl)))) hm8 fun hc => by cases hc)
        fun hb00 => ?_
      obtain ⟨hfrB0, hdenB0⟩ := hb0 hb00
      have hbag3 := freshOwnedBagH_push_fresh hSS2 hOwnS2 hbag2 hfrB0
      let S3 := HeapReach H3 (fun p => S2 p ∨ p = b0Raw)
      have hfpS3' : LiveFootprint H3 S3 :=
        liveFootprint_reach (hl.inv_noDangling hm7) fun p hp =>
          hp.elim (hfpS3.2 p) (· ▸ liveExprIn_liveObjAtH hdenB0)
      have hS2S3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSS3 : ∀ p, S p → S3 p := fun p hp => hS2S3 p (hSS2 p hp)
      have hOwnS3 : ∀ x ∈ [b0Raw, rawSty, rawSt0], S3 x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact TwoZoneReach.root (Or.inr rfl)
        · exact hS2S3 x (hOwnS2 x hx1)
      have hdS3 := liveExprIn_mono_on hbag3.1 hS.1 hSs hdS
      ecallE hext hl.inc_ok H3 S3 Fr Δ lps k s m7 _ hm7 hfpS3' (liveExprIn_liveObjAtH hdS3)
        fun H4 m8 hbr34 hfrS hm8 => ?_
      have hbag4 := freshOwnedBagH_push_fresh hSS3 hOwnS3 hbag3 hfrS
      have hfpS4 := liveFootprint_mono_on hfpS3' hbr34.1
      have hdS4 := liveExprIn_mono_on hbr34.1 hfpS3'.1 (hSS3 s hSs) hdS3
      have hdenB04 := liveExprIn_mono_on hbr34.1 hfpS3'.1 (TwoZoneReach.root (Or.inr rfl)) hdenB0
      have hle24 : LkHeapLeOn S2 H2 H4 := LkHeapLeOn.trans hbr23.1 (LkHeapLeOn.anti hS2S3 hbr34.1)
      have hfpS2_4 := liveFootprint_mono_on hfpS2' hle24
      have hEqS2 : ∀ {Hx}, LkHeapLeOn S2 H2 Hx →
          ∀ p, S2 p ↔ HeapReach Hx (fun q => S q ∨ ∃ y ∈ [rawSt0, rawSty], q = y) p := by
        intro Hx hle2x p
        have h1 := heapReach_eq_of_leOn hfpS2' hle2x (fun _ => Iff.rfl) p
        have h2 := heapReach_save_cons_eq (ys := [rawSty]) hfpS1
          (LkHeapLeOn.trans hbr12.1 (LkHeapLeOn.anti hS1S2 hle2x)) p
        have hRoot : (fun q => S1 q ∨ q = rawSty) = (fun q => S1 q ∨ ∃ y ∈ [rawSty], q = y) :=
          funext fun q => propext (by simp)
        rw [hRoot] at h1; exact h1.trans h2
      have hSafeApp : LkHandlesSafe H4 S2 [s, b0Raw] :=
        freshOwnedBagH_to_handlesSafe (consumed := [s, b0Raw]) (rest := [rawSty, rawSt0])
          (rest' := [rawSt0, rawSty]) hS (hl.inv_noDangling hm8)
          (fun x => by simp [List.count_cons]; omega)
          (fun y hy => hfpS2_4.2 y (by
            rcases List.mem_cons.mp hy with hyEq | hy1
            · rw [hyEq]; exact hS1S2 rawSt0 (TwoZoneReach.root (Or.inr rfl))
            · rw [List.mem_singleton.mp hy1]; exact TwoZoneReach.root (Or.inr rfl)))
          (hEqS2 hle24) hbag4
      ecallE hext hl.mkApp_ok H4 S2 Fr Δ lps k s b0Raw sE (.bvar 0) m8 _ hm8
        hfpS2_4 hdS4 hdenB04 hSafeApp fun appRaw H5 m9 hcons5 hm9 happ => ?_
      have ⟨hbag5Drop, hbag5Ok⟩ := freshOwnedBagH_consuming hSS2 hOwnS2 hbag4 hcons5
      have hle25 : LkHeapLeOn S2 H2 H5 :=
        LkHeapLeOn.trans hbr23.1 (LkHeapLeOn.trans (LkHeapLeOn.anti hS2S3 hbr34.1) hcons5.1)
      have hfpS5 := liveFootprint_mono_on hfpS2' hle25
      refine fAdoptExprCastB hext hl hm9 hfpS5
        (fun ec H6 m10 hbr56 hm10 => by
          have hbag6 := freshOwnedBagH_comp_borrow hSS2 hOwnS2 hbag5Drop hbr56
          have hfpS6 := liveFootprint_mono_on hfpS5 hbr56.1
          ecallE hext hl.dec_scalar_ok H6 Fr Δ lps k m10 _ hm10 fun _ m11 hm11 =>
            hclean2 H6 m11 (false, false, ec, ()) hbag6
              (hfpS6.2 rawSt0 (hS1S2 rawSt0 (TwoZoneReach.root (Or.inr rfl)))) hm11
              fun hc => by cases hc)
        fun happ0 => ?_
      have hdenApp := happ happ0; have hbag5 := hbag5Ok happ0
      have hdSTy5 := liveExprIn_mono_on hle25 hfpS2'.1 (TwoZoneReach.root (Or.inr rfl)) hdSTy
      let S5 := HeapReach H5 (fun p => S2 p ∨ p = appRaw)
      have hfpS5' : LiveFootprint H5 S5 :=
        liveFootprint_reach (hl.inv_noDangling hm9) fun p hp =>
          hp.elim (hfpS5.2 p) (· ▸ liveExprIn_liveObjAtH hdenApp)
      have hS2S5 : ∀ p, S2 p → S5 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSS5 : ∀ p, S p → S5 p := fun p hp => hS2S5 p (hSS2 p hp)
      have hOwnS5 : ∀ x ∈ [appRaw, rawSty, rawSt0], S5 x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact TwoZoneReach.root (Or.inr rfl)
        · exact hS2S5 x (hOwnS2 x hx1)
      ecallE hext hl.ctorGet_ok H5 Fr Δ lps k rawSty _ 0#32 m9 _ hm9 hdSTy5 (Or.inl rfl)
        fun bn m10 hm10 hclBn _ _ _ _ _ hbn _ _ _ _ => ?_
      have hbn5 := hbn rfl _ _ _ _ rfl
      have hS2bn : S2 bn := hclBn S2 hfpS5.1 (TwoZoneReach.root (Or.inr rfl))
      ecallE hext hl.inc_ok H5 S5 Fr Δ lps k bn m10 _ hm10 hfpS5' (liveNameIn_liveObjAtH_c hbn5)
        fun H6 m11 hbr56 hfrBn hm11 => ?_
      have hbag6 := freshOwnedBagH_push_fresh hSS5 hOwnS5 hbag5 hfrBn
      have hfpS6 := liveFootprint_mono_on hfpS5' hbr56.1
      have hdSTy6 := liveExprIn_mono_on hbr56.1 hfpS5'.1
        (hS2S5 rawSty (TwoZoneReach.root (Or.inr rfl))) hdSTy5
      ecallE hext hl.ctorGet_ok H6 Fr Δ lps k rawSty _ 1#32 m11 _ hm11 hdSTy6 (Or.inr (Or.inl rfl))
        fun bd m12 hm12 hclBd _ _ _ _ _ _ hbd _ _ _ => ?_
      have hbd6 := hbd rfl _ _ _ _ rfl
      have hS5bd : S5 bd := hclBd S5 hfpS6.1 (hS2S5 rawSty (TwoZoneReach.root (Or.inr rfl)))
      ecallE hext hl.inc_ok H6 S5 Fr Δ lps k bd m12 _ hm12 hfpS6 (liveExprIn_liveObjAtH hbd6)
        fun H7 m13 hbr67 hfrBd hm13 => ?_
      have hbag7 := freshOwnedBagH_push_fresh hSS5 (fun x hx => by
        rcases List.mem_cons.mp hx with hxEq | hx1
        · rw [hxEq]; exact hS2S5 bn hS2bn
        · exact hOwnS5 x hx1) hbag6 hfrBd
      have hbr57 := borrowStepH_trans hbr56 hbr67
      have hfpS7 := liveFootprint_mono_on hfpS5' hbr57.1
      have hdSTy7 := liveExprIn_mono_on hbr57.1 hfpS5'.1
        (hS2S5 rawSty (TwoZoneReach.root (Or.inr rfl))) hdSTy5
      have hbn7 := liveNameIn_mono_on hbr57.1 hfpS5'.1 (hS2S5 bn hS2bn) hbn5
      have hbd7 := liveExprIn_mono_on hbr67.1 hfpS6.1 hS5bd hbd6
      have hdenApp7 := liveExprIn_mono_on hbr57.1 hfpS5'.1 (TwoZoneReach.root (Or.inr rfl)) hdenApp
      ecallE hext hl.binderInfo_ok H7 Fr Δ lps k rawSty _ m13 _ hm13 hdSTy7 trivial
        fun bi m14 hm14 hbi _ => ?_
      have hbag7' : FreshOwnedBagH H H7 S ([bn, bd, appRaw] ++ [rawSty, rawSt0]) :=
        freshOwnedBagH_perm (.swap _ _ _) hbag7
      have hle27 : LkHeapLeOn S2 H2 H7 :=
        LkHeapLeOn.trans hle25 (LkHeapLeOn.anti hS2S5 hbr57.1)
      have hfpS2_7 := liveFootprint_mono_on hfpS2' hle27
      have hSafeLam : LkHandlesSafe H7 S2 [bn, bd, appRaw] :=
        freshOwnedBagH_to_handlesSafe (consumed := [bn, bd, appRaw]) (rest := [rawSty, rawSt0])
          (rest' := [rawSt0, rawSty]) hS (hl.inv_noDangling hm14)
          (fun x => by simp [List.count_cons]; omega)
          (fun y hy => hfpS2_7.2 y (by
            rcases List.mem_cons.mp hy with hyEq | hy1
            · rw [hyEq]; exact hS1S2 rawSt0 (TwoZoneReach.root (Or.inr rfl))
            · rw [List.mem_singleton.mp hy1]; exact TwoZoneReach.root (Or.inr rfl)))
          (hEqS2 hle27) hbag7'
      ecallE hext hl.mkLam_ok H7 S2 Fr Δ lps k bn bd appRaw bi bnE bdE (.app sE (.bvar 0)) biE
        m14 _ hm14 hfpS2_7 hbn7 hbd7 hdenApp7 (hbi _ _ _ _ rfl) hSafeLam
        fun lamRaw H8 m15 hcons8 hm15 hlam => ?_
      have ⟨hbag8Drop, hbag8Ok⟩ := freshOwnedBagH_consuming hSS2 hOwnS2 hbag7' hcons8
      have hle28 : LkHeapLeOn S2 H2 H8 := LkHeapLeOn.trans hle27 hcons8.1
      have hfpS8 := liveFootprint_mono_on hfpS2' hle28
      refine fAdoptExprCastB hext hl hm15 hfpS8
        (fun ec H9 m16 hbr89 hm16 => fDec1NCastB hext hl 2 hm16 fun m17 hm17 =>
          hclean2 H9 m17 (false, false, ec, ())
            (freshOwnedBagH_comp_borrow hSS2 hOwnS2 hbag8Drop hbr89)
            ((liveFootprint_mono_on hfpS8 hbr89.1).2 rawSt0
              (hS1S2 rawSt0 (TwoZoneReach.root (Or.inr rfl)))) hm17 fun hc => by cases hc)
        fun hlam0 => ?_
      have hdenLam := hlam hlam0; have hbag8 := hbag8Ok hlam0
      have hlcNewS : lkExprLC (.lam bnE bdE (.app sE (.bvar 0)) biE) := by
        dsimp only [lkExprLC, LkExpr.structLooseBVarRange] at hlcBd hlcS ⊢; rw [hlcBd, hlcS]; rfl
      have htrNewS : TrExprS env lkenv lps Δ (.lam bnE bdE (.app sE (.bvar 0)) biE)
          (.lam A_s (.app (s'.liftN 1 0) (.bvar 0))) :=
        .lam htrBd (.app
          (trExprS_pushLam_of_lc hm.metaCast.closed hlcS (fun _ h => by cases h) htrS) (.bvar rfl))
      have hetaS : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (.lam A_s (.app (s'.liftN 1 0) (.bvar 0))) s' (.forallE A_s B_s) :=
        .eta hBuA hsSTy hAsSort
      let S8 := HeapReach H8 (fun p => S2 p ∨ p = lamRaw)
      have hfpS8' : LiveFootprint H8 S8 :=
        liveFootprint_reach (hl.inv_noDangling hm15) fun p hp =>
          hp.elim (hfpS8.2 p) (· ▸ liveExprIn_liveObjAtH hdenLam)
      have hS2S8 : ∀ p, S2 p → S8 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hSS8 : ∀ p, S p → S8 p := fun p hp => hS2S8 p (hSS2 p hp)
      have hOwnS8 : ∀ x ∈ [lamRaw, rawSty, rawSt0], S8 x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact TwoZoneReach.root (Or.inr rfl)
        · exact hS2S8 x (hOwnS2 x hx1)
      refine cCall_intro (hDefEq hm15 hfpS8' (hSS8 t hSt) (TwoZoneReach.root (Or.inr rfl))
        (liveExprIn_mono_on hbag8.1 hS.1 hSt hdT) hdenLam hlcT hlcNewS hcohT (hm.cohSub _)
        htrT htrNewS (tcDefEqPairCastB_of_typed htT (IsDefEqCastB.refl_l hetaS))
        fun okE eqE errE H9 m16 hbr89 hm16 htNew => ?_)
      have hbag9 := freshOwnedBagH_comp_borrow hSS8 hOwnS8 hbag8 hbr89
      have hfpS9 := liveFootprint_mono_on hfpS8' hbr89.1
      have hlive9 : ∀ y ∈ [rawSty, rawSt0], LkLiveObjAtH H9 y :=
        fun y hy => hfpS9.2 y (hS2S8 y (hOwnS2 y hy))
      refine fDecBagHeadCastB hext hl hS hbag9 hlive9 hm16 fun H10 m17 hle910 hbag10 hm17 =>
        fDec1NCastB hext hl 2 hm17 fun m18 hm18 =>
          hclean2 H10 m18 (okE, eqE, errE, ()) hbag10
            (liveObj_of_reach_mem (liveFootprint_mono_on hS hbag9.1) (hl.inv_noDangling hm16)
              hlive9 hle910 (List.mem_cons_of_mem _ List.mem_cons_self)) hm18 fun hokE heqE =>
            let htN := htNew hokE heqE
            hcastA (.trans htN (hm.metaCast.defeq_cast hetaS (IsDefEqCastB.refl_r htN)))
    · exact False.elim (hntS uE hEq)
  · rw [ite_eq_right htt]; exact hFallback m1 hm1

/-- **Field 7 (`tryEtaExp_castB_realizes`):** full 19-rule `IsDefEqCastB` realization of
`leanTcTryEtaExpansionCoreSpec` (polymorphic `Frame`, symmetric `TcDefEqPairCastB`,
`ConsumingStepListH` for `mkApp_ok`/`mkLam_ok`, `hInferSort` + `hWhnfSort` + `hEtaSort` handling
top-boundary `Sort 8` on BOTH sides)! -/
theorem tryEtaExp_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hInfer : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hInferSort : ∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LiveExprIn H0 x xE → lkStripMData xE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfSort : ∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x (.sort uE) →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hEta : ∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hEtaSort : ∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x (.sort uE) →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → False) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  tryEtaExp_core_aux hm hl hext hinv hS hSt hSs hdT hdS hlcT hlcS hcohT hcohS htrT htrS hpair
    hInfer hInferSort hWhnf hWhnfSort hDefEq hEta
    (fun _ _ _ hm' hd' hcont => hEtaSort hm' hS hSs hd' hcont) hQ

/-- **Field 7 Verbatim at `InBound := fun _ => True` (`tryEtaExp_castB_verbatim_top`):**
100% verbatim discharge of `UnivTcFullCicCic3.TcLowerDefEqInvH.try_eta_exp_realizes` (ZERO
`hEtaSort` strengthening!) when `InBound := fun _ => True`! -/
theorem tryEtaExp_castB_verbatim_top {Frame bud env oc lkenv v tc rt st pool envP invH fops
    Γext Γc}
    (hm : TcDefEqStructCastBMetaCore (fun _ => True) bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame (fun _ => True) bud env oc lkenv v tc rt st pool envP
      invH fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB (fun _ => True) bud env oc lps v Δ tE sE t' s' A)
    (hInfer : TcCalleeLkInferH Frame (fun _ => True) bud env oc lkenv tc invH Γc k Δ lps v)
    (hInferSort : ∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LiveExprIn H0 x xE → lkStripMData xE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnf : TcCalleeLkWhnfH Frame (fun _ => True) bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfSort : ∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x (.sort uE) →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame (fun _ => True) bud env oc lkenv rt tc invH Γc k lps v)
    (hEta : ∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC (fun _ => True) bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC (fun _ => True) bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true →
        IsDefEqCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  tryEtaExp_core_aux hm hl hext hinv hS hSt hSs hdT hdS hlcT hlcS hcohT hcohS htrT htrS hpair
    hInfer hInferSort hWhnf hWhnfSort hDefEq hEta (fun _ _ hnt => absurd trivial hnt) hQ

/-- **Field 7 Verbatim at Arbitrary `InBound` (`tryEtaExp_castB_verbatim_inBound`):**
100% verbatim discharge of `UnivTcFullCicCic3.TcLowerDefEqInvH.try_eta_exp_realizes` at ANY
`InBound` (including `fun k => k ≤ 8`!) whenever `sE` is not a top-boundary `.sort`! -/
theorem tryEtaExp_castB_verbatim_inBound {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hNotTopS : ∀ uE u', sE = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 1))
    (hInfer : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hInferSort : ∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LiveExprIn H0 x xE → lkStripMData xE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfSort : ∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x (.sort uE) →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hEta : ∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  tryEtaExp_core_aux hm hl hext hinv hS hSt hSs hdT hdS hlcT hlcS hcohT hcohS htrT htrS hpair
    hInfer hInferSort hWhnf hWhnfSort hDefEq hEta
    (fun hsEq hlvl hnt => absurd (hNotTopS _ _ hsEq hlvl) hnt) hQ

end

/-! ## 3. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 etaExpandIota_castB_realizes
#assert_std3 etaExpandIota_sort_castB_realizes
#assert_std3 tryEtaExp_castB_realizes
#assert_std3 tryEtaExp_castB_verbatim_top
#assert_std3 tryEtaExp_castB_verbatim_inBound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpEta
