/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D 19-Rule `IsDefEqCastB` Deep-WP Proofs: Fields 10–13 (`SingleFile/UnivTcWhnfCastBWpRec2`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) direct 19-rule `IsDefEqCastB` +
`TcCastMeta` + `LkExprLevelsBound` + polymorphic-`Frame` (`BorrowStepH` / `FreshOwnedH`) deep-WP
proofs for Fields 10–13 (complementing Fields 1–9 in `UnivTcWhnfCastBWpRec` and the 13-field
bundle, compiled C0 bridge, boundary obstructions, and positive `Sort 0..8` non-vacuity witness
in `UnivTcWhnfCastBWpAll`):

1. Field 10: `expand_eta_struct_castB_wp` (+ `expand_eta_loop_castB`, `.proj` coherence)
2. Field 11: `to_cnstr_when_K_castB_sortSafe_wp` (**0** `hSortBound` at `Sort 0..8`) &
   `to_cnstr_when_K_castB_wp` (`0` `type_uniq`)
3. Field 12: `to_cnstr_when_structure_castB_sortSafe_wp` (**0** `hSortBound` at `Sort 0..8`) &
   `to_cnstr_when_structure_castB_wp`
4. Field 13: `induct_rec_castB_wp` (exact verbatim `TcLowerDeepInvH.induct_rec_realizes` at
   `Sort 0..8` via `rec_major_sort_bound` and `vecBuf_swap`!)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec2

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfCastBWpRec2 leaked arch imports: {arch.toList}"

local macro "wcall" hext:ident h:term : tactic =>
  `(tactic| (refine UnivTcWhnfDeepWpBase.cCall_of_extSub $hext ($h) (by decide)))

private theorem drop3_keep_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 H3 S Fr k Δ lps r1 r2 r3 r3' m3} {cont : Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hfr3 : FreshOwnedH H2 H3
      (HeapReach H2 (fun p => HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)) r3)
    (hm3 : invH H3 Fr Δ lps k m3) (hl2 : LkLiveObjAtH H3 r2)
    (hd3 : denVOfHC InBound bud env oc lkenv lps v H3 Δ r3 r3')
    (hc : ∀ H' m', FreshOwnedH H0 H' S r3 → invH H' Fr Δ lps k m' →
      denVOfHC InBound bud env oc lkenv lps v H' Δ r3 r3' → cont m') :
    cDec Γc rt r1 (cDec Γc rt 1#64 (cDec Γc rt r2 cont)) m3 := by
  have hSafe3 := handlesSafe3_of_fresh3 hfp0 hfr1 hfr2 hfr3
  have hSsub1 : ∀ p, S p → HeapReach H1 (fun q => S q ∨ q = r1) p :=
    fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1sub2 : ∀ p, HeapReach H1 (fun q => S q ∨ q = r1) p →
      HeapReach H2 (fun q => HeapReach H1 (fun a => S a ∨ a = r1) q ∨ q = r2) p :=
    fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hfpS3 := liveFootprint_mono_on hfp0
    (borrowStepH_trans hfr1.1 (borrowStepH_anti hSsub1
      (borrowStepH_trans hfr2.1 (borrowStepH_anti hS1sub2 hfr3.1)))).1
  let S23 := HeapReach H3 (fun p => S p ∨ p = r2 ∨ p = r3)
  have hfpS23 : LiveFootprint H3 S23 :=
    liveFootprint_extend2_b (hl.inv_noDangling hm3) hfpS3 hl2 (denVOfHC_liveObj hd3)
  have hEq23 : (fun p => S p ∨ ∃ x ∈ [r2, r3], p = x) = (fun p => S p ∨ p = r2 ∨ p = r3) := by
    funext p; simp
  have hDrop1 : LkDecDropSafe H3 S23 r1 := by
    have h0 := (hSafe3 H3 (hl.inv_wf hm3) (hl.inv_noDangling hm3) (LkHeapExt.refl H3)).1
    rwa [hEq23] at h0
  wcall hext (hl.dec_drop_ok H3 S23 Fr Δ lps k r1 m3 _ hm3 hfpS23 hDrop1
    fun _ H4 m4 hst4 hm4 => ?_)
  wcall hext (hl.dec_one_ok H4 Fr Δ lps k m4 _ hm4 fun _ m5 hm5 => ?_)
  have hSafe23 : LkHandlesSafe H4 S [r2, r3] :=
    (hSafe3 H3 (hl.inv_wf hm3) (hl.inv_noDangling hm3) (LkHeapExt.refl H3)).2
      H4 (hl.inv_wf hm5) (hl.inv_noDangling hm5) (hEq23.symm ▸ hst4)
  have hd3_4 := denVOfHC_mono_on hst4.1 hfpS23.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hd3
  have hfpS4 := liveFootprint_mono_on hfpS3
    (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst4.1)
  let S3 := HeapReach H4 (fun p => S p ∨ p = r3)
  have hfpS3' : LiveFootprint H4 S3 :=
    liveFootprint_extend_b (hl.inv_noDangling hm5) hfpS4 (denVOfHC_liveObj hd3_4)
  have hDrop2 : LkDecDropSafe H4 S3 r2 := by
    have h0 := (hSafe23 H4 (hl.inv_wf hm5) (hl.inv_noDangling hm5) (LkHeapExt.refl H4)).1
    have hEq3 : (fun p => S p ∨ ∃ x ∈ [r3], p = x) = (fun p => S p ∨ p = r3) := by funext p; simp
    rwa [hEq3] at h0
  wcall hext (hl.dec_drop_ok H4 S3 Fr Δ lps k r2 m5 _ hm5 hfpS3' hDrop2
    fun _ H5 m6 hst5 hm6 => ?_)
  have hfr3_5 := freshOwnedH_drop2_keep_third hfp0 (hl.inv_wf hm3) (hl.inv_noDangling hm3)
    (hl.inv_wf hm5) (hl.inv_noDangling hm5) (hl.inv_wf hm6) (hl.inv_noDangling hm6)
    hfr1 hfr2 hfr3 hst4 hst5
  exact hc H5 m6 hfr3_5 hm6
    (denVOfHC_mono_on hst5.1 hfpS3'.1 (TwoZoneReach.root (Or.inr rfl)) hd3_4)

private theorem drop2_err_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 H3 S Fr k Δ lps r1 r2 m3} {cont : Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S)
    (hfpS1 : LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = r1)))
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hbr3 : BorrowStepH (HeapReach H2 (fun p =>
      HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)) H2 H3)
    (hm3 : invH H3 Fr Δ lps k m3)
    (hc : ∀ H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' → cont m') :
    cDec Γc rt r2 (cDec Γc rt r1 cont) m3 := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = r1)
  have hfr2' := freshOwnedH_comp_borrow hfpS1
    (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
    (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr2 hbr3
  wcall hext (hl.dec_drop_ok H3 S1 Fr Δ lps k r2 m3 _ hm3
    (liveFootprint_mono_on hfpS1 hfr2'.1.1) hfr2'.2.1 fun _ H4 m4 hst4 hm4 => ?_)
  have hbr14 := freshOwnedH_drop_to_borrow hfpS1 (hl.inv_wf hm3) (hl.inv_noDangling hm3)
    (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr2' hst4
  have hfr1' := freshOwnedH_comp_borrow hfp0
    (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
    (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr1 hbr14
  wcall hext (hl.dec_drop_ok H4 S Fr Δ lps k r1 m4 _ hm4
    (liveFootprint_mono_on hfp0 hfr1'.1.1) hfr1'.2.1 fun _ H5 m5 hst5 hm5 =>
    hc H5 m5 (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm4) (hl.inv_noDangling hm4)
      (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfr1' hst5) hm5)

private theorem drop2_keep_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 H3 S Fr k Δ lps r1 r2 res res' m3} {cont : Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S)
    (hfpS1 : LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = r1)))
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hfrRes : FreshOwnedH H2 H3 (HeapReach H2 (fun p =>
      HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)) res)
    (hm3 : invH H3 Fr Δ lps k m3)
    (hdRes3 : denVOfHC InBound bud env oc lkenv lps v H3 Δ res res')
    (hc : ∀ H' m', FreshOwnedH H0 H' S res → invH H' Fr Δ lps k m' →
      denVOfHC InBound bud env oc lkenv lps v H' Δ res res' → cont m') :
    cDec Γc rt r2 (cDec Γc rt r1 cont) m3 := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = r1)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1sub2 : ∀ p, S1 p → HeapReach H2 (fun q => S1 q ∨ q = r2) p :=
    fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hfpS13 := liveFootprint_mono_on hfpS1
    (borrowStepH_trans hfr2.1 (borrowStepH_anti hS1sub2 hfrRes.1)).1
  let S1r := HeapReach H3 (fun p => S1 p ∨ p = res)
  have hfpS1r : LiveFootprint H3 S1r :=
    liveFootprint_extend_b (hl.inv_noDangling hm3) hfpS13 (denVOfHC_liveObj hdRes3)
  have hDrop2 := decDropSafe_of_fresh_keep hfpS1 (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr2 hfrRes
  wcall hext (hl.dec_drop_ok H3 S1r Fr Δ lps k r2 m3 _ hm3 hfpS1r hDrop2
    fun _ H4 m4 hst4 hm4 => ?_)
  have hfrRes4 : FreshOwnedH H1 H4 S1 res :=
    freshOwnedH_drop_keep_other hfpS1 (hl.inv_wf hm3) (hl.inv_noDangling hm3)
      (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr2 hfrRes hst4
  have hdRes4 := denVOfHC_mono_on hst4.1 hfpS1r.1 (TwoZoneReach.root (Or.inr rfl)) hdRes3
  have hfpS4 := liveFootprint_mono_on hfp0
    (borrowStepH_trans hfr1.1 (borrowStepH_anti hSsub1 hfrRes4.1)).1
  let Sr := HeapReach H4 (fun p => S p ∨ p = res)
  have hfpSr : LiveFootprint H4 Sr :=
    liveFootprint_extend_b (hl.inv_noDangling hm4) hfpS4 (denVOfHC_liveObj hdRes4)
  have hDrop1 := decDropSafe_of_fresh_keep hfp0 (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr1 hfrRes4
  wcall hext (hl.dec_drop_ok H4 Sr Fr Δ lps k r1 m4 _ hm4 hfpSr hDrop1
    fun _ H5 m5 hst5 hm5 => ?_)
  have hfrRes5 : FreshOwnedH H0 H5 S res :=
    freshOwnedH_drop_keep_other hfp0 (hl.inv_wf hm4) (hl.inv_noDangling hm4)
      (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfr1 hfrRes4 hst5
  have hdRes5 := denVOfHC_mono_on hst5.1 hfpSr.1 (TwoZoneReach.root (Or.inr rfl)) hdRes4
  exact hc H5 m5 hfrRes5 hm5 hdRes5

private theorem retOrig_after2_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 H3 S Fr k Δ lps r1 r2 e e' A m3} {Q : Post tExpE}
    (hfp0 : LiveFootprint H0 S) (hSe : S e)
    (hdE0 : denVOfHC InBound bud env oc lkenv lps v H0 Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hfpS1 : LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = r1)))
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hfpS2 : LiveFootprint H2 (HeapReach H2 (fun p =>
      HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)))
    (hbr3 : BorrowStepH (HeapReach H2 (fun p =>
      HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)) H2 H3)
    (hm3 : invH H3 Fr Δ lps k m3)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H0 S Fr k Δ lps e' A Q) :
    cInc Γc e (cDec Γc rt r2 (cDec Γc rt r1 (fun m'' => Q (true, e, 0#32, ()) m''))) m3 := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = r1)
  let S2 := HeapReach H2 (fun p => S1 p ∨ p = r2)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hbr03 : BorrowStepH S H0 H3 :=
    borrowStepH_trans hfr1.1 (borrowStepH_anti hSsub1
      (borrowStepH_trans hfr2.1 (borrowStepH_anti hS1sub2 hbr3)))
  have hdE3 := denVOfHC_mono_on hbr03.1 hfp0.1 hSe hdE0
  wcall hext (hl.inc_ok H3 S2 Fr Δ lps k e m3 _ hm3 (liveFootprint_mono_on hfpS2 hbr3.1)
    (denVOfHC_liveObj hdE3) fun H4 m4 hbr4 hfrE hm4 => ?_)
  have hfrE2 : FreshOwnedH H2 H4 S2 e := freshOwnedH_borrow_pre hbr3 hfrE
  have hdE4 := denVOfHC_mono_on (borrowStepH_anti (fun _ hp => hS1sub2 _ (hSsub1 _ hp)) hbr4).1
    (liveFootprint_mono_on hfp0 hbr03.1).1 hSe hdE3
  exact drop2_keep_castB hl hext hfp0 hfpS1 hfr1 hfr2 hfrE2 hm4 hdE4 fun H5 m5 hfrE5 hm5 hdE5 =>
    hQ true e 0#32 H5 m5 hfrE5.1 hm5 fun _ => ⟨hfrE5, e', hdE5, heT⟩

private theorem rec_infer_whnf_sort_ret_orig
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv ivV e eE uE u' flags e' A m} {Q : Post tExpE}
    {afterInd : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hiv : UnivTcWhnfDeepWpBase.LiveInductValIn H iv ivV)
    (hdE : LiveExprIn H e eE) (hdV : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hstrip : lkStripMData eE = .sort uE) (hlvl : lkLevelToVLevel lps uE = some u')
    (hInfS : TcCalleeLkInferSortH Frame lps tc invH Γc k Δ)
    (hWhnfS : TcCalleeLkWhnfSortH Frame lps tc invH Γc k Δ)
    (hWhnfCS : TcCalleeLkWhnfCoreSortH Frame lps tc invH Γc k Δ)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    recInferExt Γc rt tc e (fun ec m' => Q (false, 0#64, ec, ()) m') (fun eTy =>
      recWhnfMajor Γc rt tc eTy flags
        (fun ec => cDec Γc rt eTy (fun m' => Q (false, 0#64, ec, ()) m'))
        (fun appType =>
          cCall1 Γc "lk_expr_get_app_fn" t1 i64 (appType, ()) (fun fn =>
            recIsInductConst Γc tc iv fn
              (cInc Γc e (cDec Γc rt appType (cDec Γc rt eTy
                (fun m'' => Q (true, e, 0#32, ()) m''))))
              (afterInd eTy appType)))) m := by
  dsimp only [recInferExt]
  refine cCall_intro (hInfS hm hfp hSe hdE hstrip hlvl fun raw H1 m1 hbr1 hm1 hres => ?_)
  refine wcAdoptTcResH hext hl hfp hbr1 hm1 (fun hr0 => (hres hr0).1)
    (fun ec H' m' hbr' hm' => hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc)
    (fun hr0 => ?_)
  obtain ⟨hfr1, hdETy⟩ := hres hr0
  have hfp1 := liveFootprint_mono_on hfp hbr1.1
  let S1 := HeapReach H1 (fun p => S p ∨ p = raw)
  have hfpS1 : LiveFootprint H1 S1 :=
    liveFootprint_extend_b (hl.inv_noDangling hm1) hfp1
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdETy)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hWhnfErr : ∀ ec H' m', BorrowStepH S1 H1 H' → invH H' Fr Δ lps k m' →
      cDec Γc rt raw (fun m'' => Q (false, 0#64, ec, ()) m'') m' := fun ec H' m' hbr' hm' => by
    have hfr1' := freshOwnedH_comp_borrow hfp hSsub1 (TwoZoneReach.root (Or.inr rfl))
      (hl.inv_wf hm') (hl.inv_noDangling hm') hfr1 hbr'
    wcall hext (hl.dec_drop_ok H' S Fr Δ lps k raw m' _ hm'
      (liveFootprint_mono_on hfp hfr1'.1.1) hfr1'.2.1 fun _ H2 m2 hst2 hm2 =>
      hQ false 0#64 ec H2 m2
        (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm') (hl.inv_noDangling hm')
          (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfr1' hst2)
        hm2 fun hc => by cases hc)
  have hAfterApp : ∀ appType H2 m2, FreshOwnedH H1 H2 S1 appType → invH H2 Fr Δ lps k m2 →
      LiveExprIn H2 appType (.sort (.succ uE)) →
      cCall1 Γc "lk_expr_get_app_fn" t1 i64 (appType, ()) (fun fn =>
        recIsInductConst Γc tc iv fn
          (cInc Γc e (cDec Γc rt appType (cDec Γc rt raw
            (fun m'' => Q (true, e, 0#32, ()) m''))))
          (afterInd raw appType)) m2 := fun appType H2 m2 hfr2 hm2 hdApp => by
    wcall hext (hl.getAppFn_ok H2 Fr Δ lps k appType (.sort (.succ uE)) m2 _ hm2 hdApp
      fun fn hfn => ?_)
    rcases hfn with ⟨hdA, argsA, hspA, hdFn, _, _⟩
    have hnil : argsA = [] := by
      cases hrev : argsA.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hrev
      | cons a init =>
        have hEq : argsA = init.reverse ++ [a] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [hEq, UnivTcWhnfDeepWpBase.lkMkAppSpine_append] at hspA
        simp [lkMkAppSpine] at hspA
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at hspA; subst hspA
    have hbr02 := borrowStepH_trans hbr1 (borrowStepH_anti hSsub1 hfr2.1)
    have hiv2 : UnivTcWhnfDeepWpBase.LiveInductValIn H2 iv ivV :=
      UnivTcWhnfDeepWpBase.liveInductValIn_mono_on hbr02.1 hfp.1 hSiv hiv
    have hfpS2 : LiveFootprint H2 (HeapReach H2 (fun p => S1 p ∨ p = appType)) :=
      liveFootprint_extend_b (hl.inv_noDangling hm2) (liveFootprint_mono_on hfpS1 hfr2.1.1)
        (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdApp)
    exact wcRecIsInductConstH hext hl hm2 hiv2 hdFn
      (retOrig_after2_castB hl hext hfp hSe hdV heT hfpS1 hfr1 hfr2 hfpS2
        (borrowStepH_refl_b _ H2) hm2 hQ)
      fun _ hc => by cases hc
  dsimp only [recWhnfMajor]
  by_cases hfl : (flags &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hfl]
    refine cCall_intro (hWhnfCS hm1 hfpS1 (TwoZoneReach.root (Or.inr rfl)) hdETy
      fun appRaw H2 m2 hbr2 hm2 happ => ?_)
    refine wcAdoptTcResH hext hl hfpS1 hbr2 hm2 (fun h0 => (happ h0).1) hWhnfErr fun h0 =>
      let ⟨hfr2, hdApp⟩ := happ h0; hAfterApp appRaw H2 m2 hfr2 hm2 hdApp
  · rw [ite_eq_right hfl]
    refine cCall_intro (hWhnfS hm1 hfpS1 (TwoZoneReach.root (Or.inr rfl)) hdETy
      fun appRaw H2 m2 hbr2 hm2 happ => ?_)
    refine wcAdoptTcResH hext hl hfpS1 hbr2 hm2 (fun h0 => (happ h0).1) hWhnfErr fun h0 =>
      let ⟨hfr2, hdApp⟩ := happ h0; hAfterApp appRaw H2 m2 hfr2 hm2 hdApp

public section

/-! ## 1. Field 10: `expand_eta_struct_castB_wp` (`leanTcExpandEtaStructSpec`) -/

private theorem expand_eta_loop_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 S Fr Fr1 k Δ lps iName e eE data argPtrs indNm baseE nfields} {Q : Post tExpE}
    (hfp0 : LiveFootprint H0 S) (hbuf : hl.VecBuf Fr data argPtrs Fr1)
    (hSiNm : S iName) (hnm0 : LiveNameIn H0 iName indNm)
    (hSe : S e) (he0 : LiveExprIn H0 e eE) (hnfLt : nfields < 2 ^ 63)
    (hFreeErr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr1 Δ lps k m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q (false, 0#64, ec, ()) m'') m')
    (hDone : ∀ res H' m', FreshOwnedH H0 H' S res → invH H' Fr1 Δ lps k m' →
      LiveExprIn H' res (lkMkAppSpine baseE
        ((List.range nfields).map (fun j => .proj indNm j eE))) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q (true, res, 0#32, ()) m'') m') :
    ∀ (rem : Nat) (i res : BitVec 64) (H : LkHeapMap) (m : Mem 64),
      i.toNat + rem = nfields →
      FreshOwnedH H0 H S res → invH H Fr1 Δ lps k m →
      LiveExprIn H res (lkMkAppSpine baseE ((List.range i.toNat).map (fun j => .proj indNm j eE))) →
      recExpandEtaLoop Γc rt tc iName e data Q rem i res m
  | 0, i, res, H, m, hsum, hfrRes, hm, hdRes => by
    dsimp only [recExpandEtaLoop]
    have hiEq : i.toNat = nfields := by omega
    wcall hext (hl.dec_one_ok H Fr1 Δ lps k m _ hm fun _ m1 hm1 =>
      hDone res H m1 hfrRes hm1 (hiEq ▸ hdRes))
  | rem + 1, i, res, H, m, hsum, hfrRes, hm, hdRes => by
    dsimp only [recExpandEtaLoop]
    have hfpH := liveFootprint_mono_on hfp0 hfrRes.1.1
    let Sres := HeapReach H (fun p => S p ∨ p = res)
    have hfpRes : LiveFootprint H Sres :=
      liveFootprint_extend_b (hl.inv_noDangling hm) hfpH
        (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdRes)
    have hSsubRes : ∀ p, S p → Sres p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hResIn : Sres res := TwoZoneReach.root (Or.inr rfl)
    have hnmH := liveNameIn_mono_on hfrRes.1.1 hfp0.1 hSiNm hnm0
    have heH := liveExprIn_mono_on hfrRes.1.1 hfp0.1 hSe he0
    wcall hext (hl.inc_ok H Sres Fr1 Δ lps k iName m _ hm hfpRes
      (UnivTcWhnfDeepWpBase.liveNameIn_liveObjAtH hnmH) fun H2 m2 hbr2 hfrNm hm2 => ?_)
    have hfpRes2 := liveFootprint_mono_on hfpRes hbr2.1
    let Sres2 := HeapReach H2 (fun p => Sres p ∨ p = iName)
    have hnm2 := liveNameIn_mono_on hbr2.1 hfpRes.1 (hSsubRes iName hSiNm) hnmH
    have hfpRes2' : LiveFootprint H2 Sres2 :=
      liveFootprint_extend_b (hl.inv_noDangling hm2) hfpRes2
        (UnivTcWhnfDeepWpBase.liveNameIn_liveObjAtH hnm2)
    wcall hext (hl.box_ok H2 Fr1 Δ lps k i m2 _ hm2 (by omega) fun boxI hboxI hboxSc => ?_)
    have he2 := liveExprIn_mono_on hbr2.1 hfpRes.1 (hSsubRes e hSe) heH
    wcall hext (hl.inc_ok H2 Sres2 Fr1 Δ lps k e m2 _ hm2 hfpRes2'
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH he2) fun H3 m3 hbr3 hfrE hm3 => ?_)
    have hbrH3 := borrowStepH_trans hbr2
      (borrowStepH_anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hbr3)
    have hfpRes3 := liveFootprint_mono_on hfpRes hbrH3.1
    have hnm3 := liveNameIn_mono_on hbrH3.1 hfpRes.1 (hSsubRes iName hSiNm) hnmH
    have he3 := liveExprIn_mono_on hbrH3.1 hfpRes.1 (hSsubRes e hSe) heH
    have hbox3 : LiveNatIn H3 boxI i.toNat := liveNatIn_of_tagged (hl.inv_wf hm2) hboxSc hboxI
    wcall hext (hl.exprMkProj_ok H3 Sres Fr1 Δ lps k iName indNm boxI i.toNat e eE m3 _ hm3
      hfpRes3 hnm3 hbox3 hboxSc he3 (handlesSafe2_of_fresh2 hfpRes hfrNm hfrE)
      fun prRaw H4 m4 hcPr hm4 hpr => ?_)
    have ⟨hbrH4, hfrPrC⟩ := consuming2To1H_comp_fresh2 hfpRes (hl.inv_wf hm4)
      (hl.inv_noDangling hm4) hfrNm hfrE hcPr
    refine wcAdoptExprH hext hl hm4 (liveFootprint_mono_on hfpRes hbrH4.1)
      (fun ec H5 m5 hbr5 hm5 => by
        have hfrRes5 := freshOwnedH_comp_borrow hfp0 hSsubRes hResIn
          (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrRes (borrowStepH_trans hbrH4 hbr5)
        wcall hext (hl.dec_drop_ok H5 S Fr1 Δ lps k res m5 _ hm5
          (liveFootprint_mono_on hfp0 hfrRes5.1.1) hfrRes5.2.1 fun _ H6 m6 hst6 hm6 => ?_)
        wcall hext (hl.dec_one_ok H6 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 =>
          hFreeErr ec H6 m7
            (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm5) (hl.inv_noDangling hm5)
              (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrRes5 hst6) hm7))
      (fun hprNe0 => ?_)
    have hfrPr := hfrPrC hprNe0
    have hdPr4 := hpr hprNe0
    have hdRes4 := liveExprIn_mono_on hbrH4.1 hfpRes.1 hResIn hdRes
    have hfpS4 := liveFootprint_mono_on hfp0
      (borrowStepH_trans hfrRes.1 (borrowStepH_anti hSsubRes hbrH4)).1
    wcall hext (hl.exprMkApp_ok H4 S Fr1 Δ lps k res prRaw _ (.proj indNm i.toNat eE) m4 _ hm4
      hfpS4 hdRes4 hdPr4 (handlesSafe2_of_fresh2 hfp0 hfrRes hfrPr)
      fun nxt H5 m5 hcApp hm5 hnxt => ?_)
    have ⟨hbr05, hfrNxtC⟩ := consuming2To1H_comp_fresh2 hfp0 (hl.inv_wf hm5)
      (hl.inv_noDangling hm5) hfrRes hfrPr hcApp
    dsimp only; by_cases hnZ : nxt = 0#64
    · rw [ite_eq_left hnZ]
      refine wcFailH hext hl hm5 (liveFootprint_mono_on hfp0 hbr05.1)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H6 m6 hbr6 hm6 => ?_
      wcall hext (hl.dec_one_ok H6 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 => ?_)
      wcall hext (hl.dec_one_ok H6 Fr1 Δ lps k m7 _ hm7 fun _ m8 hm8 => ?_)
      wcall hext (hl.dec_one_ok H6 Fr1 Δ lps k m8 _ hm8 fun _ m9 hm9 =>
        hFreeErr ec H6 m9 (borrowStepH_trans hbr05 hbr6) hm9)
    · rw [ite_eq_right hnZ]
      have hfrNxt := hfrNxtC hnZ
      have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
        UnivTcWhnfDeepWpBase.bv64_add_toNat i 1#64 (by simp; omega)
      have hdNxt' : LiveExprIn H5 nxt (lkMkAppSpine baseE
          ((List.range (i + 1#64).toNat).map (fun j => .proj indNm j eE))) := by
        rw [hi1, List.range_succ, List.map_append, List.map_singleton,
          UnivTcWhnfDeepWpBase.lkMkAppSpine_append]
        exact hnxt hnZ
      wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m5 _ hm5 fun _ m6 hm6 => ?_)
      wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 =>
        expand_eta_loop_castB hl hext hfp0 hbuf hSiNm hnm0 hSe he0 hnfLt hFreeErr hDone
          rem (i + 1#64) nxt H5 m7 (by omega) hfrNxt hm7 hdNxt')

/-- Field 10: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_expand_eta_struct` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.expand_eta_struct_realizes` verbatim! -/
theorem expand_eta_struct_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv eType e eTy' e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSty : S eType) (hSe : S e)
    (heta : IsEtaStructInEnv env lkenv H iv) (hhead : HeadIsIndValH H eType iv)
    (hdTy : denVOfHC InBound bud env oc lkenv lps v H Δ eType eTy')
    (hdE : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eTy')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcExpandEtaStructSpec Γc (rt, tc, iv, eType, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨indV, decl, df, hiv, hfindInd, hdefs, hEtaDef⟩ := heta
  obtain ⟨indV2, hiv2, usH, argsH, hdTyH⟩ := hhead
  have hnmEq := liveInductValIn_name_eq (hl.inv_wf hm) hiv2 hiv
  obtain ⟨eTyE, hdETy, hlcETy, hcohETy, htrETy⟩ := hdTy
  obtain ⟨eE, hdEE, hlcEE, hcohEE, htrEE⟩ := hdE
  have htyEq : eTyE = lkMkAppSpine (.const indV.toConstantVal.name usH) argsH := by
    rw [← hnmEq]; exact liveExprIn_func (hl.inv_wf hm) hdETy hdTyH
  dsimp only [leanTcExpandEtaStructSpec]
  refine wcCollectArgsH hext hl hm hdETy
    (fun m1 hm1 => by
      dsimp only [recEtaAfterCollect]; rw [ite_eq_left rfl]
      refine wcFailH hext hl hm1 hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m2 hbr1 hm2 => ?_
      exact wcVecFreeH hext hl (hl.vecBuf_nil Fr) hm2 fun m3 hm3 =>
        hQ false 0#64 ec H1 m3 hbr1 hm3 fun hc => by cases hc)
    (fun data sz ind indE argEs argPtrs Fr1 m1 hind0 hdz hszLt hbuf hsp hna hlenE hlenP hdInd
      hrInd hdenArgs hbf => ?_)
  dsimp only [recEtaAfterCollect]; rw [ite_eq_right hind0]
  have hFreeErr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr1 Δ lps k m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q (false, 0#64, ec, ()) m'') m' := fun ec H' m' hbr' hm' =>
    wcVecFreeH hext hl hbuf hm' fun m'' hm'' =>
      hQ false 0#64 ec H' m'' hbr' hm'' fun hc => by cases hc
  have hRetOrig : ∀ H' m', BorrowStepH S H H' → invH H' Fr1 Δ lps k m' →
      cInc Γc e (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q (true, e, 0#32, ()) m'')) m' := fun H' m' hbr' hm' => by
    have hfp' := liveFootprint_mono_on hfp hbr'.1
    have hdEE' := liveExprIn_mono_on hbr'.1 hfp.1 hSe hdEE
    wcall hext (hl.inc_ok H' S Fr1 Δ lps k e m' _ hm' hfp'
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdEE') fun H'' m'' hbrInc hfrE hm'' => ?_)
    have hfrFinal := freshOwnedH_borrow_pre hbr' hfrE
    exact wcVecFreeH hext hl hbuf hm'' fun m3 hm3 =>
      hQ true e 0#32 H'' m3 hfrFinal.1 hm3 fun _ =>
        ⟨hfrFinal, e', ⟨eE, liveExprIn_mono_on hfrFinal.1.1 hfp.1 hSe hdEE, hlcEE, hcohEE, htrEE⟩,
          heT⟩
  have ⟨hdEeq, _⟩ := UnivTcWhnfDeepWpBase.lkMkAppSpine_inj (fun _ _ h => by cases h) hna
    (htyEq.symm.trans hsp)
  subst hdEeq
  refine wcTagExprH hext hl hbf hdInd fun it _ _ _ => ?_
  by_cases hit : it ≠ 4#32
  · rw [ite_eq_left hit]; exact hRetOrig H m1 (borrowStepH_refl_b S H) hbf
  · rw [ite_eq_right hit]
    wcall hext (hl.inductValCtors_ok H Fr1 Δ lps k iv indV m1 _ hbf hiv
      fun ctors hcs hrcs _ => ?_); dsimp only
    by_cases hcEmpty : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hcEmpty]; exact hRetOrig H m1 (borrowStepH_refl_b S H) hbf
    · rw [ite_eq_right hcEmpty]
      obtain ⟨ctorNm, cv, hctorsEq, hcvFind, _, _, hnfLt, hEtaRule⟩ :=
        hr.eta_struct_rule hfindInd hdefs hEtaDef
      rw [hctorsEq] at hcs
      wcall hext (hl.listHead_ok H Fr1 Δ lps k ctors ctorNm [] m1 _ hbf hcs
        fun cNmP hcNm hrcNm => ?_)
      have hScNm : S cNmP := reach_in_closed hfp.1 (reach_in_closed hfp.1 hSiv hrcs) hrcNm
      refine wcRecTcFindCinfoH hext hl hbf hfp hcNm fun ctorCi H2 m2 hbr2 hm2 hci => ?_
      dsimp only [recEtaAfterCtorCi]
      have hfp2 := liveFootprint_mono_on hfp hbr2.1
      by_cases hci0 : ctorCi = 0#64
      · rw [ite_eq_left hci0]
        refine wcFailH hext hl hm2 hfp2 (Or.inl rfl) (Or.inl rfl) (hfp2.2 cNmP hScNm)
          fun ec H3 m3 hbr3 hm3 => hFreeErr ec H3 m3 (borrowStepH_trans hbr2 hbr3) hm3
      · rw [ite_eq_right hci0]
        obtain ⟨ciV, haci, _, hfind⟩ := hci hci0
        rw [hcvFind] at hfind; injection hfind with hciEq; subst hciEq
        wcall hext (hl.cinfoIsCtor_ok H2 Fr1 Δ lps k ctorCi (.ctorInfo cv) m2 _ hm2 haci
          fun isC _ => ?_); dsimp only
        by_cases hisC : isC = 0#32
        · rw [ite_eq_left hisC]; exact hRetOrig H2 m2 hbr2 hm2
        · rw [ite_eq_right hisC]
          wcall hext (hl.cinfoVal_ok H2 Fr1 Δ lps k ctorCi (.ctorInfo cv) m2 _ hm2 haci
            fun ctorVal _ hcv _ _ => ?_)
          have hcvR := hcv cv rfl
          wcall hext (hl.ctorValNparams_ok H2 Fr1 Δ lps k ctorVal cv m2 _ hm2 hcvR
            fun npRaw hnpRaw => ?_)
          wcall hext (hl.natToU64Sat_ok H2 Fr1 Δ lps k npRaw cv.numParams m2 _ hm2 hnpRaw
            fun nparams hnpSat => ?_)
          wcall hext (hl.ctorValNfields_ok H2 Fr1 Δ lps k ctorVal cv m2 _ hm2 hcvR
            fun nfRaw hnfRaw => ?_)
          wcall hext (hl.natToU64Sat_ok H2 Fr1 Δ lps k nfRaw cv.numFields m2 _ hm2 hnfRaw
            fun nfields hnfSat => ?_)
          have hnfEq : nfields.toNat = cv.numFields := hnfSat.2 (by omega)
          have hSind : S ind := reach_in_closed hfp.1 hSty hrInd
          have hdInd2 := liveExprIn_mono_on hbr2.1 hfp.1 hSind hdInd
          refine wcGetConstNmH hext hl hm2 hdInd2 fun iName hiNm hriNm => ?_
          refine wcGetConstLvlsH hext hl hm2 hdInd2 fun lvls hlvls hrlvls _ => ?_
          have hSiName : S iName := reach_in_closed hfp2.1 hSind hriNm
          have hSlvls : S lvls := reach_in_closed hfp2.1 hSind hrlvls
          have hcNm2 := liveNameIn_mono_on hbr2.1 hfp.1 hScNm hcNm
          wcall hext (hl.inc_ok H2 S Fr1 Δ lps k cNmP m2 _ hm2 hfp2
            (UnivTcWhnfDeepWpBase.liveNameIn_liveObjAtH hcNm2) fun H3 m3 hbr3 hfrCn hm3 => ?_)
          have hfp3 := liveFootprint_mono_on hfp2 hbr3.1
          let Scn := HeapReach H3 (fun p => S p ∨ p = cNmP)
          have hcNm3 := liveNameIn_mono_on hbr3.1 hfp2.1 hScNm hcNm2
          have hfpScn : LiveFootprint H3 Scn :=
            liveFootprint_extend_b (hl.inv_noDangling hm3) hfp3
              (UnivTcWhnfDeepWpBase.liveNameIn_liveObjAtH hcNm3)
          have hlvls3 := UnivTcDefEqDeltaWpBase.liveLevelsIn_mono_on hbr3.1 hfp2.1 hSlvls hlvls
          wcall hext (hl.inc_ok H3 Scn Fr1 Δ lps k lvls m3 _ hm3 hfpScn
            (UnivTcWhnfDeepWpBase.liveLvlsIn_liveObjAtH hlvls3) fun H4 m4 hbr4 hfrLv hm4 => ?_)
          have hbr24 := borrowStepH_trans hbr3
            (borrowStepH_anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hbr4)
          have hfp4 := liveFootprint_mono_on hfp2 hbr24.1
          wcall hext (hl.exprMkConst_ok H4 S Fr1 Δ lps k cNmP ctorNm lvls usH m4 _ hm4 hfp4
            (liveNameIn_mono_on hbr24.1 hfp2.1 hScNm hcNm2)
            (UnivTcDefEqDeltaWpBase.liveLevelsIn_mono_on hbr24.1 hfp2.1 hSlvls hlvls)
            (handlesSafe2_of_fresh2 hfp2 hfrCn hfrLv) fun cRaw H5 m5 hcConst hm5 hc => ?_)
          have ⟨hbr25, hfrCC⟩ := consuming2To1H_comp_fresh2 hfp2 (hl.inv_wf hm5)
            (hl.inv_noDangling hm5) hfrCn hfrLv hcConst
          have hbr05 := borrowStepH_trans hbr2 hbr25
          refine wcAdoptExprH hext hl hm5 (liveFootprint_mono_on hfp hbr05.1)
            (fun ec H6 m6 hbr6 hm6 => hFreeErr ec H6 m6 (borrowStepH_trans hbr05 hbr6) hm6)
            (fun hcNe0 => ?_)
          have hfrC := hfrCC hcNe0
          have hdC5 := hc hcNe0
          obtain ⟨_, argVs, hlenV, htrHd, htrArgs, htyVeq⟩ :=
            UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv (hsp ▸ htrETy)
          have ⟨_, hlcArgs⟩ := lkExprLC_mkAppSpine_inv (hsp ▸ hlcETy)
          have ⟨_, hcohArgs⟩ := trExprCohSub_mkAppSpine_inv (hsp ▸ hcohETy)
          cases htrHd with
          | const hls =>
            rename_i us'
            obtain ⟨hnpLe, fieldVs, hlenF, htrFlds, hEtaEq⟩ :=
              hEtaRule hls htrEE (htyVeq ▸ heTy)
            have hnpEq : nparams.toNat = cv.numParams := hnpSat.2 (by omega)
            let cnt : BitVec 64 := if nparams.ult sz = true then nparams else sz
            have hcntEq : cnt.toNat = cv.numParams := by
              by_cases hlt : nparams.ult sz = true
              · simp [cnt, hlt, hnpEq]
              · have hge : sz.toNat ≤ nparams.toNat :=
                  (UnivTcWhnfDeepWpBase.bv64_ult_false_iff nparams sz).mp
                    (by cases h : nparams.ult sz <;> simp_all)
                have : sz.toNat = cv.numParams := by omega
                simp [cnt, hlt, this]
            wcall hext (hl.mkAppSlice_ok H5 S Fr Fr1 Δ lps k cRaw (.const ctorNm usH) data argPtrs
              argEs 0#64 cnt m5 _ hbuf hm5 (liveFootprint_mono_on hfp hbr05.1)
              (fun hd0 => List.eq_nil_of_length_eq_zero (by rw [hlenE, hdz hd0]; rfl))
              hdC5 hfrC.2.1 (hlenP.trans hlenE.symm)
              (fun i hi => liveExprIn_mono_on hbr05.1 hfp.1
                (reach_in_closed hfp.1 hSty (hdenArgs i (hlenE ▸ hi)).2)
                (hdenArgs i (hlenE ▸ hi)).1)
              (by simp [hcntEq]; omega) fun rRaw H6 m6 hcSl hm6 hrSl => ?_)
            have ⟨hbr26, hfrRC⟩ := consumingStep1H_comp_fresh hfp2 (hl.inv_wf hm6)
              (hl.inv_noDangling hm6) hfrC hcSl
            have hbr06 := borrowStepH_trans hbr2 hbr26
            refine wcAdoptExprH hext hl hm6 (liveFootprint_mono_on hfp hbr06.1)
              (fun ec H7 m7 hbr7 hm7 => by
                wcall hext (hl.dec_one_ok H7 Fr1 Δ lps k m7 _ hm7 fun _ m8 hm8 =>
                  hFreeErr ec H7 m8 (borrowStepH_trans hbr06 hbr7) hm8))
              (fun hrNe0 => ?_)
            have hfrR2 := hfrRC hrNe0
            have hdR6 := hrSl hrNe0
            have he2 := liveExprIn_mono_on hbr2.1 hfp.1 hSe hdEE
            rw [hnfEq]
            refine expand_eta_loop_castB hl hext hfp2 hbuf hSiName hiNm hSe he2 hnfLt
              (fun ec H7 m7 hbr7 hm7 => hFreeErr ec H7 m7 (borrowStepH_trans hbr2 hbr7) hm7)
              (fun res H7 m7 hfrRes hm7 hdRes =>
                wcVecFreeH hext hl hbuf hm7 fun m8 hm8 =>
                  hQ true res 0#32 H7 m8 (borrowStepH_trans hbr2 hfrRes.1) hm8 fun _ =>
                    ⟨freshOwnedH_borrow_pre hbr2 hfrRes, ?_⟩)
              cv.numFields 0#64 rRaw H6 m6 (by simp) hfrR2 hm6
              (by simpa only [BitVec.toNat_ofNat, Nat.zero_mod, List.range_zero, List.map_nil,
                lkMkAppSpine, List.foldl_nil] using hdR6)
            have hlcTk : ∀ (i : Nat) (hi : i < ((argEs.drop 0).take cnt.toNat).length),
                lkExprLC ((argEs.drop 0).take cnt.toNat)[i] := fun i hi => by
              simp only [List.drop_zero, List.getElem_take]
              exact hlcArgs i (by simp at hi; omega)
            have hcohTk : ∀ (i : Nat) (hi : i < ((argEs.drop 0).take cnt.toNat).length),
                TrExprCohSub InBound bud env oc lkenv lps v Δ
                  ((argEs.drop 0).take cnt.toNat)[i] := fun i hi => by
              simp only [List.drop_zero, List.getElem_take]
              exact hcohArgs i (by simp at hi; omega)
            have hlcBase := lkExprLC_mkAppSpine (hdE := .const ctorNm usH) rfl hlcTk
            have hcohBase := trExprCohSub_mkAppSpine
              (trExprCohSub_of_noProj (e := .const ctorNm usH) trivial) hcohTk
            have hlcFlds : ∀ (i : Nat)
                (hi : i < ((List.range cv.numFields).map
                  (fun j => LkExpr.proj indV.toConstantVal.name j eE)).length),
                lkExprLC ((List.range cv.numFields).map
                  (fun j => LkExpr.proj indV.toConstantVal.name j eE))[i] := fun i hi => by
              simp only [List.getElem_map, List.getElem_range]; exact hlcEE
            have hcohFlds : ∀ (i : Nat)
                (hi : i < ((List.range cv.numFields).map
                  (fun j => LkExpr.proj indV.toConstantVal.name j eE)).length),
                TrExprCohSub InBound bud env oc lkenv lps v Δ
                  ((List.range cv.numFields).map
                    (fun j => LkExpr.proj indV.toConstantVal.name j eE))[i] := fun i hi => by
              simp only [List.getElem_map, List.getElem_range]
              exact trExprCohSub_proj_of_coh hcohEE (htrFlds i (by simpa using hi)).2
            have htrBase : TrExprS env lkenv lps Δ
                (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
                (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take cv.numParams)) := by
              simpa only [hcntEq, List.drop_zero] using
                UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_slice hlenV 0 cnt.toNat (.const hls) htrArgs
            have htrFull : TrExprS env lkenv lps Δ
                (lkMkAppSpine (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
                  ((List.range cv.numFields).map (fun j => .proj indV.toConstantVal.name j eE)))
                (VExpr.apps (.const (lkNameToVName ctorNm) us')
                  (argVs.take cv.numParams ++ fieldVs)) := by
              rw [VExpr.apps_append]
              exact UnivTcWhnfDeepWpBase.trExprS_mkAppSpine
                (by simp [hlenF]) htrBase fun i hi => by
                  have hi' : i < cv.numFields := by simpa using hi
                  simpa [List.getElem_map, List.getElem_range] using (htrFlds i hi').1
            exact ⟨_, ⟨_, hdRes, lkExprLC_mkAppSpine hlcBase hlcFlds,
              trExprCohSub_mkAppSpine hcohBase hcohFlds, htrFull⟩,
              hmE.metaCast.defeq_cast hEtaEq heT⟩

/-! ## 3. Field 11: `to_cnstr_when_K_castB_{sortSafe_,}wp` (`leanTcToCnstrWhenKSpec`) -/

private theorem to_cnstr_when_K_typed_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv np e flags e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hkTgt : IsKTargetInEnv env lkenv H iv np)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hpreE : TcInferPreCastB InBound bud env oc lkenv lps v Δ true hd.choose)
    (hMkNull : ∀ {H0 S0 Fr0 iv' ty np' ty' w m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 ty → IsKTargetInEnv env lkenv H0 iv' np' →
      HeadIsIndValH H0 ty iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ ty ty' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
      (∀ ok hv nc err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 nc ∧
          ∃ ncE nc' T,
            LiveExprIn H1 nc ncE ∧ lkExprLC ncE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
            TrExprS env lkenv lps Δ ncE nc' ∧
            (∀ uE u', lkStripMData ncE = .sort uE → lkLevelToVLevel lps uE = some u' →
              InBound (u'.eval v + 2)) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
            (∀ x' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' ty' →
              InBound (w'.eval v) →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' nc' ty')) →
        Q' (ok, hv, nc, err, ()) m'') →
      Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (rt, tc, iv', ty, np', ()) m' Q'
        (fun _ _ _ _ => False))
    (hInf : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hDefEq : TcCalleeLkIsDefEqTriH Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcToCnstrWhenKSpec Γc (rt, tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hdE, hlcE, hcohE, htrE⟩ := hd.choose_spec
  let eE := hd.choose
  dsimp only [leanTcToCnstrWhenKSpec]
  refine wcRecInferExtH hext hl hm hfp (fun hm' => hInf hm' hfp hSe hdE hlcE hpreE)
    (fun ec H1 m1 hbr1 hm1 => hQ false 0#64 ec H1 m1 hbr1 hm1 fun hc => by cases hc)
    (fun eTy H1 m1 hfr1 hm1 heTyPost => ?_)
  obtain ⟨eTyE, e1', eTy', u, hdETy, hlcETy, hcohETy, _, htrE1, htrETy, he1T, hBu, heTySort⟩ :=
    heTyPost
  have heEq1 := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) htrE htrE1
    (hcohE.top _ _ htrE htrE1) heT
  have heETy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eTy' :=
    IsDefEqCastB.refl_r (hmE.metaCast.defeq_cast (.symm heEq1) he1T)
  have hfp1 := liveFootprint_mono_on hfp hfr1.1.1
  let S1 := HeapReach H1 (fun p => S p ∨ p = eTy)
  have hfpS1 : LiveFootprint H1 S1 :=
    liveFootprint_extend_b (hl.inv_noDangling hm1) hfp1
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdETy)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have heTyIn1 : S1 eTy := TwoZoneReach.root (Or.inr rfl)
  refine wcRecWhnfMajorH hext hl hm1 hfpS1
    (fun hm' => hWhnf hm' hfpS1 heTyIn1 ⟨eTyE, hdETy, hlcETy, hcohETy, htrETy⟩ heTySort)
    (fun hm' => hWhnfC hm' hfpS1 heTyIn1 ⟨eTyE, hdETy, hlcETy, hcohETy, htrETy⟩ heTySort)
    (fun ec H2 m2 hbr2 hm2 => by
      have hfr1' := freshOwnedH_comp_borrow hfp hSsub1 heTyIn1
        (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfr1 hbr2
      wcall hext (hl.dec_drop_ok H2 S Fr Δ lps k eTy m2 _ hm2
        (liveFootprint_mono_on hfp hfr1'.1.1) hfr1'.2.1 fun _ H3 m3 hst3 hm3 =>
        hQ false 0#64 ec H3 m3
          (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm2) (hl.inv_noDangling hm2)
            (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr1' hst3)
          hm3 fun hc => by cases hc))
    (fun appType appTy' H2 m2 hfr2 hm2 hdApp hdeqApp => ?_)
  obtain ⟨appTyE, hdAppE, hlcApp, hcohApp, htrAppE⟩ := hdApp
  have hbr02 := borrowStepH_trans hfr1.1 (borrowStepH_anti hSsub1 hfr2.1)
  have hfpS12 := liveFootprint_mono_on hfpS1 hfr2.1.1
  let S2 := HeapReach H2 (fun p => S1 p ∨ p = appType)
  have hfpS2 : LiveFootprint H2 S2 :=
    liveFootprint_extend_b (hl.inv_noDangling hm2) hfpS12
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdAppE)
  have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsub2 : ∀ p, S p → S2 p := fun _ hp => hS1sub2 _ (hSsub1 _ hp)
  have hAppIn2 : S2 appType := TwoZoneReach.root (Or.inr rfl)
  have hkTgt2 : IsKTargetInEnv env lkenv H2 iv np :=
    isKTargetInEnv_mono_on hbr02.1 hfp.1 hSiv hkTgt
  have ⟨indV, decl, df, hiv2, hfindInd, _, hdp, hdefs, hkDef⟩ := hkTgt2
  have heAppTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' appTy' :=
    .defeq hBu hdeqApp heETy
  dsimp only [recKAfterAppType]
  wcall hext (hl.getAppFn_ok H2 Fr Δ lps k appType appTyE m2 _ hm2 hdAppE fun appTypeI hfn => ?_)
  rcases hfn with ⟨hdA, argsA, hspA, hdAppI, _, _⟩
  refine wcRecIsInductConstH hext hl hm2 hiv2 hdAppI
    (retOrig_after2_castB hl hext hfp hSe hd heT hfpS1 hfr1 hfr2 hfpS2
      (borrowStepH_refl_b S2 H2) hm2 hQ)
    fun us hhdEq => ?_
  have hHeadInd : HeadIsIndValH H2 appType iv :=
    ⟨indV, hiv2, us, argsA, by
      dsimp only [lkMkAppSpine] at hspA; rw [← hhdEq, ← hspA]; exact hdAppE⟩
  dsimp only [recKAfterIndConst]
  refine cCall_intro (hMkNull hm2 hfpS2 (hSsub2 iv hSiv) hAppIn2 hkTgt2 hHeadInd
    ⟨appTyE, hdAppE, hlcApp, hcohApp, htrAppE⟩ hBu (IsDefEqCastB.refl_r hdeqApp)
    fun ok hasV nc err H3 m3 hbr3 hm3 hnc => ?_); dsimp only
  cases ok
  · simp only [↓reduceIte]
    exact drop2_err_castB hl hext hfp hfpS1 hfr1 hfr2 hbr3 hm3 fun H' m' hbr' hm' =>
      hQ false 0#64 err H' m' hbr' hm' fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]; cases hasV
    · simp only [↓reduceIte]
      exact retOrig_after2_castB hl hext hfp hSe hd heT hfpS1 hfr1 hfr2 hfpS2 hbr3 hm3 hQ
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrNc, ncE, nc', T, hdNc3, hlcNc, hcohNc, htrNc, hncSortB, hncT, _⟩ := hnc rfl rfl
      have hfpS23 := liveFootprint_mono_on hfpS2 hbr3.1
      let S3 := HeapReach H3 (fun p => S2 p ∨ p = nc)
      have hfpS3 : LiveFootprint H3 S3 :=
        liveFootprint_extend_b (hl.inv_noDangling hm3) hfpS23
          (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdNc3)
      have hS2sub3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hNcIn3 : S3 nc := TwoZoneReach.root (Or.inr rfl)
      have hDrop3Err : ∀ ec Hx mx, BorrowStepH S3 H3 Hx → invH Hx Fr Δ lps k mx →
          cDec Γc rt nc (cDec Γc rt appType (cDec Γc rt eTy
            (fun m' => Q (false, 0#64, ec, ()) m'))) mx := fun ec Hx mx hbrx hmx => by
        have hfrNcX := freshOwnedH_comp_borrow hfpS2 hS2sub3 hNcIn3
          (hl.inv_wf hmx) (hl.inv_noDangling hmx) hfrNc hbrx
        wcall hext (hl.dec_drop_ok Hx S2 Fr Δ lps k nc mx _ hmx
          (liveFootprint_mono_on hfpS2 hfrNcX.1.1) hfrNcX.2.1 fun _ Hy my hsty hmy =>
          drop2_err_castB hl hext hfp hfpS1 hfr1 hfr2
            (freshOwnedH_drop_to_borrow hfpS2 (hl.inv_wf hmx) (hl.inv_noDangling hmx)
              (hl.inv_wf hmy) (hl.inv_noDangling hmy) hfrNcX hsty)
            hmy fun H' m' hbr' hm' => hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc)
      refine wcRecInferExtH hext hl hm3 hfpS3
        (fun hm' => hInf hm' hfpS3 hNcIn3 hdNc3 hlcNc ⟨(fun hc => by cases hc),
          fun _ => ⟨⟨nc', T, htrNc, hncT⟩, hncSortB⟩⟩)
        hDrop3Err (fun newTy H4 m4 hfrNew hm4 hnewPost => ?_)
      obtain ⟨newTyE, nc1', newTy', u2, hdNew4, hlcNew, hcohNew, _, htrNc1, htrNew, hnc1T,
        _, hnewSort⟩ := hnewPost
      have hfpS34 := liveFootprint_mono_on hfpS3 hfrNew.1.1
      let S4 := HeapReach H4 (fun p => S3 p ∨ p = newTy)
      have hfpS4 : LiveFootprint H4 S4 :=
        liveFootprint_extend_b (hl.inv_noDangling hm4) hfpS34
          (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdNew4)
      have hS3sub4 : ∀ p, S3 p → S4 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hNewIn4 : S4 newTy := TwoZoneReach.root (Or.inr rfl)
      have hbr24 := borrowStepH_trans hbr3 (borrowStepH_anti hS2sub3 hfrNew.1)
      have hdApp4 := liveExprIn_mono_on hbr24.1 hfpS2.1 hAppIn2 hdAppE
      have hpairAN : TcDefEqPairCastB InBound bud env oc lps v Δ appTyE newTyE appTy' newTy'
          (.sort u) := Or.inl ⟨IsDefEqCastB.refl_r hdeqApp, Or.inl ⟨.sort u2, hnewSort⟩⟩
      refine wcRecIsDefEqExtH hext hl hm4 hfpS4
        (fun hm' => hDefEq hm' hfpS4 (hS3sub4 _ (hS2sub3 _ hAppIn2)) hNewIn4 hdApp4 hdNew4
          hlcApp hlcNew hcohApp hcohNew htrAppE htrNew hpairAN)
        (fun ec H5 m5 hbr5 hm5 => by
          have hfrNew5 := freshOwnedH_comp_borrow hfpS3 hS3sub4 hNewIn4
            (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrNew hbr5
          wcall hext (hl.dec_drop_ok H5 S3 Fr Δ lps k newTy m5 _ hm5
            (liveFootprint_mono_on hfpS3 hfrNew5.1.1) hfrNew5.2.1 fun _ H6 m6 hst6 hm6 =>
            hDrop3Err ec H6 m6 (freshOwnedH_drop_to_borrow hfpS3 (hl.inv_wf hm5)
              (hl.inv_noDangling hm5) (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrNew5 hst6) hm6))
        (fun deq H5 m5 hbr5 hm5 hdeq => ?_)
      cases deq
      · simp only [↓reduceIte]
        have hbr05 := borrowStepH_trans hbr02 (borrowStepH_anti hSsub2
          (borrowStepH_trans hbr24 (borrowStepH_anti (fun _ hp => hS3sub4 _ (hS2sub3 _ hp)) hbr5)))
        have hdE5 := denVOfHC_mono_on hbr05.1 hfp.1 hSe hd
        wcall hext (hl.inc_ok H5 S4 Fr Δ lps k e m5 _ hm5 (liveFootprint_mono_on hfpS4 hbr5.1)
          (denVOfHC_liveObj hdE5) fun H6 m6 hbr6 hfrE hm6 => ?_)
        have hfrE4 : FreshOwnedH H4 H6 S4 e := freshOwnedH_borrow_pre hbr5 hfrE
        have hdE6 := denVOfHC_mono_on
          (borrowStepH_anti (fun _ hp => hS3sub4 _ (hS2sub3 _ (hSsub2 _ hp))) hbr6).1
          (liveFootprint_mono_on hfp hbr05.1).1 hSe hdE5
        exact drop2_keep_castB hl hext hfpS2 hfpS3 hfrNc hfrNew hfrE4 hm6 hdE6
          fun H7 m7 hfrE7 hm7 hdE7 =>
            drop2_keep_castB hl hext hfp hfpS1 hfr1 hfr2 hfrE7 hm7 hdE7
              fun H8 m8 hfrE8 hm8 hdE8 => hQ true e 0#32 H8 m8 hfrE8.1 hm8 fun _ =>
                ⟨hfrE8, e', hdE8, heT⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hfrNew5 := freshOwnedH_comp_borrow hfpS3 hS3sub4 hNewIn4
          (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrNew hbr5
        wcall hext (hl.dec_drop_ok H5 S3 Fr Δ lps k newTy m5 _ hm5
          (liveFootprint_mono_on hfpS3 hfrNew5.1.1) hfrNew5.2.1 fun _ H6 m6 hst6 hm6 => ?_)
        have hbr36 := freshOwnedH_drop_to_borrow hfpS3 (hl.inv_wf hm5) (hl.inv_noDangling hm5)
          (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrNew5 hst6
        have hfrNc6 := freshOwnedH_comp_borrow hfpS2 hS2sub3 hNcIn3
          (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrNc hbr36
        have hdNc6 : denVOfHC InBound bud env oc lkenv lps v H6 Δ nc nc' :=
          ⟨ncE, liveExprIn_mono_on hbr36.1 hfpS3.1 hNcIn3 hdNc3, hlcNc, hcohNc, htrNc⟩
        refine drop2_keep_castB hl hext hfp hfpS1 hfr1 hfr2 hfrNc6 hm6 hdNc6
          fun H8 m8 hfrNc8 hm8 hdNc8 => hQ true nc 0#32 H8 m8 hfrNc8.1 hm8 fun _ =>
            ⟨hfrNc8, nc', hdNc8, ?_⟩
        -- Zero-`type_uniq` 19-rule K-reduction proof!
        have hAppNew : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx appTy' newTy'
            (.sort u) := hdeq rfl
        have hnc1App : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc1' appTy' :=
          .defeq hBu (.symm hAppNew) hnc1T
        have hncEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx nc' nc1' T :=
          hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) htrNc htrNc1
            (hcohNc.top _ _ htrNc htrNc1) hncT
        have hncApp : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' appTy' :=
          IsDefEqCastB.refl_r (hmE.metaCast.defeq_cast (.symm hncEq) hnc1App)
        have htrAppSp : TrExprS env lkenv lps Δ
            (lkMkAppSpine (.const indV.toConstantVal.name us) argsA) appTy' := by
          rw [← hhdEq, ← hspA]; exact htrAppE
        obtain ⟨_, argVs, _, htrHd, _, happEq⟩ :=
          UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv htrAppSp
        cases htrHd with
        | const hls =>
          obtain ⟨_, _, hKprop⟩ := hr.k_target_rule hfindInd hdp hdefs hkDef
          have hAppProp : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx appTy'
              (.sort .zero) := happEq ▸ (hKprop hls hBu (happEq ▸ IsDefEqCastB.refl_r hdeqApp)).2.1
          exact hmE.metaCast.defeq_cast (.proofIrrel hAppProp heAppTy hncApp) heT

/-- Field 11 (`Sort 0..8` unconditionally sound, **0** `hSortBound`!): uses `SF-C2`'s `.sort`
fast-path callees (`TcCalleeLkInferSortH` / `WhnfSort` / `WhnfCoreSort`) + `TcCalleeLkIsDefEqTriH`
so `e = Sort 7` returns `e` cleanly without needing `InBound (7 + 2)`! -/
theorem to_cnstr_when_K_castB_sortSafe_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv np e flags e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hkTgt : IsKTargetInEnv env lkenv H iv np)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hMkNull : ∀ {H0 S0 Fr0 iv' ty np' ty' w m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 ty → IsKTargetInEnv env lkenv H0 iv' np' →
      HeadIsIndValH H0 ty iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ ty ty' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
      (∀ ok hv nc err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 nc ∧
          ∃ ncE nc' T,
            LiveExprIn H1 nc ncE ∧ lkExprLC ncE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
            TrExprS env lkenv lps Δ ncE nc' ∧
            (∀ uE, lkStripMData ncE ≠ .sort uE) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
            (∀ x' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' ty' →
              InBound (w'.eval v) →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' nc' ty')) →
        Q' (ok, hv, nc, err, ()) m'') →
      Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (rt, tc, iv', ty, np', ()) m' Q'
        (fun _ _ _ _ => False))
    (hInf : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hInfS : TcCalleeLkInferSortH Frame lps tc invH Γc k Δ)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfS : TcCalleeLkWhnfSortH Frame lps tc invH Γc k Δ)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfCS : TcCalleeLkWhnfCoreSortH Frame lps tc invH Γc k Δ)
    (hDefEq : TcCalleeLkIsDefEqTriH Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcToCnstrWhenKSpec Γc (rt, tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hs : ∃ uE u', lkStripMData hd.choose = .sort uE ∧ lkLevelToVLevel lps uE = some u'
  · obtain ⟨uE, u', hstrip, hlvl⟩ := hs
    obtain ⟨indV, _, _, hiv, _⟩ := hkTgt
    exact rec_infer_whnf_sort_ret_orig hl hext hm hfp hSiv hSe hiv hd.choose_spec.1 hd heT
      hstrip hlvl hInfS hWhnfS hWhnfCS hQ
  · exact to_cnstr_when_K_typed_castB hmE hr hl hext hm hfp hSiv hSe hkTgt hd heT
      ⟨(fun hc => by cases hc), fun _ => ⟨⟨e', A, hd.choose_spec.2.2.2, heT⟩,
        fun uE u' h1 h2 => False.elim (hs ⟨uE, u', h1, h2⟩)⟩⟩
      (fun hm' hfp' hSiv' hSty' hk' hhd' hd' hBw' hT' hQ' =>
        hMkNull hm' hfp' hSiv' hSty' hk' hhd' hd' hBw' hT' fun ok hv nc err H1 m'' hbr hm1 hres =>
          hQ' ok hv nc err H1 m'' hbr hm1 fun h1 h2 =>
            let ⟨hfr, ncE, nc', T, hdNc, hlc, hcoh, htr, hne, hT, hK⟩ := hres h1 h2
            ⟨hfr, ncE, nc', T, hdNc, hlc, hcoh, htr, fun uE _ hs' _ => False.elim (hne uE hs'),
              hT, hK⟩)
      hInf hWhnf hWhnfC hDefEq hQ

/-- Field 11 matching `UnivTcFullCicCic2.TcLowerDeepInvH.to_cnstr_when_K_realizes` verbatim
under `hSortBound` (`trivial` when `InBound := fun _ => True`) and `LkIsDefEqRet012H` (`cWrapExpB`).
-/
theorem to_cnstr_when_K_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    (hSortBound : ∀ {H0 Fr0 Δ0 lps0 k0 m0 p eE uE u'}, invH H0 Fr0 Δ0 lps0 k0 m0 →
      LiveExprIn H0 p eE → lkStripMData eE = .sort uE → lkLevelToVLevel lps0 uE = some u' →
      InBound (u'.eval v + 2))
    (hRet012 : LkIsDefEqRet012H tc Γc)
    {H S Fr k Δ lps iv np e flags e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hkTgt : IsKTargetInEnv env lkenv H iv np)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hMkNull : ∀ {H0 S0 Fr0 iv' ty np' ty' w m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 ty → IsKTargetInEnv env lkenv H0 iv' np' →
      HeadIsIndValH H0 ty iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ ty ty' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
      (∀ ok hv nc err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 nc ∧
          ∃ ncE nc' T,
            LiveExprIn H1 nc ncE ∧ lkExprLC ncE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
            TrExprS env lkenv lps Δ ncE nc' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
            (∀ x' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' ty' →
              InBound (w'.eval v) →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' nc' ty')) →
        Q' (ok, hv, nc, err, ()) m'') →
      Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (rt, tc, iv', ty, np', ()) m' Q'
        (fun _ _ _ _ => False))
    (hInf : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hDefEq : TcCalleeLkIsDefEqH Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcToCnstrWhenKSpec Γc (rt, tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False) :=
  to_cnstr_when_K_typed_castB hmE hr hl hext hm hfp hSiv hSe hkTgt hd heT
    ⟨(fun hc => by cases hc), fun _ => ⟨⟨e', A, hd.choose_spec.2.2.2, heT⟩,
      fun _ _ h1 h2 => hSortBound hm hd.choose_spec.1 h1 h2⟩⟩
    (fun hm' hfp' hSiv' hSty' hk' hhd' hd' hBw' hT' hQ' =>
      hMkNull hm' hfp' hSiv' hSty' hk' hhd' hd' hBw' hT' fun ok hv nc err H1 m'' hbr hm1 hres =>
        hQ' ok hv nc err H1 m'' hbr hm1 fun h1 h2 =>
          let ⟨hfr, ncE, nc', T, hdNc, hlc, hcoh, htr, hT, hK⟩ := hres h1 h2
          ⟨hfr, ncE, nc', T, hdNc, hlc, hcoh, htr,
            fun _ _ hs1 hs2 => hSortBound hm1 hdNc hs1 hs2, hT, hK⟩)
    hInf hWhnf hWhnfC
      (tcCalleeLkIsDefEqTriH_of_ret012 (Frame := Frame) (invH := invH) hDefEq hRet012) hQ

/-! ## 4. Field 12: `to_cnstr_when_structure_castB_{sortSafe_,}wp` -/

private theorem to_cnstr_when_structure_core_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv e flags e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hIv : IsIndValInEnv lkenv H iv)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hSortOpt : (∀ uE u', lkStripMData hd.choose = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)) ∨
      (TcCalleeLkInferSortH Frame lps tc invH Γc k Δ ∧
       TcCalleeLkWhnfSortH Frame lps tc invH Γc k Δ ∧
       TcCalleeLkWhnfCoreSortH Frame lps tc invH Γc k Δ))
    (hEta : ∀ {H0 S0 Fr0 iv' eTy x eTy' x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 eTy → S0 x → IsEtaStructInEnv env lkenv H0 iv' →
      HeadIsIndValH H0 eTy iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ eTy eTy' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' eTy' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_expand_eta_struct" t5 tExpE (rt, tc, iv', eTy, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hInf : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcToCnstrWhenStructureSpec Γc (rt, tc, iv, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨indV, hiv, hfindIv⟩ := hIv
  have ⟨hdE, hlcE, hcohE, htrE⟩ := hd.choose_spec
  let eE := hd.choose
  have hRetE : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      cInc Γc e (fun m'' => Q (true, e, 0#32, ()) m'') m' := fun H' m' hbr' hm' => by
    have hdE' := denVOfHC_mono_on hbr'.1 hfp.1 hSe hd
    wcall hext (hl.inc_ok H' S Fr Δ lps k e m' _ hm' (liveFootprint_mono_on hfp hbr'.1)
      (denVOfHC_liveObj hdE') fun H'' m'' hbrInc hfrE hm'' => ?_)
    have hfrFinal := freshOwnedH_borrow_pre hbr' hfrE
    exact hQ true e 0#32 H'' m'' hfrFinal.1 hm'' fun _ =>
      ⟨hfrFinal, e', denVOfHC_mono_on hfrFinal.1.1 hfp.1 hSe hd, heT⟩
  dsimp only [leanTcToCnstrWhenStructureSpec]
  wcall hext (hl.inductValHasEta_ok H Fr Δ lps k iv indV m _ hm hiv fun heta hhasEta => ?_)
  dsimp only; by_cases hhe : heta = 0#32
  · rw [ite_eq_left hhe]; exact hRetE H m (borrowStepH_refl_b S H) hm
  · rw [ite_eq_right hhe]
    obtain ⟨decl, df, hdefs, hEtaDef⟩ := hr.ind_has_eta hfindIv (hhasEta hhe)
    wcall hext (hl.isCtorApp_ok H S Fr Δ lps k e eE m _ hm hfp hdE
      fun ica H1 m1 hbr1 hm1 => ?_); dsimp only
    by_cases hica : ica ≠ 0#32
    · rw [ite_eq_left hica]; exact hRetE H1 m1 hbr1 hm1
    · rw [ite_eq_right hica]
      have hfp1 := liveFootprint_mono_on hfp hbr1.1
      have hdE1 := liveExprIn_mono_on hbr1.1 hfp.1 hSe hdE
      have hdV1 := denVOfHC_mono_on hbr1.1 hfp.1 hSe hd
      have hiv1 : UnivTcWhnfDeepWpBase.LiveInductValIn H1 iv indV :=
        UnivTcWhnfDeepWpBase.liveInductValIn_mono_on hbr1.1 hfp.1 hSiv hiv
      have hQ1 : ∀ ok r err H' m', BorrowStepH S H1 H' → invH H' Fr Δ lps k m' →
          (ok = true → FreshOwnedH H1 H' S r ∧
            ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
          Q (ok, r, err, ()) m' := fun ok r err H' m' hbr' hm' hres =>
        hQ ok r err H' m' (borrowStepH_trans hbr1 hbr') hm' fun hok =>
          let ⟨hfr, r', hdr', hdeq'⟩ := hres hok; ⟨freshOwnedH_borrow_pre hbr1 hfr, r', hdr', hdeq'⟩
      have hTyped : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
          recInferExt Γc rt tc e (fun ec m' => Q (false, 0#64, ec, ()) m') (fun eTy0 =>
            recWhnfMajor Γc rt tc eTy0 flags
              (fun ec => cDec Γc rt eTy0 (fun m' => Q (false, 0#64, ec, ()) m'))
              (fun eType => recStructAfterEType Γc rt tc iv e eTy0 eType Q)) m1 := fun hpreE => by
        refine wcRecInferExtH hext hl hm1 hfp1 (fun hm' => hInf hm' hfp1 hSe hdE1 hlcE hpreE)
          (fun ec H2 m2 hbr2 hm2 => hQ1 false 0#64 ec H2 m2 hbr2 hm2 fun hc => by cases hc)
          (fun eTy0 H2 m2 hfr1 hm2 hty0Post => ?_)
        obtain ⟨eTy0E, e1', eTy0', u, hdETy0, hlcETy0, hcohETy0, _, htrE1, htrETy0, he1T, hBu,
          heTy0Sort⟩ := hty0Post
        have heEq1 := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ)
          htrE htrE1 (hcohE.top _ _ htrE htrE1) heT
        have heETy0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eTy0' :=
          IsDefEqCastB.refl_r (hmE.metaCast.defeq_cast (.symm heEq1) he1T)
        have hfp2 := liveFootprint_mono_on hfp1 hfr1.1.1
        let S1 := HeapReach H2 (fun p => S p ∨ p = eTy0)
        have hfpS1 : LiveFootprint H2 S1 :=
          liveFootprint_extend_b (hl.inv_noDangling hm2) hfp2
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdETy0)
        have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have heTy0In1 : S1 eTy0 := TwoZoneReach.root (Or.inr rfl)
        refine wcRecWhnfMajorH hext hl hm2 hfpS1
          (fun hm' => hWhnf hm' hfpS1 heTy0In1
            ⟨eTy0E, hdETy0, hlcETy0, hcohETy0, htrETy0⟩ heTy0Sort)
          (fun hm' => hWhnfC hm' hfpS1 heTy0In1
            ⟨eTy0E, hdETy0, hlcETy0, hcohETy0, htrETy0⟩ heTy0Sort)
          (fun ec H3 m3 hbr3 hm3 => by
            have hfr1' := freshOwnedH_comp_borrow hfp1 hSsub1 heTy0In1
              (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr1 hbr3
            wcall hext (hl.dec_drop_ok H3 S Fr Δ lps k eTy0 m3 _ hm3
              (liveFootprint_mono_on hfp1 hfr1'.1.1) hfr1'.2.1 fun _ H4 m4 hst4 hm4 =>
              hQ1 false 0#64 ec H4 m4
                (freshOwnedH_drop_to_borrow hfp1 (hl.inv_wf hm3) (hl.inv_noDangling hm3)
                  (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr1' hst4)
                hm4 fun hc => by cases hc))
          (fun eType eType' H3 m3 hfr2 hm3 hdEType hdeqEType => ?_)
        obtain ⟨eTypeE, hdETypeE, hlcEType, hcohEType, htrETypeE⟩ := hdEType
        have hbr13 := borrowStepH_trans hfr1.1 (borrowStepH_anti hSsub1 hfr2.1)
        have hfpS13 := liveFootprint_mono_on hfpS1 hfr2.1.1
        let S2 := HeapReach H3 (fun p => S1 p ∨ p = eType)
        have hfpS2 : LiveFootprint H3 S2 :=
          liveFootprint_extend_b (hl.inv_noDangling hm3) hfpS13
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdETypeE)
        have hSsub2 : ∀ p, S p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl (hSsub1 _ hp))
        have hETypeIn2 : S2 eType := TwoZoneReach.root (Or.inr rfl)
        have hiv3 : UnivTcWhnfDeepWpBase.LiveInductValIn H3 iv indV :=
          UnivTcWhnfDeepWpBase.liveInductValIn_mono_on hbr13.1 hfp1.1 hSiv hiv1
        have hEta3 : IsEtaStructInEnv env lkenv H3 iv :=
          ⟨indV, decl, df, hiv3, hfindIv, hdefs, hEtaDef⟩
        have heEType : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eType' :=
          .defeq hBu hdeqEType heETy0
        dsimp only [recStructAfterEType]
        wcall hext (hl.getAppFn_ok H3 Fr Δ lps k eType eTypeE m3 _ hm3 hdETypeE fun fn hfn => ?_)
        rcases hfn with ⟨hdF, argsF, hspF, hdFn, _, _⟩
        refine wcRecIsInductConstH hext hl hm3 hiv3 hdFn
          (retOrig_after2_castB hl hext hfp1 hSe hdV1 heT hfpS1 hfr1 hfr2 hfpS2
            (borrowStepH_refl_b S2 H3) hm3 hQ1)
          fun us hhdEq => ?_
        have hHeadInd : HeadIsIndValH H3 eType iv :=
          ⟨indV, hiv3, us, argsF, by
            dsimp only [lkMkAppSpine] at hspF; rw [← hhdEq, ← hspF]; exact hdETypeE⟩
        refine cCall_intro (hEta hm3 hfpS2 (hSsub2 iv hSiv) hETypeIn2 (hSsub2 e hSe) hEta3 hHeadInd
          ⟨eTypeE, hdETypeE, hlcEType, hcohEType, htrETypeE⟩
          (denVOfHC_mono_on hbr13.1 hfp1.1 hSe hdV1) heEType heT
          fun ok r err H4 m4 hbr4 hm4 hrOk => ?_)
        cases ok
        · exact drop2_err_castB hl hext hfp1 hfpS1 hfr1 hfr2 hbr4 hm4 fun H' m' hbr' hm' =>
            hQ1 false r err H' m' hbr' hm' fun hc => by cases hc
        · obtain ⟨hfrR, r', hdr4, hdeqR⟩ := hrOk rfl
          exact drop2_keep_castB hl hext hfp1 hfpS1 hfr1 hfr2 hfrR hm4 hdr4
            fun H' m' hfrR' hm' hdr' => hQ1 true r err H' m' hfrR'.1 hm' fun _ =>
              ⟨hfrR', r', hdr', hdeqR⟩
      rcases hSortOpt with hSB | ⟨hInfS, hWhnfS, hWhnfCS⟩
      · exact hTyped ⟨(fun hc => by cases hc), fun _ => ⟨⟨e', A, htrE, heT⟩, hSB⟩⟩
      · by_cases hs : ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
        · obtain ⟨uE, u', hstrip, hlvl⟩ := hs
          exact rec_infer_whnf_sort_ret_orig hl hext hm1 hfp1 hSiv hSe hiv1 hdE1 hdV1 heT
            hstrip hlvl hInfS hWhnfS hWhnfCS hQ1
        · exact hTyped ⟨(fun hc => by cases hc), fun _ => ⟨⟨e', A, htrE, heT⟩,
            fun uE u' h1 h2 => False.elim (hs ⟨uE, u', h1, h2⟩)⟩⟩

/-- Field 12 (`Sort 0..8` unconditionally sound, **0** `hSortBound`!): handles `e = Sort 7` cleanly
via `SF-C2`'s `.sort` fast-path callees (`TcCalleeLkInferSortH` / `WhnfSort` / `WhnfCoreSort`)! -/
theorem to_cnstr_when_structure_castB_sortSafe_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv e flags e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hIv : IsIndValInEnv lkenv H iv)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hEta : ∀ {H0 S0 Fr0 iv' eTy x eTy' x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 eTy → S0 x → IsEtaStructInEnv env lkenv H0 iv' →
      HeadIsIndValH H0 eTy iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ eTy eTy' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' eTy' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_expand_eta_struct" t5 tExpE (rt, tc, iv', eTy, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hInf : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hInfS : TcCalleeLkInferSortH Frame lps tc invH Γc k Δ)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfS : TcCalleeLkWhnfSortH Frame lps tc invH Γc k Δ)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfCS : TcCalleeLkWhnfCoreSortH Frame lps tc invH Γc k Δ)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcToCnstrWhenStructureSpec Γc (rt, tc, iv, e, flags, ()) m Q (fun _ _ _ _ => False) :=
  to_cnstr_when_structure_core_castB hmE hr hl hext hm hfp hSiv hSe hIv hd heT
    (Or.inr ⟨hInfS, hWhnfS, hWhnfCS⟩) hEta hInf hWhnf hWhnfC hQ

/-- Field 12 matching `UnivTcFullCicCic2.TcLowerDeepInvH.to_cnstr_when_structure_realizes`
verbatim under `hSortBound` (`trivial` when `InBound := fun _ => True`). -/
theorem to_cnstr_when_structure_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv e flags e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hIv : IsIndValInEnv lkenv H iv)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hSortBound : ∀ {uE u'}, lkStripMData hd.choose = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2))
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hEta : ∀ {H0 S0 Fr0 iv' eTy x eTy' x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 eTy → S0 x → IsEtaStructInEnv env lkenv H0 iv' →
      HeadIsIndValH H0 eTy iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ eTy eTy' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' eTy' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_expand_eta_struct" t5 tExpE (rt, tc, iv', eTy, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hInf : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcToCnstrWhenStructureSpec Γc (rt, tc, iv, e, flags, ()) m Q (fun _ _ _ _ => False) :=
  to_cnstr_when_structure_core_castB hmE hr hl hext hm hfp hSiv hSe hIv hd heT
    (Or.inl fun _ _ h1 h2 => hSortBound h1 h2) hEta hInf hWhnf hWhnfC hQ

/-! ## 5. Field 13: `induct_rec_castB_wp` (`leanTcInductiveReduceRecSpec`) -/

private theorem induct_rec_after_rhs_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 Hmaj HK : LkHeapMap} {S : BitVec 64 → Prop} {Fr Fr1 Fr2 k Δ lps}
    {recVal recData recSz majData majSz majorIdx ruleNf major rhsRaw}
    {e' A Tmaj : VExpr} {mK} {Q : Post tExpOE}
    {recNmN : LkName} {recUs : List LkLevel} {recUs' : List VLevel}
    {rv : LkRecursorVal} {iv : LkInductiveVal} {ruleV : LkRecursorRule}
    {recArgEs majArgEs : List LkExpr} {recPtrs majPtrs : List (BitVec 64)}
    {recArgVs majArgVs : List VExpr} {majUs' : List VLevel}
    (_hfp0 : LiveFootprint H0 S) (hbufR : hl.VecBuf Fr recData recPtrs Fr1)
    (hbufM : hl.VecBuf Fr1 majData majPtrs Fr2)
    (hrecFind : lkenv.find? recNmN = some (.recInfo rv))
    (hindFind : lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv))
    (hruleMem : ruleV ∈ rv.rules) (hlenUsEq : recUs.length = rv.toConstantVal.levelParams.length)
    (hrecLs : lkLevelsToVLevels lps recUs = some recUs')
    (hszRLt : recSz.toNat < 2 ^ 61) (hlenRE : recArgEs.length = recSz.toNat)
    (hlenRP : recPtrs.length = recSz.toNat) (hlenRV : recArgVs.length = recArgEs.length)
    (hlenME : majArgEs.length = majSz.toNat) (hlenMP : majPtrs.length = majSz.toNat)
    (hlenMV : majArgVs.length = majArgEs.length)
    (hdzM : majData = 0#64 → majSz = 0#64)
    (hlcRecArgs : ∀ (i : Nat) (hi : i < recArgEs.length), lkExprLC recArgEs[i])
    (hcohRecArgs : ∀ (i : Nat) (hi : i < recArgEs.length),
      TrExprCohSub InBound bud env oc lkenv lps v Δ recArgEs[i])
    (htrRecArgs : ∀ (i : Nat) (hi : i < recArgEs.length),
      TrExprS env lkenv lps Δ recArgEs[i] (recArgVs[i]'(hlenRV.symm ▸ hi)))
    (hlcMajArgs : ∀ (i : Nat) (hi : i < majArgEs.length), lkExprLC majArgEs[i])
    (hcohMajArgs : ∀ (i : Nat) (hi : i < majArgEs.length),
      TrExprCohSub InBound bud env oc lkenv lps v Δ majArgEs[i])
    (htrMajArgs : ∀ (i : Nat) (hi : i < majArgEs.length),
      TrExprS env lkenv lps Δ majArgEs[i] (majArgVs[i]'(hlenMV.symm ▸ hi)))
    (heEq : e' = VExpr.apps (.const (lkNameToVName recNmN) recUs') recArgVs)
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hmajIdxEq : majorIdx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (hmajLt : majorIdx.toNat < recSz.toNat) (hrecDataNe : recData ≠ 0#64)
    (hmajV : majorIdx.toNat < recArgVs.length)
    (hnfLe : ruleNf.toNat ≤ majSz.toNat) (hnfEq : ruleNf.toNat = ruleV.nfields)
    (hdeqMaj : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (recArgVs[majorIdx.toNat]'hmajV)
      (VExpr.apps (.const (lkNameToVName ruleV.ctor) majUs') majArgVs) Tmaj)
    (_hfrMaj : FreshOwnedH H0 Hmaj S major)
    (hfpSmaj : LiveFootprint Hmaj (HeapReach Hmaj (fun p => S p ∨ p = major)))
    (hfrRhs : FreshOwnedH Hmaj HK (HeapReach Hmaj (fun p => S p ∨ p = major)) rhsRaw)
    (hFreeAll : ∀ (ok hv : Bool) (r : BitVec 64) (ec : BitVec 32) H' m',
      BorrowStepH (HeapReach Hmaj (fun p => S p ∨ p = major)) Hmaj H' →
      invH H' Fr2 Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH Hmaj H' (HeapReach Hmaj (fun p => S p ∨ p = major)) r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, majData, ())
        (cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
          (fun m'' => Q (ok, hv, r, ec, ()) m''))) m')
    (hrvK : UnivTcWhnfDeepWpBase.LiveRecValIn HK recVal rv)
    (hdRhsK : LiveExprIn HK rhsRaw
      (ruleV.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs))
    (hdenRecK : ∀ (i : Nat) (hi : i < recArgEs.length),
      LiveExprIn HK (recPtrs[i]'(hlenRP.trans hlenRE.symm ▸ hi)) recArgEs[i] ∧
      S (recPtrs[i]'(hlenRP.trans hlenRE.symm ▸ hi)))
    (hdenMajK : ∀ (i : Nat) (hi : i < majArgEs.length),
      LiveExprIn HK (majPtrs[i]'(hlenMP.trans hlenME.symm ▸ hi)) majArgEs[i] ∧
      HeapReach Hmaj (fun p => S p ∨ p = major) (majPtrs[i]'(hlenMP.trans hlenME.symm ▸ hi)))
    (hmK : invH HK Fr2 Δ lps k mK) :
    recIndAfterRhs Γc rt tc recVal recData recSz majorIdx major majData majSz ruleNf
      rhsRaw Q mK := by
  let Smaj := HeapReach Hmaj (fun p => S p ∨ p = major)
  have hSsubM : ∀ p, S p → Smaj p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hfpSmajK := liveFootprint_mono_on hfpSmaj hfrRhs.1.1
  dsimp only [recIndAfterRhs]
  wcall hext (hl.recValNparams_ok HK Fr2 Δ lps k recVal rv mK _ hmK hrvK fun npR hnpR => ?_)
  wcall hext (hl.natToU64Sat_ok HK Fr2 Δ lps k npR rv.numParams mK _ hmK hnpR fun np hnpSat => ?_)
  wcall hext (hl.recValNmotives_ok HK Fr2 Δ lps k recVal rv mK _ hmK hrvK fun nmR hnmR => ?_)
  wcall hext (hl.natToU64Sat_ok HK Fr2 Δ lps k nmR rv.numMotives mK _ hmK hnmR fun nm hnmSat => ?_)
  wcall hext (hl.recValNminors_ok HK Fr2 Δ lps k recVal rv mK _ hmK hrvK fun nmiR hnmiR => ?_)
  wcall hext (hl.natToU64Sat_ok HK Fr2 Δ lps k nmiR rv.numMinors mK _ hmK hnmiR
    fun nmi hnmiSat => ?_)
  have hnpEq : np.toNat = rv.numParams := hnpSat.2 (by omega)
  have hnmEq : nm.toNat = rv.numMotives := hnmSat.2 (by omega)
  have hnmiEq : nmi.toNat = rv.numMinors := hnmiSat.2 (by omega)
  have hpmmEq : (np + nm + nmi).toNat = rv.numParams + rv.numMotives + rv.numMinors := by
    have h12 : (np + nm).toNat = np.toNat + nm.toNat :=
      UnivTcWhnfDeepWpBase.bv64_add_toNat np nm (by omega)
    rw [UnivTcWhnfDeepWpBase.bv64_add_toNat (np + nm) nmi (by omega), h12, hnpEq, hnmEq, hnmiEq]
  obtain ⟨Fr1', Fr2', _, hbufRsw, hmKsw, hswBack⟩ :=
    hl.vecBuf_swap hbufR hbufM hrecDataNe HK Δ lps k mK hmK
  wcall hext (hl.mkAppSlice_ok HK Smaj Fr1' Fr2' Δ lps k rhsRaw
    (ruleV.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs)
    recData recPtrs recArgEs 0#64 (np + nm + nmi) mK _ hbufRsw hmKsw hfpSmajK
    (fun hd0 => absurd hd0 hrecDataNe) hdRhsK hfrRhs.2.1 (hlenRP.trans hlenRE.symm)
    (fun i hi => (hdenRecK i hi).1) (by simp [hpmmEq]; omega) fun r1 H1 m1 hc1 hm1sw hr1 => ?_)
  have hm1 := hswBack H1 m1 hm1sw
  have ⟨hbrM1, hfr1C⟩ := consumingStep1H_comp_fresh hfpSmaj (hl.inv_wf hm1)
    (hl.inv_noDangling hm1) hfrRhs hc1
  dsimp only; by_cases hr1Z : r1 = 0#64
  · rw [ite_eq_left hr1Z]
    refine wcFailH hext hl hm1 (liveFootprint_mono_on hfpSmaj hbrM1.1)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hbr2 hm2 => ?_
    wcall hext (hl.dec_one_ok H2 Fr2 Δ lps k m2 _ hm2 fun _ m3 hm3 =>
      hFreeAll false false 0#64 ec H2 m3 (borrowStepH_trans hbrM1 hbr2) hm3
        fun hc => by cases hc)
  · rw [ite_eq_right hr1Z]
    have hfr1 := hfr1C hr1Z
    have hdR1 := hr1 hr1Z
    wcall hext (hl.dec_one_ok H1 Fr2 Δ lps k m1 _ hm1 fun _ m2 hm2 => ?_)
    have hstart2 : (majSz - ruleNf).toNat = majArgEs.length - ruleV.nfields := by
      rw [UnivTcWhnfDeepWpBase.bv64_sub_toNat majSz ruleNf hnfLe, hlenME, hnfEq]
    wcall hext (hl.mkAppSlice_ok H1 Smaj Fr1 Fr2 Δ lps k r1 _ majData majPtrs
      majArgEs (majSz - ruleNf) ruleNf m2 _ hbufM hm2 (liveFootprint_mono_on hfpSmaj hbrM1.1)
      (fun hd0 => List.eq_nil_of_length_eq_zero (by rw [hlenME, hdzM hd0]; rfl))
      hdR1 hfr1.2.1 (hlenMP.trans hlenME.symm)
      (fun i hi => liveExprIn_mono_on hc1.1 hfpSmajK.1 (hdenMajK i hi).2 (hdenMajK i hi).1)
      (by rw [hstart2, hnfEq]; omega) fun r2 H2 m3 hc2 hm3 hr2 => ?_)
    have ⟨hbrM2, hfr2C⟩ := consumingStep1H_comp_fresh hfpSmaj (hl.inv_wf hm3)
      (hl.inv_noDangling hm3) hfr1 hc2
    dsimp only; by_cases hr2Z : r2 = 0#64
    · rw [ite_eq_left hr2Z]
      refine wcFailH hext hl hm3 (liveFootprint_mono_on hfpSmaj hbrM2.1)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m4 hbr3 hm4 => ?_
      wcall hext (hl.dec_one_ok H3 Fr2 Δ lps k m4 _ hm4 fun _ m5 hm5 =>
        hFreeAll false false 0#64 ec H3 m5 (borrowStepH_trans hbrM2 hbr3) hm5
          fun hc => by cases hc)
    · rw [ite_eq_right hr2Z]
      have hfr2 := hfr2C hr2Z
      have hdR2 := hr2 hr2Z
      wcall hext (hl.dec_one_ok H2 Fr2 Δ lps k m3 _ hm3 fun _ m4 hm4 => ?_)
      have hmajV' : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length :=
        hmajIdxEq ▸ hmajV
      have hdeqMaj' : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmajV')
          (VExpr.apps (.const (lkNameToVName ruleV.ctor) majUs') majArgVs) Tmaj := by
        simpa only [hmajIdxEq] using hdeqMaj
      obtain ⟨rhs', htrRhs', hIota⟩ := hr.induct_iota_sound hrecFind hindFind hruleMem hlenUsEq
        hrecLs hmajV' (by omega) (heEq ▸ heT) hdeqMaj'
      let r1E := lkMkAppSpine (ruleV.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs)
        ((recArgEs.drop 0).take (np + nm + nmi).toNat)
      let r2E := lkMkAppSpine r1E ((majArgEs.drop (majSz - ruleNf).toNat).take ruleNf.toNat)
      have hlcRhs := lkExprLC_instantiateLParamsPure rv.toConstantVal.levelParams recUs
        (hr.rec_rule_rhs_lc hrecFind hruleMem)
      have hcohRhs : TrExprCohSub InBound bud env oc lkenv lps v Δ
          (ruleV.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) :=
        trExprCohSub_of_noProj (lkExprNoProj_instantiateLParamsPure _ _
          (hr.rec_rule_rhs_noProj hrecFind hruleMem))
      have hlcR1 : lkExprLC r1E := lkExprLC_mkAppSpine hlcRhs fun i hi => by
        simp only [List.drop_zero, List.getElem_take]
        exact hlcRecArgs i (by simp at hi; omega)
      have hcohR1 : TrExprCohSub InBound bud env oc lkenv lps v Δ r1E :=
        trExprCohSub_mkAppSpine hcohRhs fun i hi => by
          simp only [List.drop_zero, List.getElem_take]
          exact hcohRecArgs i (by simp at hi; omega)
      have hlcR2 : lkExprLC r2E := lkExprLC_mkAppSpine hlcR1 fun i hi => by
        simp only [List.getElem_take, List.getElem_drop]
        exact hlcMajArgs _ (by simp at hi; omega)
      have hcohR2 : TrExprCohSub InBound bud env oc lkenv lps v Δ r2E :=
        trExprCohSub_mkAppSpine hcohR1 fun i hi => by
          simp only [List.getElem_take, List.getElem_drop]
          exact hcohMajArgs _ (by simp at hi; omega)
      have htrR1 : TrExprS env lkenv lps Δ r1E
          (VExpr.apps rhs' (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors))) := by
        simpa only [r1E, hpmmEq, List.drop_zero] using
          UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_slice hlenRV 0 (np + nm + nmi).toNat
            htrRhs' htrRecArgs
      have htrR2 : TrExprS env lkenv lps Δ r2E
          (VExpr.apps rhs' (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
            majArgVs.drop (majArgVs.length - ruleV.nfields))) := by
        rw [VExpr.apps_append]
        have htk : (majArgVs.drop (majSz - ruleNf).toNat).take ruleNf.toNat =
            majArgVs.drop (majArgVs.length - ruleV.nfields) := by
          rw [hstart2, hlenMV, hnfEq, List.take_of_length_le (by simp [hlenMV]; omega)]
        rw [← htk]
        exact UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_slice hlenMV (majSz - ruleNf).toNat
          ruleNf.toNat htrR1 htrMajArgs
      by_cases hextra : (majorIdx + 1#64).ult recSz = true
      · rw [ite_eq_left hextra]
        have hm1Eq : (majorIdx + 1#64).toNat = majorIdx.toNat + 1 :=
          UnivTcWhnfDeepWpBase.bv64_add_toNat majorIdx 1#64 (by simp; omega)
        have hm1Lt : majorIdx.toNat + 1 < recSz.toNat := by
          have := (UnivTcWhnfDeepWpBase.bv64_ult_iff (majorIdx + 1#64) recSz).mp hextra
          rwa [hm1Eq] at this
        have hsub1 : (recSz - majorIdx).toNat = recSz.toNat - majorIdx.toNat :=
          UnivTcWhnfDeepWpBase.bv64_sub_toNat recSz majorIdx (Nat.le_of_lt hmajLt)
        have hremEq : (recSz - majorIdx - 1#64).toNat = recSz.toNat - majorIdx.toNat - 1 := by
          rw [UnivTcWhnfDeepWpBase.bv64_sub_toNat (recSz - majorIdx) 1#64
            (by simp [hsub1]; omega), hsub1]; rfl
        obtain ⟨Fr1'', Fr2'', _, hbufRsw2, hm4sw, hswBack2⟩ :=
          hl.vecBuf_swap hbufR hbufM hrecDataNe H2 Δ lps k m4 hm4
        wcall hext (hl.mkAppSlice_ok H2 Smaj Fr1'' Fr2'' Δ lps k r2 r2E recData recPtrs
          recArgEs (majorIdx + 1#64) (recSz - majorIdx - 1#64) m4 _ hbufRsw2 hm4sw
          (liveFootprint_mono_on hfpSmaj hbrM2.1) (fun hd0 => absurd hd0 hrecDataNe) hdR2 hfr2.2.1
          (hlenRP.trans hlenRE.symm)
          (fun i hi => liveExprIn_mono_on (LkHeapLeOn.trans hc1.1 hc2.1) hfpSmajK.1
            (hSsubM _ (hdenRecK i hi).2) (hdenRecK i hi).1)
          (by rw [hm1Eq, hremEq, hlenRE]; omega) fun r3 H3 m5 hc3 hm5sw hr3 => ?_)
        have hm5 := hswBack2 H3 m5 hm5sw
        have ⟨hbrM3, hfr3C⟩ := consumingStep1H_comp_fresh hfpSmaj (hl.inv_wf hm5)
          (hl.inv_noDangling hm5) hfr2 hc3
        dsimp only; by_cases hr3Z : r3 = 0#64
        · rw [ite_eq_left hr3Z]
          refine wcFailH hext hl hm5 (liveFootprint_mono_on hfpSmaj hbrM3.1)
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H4 m6 hbr4 hm6 => ?_
          wcall hext (hl.dec_one_ok H4 Fr2 Δ lps k m6 _ hm6 fun _ m7 hm7 =>
            hFreeAll false false 0#64 ec H4 m7 (borrowStepH_trans hbrM3 hbr4) hm7
              fun hc => by cases hc)
        · rw [ite_eq_right hr3Z]
          have hfr3 := hfr3C hr3Z
          have hdR3 := hr3 hr3Z
          wcall hext (hl.dec_one_ok H3 Fr2 Δ lps k m5 _ hm5 fun _ m6 hm6 => ?_)
          refine hFreeAll true true r3 0#32 H3 m6 hfr3.1 hm6 fun _ _ => ⟨hfr3, ?_⟩
          have htk3 : (recArgVs.drop (majorIdx + 1#64).toNat).take
              (recSz - majorIdx - 1#64).toNat =
              recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by
            rw [hm1Eq, hmajIdxEq, hremEq,
              List.take_of_length_le (by simp [hlenRV, hlenRE, hmajIdxEq]; omega)]
          have hlcR3 : lkExprLC (lkMkAppSpine r2E
              ((recArgEs.drop (majorIdx + 1#64).toNat).take (recSz - majorIdx - 1#64).toNat)) :=
            lkExprLC_mkAppSpine hlcR2 fun i hi => by
              simp only [List.getElem_take, List.getElem_drop]
              exact hlcRecArgs _ (by simp at hi; omega)
          have hcohR3 : TrExprCohSub InBound bud env oc lkenv lps v Δ (lkMkAppSpine r2E
              ((recArgEs.drop (majorIdx + 1#64).toNat).take (recSz - majorIdx - 1#64).toNat)) :=
            trExprCohSub_mkAppSpine hcohR2 fun i hi => by
              simp only [List.getElem_take, List.getElem_drop]
              exact hcohRecArgs _ (by simp at hi; omega)
          have htrR3 : TrExprS env lkenv lps Δ
              (lkMkAppSpine r2E
                ((recArgEs.drop (majorIdx + 1#64).toNat).take (recSz - majorIdx - 1#64).toNat))
              (VExpr.apps rhs' (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
                majArgVs.drop (majArgVs.length - ruleV.nfields) ++
                recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors +
                  rv.numIndices + 1))) := by
            rw [VExpr.apps_append, ← htk3]
            exact UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_slice hlenRV (majorIdx + 1#64).toNat
              (recSz - majorIdx - 1#64).toNat htrR2 htrRecArgs
          exact ⟨_, ⟨_, hdR3, hlcR3, hcohR3, htrR3⟩, heEq.symm ▸ hIota⟩
      · rw [ite_eq_right hextra]
        have hge : recSz.toNat ≤ majorIdx.toNat + 1 := by
          have := (UnivTcWhnfDeepWpBase.bv64_ult_false_iff (majorIdx + 1#64) recSz).mp
            (by cases h : (majorIdx + 1#64).ult recSz <;> simp_all)
          rwa [UnivTcWhnfDeepWpBase.bv64_add_toNat majorIdx 1#64 (by simp; omega)] at this
        have hdropNil : recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors +
            rv.numIndices + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdropNil, List.append_nil] at hIota
        exact hFreeAll true true r2 0#32 H2 m4 hfr2.1 hm4 fun _ _ =>
          ⟨hfr2, _, ⟨_, hdR2, hlcR2, hcohR2, htrR2⟩, heEq.symm ▸ hIota⟩

private theorem induct_rec_after_norm_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 HA : LkHeapMap} {S : BitVec 64 → Prop} {Fr Fr1 k Δ lps}
    {recFn recInfo recVal recData recSz majorIdx major e' A Tmaj maj' mA} {Q : Post tExpOE}
    {recNmN : LkName} {recUs : List LkLevel} {recUs' : List VLevel}
    {rv : LkRecursorVal} {iv : LkInductiveVal}
    {recArgEs : List LkExpr} {recPtrs : List (BitVec 64)} {recArgVs : List VExpr}
    (hfp0 : LiveFootprint H0 S) (hbufR : hl.VecBuf Fr recData recPtrs Fr1)
    (hSrecFn : S recFn) (hdRecFn0 : LiveExprIn H0 recFn (.const recNmN recUs))
    (hSrecCi : S recInfo) (hrecCi0 : LiveCInfoIn H0 recInfo (.recInfo rv))
    (hrecFind : lkenv.find? recNmN = some (.recInfo rv))
    (hSrv : S recVal) (hrv0 : UnivTcWhnfDeepWpBase.LiveRecValIn H0 recVal rv)
    (hindFind : lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv))
    (hszRLt : recSz.toNat < 2 ^ 61) (hlenRE : recArgEs.length = recSz.toNat)
    (hlenRP : recPtrs.length = recSz.toNat) (hlenRV : recArgVs.length = recArgEs.length)
    (hdenRecArgs0 : ∀ (i : Nat) (hi : i < recSz.toNat),
      LiveExprIn H0 (recPtrs[i]'(hlenRP.symm ▸ hi)) (recArgEs[i]'(hlenRE.symm ▸ hi)) ∧
      S (recPtrs[i]'(hlenRP.symm ▸ hi)))
    (hlcRecArgs : ∀ (i : Nat) (hi : i < recArgEs.length), lkExprLC recArgEs[i])
    (hcohRecArgs : ∀ (i : Nat) (hi : i < recArgEs.length),
      TrExprCohSub InBound bud env oc lkenv lps v Δ recArgEs[i])
    (htrRecArgs : ∀ (i : Nat) (hi : i < recArgEs.length),
      TrExprS env lkenv lps Δ recArgEs[i] (recArgVs[i]'(hlenRV.symm ▸ hi)))
    (hrecLs : lkLevelsToVLevels lps recUs = some recUs')
    (heEq : e' = VExpr.apps (.const (lkNameToVName recNmN) recUs') recArgVs)
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hmajIdxEq : majorIdx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (hmajLt : majorIdx.toNat < recSz.toNat) (hrecDataNe : recData ≠ 0#64)
    (hmajV : majorIdx.toNat < recArgVs.length)
    (hfrMaj : FreshOwnedH H0 HA S major) (hmA : invH HA Fr1 Δ lps k mA)
    (hdMaj : denVOfHC InBound bud env oc lkenv lps v HA Δ major maj')
    (hdeqMaj : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (recArgVs[majorIdx.toNat]'hmajV) maj' Tmaj)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H0 S Fr k Δ lps e' A Q) :
    recIndAfterNorm Γc rt tc recFn recInfo recVal recData recSz majorIdx major Q mA := by
  have hFreeRec : ∀ (ok hv : Bool) (r : BitVec 64) (ec : BitVec 32) H' m',
      BorrowStepH S H0 H' → invH H' Fr1 Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H0 H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
        (fun m'' => Q (ok, hv, r, ec, ()) m'') m' := fun ok hv r ec H' m' hbr' hm' hres =>
    wcVecFreeH hext hl hbufR hm' fun m'' hm'' => hQ ok hv r ec H' m'' hbr' hm'' hres
  obtain ⟨majE, hdMajE, hlcMaj, hcohMaj, htrMaj⟩ := hdMaj
  have hfpA := liveFootprint_mono_on hfp0 hfrMaj.1.1
  let Smaj := HeapReach HA (fun p => S p ∨ p = major)
  have hfpSmaj : LiveFootprint HA Smaj :=
    liveFootprint_extend_b (hl.inv_noDangling hmA) hfpA
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdMajE)
  have hSsubM : ∀ p, S p → Smaj p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hMajIn : Smaj major := TwoZoneReach.root (Or.inr rfl)
  have hrvA : UnivTcWhnfDeepWpBase.LiveRecValIn HA recVal rv :=
    UnivTcWhnfDeepWpBase.liveRecValIn_mono_on hfrMaj.1.1 hfp0.1 hSrv hrv0
  dsimp only [recIndAfterNorm]
  wcall hext (hl.getRecRuleFor_ok HA Smaj Fr1 Δ lps k recVal rv major majE mA _ hmA hfpSmaj
    hrvA hdMajE fun rule HB mB hbrAB hmB hrule => ?_)
  have hfrMajB := freshOwnedH_comp_borrow hfp0 hSsubM hMajIn
    (hl.inv_wf hmB) (hl.inv_noDangling hmB) hfrMaj hbrAB
  have hdMajB := liveExprIn_mono_on hbrAB.1 hfpSmaj.1 hMajIn hdMajE
  have hfpSmajB := liveFootprint_mono_on hfpSmaj hbrAB.1
  dsimp only; by_cases hru : rule = 0#64
  · rw [ite_eq_left hru]
    wcall hext (hl.dec_drop_ok HB S Fr1 Δ lps k major mB _ hmB
      (liveFootprint_mono_on hfp0 hfrMajB.1.1) hfrMajB.2.1 fun _ HC mC hstC hmC =>
      hFreeRec true false 0#64 0#32 HC mC
        (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hmB) (hl.inv_noDangling hmB)
          (hl.inv_wf hmC) (hl.inv_noDangling hmC) hfrMajB hstC) hmC fun _ hc => by cases hc)
  · rw [ite_eq_right hru]
    obtain ⟨ruleV, majUs, majArgs0, hruleR, hruleMem, _, hmajSp0⟩ := hrule hru
    refine wcCollectArgsH hext hl hmB hdMajB
      (fun mC hmC => by
        dsimp only [recIndAfterMajorArgs]; rw [ite_eq_left rfl]
        refine wcFailH hext hl hmC hfpSmajB (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec HC mD hbrC hmD => ?_
        refine wcVecFreeH hext hl (hl.vecBuf_nil Fr1) hmD fun mE hmE => ?_
        have hfrMajC := freshOwnedH_comp_borrow hfp0 hSsubM hMajIn
          (hl.inv_wf hmE) (hl.inv_noDangling hmE) hfrMaj (borrowStepH_trans hbrAB hbrC)
        wcall hext (hl.dec_drop_ok HC S Fr1 Δ lps k major mE _ hmE
          (liveFootprint_mono_on hfp0 hfrMajC.1.1) hfrMajC.2.1 fun _ HD mF hstD hmF =>
          hFreeRec false false 0#64 ec HD mF
            (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hmE) (hl.inv_noDangling hmE)
              (hl.inv_wf hmF) (hl.inv_noDangling hmF) hfrMajC hstD) hmF fun hc => by cases hc))
      (fun majData majSz majHd majHdE majArgEs majPtrs Fr2 mC hmh0 hdzM hszMLt hbufM hspM hnaM
        hlenME hlenMP hdMH _ hdenMajArgs hbfM => ?_)
    dsimp only [recIndAfterMajorArgs]; rw [ite_eq_right hmh0]
    have hFreeAll : ∀ (ok hv : Bool) (r : BitVec 64) (ec : BitVec 32) H' m',
        BorrowStepH Smaj HA H' → invH H' Fr2 Δ lps k m' →
        (ok = true → hv = true → FreshOwnedH HA H' Smaj r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, majData, ())
          (cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
            (fun m'' => Q (ok, hv, r, ec, ()) m''))) m' := fun ok hv r ec H' m' hbr' hm' hres => by
      refine wcVecFreeH hext hl hbufM hm' fun m1' hm1' => ?_
      by_cases hok : ok = true ∧ hv = true
      · obtain ⟨rfl, rfl⟩ := hok; obtain ⟨hfrR, r', hdr', hdeq'⟩ := hres rfl rfl
        have hfpS' := liveFootprint_mono_on hfp0
          (borrowStepH_trans hfrMaj.1 (borrowStepH_anti hSsubM hfrR.1)).1
        let Sr := HeapReach H' (fun p => S p ∨ p = r)
        have hfpSr : LiveFootprint H' Sr :=
          liveFootprint_extend_b (hl.inv_noDangling hm1') hfpS' (denVOfHC_liveObj hdr')
        have hDropM := decDropSafe_of_fresh_keep hfp0
          (hl.inv_wf hm1') (hl.inv_noDangling hm1') hfrMaj hfrR
        wcall hext (hl.dec_drop_ok H' Sr Fr1 Δ lps k major m1' _ hm1' hfpSr hDropM
          fun _ H2' m2' hst2' hm2' => ?_)
        have hfrR2 : FreshOwnedH H0 H2' S r :=
          freshOwnedH_drop_keep_other hfp0 (hl.inv_wf hm1') (hl.inv_noDangling hm1')
            (hl.inv_wf hm2') (hl.inv_noDangling hm2') hfrMaj hfrR hst2'
        have hdr2 := denVOfHC_mono_on hst2'.1 hfpSr.1 (TwoZoneReach.root (Or.inr rfl)) hdr'
        exact hFreeRec true true r ec H2' m2' hfrR2.1 hm2' fun _ _ => ⟨hfrR2, r', hdr2, hdeq'⟩
      · have hfrMaj' := freshOwnedH_comp_borrow hfp0 hSsubM hMajIn
          (hl.inv_wf hm1') (hl.inv_noDangling hm1') hfrMaj hbr'
        wcall hext (hl.dec_drop_ok H' S Fr1 Δ lps k major m1' _ hm1'
          (liveFootprint_mono_on hfp0 hfrMaj'.1.1) hfrMaj'.2.1 fun _ H2' m2' hst2' hm2' =>
          hFreeRec ok hv r ec H2' m2'
            (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm1') (hl.inv_noDangling hm1')
              (hl.inv_wf hm2') (hl.inv_noDangling hm2') hfrMaj' hst2') hm2'
            fun ho hh => absurd ⟨ho, hh⟩ hok)
    have ⟨hmajH, _⟩ := UnivTcWhnfDeepWpBase.lkMkAppSpine_inj (fun _ _ h => by cases h) hnaM
      (hmajSp0.symm.trans hspM)
    subst hmajH
    wcall hext (hl.recRuleNfields_ok HB Fr2 Δ lps k rule ruleV mC _ hbfM hruleR fun rfRaw hrf => ?_)
    wcall hext (hl.natToU64Sat_ok HB Fr2 Δ lps k rfRaw ruleV.nfields mC _ hbfM hrf
      fun ruleNf hnfSat => ?_); dsimp only
    by_cases hnfUlt : majSz.ult ruleNf = true
    · rw [ite_eq_left hnfUlt]
      exact hFreeAll true false 0#64 0#32 HB mC hbrAB hbfM fun _ hc => by cases hc
    · rw [ite_eq_right hnfUlt]
      have hnfLe : ruleNf.toNat ≤ majSz.toNat :=
        (UnivTcWhnfDeepWpBase.bv64_ult_false_iff majSz ruleNf).mp
          (by cases h : majSz.ult ruleNf <;> simp_all)
      have hnfNe : ruleNf ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => by
        have : ruleNf.toNat = 2 ^ 64 - 1 := by rw [h]; rfl
        omega
      have hnfEq : ruleNf.toNat = ruleV.nfields := hnfSat.1 hnfNe
      have hdRecFnB := liveExprIn_mono_on hfrMajB.1.1 hfp0.1 hSrecFn hdRecFn0
      have hrecCiB := liveCInfoIn_mono_on hfrMajB.1.1 hfp0.1 hSrecCi hrecCi0
      refine wcGetConstLvlsH hext hl hbfM hdRecFnB fun recUsP hrecUsP _ _ => ?_
      wcall hext (hl.cinfoLparams_ok HB Fr2 Δ lps k recInfo (.recInfo rv) mC _ hbfM hrecCiB
        fun recLpsP hrecLpsP _ => ?_)
      have ⟨_, hrecHdT⟩ := hasTypeCastB_apps_head hmE (heEq ▸ heT)
      have hUsLenEq : recUs.length = rv.toConstantVal.levelParams.length :=
        hr.rec_us_len_eq hrecFind hrecLs hrecHdT
      have hLpsLenLt : rv.toConstantVal.levelParams.length < 2 ^ 64 :=
        hr.rec_lparams_len_lt hrecFind
      have hUsLenLt : recUs.length < 2 ^ 64 := hUsLenEq ▸ hLpsLenLt
      wcall hext (hl.listLength_ok HB Fr2 Δ lps k recUsP mC _ hbfM
        (Or.inr ⟨recUs, hrecUsP, hUsLenLt⟩) fun usLen _ _ => ?_)
      wcall hext (hl.listLength_ok HB Fr2 Δ lps k recLpsP mC _ hbfM
        (Or.inl ⟨rv.toConstantVal.levelParams, hrecLpsP, hLpsLenLt⟩) fun lpsLen _ _ => ?_)
      dsimp only; by_cases hlenNe : usLen ≠ lpsLen
      · rw [ite_eq_left hlenNe]
        exact hFreeAll true false 0#64 0#32 HB mC hbrAB hbfM fun _ hc => by cases hc
      · rw [ite_eq_right hlenNe]
        obtain ⟨_, R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs HB Fr2 Δ lps k mC hbfM
        refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
        wcall hext (hl.recRuleRhs_ok HB Fr2 Δ lps k rule ruleV mC _ hbfM hruleR
          fun ruleRhs hruleRhs _ => ?_)
        have hOffsLt : ∀ u ∈ recUs, u.getOffset < 2 ^ 63 := by
          rcases hdRecFnB with ⟨_, _, _, _, _, hdb⟩
          exact fun u hu => UnivTcWhnfDeepWpBase.lkLevel_depthBounded_getOffset_lt (hdb u hu)
        wcall hext (hl.exprInstLparams_ok HB Smaj Fr2 Δ lps k ruleRhs ruleV.rhs recLpsP
          rv.toConstantVal.levelParams recUsP recUs mC _ hbfM hfpSmajB hruleRhs hrecLpsP hrecUsP
          (hr.rec_rule_rhs_reduced hrecFind hruleMem)
          (lkExpr_bVarRangeBounded_levelsDepthLt (liveExprIn_bvarBounded hruleRhs)) hOffsLt
          fun rhsRaw HK mK hbrBK hmK hrhs => ?_)
        have hbrAK := borrowStepH_trans hbrAB hbrBK
        refine wcAdoptExprH hext hl hmK (liveFootprint_mono_on hfpSmaj hbrAK.1)
          (fun ec H' m' hbr' hm' =>
            hFreeAll false false 0#64 ec H' m' (borrowStepH_trans hbrAK hbr') hm'
              fun hc => by cases hc)
          (fun hrhsNe0 => ?_)
        obtain ⟨hfrRhsBK, hdRhsK⟩ := hrhs hrhsNe0
        have hfrRhs := freshOwnedH_borrow_pre hbrAB hfrRhsBK
        obtain ⟨_, majArgVs, hlenMV, htrMajHd, htrMajArgs, hmajEq⟩ :=
          UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv (hspM ▸ htrMaj)
        have ⟨_, hlcMajArgs⟩ := lkExprLC_mkAppSpine_inv (hspM ▸ hlcMaj)
        have ⟨_, hcohMajArgs⟩ := trExprCohSub_mkAppSpine_inv (hspM ▸ hcohMaj)
        cases htrMajHd with
        | const _ =>
          rename_i majUs'
          have hbr0K := borrowStepH_trans hfrMaj.1 (borrowStepH_anti hSsubM hbrAK)
          exact induct_rec_after_rhs_castB hr hl hext hfp0 hbufR hbufM hrecFind hindFind hruleMem
            hUsLenEq hrecLs hszRLt hlenRE hlenRP hlenRV hlenME hlenMP hlenMV hdzM hlcRecArgs
            hcohRecArgs htrRecArgs hlcMajArgs hcohMajArgs htrMajArgs heEq heT hmajIdxEq hmajLt
            hrecDataNe hmajV hnfLe hnfEq (by simpa only [hmajEq] using hdeqMaj) hfrMaj hfpSmaj
            hfrRhs hFreeAll
            (UnivTcWhnfDeepWpBase.liveRecValIn_mono_on hbr0K.1 hfp0.1 hSrv hrv0) hdRhsK
            (fun i hi => ⟨liveExprIn_mono_on hbr0K.1 hfp0.1 (hdenRecArgs0 i (hlenRE ▸ hi)).2
              (hdenRecArgs0 i (hlenRE ▸ hi)).1, (hdenRecArgs0 i (hlenRE ▸ hi)).2⟩)
            (fun i hi =>
              have hInSmaj : Smaj (majPtrs[i]'(hlenMP.trans hlenME.symm ▸ hi)) :=
                reach_in_closed hfpSmajB.1 hMajIn (hdenMajArgs i (hlenME ▸ hi)).2
              ⟨liveExprIn_mono_on hbrBK.1 hfpSmajB.1 hInSmaj (hdenMajArgs i (hlenME ▸ hi)).1,
                hInSmaj⟩)
            hmK

private theorem induct_rec_after_whnf_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 HW : LkHeapMap} {S : BitVec 64 → Prop} {Fr Fr1 k Δ lps}
    {recFn recInfo recVal inductVal recData recSz majorIdx flags major}
    {iv : LkInductiveVal} {recPtrs : List (BitVec 64)} {e' A maj0' maj' Tmaj : VExpr}
    {mW} {Q : Post tExpOE}
    (hv : okV lps) (hfp0 : LiveFootprint H0 S) (hbufR : hl.VecBuf Fr recData recPtrs Fr1)
    (hSiv0 : S inductVal) (hiv0 : UnivTcWhnfDeepWpBase.LiveInductValIn H0 inductVal iv)
    (hindFind' : lkenv.find? iv.toConstantVal.name = some (.inductInfo iv))
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hToStruct : ∀ {H0' S0 Fr0 iv' x flags' x' T m' Q'}, invH H0' Fr0 Δ lps k m' →
      LiveFootprint H0' S0 → S0 iv' → S0 x → IsIndValInEnv lkenv H0' iv' →
      denVOfHC InBound bud env oc lkenv lps v H0' Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0' H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0' H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_to_cnstr_when_structure" recT4i tExpE (rt, tc, iv', x, flags', ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H0 H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m')
    (hAfterNorm : ∀ maj1 maj1' HA mA, FreshOwnedH H0 HA S maj1 → invH HA Fr1 Δ lps k mA →
      denVOfHC InBound bud env oc lkenv lps v HA Δ maj1 maj1' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj0' maj1' Tmaj →
      recIndAfterNorm Γc rt tc recFn recInfo recVal recData recSz majorIdx maj1 Q mA)
    (hfrMaj : FreshOwnedH H0 HW S major) (hmW : invH HW Fr1 Δ lps k mW)
    (hdMaj : denVOfHC InBound bud env oc lkenv lps v HW Δ major maj')
    (hdeqMaj : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj0' maj' Tmaj) :
    recIndAfterWhnf Γc rt tc recFn recInfo recVal inductVal recData recSz majorIdx flags
      major Q mW := by
  obtain ⟨majE, hdMajE, hlcMaj, hcohMaj, htrMaj⟩ := hdMaj
  have hfpW := liveFootprint_mono_on hfp0 hfrMaj.1.1
  let Smaj := HeapReach HW (fun p => S p ∨ p = major)
  have hfpSmaj : LiveFootprint HW Smaj :=
    liveFootprint_extend_b (hl.inv_noDangling hmW) hfpW
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdMajE)
  have hSsubM : ∀ p, S p → Smaj p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hMajIn : Smaj major := TwoZoneReach.root (Or.inr rfl)
  have hFreeMaj : ∀ ec H' m', BorrowStepH Smaj HW H' → invH H' Fr1 Δ lps k m' →
      cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
        (fun m'' => Q (false, false, 0#64, ec, ()) m'')) m' := fun ec H' m' hbr' hm' => by
    have hfrMaj' := freshOwnedH_comp_borrow hfp0 hSsubM hMajIn
      (hl.inv_wf hm') (hl.inv_noDangling hm') hfrMaj hbr'
    wcall hext (hl.dec_drop_ok H' S Fr1 Δ lps k major m' _ hm'
      (liveFootprint_mono_on hfp0 hfrMaj'.1.1) hfrMaj'.2.1 fun _ H2' m2' hst2' hm2' =>
      wcVecFreeH hext hl hbufR hm2' fun m3' hm3' =>
        hQ false false 0#64 ec H2' m3'
          (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm') (hl.inv_noDangling hm')
            (hl.inv_wf hm2') (hl.inv_noDangling hm2') hfrMaj' hst2') hm3' fun hc => by cases hc)
  dsimp only [recIndAfterWhnf]
  refine wcTagExprH hext hl hmW hdMajE fun mt _ _ h9 => ?_
  by_cases hmt : mt = 9#32
  · rw [ite_eq_left hmt]
    obtain ⟨l, rfl⟩ := h9 hmt
    refine wcGetLitH hext hl hmW hdMajE fun lv hlv _ => ?_
    refine wcTagLitH hext hl hmW hlv fun lt _ _ => ?_
    by_cases hlt0 : lt = 0#32
    · rw [ite_eq_left hlt0]
      obtain ⟨_, R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs HW Fr1 Δ lps k mW hmW
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      wcall hext (hl.natLitToCtor_ok HW Smaj Fr1 Δ lps k major (.lit l) mW _ hv hmW hfpSmaj
        hdMajE fun ncRaw H1 m1 hbr1 hm1 hnc => ?_)
      refine wcAdoptExprH hext hl hm1 (liveFootprint_mono_on hfpSmaj hbr1.1)
        (fun ec H2 m2 hbr2 hm2 => hFreeMaj ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2)
        (fun hncNe0 => ?_)
      obtain ⟨hfrNc, hncPost⟩ := hnc hncNe0
      obtain ⟨nc', hdNc1, hdeqNc⟩ := hncPost maj' Tmaj htrMaj (IsDefEqCastB.refl_r hdeqMaj)
      have hfpS1 := liveFootprint_mono_on hfp0
        (borrowStepH_trans hfrMaj.1 (borrowStepH_anti hSsubM hbr1)).1
      let Snc := HeapReach H1 (fun p => S p ∨ p = ncRaw)
      have hfpSnc : LiveFootprint H1 Snc :=
        liveFootprint_extend_b (hl.inv_noDangling hm1) hfpS1 (denVOfHC_liveObj hdNc1)
      have hDropM := decDropSafe_of_fresh_keep hfp0
        (hl.inv_wf hm1) (hl.inv_noDangling hm1) hfrMaj hfrNc
      wcall hext (hl.dec_drop_ok H1 Snc Fr1 Δ lps k major m1 _ hm1 hfpSnc hDropM
        fun _ H2 m2 hst2 hm2 => ?_)
      have hfrNc2 : FreshOwnedH H0 H2 S ncRaw :=
        freshOwnedH_drop_keep_other hfp0 (hl.inv_wf hm1) (hl.inv_noDangling hm1)
          (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfrMaj hfrNc hst2
      have hdNc2 := denVOfHC_mono_on hst2.1 hfpSnc.1 (TwoZoneReach.root (Or.inr rfl)) hdNc1
      wcall hext (hl.dec_one_ok H2 Fr1 Δ lps k m2 _ hm2 fun _ m3 hm3 =>
        hAfterNorm ncRaw nc' H2 m3 hfrNc2 hm3 hdNc2 (.trans hdeqMaj hdeqNc))
    · rw [ite_eq_right hlt0]
      wcall hext (hl.strLitToCtor_ok HW Smaj Fr1 Δ lps k major (.lit l) mW _ hv hmW hfpSmaj
        hdMajE fun scRaw H1 m1 hbr1 hm1 hsc => ?_)
      refine wcAdoptExprH hext hl hm1 (liveFootprint_mono_on hfpSmaj hbr1.1)
        (fun ec H2 m2 hbr2 hm2 => hFreeMaj ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2)
        (fun hscNe0 => ?_)
      obtain ⟨hfrSc, hscPost⟩ := hsc hscNe0
      obtain ⟨sc', hdSc', hdeqSc⟩ := hscPost maj' Tmaj htrMaj (IsDefEqCastB.refl_r hdeqMaj)
      have hfpSmaj1 := liveFootprint_mono_on hfpSmaj hbr1.1
      let Ssc := HeapReach H1 (fun p => Smaj p ∨ p = scRaw)
      have hfpSsc : LiveFootprint H1 Ssc :=
        liveFootprint_extend_b (hl.inv_noDangling hm1) hfpSmaj1 (denVOfHC_liveObj hdSc')
      refine wcRecWhnfMajorH hext hl hm1 hfpSsc
        (fun hm' => hWhnf hm' hfpSsc (TwoZoneReach.root (Or.inr rfl)) hdSc'
          (IsDefEqCastB.refl_r hdeqSc))
        (fun hm' => hWhnfC hm' hfpSsc (TwoZoneReach.root (Or.inr rfl)) hdSc'
          (IsDefEqCastB.refl_r hdeqSc))
        (fun ec H2 m2 hbr2 hm2 => by
          have hfrSc2 := freshOwnedH_comp_borrow hfpSmaj
            (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
            (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfrSc hbr2
          wcall hext (hl.dec_drop_ok H2 Smaj Fr1 Δ lps k scRaw m2 _ hm2
            (liveFootprint_mono_on hfpSmaj hfrSc2.1.1) hfrSc2.2.1 fun _ H3 m3 hst3 hm3 =>
            hFreeMaj ec H3 m3
              (freshOwnedH_drop_to_borrow hfpSmaj (hl.inv_wf hm2) (hl.inv_noDangling hm2)
                (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfrSc2 hst3) hm3))
        (fun wsc wsc' H2 m2 hfrWsc hm2 hdWsc2 hdeqWsc =>
          drop3_keep_castB hl hext hfp0 hfrMaj hfrSc hfrWsc hm2
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH
              (liveExprIn_mono_on hfrWsc.1.1 hfpSsc.1 (TwoZoneReach.root (Or.inr rfl))
                hdSc'.choose_spec.1))
            hdWsc2 fun H4 m5 hfrWsc4 hm5 hdWsc4 =>
              hAfterNorm wsc wsc' H4 m5 hfrWsc4 hm5 hdWsc4 (.trans hdeqMaj (.trans hdeqSc hdeqWsc)))
  · rw [ite_eq_right hmt]
    have hivW : UnivTcWhnfDeepWpBase.LiveInductValIn HW inductVal iv :=
      UnivTcWhnfDeepWpBase.liveInductValIn_mono_on hfrMaj.1.1 hfp0.1 hSiv0 hiv0
    refine cCall_intro (hToStruct hmW hfpSmaj (hSsubM _ hSiv0) hMajIn ⟨iv, hivW, hindFind'⟩
      ⟨majE, hdMajE, hlcMaj, hcohMaj, htrMaj⟩ (IsDefEqCastB.refl_r hdeqMaj)
      fun ok sm err H1 m1 hbr1 hm1 hsm => ?_); dsimp only
    cases ok
    · simp only [↓reduceIte]; exact hFreeMaj err H1 m1 hbr1 hm1
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrSm, sm', hdSm1, hdeqSm⟩ := hsm rfl
      have hfpS1 := liveFootprint_mono_on hfp0
        (borrowStepH_trans hfrMaj.1 (borrowStepH_anti hSsubM hbr1)).1
      let Ssm := HeapReach H1 (fun p => S p ∨ p = sm)
      have hfpSsm : LiveFootprint H1 Ssm :=
        liveFootprint_extend_b (hl.inv_noDangling hm1) hfpS1 (denVOfHC_liveObj hdSm1)
      have hDropM := decDropSafe_of_fresh_keep hfp0
        (hl.inv_wf hm1) (hl.inv_noDangling hm1) hfrMaj hfrSm
      wcall hext (hl.dec_drop_ok H1 Ssm Fr1 Δ lps k major m1 _ hm1 hfpSsm hDropM
        fun _ H2 m2 hst2 hm2 => ?_)
      have hfrSm2 : FreshOwnedH H0 H2 S sm :=
        freshOwnedH_drop_keep_other hfp0 (hl.inv_wf hm1) (hl.inv_noDangling hm1)
          (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfrMaj hfrSm hst2
      have hdSm2 := denVOfHC_mono_on hst2.1 hfpSsm.1 (TwoZoneReach.root (Or.inr rfl)) hdSm1
      wcall hext (hl.dec_one_ok H2 Fr1 Δ lps k m2 _ hm2 fun _ m3 hm3 =>
        hAfterNorm sm sm' H2 m3 hfrSm2 hm3 hdSm2 (.trans hdeqMaj hdeqSm))

private theorem induct_rec_after_k_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 HK : LkHeapMap} {S : BitVec 64 → Prop} {Fr Fr1 k Δ lps}
    {recFn recInfo recVal inductVal recData recSz majorIdx flags major}
    {recNmN : LkName} {recUs : List LkLevel} {recUs' : List VLevel} {rv : LkRecursorVal}
    {recPtrs : List (BitVec 64)} {recArgVs : List VExpr} {e' A maj' Tmaj : VExpr}
    {mK} {Q : Post tExpOE}
    (hfp0 : LiveFootprint H0 S) (hbufR : hl.VecBuf Fr recData recPtrs Fr1)
    (hrecFind : lkenv.find? recNmN = some (.recInfo rv))
    (hrecLs : lkLevelsToVLevels lps recUs = some recUs')
    (heEq : e' = VExpr.apps (.const (lkNameToVName recNmN) recUs') recArgVs)
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hmajIdxEq : majorIdx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (hmajV : majorIdx.toNat < recArgVs.length)
    (hInf : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hIsProp : TcCalleeLkIsPropH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H0 H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m')
    (hAfterWhnf : ∀ maj1 maj1' HW mW, FreshOwnedH H0 HW S maj1 → invH HW Fr1 Δ lps k mW →
      denVOfHC InBound bud env oc lkenv lps v HW Δ maj1 maj1' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[majorIdx.toNat]'hmajV) maj1' Tmaj →
      recIndAfterWhnf Γc rt tc recFn recInfo recVal inductVal recData recSz majorIdx flags
        maj1 Q mW)
    (hfrMaj : FreshOwnedH H0 HK S major) (hmK : invH HK Fr1 Δ lps k mK)
    (hdMaj : denVOfHC InBound bud env oc lkenv lps v HK Δ major maj')
    (hdeqMaj : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (recArgVs[majorIdx.toNat]'hmajV) maj' Tmaj) :
    recIndAfterK Γc rt tc recFn recInfo recVal inductVal recData recSz majorIdx flags
      major Q mK := by
  obtain ⟨majE, hdMajE, hlcMaj, hcohMaj, htrMaj⟩ := hdMaj
  have hfpK := liveFootprint_mono_on hfp0 hfrMaj.1.1
  let Smaj := HeapReach HK (fun p => S p ∨ p = major)
  have hfpSmaj : LiveFootprint HK Smaj :=
    liveFootprint_extend_b (hl.inv_noDangling hmK) hfpK
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdMajE)
  have hSsubM : ∀ p, S p → Smaj p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hMajIn : Smaj major := TwoZoneReach.root (Or.inr rfl)
  have hFreeMaj : ∀ ec H' m', BorrowStepH Smaj HK H' → invH H' Fr1 Δ lps k m' →
      cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
        (fun m'' => Q (false, false, 0#64, ec, ()) m'')) m' := fun ec H' m' hbr' hm' => by
    have hfrMaj' := freshOwnedH_comp_borrow hfp0 hSsubM hMajIn
      (hl.inv_wf hm') (hl.inv_noDangling hm') hfrMaj hbr'
    wcall hext (hl.dec_drop_ok H' S Fr1 Δ lps k major m' _ hm'
      (liveFootprint_mono_on hfp0 hfrMaj'.1.1) hfrMaj'.2.1 fun _ H2' m2' hst2' hm2' =>
      wcVecFreeH hext hl hbufR hm2' fun m3' hm3' =>
        hQ false false 0#64 ec H2' m3'
          (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm') (hl.inv_noDangling hm')
            (hl.inv_wf hm2') (hl.inv_noDangling hm2') hfrMaj' hst2') hm3' fun hc => by cases hc)
  have hmajV' : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length :=
    hmajIdxEq ▸ hmajV
  have hdeqMaj' : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmajV') maj' Tmaj := by
    simpa only [hmajIdxEq] using hdeqMaj
  have hpreMaj : TcInferPreCastB InBound bud env oc lkenv lps v Δ true majE :=
    ⟨(fun hc => by cases hc), fun _ => ⟨⟨maj', Tmaj, htrMaj, IsDefEqCastB.refl_r hdeqMaj⟩,
      fun _ _ hst hlvl => hr.rec_major_sort_bound hrecFind hrecLs hmajV' (heEq ▸ heT)
        hdeqMaj' htrMaj hst hlvl⟩⟩
  dsimp only [recIndAfterK]
  refine wcRecInferExtH hext hl hmK hfpSmaj
    (fun hm' => hInf hm' hfpSmaj hMajIn hdMajE hlcMaj hpreMaj)
    hFreeMaj (fun mty H1 m1 hfrMty hm1 hmtyPost => ?_)
  obtain ⟨mtyE, _, mty', uM, hdMty1, hlcMty, _, _, _, htrMty, _, _, hmtySort⟩ := hmtyPost
  have hfpSmaj1 := liveFootprint_mono_on hfpSmaj hfrMty.1.1
  let Smty := HeapReach H1 (fun p => Smaj p ∨ p = mty)
  have hfpSmty : LiveFootprint H1 Smty :=
    liveFootprint_extend_b (hl.inv_noDangling hm1) hfpSmaj1
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdMty1)
  have hSmajSub : ∀ p, Smaj p → Smty p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hMtyIn : Smty mty := TwoZoneReach.root (Or.inr rfl)
  have hpreProp : TcInferPreCastB InBound bud env oc lkenv lps v Δ true mtyE ∨
      ∃ uE u', lkStripMData mtyE = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
    by_cases hs : ∃ uE u', lkStripMData mtyE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
    · exact Or.inr hs
    · exact Or.inl ⟨(fun hc => by cases hc), fun _ => ⟨⟨mty', .sort uM, htrMty, hmtySort⟩,
        fun uE u' h1 h2 => False.elim (hs ⟨uE, u', h1, h2⟩)⟩⟩
  refine wcRecIsPropExtH hext hl hm1 hfpSmty
    (fun hm' hQ' => hIsProp hm' hfpSmty hMtyIn hdMty1 hlcMty hpreProp fun res H2 m2 hbr2 hm2 _ =>
      hQ' res H2 m2 hbr2 hm2)
    (fun ec H2 m2 hbr2 hm2 => by
      have hfrMty2 := freshOwnedH_comp_borrow hfpSmaj hSmajSub hMtyIn
        (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfrMty hbr2
      wcall hext (hl.dec_drop_ok H2 Smaj Fr1 Δ lps k mty m2 _ hm2
        (liveFootprint_mono_on hfpSmaj hfrMty2.1.1) hfrMty2.2.1 fun _ H3 m3 hst3 hm3 =>
        hFreeMaj ec H3 m3 (freshOwnedH_drop_to_borrow hfpSmaj (hl.inv_wf hm2)
          (hl.inv_noDangling hm2) (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfrMty2 hst3) hm3))
    (fun isP H2 m2 hbr2 hm2 => ?_)
  have hdMaj2 := liveExprIn_mono_on
    (borrowStepH_trans hfrMty.1 (borrowStepH_anti hSmajSub hbr2)).1 hfpSmaj.1 hMajIn hdMajE
  cases isP
  · simp only [↓reduceIte]
    have hfpSmty2 := liveFootprint_mono_on hfpSmty hbr2.1
    refine wcRecWhnfMajorH hext hl hm2 hfpSmty2
      (fun hm' => hWhnf hm' hfpSmty2 (hSmajSub _ hMajIn) ⟨majE, hdMaj2, hlcMaj, hcohMaj, htrMaj⟩
        (IsDefEqCastB.refl_r hdeqMaj))
      (fun hm' => hWhnfC hm' hfpSmty2 (hSmajSub _ hMajIn) ⟨majE, hdMaj2, hlcMaj, hcohMaj, htrMaj⟩
        (IsDefEqCastB.refl_r hdeqMaj))
      (fun ec H3 m3 hbr3 hm3 => by
        have hfrMty3 := freshOwnedH_comp_borrow hfpSmaj hSmajSub hMtyIn
          (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfrMty (borrowStepH_trans hbr2 hbr3)
        wcall hext (hl.dec_drop_ok H3 Smaj Fr1 Δ lps k mty m3 _ hm3
          (liveFootprint_mono_on hfpSmaj hfrMty3.1.1) hfrMty3.2.1 fun _ H4 m4 hst4 hm4 =>
          hFreeMaj ec H4 m4 (freshOwnedH_drop_to_borrow hfpSmaj (hl.inv_wf hm3)
            (hl.inv_noDangling hm3) (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfrMty3 hst4) hm4))
      (fun wm wm' H3 m3 hfrWm hm3 hdWm3 hdeqWm =>
        drop3_keep_castB hl hext hfp0 hfrMaj hfrMty (freshOwnedH_borrow_pre hbr2 hfrWm) hm3
          (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH
            (liveExprIn_mono_on (freshOwnedH_borrow_pre hbr2 hfrWm).1.1 hfpSmty.1 hMtyIn hdMty1))
          hdWm3 fun H5 m6 hfrWm5 hm6 hdWm5 =>
            hAfterWhnf wm wm' H5 m6 hfrWm5 hm6 hdWm5 (.trans hdeqMaj hdeqWm))
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hfrMty2 := freshOwnedH_comp_borrow hfpSmaj hSmajSub hMtyIn
      (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfrMty hbr2
    wcall hext (hl.dec_drop_ok H2 Smaj Fr1 Δ lps k mty m2 _ hm2
      (liveFootprint_mono_on hfpSmaj hfrMty2.1.1) hfrMty2.2.1 fun _ H3 m3 hst3 hm3 => ?_)
    have hbrK3 := freshOwnedH_drop_to_borrow hfpSmaj (hl.inv_wf hm2) (hl.inv_noDangling hm2)
      (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfrMty2 hst3
    have hfrMaj3 := freshOwnedH_comp_borrow hfp0 hSsubM hMajIn
      (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfrMaj hbrK3
    have hdMaj3 := liveExprIn_mono_on hbrK3.1 hfpSmaj.1 hMajIn hdMajE
    exact hAfterWhnf major maj' H3 m3 hfrMaj3 hm3 ⟨majE, hdMaj3, hlcMaj, hcohMaj, htrMaj⟩ hdeqMaj

/-- Field 13: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_inductive_reduce_rec` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.induct_rec_realizes` **verbatim** at `Sort 0..8` (**0**
`hSortBound`!) via `rec_major_sort_bound` and `vecBuf_swap`! -/
theorem induct_rec_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e cr cp e' A m Q}
    (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hInf : TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hIsProp : TcCalleeLkIsPropH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hWhnfC : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hToK : ∀ {H0 S0 Fr0 iv np x flags x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv → S0 x → IsKTargetInEnv env lkenv H0 iv np →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_to_cnstr_when_K" recT5i tExpE (rt, tc, iv, np, x, flags, ()) m' Q'
        (fun _ _ _ _ => False))
    (hToStruct : ∀ {H0 S0 Fr0 iv x flags x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv → S0 x → IsIndValInEnv lkenv H0 iv →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_to_cnstr_when_structure" recT4i tExpE (rt, tc, iv, x, flags, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcInductiveReduceRecSpec Γc (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlcE, hcohE, htrE⟩ := hd
  dsimp only [leanTcInductiveReduceRecSpec]
  wcall hext (hl.getAppFn_ok H Fr Δ lps k e eE m _ hm hdE fun recFn hrecFn => ?_)
  rcases hrecFn with ⟨recHdE, recArgs0, hrecSp0, hdRecFn, hrRecFn0, hrecNa0⟩
  have hSrecFn : S recFn := reach_in_closed hfp.1 hSe hrRecFn0
  refine wcTagExprH hext hl hm hdRecFn fun ft h4 _ _ => ?_
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]
    exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    obtain ⟨recNmN, recUs, rfl⟩ := h4 (Decidable.of_not_not hft)
    refine wcGetConstNmH hext hl hm hdRecFn fun recNm hrecNm _ => ?_
    refine wcRecTcFindCinfoH hext hl hm hfp hrecNm fun recInfo H1 m1 hbr1 hm1 hrecInfo => ?_
    dsimp only [recIndAfterRecInfo]
    by_cases hri0 : recInfo = 0#64
    · rw [ite_eq_left hri0]
      exact hQ true false 0#64 0#32 H1 m1 hbr1 hm1 fun _ hc => by cases hc
    · rw [ite_eq_right hri0]
      obtain ⟨recCiV, hrecCi, _, hrecFind⟩ := hrecInfo hri0
      wcall hext (hl.cinfoIsRec_ok H1 Fr Δ lps k recInfo recCiV m1 _ hm1 hrecCi
        fun isRec hisRec => ?_); dsimp only
      by_cases hisR0 : isRec = 0#32
      · rw [ite_eq_left hisR0]
        exact hQ true false 0#64 0#32 H1 m1 hbr1 hm1 fun _ hc => by cases hc
      · rw [ite_eq_right hisR0]
        obtain ⟨rv, rfl⟩ := hisRec hisR0
        wcall hext (hl.cinfoVal_ok H1 Fr Δ lps k recInfo (.recInfo rv) m1 _ hm1 hrecCi
          fun recVal _ _ _ hrv => ?_)
        have hrvR := hrv rv rfl
        wcall hext (hl.recValRules_ok H1 Fr Δ lps k recVal rv m1 _ hm1 hrvR fun rules => ?_)
        dsimp only; by_cases hru0 : rules = 0#64 ∨ (rules &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hru0]
          exact hQ true false 0#64 0#32 H1 m1 hbr1 hm1 fun _ hc => by cases hc
        · rw [ite_eq_right hru0]
          have hIdxLt : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1 :=
            hr.rec_idx_lt hrecFind
          wcall hext (hl.recValGetMajorInduct_ok H1 Fr Δ lps k recVal rv m1 _ hm1 hrvR hIdxLt
            fun majIndNm hdmajInd _ => ?_)
          have hfp1 := liveFootprint_mono_on hfp hbr1.1
          let S1r := HeapReach H1 (fun p => S p ∨ p = recInfo ∨ p = recVal)
          have hfp1r : LiveFootprint H1 S1r :=
            liveFootprint_extend2_b (hl.inv_noDangling hm1) hfp1
              (UnivTcWhnfDeepWpBase.liveCInfoIn_liveObjAtH hrecCi)
              (UnivTcWhnfDeepWpBase.liveRecValIn_liveObjAtH hrvR)
          have hSsub1r : ∀ p, S p → S1r p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          refine wcRecTcFindCinfoH hext hl hm1 hfp1r hdmajInd fun indCi H2 m2 hbr12 hm2 hindCi => ?_
          have hbr02 := borrowStepH_trans hbr1 (borrowStepH_anti hSsub1r hbr12)
          dsimp only [recIndAfterIndCi]
          by_cases hic0 : indCi = 0#64
          · rw [ite_eq_left hic0]
            exact hQ true false 0#64 0#32 H2 m2 hbr02 hm2 fun _ hc => by cases hc
          · rw [ite_eq_right hic0]
            obtain ⟨indCiV, hindCiR, hindNmEq, hindFind⟩ := hindCi hic0
            wcall hext (hl.cinfoIsInduct_ok H2 Fr Δ lps k indCi indCiV m2 _ hm2 hindCiR
              fun isInd hisInd => ?_); dsimp only
            by_cases hisI0 : isInd = 0#32
            · rw [ite_eq_left hisI0]
              exact hQ true false 0#64 0#32 H2 m2 hbr02 hm2 fun _ hc => by cases hc
            · rw [ite_eq_right hisI0]
              obtain ⟨iv, rfl⟩ := hisInd hisI0
              wcall hext (hl.cinfoVal_ok H2 Fr Δ lps k indCi (.inductInfo iv) m2 _ hm2 hindCiR
                fun inductVal _ _ hiv _ => ?_)
              have hivR := hiv iv rfl
              wcall hext (hl.inductValHasLargeElim_ok H2 Fr Δ lps k inductVal iv m2 _ hm2 hivR
                fun hle => ?_); dsimp only
              by_cases hle0 : hle = 0#32
              · rw [ite_eq_left hle0]
                exact hQ true false 0#64 0#32 H2 m2 hbr02 hm2 fun _ hc => by cases hc
              · rw [ite_eq_right hle0]
                have hfp2 := liveFootprint_mono_on hfp1r hbr12.1
                let S2 := HeapReach H2 (fun p => S1r p ∨ p = inductVal)
                have hfpS2 : LiveFootprint H2 S2 :=
                  liveFootprint_extend_b (hl.inv_noDangling hm2) hfp2
                    (UnivTcWhnfDeepWpBase.liveInductValIn_liveObjAtH hivR)
                have hS1rSub2 : ∀ p, S1r p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                have hSsub2 : ∀ p, S p → S2 p := fun _ hp => hS1rSub2 _ (hSsub1r _ hp)
                have hdE2 := liveExprIn_mono_on hbr02.1 hfp.1 hSe hdE
                have hQ2 : ∀ ok hv r err H' m', BorrowStepH S2 H2 H' → invH H' Fr Δ lps k m' →
                    (ok = true → hv = true → FreshOwnedH H2 H' S2 r ∧
                      ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
                        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
                    Q (ok, hv, r, err, ()) m' := fun ok hv r err H' m' hbr' hm' hres =>
                  hQ ok hv r err H' m' (borrowStepH_trans hbr02 (borrowStepH_anti hSsub2 hbr'))
                    hm' fun h1 h2 =>
                      let ⟨hfr, r', hdr', hdeq'⟩ := hres h1 h2
                      ⟨freshOwnedH_borrow_pre hbr02 (freshOwnedH_anti hSsub2 hfr), r', hdr', hdeq'⟩
                refine wcCollectArgsH hext hl hm2 hdE2
                  (fun m3 hm3 => by
                    dsimp only [recIndAfterRecArgs]; rw [ite_eq_left rfl]
                    refine wcFailH hext hl hm3 hfpS2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                      fun ec H3 m4 hbr23 hm4 => ?_
                    exact wcVecFreeH hext hl (hl.vecBuf_nil Fr) hm4 fun m5 hm5 =>
                      hQ2 false false 0#64 ec H3 m5 hbr23 hm5 fun hc => by cases hc)
                  (fun recData recSz recHd recHdE1 recArgEs recPtrs Fr1 m3 hrh0 hdzR hszRLt
                    hbufR hspR hnaR hlenRE hlenRP hdRH _ hdenRecArgs hbfR => ?_)
                dsimp only [recIndAfterRecArgs]; rw [ite_eq_right hrh0]
                have hFreeRec : ∀ (ok hv : Bool) (r : BitVec 64) (ec : BitVec 32) H' m',
                    BorrowStepH S2 H2 H' → invH H' Fr1 Δ lps k m' →
                    (ok = true → hv = true → FreshOwnedH H2 H' S2 r ∧
                      ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
                        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
                    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
                      (fun m'' => Q (ok, hv, r, ec, ()) m'') m' :=
                  fun ok hv r ec H' m' hbr' hm' hres =>
                    wcVecFreeH hext hl hbufR hm' fun m'' hm'' =>
                      hQ2 ok hv r ec H' m'' hbr' hm'' hres
                have ⟨hrecH, _⟩ := UnivTcWhnfDeepWpBase.lkMkAppSpine_inj (fun _ _ h => by cases h)
                  hnaR (hrecSp0.symm.trans hspR)
                subst hrecH
                have hS2recCi : S2 recInfo := hS1rSub2 _ (TwoZoneReach.root (Or.inr (Or.inl rfl)))
                have hS2rv : S2 recVal := hS1rSub2 _ (TwoZoneReach.root (Or.inr (Or.inr rfl)))
                have hS2iv : S2 inductVal := TwoZoneReach.root (Or.inr rfl)
                have hrv2 : UnivTcWhnfDeepWpBase.LiveRecValIn H2 recVal rv :=
                  UnivTcWhnfDeepWpBase.liveRecValIn_mono_on hbr12.1 hfp1r.1
                    (TwoZoneReach.root (Or.inr (Or.inr rfl))) hrvR
                wcall hext (hl.recValGetMajorIdx_ok H2 Fr1 Δ lps k recVal rv m3 _ hbfR hrv2
                  hIdxLt fun majorIdx hmajIdxEq => ?_); dsimp only
                by_cases hmajUlt : majorIdx.ult recSz = false
                · rw [ite_eq_left hmajUlt]
                  exact hFreeRec true false 0#64 0#32 H2 m3 (borrowStepH_refl_b S2 H2) hbfR
                    fun _ hc => by cases hc
                · rw [ite_eq_right hmajUlt]
                  have hmajLt : majorIdx.toNat < recSz.toNat :=
                    (UnivTcWhnfDeepWpBase.bv64_ult_iff majorIdx recSz).mp
                      (by cases h : majorIdx.ult recSz <;> simp_all)
                  have hrecDataNe : recData ≠ 0#64 := fun hd0 => by
                    have hz := hdzR hd0; rw [hz] at hmajLt; exact absurd hmajLt (Nat.not_lt_zero _)
                  obtain ⟨_, recArgVs, hlenRV, htrRecHd, htrRecArgs, heEq⟩ :=
                    UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv (hspR ▸ htrE)
                  have ⟨_, hlcRecArgs⟩ := lkExprLC_mkAppSpine_inv (hspR ▸ hlcE)
                  have ⟨_, hcohRecArgs⟩ := trExprCohSub_mkAppSpine_inv (hspR ▸ hcohE)
                  cases htrRecHd with
                  | const hrecLs =>
                    have hmajP : majorIdx.toNat < recPtrs.length := hlenRP.symm ▸ hmajLt
                    have hmajE : majorIdx.toNat < recArgEs.length := hlenRE.symm ▸ hmajLt
                    have hmajV : majorIdx.toNat < recArgVs.length := hlenRV.symm ▸ hmajE
                    obtain ⟨Tmaj, hmaj0T⟩ := hasTypeCastB_apps_arg hmE (heEq ▸ heT)
                      majorIdx.toNat hmajV
                    have hindFind' : lkenv.find? iv.toConstantVal.name = some (.inductInfo iv) := by
                      change iv.toConstantVal.name = _ at hindNmEq
                      rw [hindNmEq]; exact hindFind
                    obtain ⟨Rmaj, hRmaj⟩ := hl.vecBuf_rd64 hbufR hbfR hrecDataNe hmajP
                    have hmulM : majorIdx * 8#64 = BitVec.ofNat 64 (majorIdx.toNat * 8) :=
                      UnivTcWhnfDeepWpBase.bv64_mul8_eq majorIdx (by omega)
                    rw [← hmulM] at hRmaj
                    refine ⟨recPtrs[majorIdx.toNat]'hmajP, Rmaj, hRmaj, ?_⟩
                    have hdenRecS2 : ∀ (i : Nat) (hi : i < recSz.toNat),
                        LiveExprIn H2 (recPtrs[i]'(hlenRP.symm ▸ hi))
                          (recArgEs[i]'(hlenRE.symm ▸ hi)) ∧
                        S2 (recPtrs[i]'(hlenRP.symm ▸ hi)) := fun i hi =>
                      ⟨(hdenRecArgs i hi).1,
                        reach_in_closed hfpS2.1 (hSsub2 e hSe) (hdenRecArgs i hi).2⟩
                    have hmaj0Den : denVOfHC InBound bud env oc lkenv lps v H2 Δ
                        (recPtrs[majorIdx.toNat]'hmajP) (recArgVs[majorIdx.toNat]'hmajV) :=
                      ⟨recArgEs[majorIdx.toNat]'hmajE, (hdenRecS2 _ hmajLt).1,
                        hlcRecArgs _ hmajE, hcohRecArgs _ hmajE, htrRecArgs _ hmajE⟩
                    wcall hext (hl.inc_ok H2 S2 Fr1 Δ lps k (recPtrs[majorIdx.toNat]'hmajP) m3 _
                      hbfR hfpS2 (denVOfHC_liveObj hmaj0Den) fun H3 m4 hbr23 hfrMaj0 hm4 => ?_)
                    have hdRecFn2 := liveExprIn_mono_on hbr02.1 hfp.1 hSrecFn hdRecFn
                    have hrecCi2 := liveCInfoIn_mono_on hbr12.1 hfp1r.1
                      (TwoZoneReach.root (Or.inr (Or.inl rfl))) hrecCi
                    have hAfterNorm :=
                      fun (maj1 : BitVec 64) (maj1' : VExpr) (HA : LkHeapMap) (mA : Mem 64)
                          (hfrM : FreshOwnedH H2 HA S2 maj1) (hmA : invH HA Fr1 Δ lps k mA)
                          (hdM : denVOfHC InBound bud env oc lkenv lps v HA Δ maj1 maj1')
                          (hdeqM : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                            (recArgVs[majorIdx.toNat]'hmajV) maj1' Tmaj) =>
                        induct_rec_after_norm_castB hmE hr hl hext hfpS2 hbufR
                          (hSsub2 recFn hSrecFn) hdRecFn2 hS2recCi hrecCi2 hrecFind hS2rv hrv2
                          hindFind hszRLt hlenRE hlenRP hlenRV hdenRecS2 hlcRecArgs hcohRecArgs
                          htrRecArgs hrecLs heEq heT hmajIdxEq hmajLt hrecDataNe hmajV hfrM hmA
                          hdM hdeqM hQ2
                    have hAfterWhnf :=
                      fun (maj1 : BitVec 64) (maj1' : VExpr) (HW : LkHeapMap) (mW : Mem 64)
                          (hfrM : FreshOwnedH H2 HW S2 maj1) (hmW : invH HW Fr1 Δ lps k mW)
                          (hdM : denVOfHC InBound bud env oc lkenv lps v HW Δ maj1 maj1')
                          (hdeqM : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                            (recArgVs[majorIdx.toNat]'hmajV) maj1' Tmaj) =>
                        induct_rec_after_whnf_castB hl hext (flags := recPackCheap cr cp) hv hfpS2
                          hbufR hS2iv hivR hindFind' hWhnf hWhnfC hToStruct hQ2 hAfterNorm hfrM
                          hmW hdM hdeqM
                    have hAfterK :=
                      fun (maj1 : BitVec 64) (maj1' : VExpr) (HK : LkHeapMap) (mK : Mem 64)
                          (hfrM : FreshOwnedH H2 HK S2 maj1) (hmK : invH HK Fr1 Δ lps k mK)
                          (hdM : denVOfHC InBound bud env oc lkenv lps v HK Δ maj1 maj1')
                          (hdeqM : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                            (recArgVs[majorIdx.toNat]'hmajV) maj1' Tmaj) =>
                        induct_rec_after_k_castB hr hl hext (flags := recPackCheap cr cp) hfpS2
                          hbufR hrecFind hrecLs heEq heT hmajIdxEq hmajV hInf hIsProp hWhnf hWhnfC
                          hQ2 hAfterWhnf hfrM hmK hdM hdeqM
                    have hrv3 : UnivTcWhnfDeepWpBase.LiveRecValIn H3 recVal rv :=
                      UnivTcWhnfDeepWpBase.liveRecValIn_mono_on hbr23.1 hfpS2.1 hS2rv hrv2
                    wcall hext (hl.recValK_ok H3 Fr1 Δ lps k recVal rv m4 _ hm4 hrv3
                      fun isK hisK => ?_); dsimp only
                    have hdMaj0_3 :=
                      denVOfHC_mono_on hbr23.1 hfpS2.1 (hdenRecS2 _ hmajLt).2 hmaj0Den
                    by_cases hk0 : isK ≠ 0#32
                    · rw [ite_eq_left hk0]
                      obtain ⟨hnpIvEq, decl, df, hdp, hdefs, hkDef⟩ :=
                        hr.rec_k_target hrecFind hindFind (hisK hk0)
                      wcall hext (hl.recValNparams_ok H3 Fr1 Δ lps k recVal rv m4 _ hm4 hrv3
                        fun npR hnpR => ?_)
                      wcall hext (hl.natToU64Sat_ok H3 Fr1 Δ lps k npR rv.numParams m4 _ hm4 hnpR
                        fun nparams hnpSat => ?_)
                      have hnpEq : nparams.toNat = iv.numParams := by
                        rw [hnpSat.2 (by omega), hnpIvEq]
                      have hfpS23 := liveFootprint_mono_on hfpS2 hbr23.1
                      let Sm0 := HeapReach H3 (fun p => S2 p ∨ p = recPtrs[majorIdx.toNat]'hmajP)
                      have hfpSm0 : LiveFootprint H3 Sm0 :=
                        liveFootprint_extend_b (hl.inv_noDangling hm4) hfpS23
                          (denVOfHC_liveObj hdMaj0_3)
                      have hS2subM0 : ∀ p, S2 p → Sm0 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                      have hM0In : Sm0 (recPtrs[majorIdx.toNat]'hmajP) :=
                        TwoZoneReach.root (Or.inr rfl)
                      have hiv3 : UnivTcWhnfDeepWpBase.LiveInductValIn H3 inductVal iv :=
                        UnivTcWhnfDeepWpBase.liveInductValIn_mono_on hbr23.1 hfpS2.1 hS2iv hivR
                      have hKTgt3 : IsKTargetInEnv env lkenv H3 inductVal nparams :=
                        ⟨iv, decl, df, hiv3, hindFind', hnpEq, hdp, hdefs, hkDef⟩
                      refine cCall_intro (hToK hm4 hfpSm0 (hS2subM0 _ hS2iv) hM0In hKTgt3 hdMaj0_3
                        hmaj0T fun ok mkV err H4 m5 hbr34 hm5 hmk => ?_); dsimp only
                      cases ok
                      · simp only [↓reduceIte]
                        have hfrMaj04 := freshOwnedH_comp_borrow hfpS2 hS2subM0 hM0In
                          (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrMaj0 hbr34
                        wcall hext (hl.dec_drop_ok H4 S2 Fr1 Δ lps k (recPtrs[majorIdx.toNat]'hmajP)
                          m5 _ hm5 (liveFootprint_mono_on hfpS2 hfrMaj04.1.1) hfrMaj04.2.1
                          fun _ H5 m6 hst5 hm6 =>
                          hFreeRec false false 0#64 err H5 m6
                            (freshOwnedH_drop_to_borrow hfpS2 (hl.inv_wf hm5)
                              (hl.inv_noDangling hm5) (hl.inv_wf hm6) (hl.inv_noDangling hm6)
                              hfrMaj04 hst5) hm6 fun hc => by cases hc)
                      · simp only [Bool.true_eq_false, ↓reduceIte]
                        obtain ⟨hfrMk, mkV', hdMk4, hdeqMk⟩ := hmk rfl
                        have hfpS24 := liveFootprint_mono_on hfpS2
                          (borrowStepH_trans hbr23 (borrowStepH_anti hS2subM0 hbr34)).1
                        let Smk := HeapReach H4 (fun p => S2 p ∨ p = mkV)
                        have hfpSmk : LiveFootprint H4 Smk :=
                          liveFootprint_extend_b (hl.inv_noDangling hm5) hfpS24
                            (denVOfHC_liveObj hdMk4)
                        have hDropM0 := decDropSafe_of_fresh_keep hfpS2
                          (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrMaj0 hfrMk
                        wcall hext (hl.dec_drop_ok H4 Smk Fr1 Δ lps k
                          (recPtrs[majorIdx.toNat]'hmajP) m5 _ hm5 hfpSmk hDropM0
                          fun _ H5 m6 hst5 hm6 => ?_)
                        have hfrMk5 : FreshOwnedH H2 H5 S2 mkV :=
                          freshOwnedH_drop_keep_other hfpS2 (hl.inv_wf hm5) (hl.inv_noDangling hm5)
                            (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrMaj0 hfrMk hst5
                        have hdMk5 := denVOfHC_mono_on hst5.1 hfpSmk.1
                          (TwoZoneReach.root (Or.inr rfl)) hdMk4
                        wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 =>
                          hAfterK mkV mkV' H5 m7 hfrMk5 hm7 hdMk5 hdeqMk)
                    · rw [ite_eq_right hk0]
                      exact hAfterK (recPtrs[majorIdx.toNat]'hmajP) _ H3 m4 hfrMaj0 hm4 hdMaj0_3
                        hmaj0T

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 expand_eta_struct_castB_wp
#assert_std3 to_cnstr_when_K_castB_sortSafe_wp
#assert_std3 to_cnstr_when_K_castB_wp
#assert_std3 to_cnstr_when_structure_castB_sortSafe_wp
#assert_std3 to_cnstr_when_structure_castB_wp
#assert_std3 induct_rec_castB_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec2
