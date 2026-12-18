/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D 19-Rule `IsDefEqCastB` Deep-WP Proofs: Fields 1–9 (`SingleFile/UnivTcWhnfCastBWpRec`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) direct 19-rule `IsDefEqCastB` +
`TcCastMeta` + `LkExprLevelsBound` + polymorphic-`Frame` (`BorrowStepH` / `FreshOwnedH`) deep-WP
proofs matching `UnivTcFullCicCic2.TcLowerDeepInvH` **verbatim** for Fields 1–9 (complementing
Fields 10–13, the 13-field bundle, compiled C0 instantiation, obstructions, and positive `Sort 0..8`
non-vacuity in `UnivTcWhnfCastBWpAll`):

1. `reduce_proj_core_castB_wp` (`leanTcReduceProjCoreSpec`, closing the Wave-B `S sn` + `innerTyB`
   edge gaps via footprint extension `S_sn := HeapReach H (S ∨ · = sn)` + `borrowStepH_anti`)
2. `reduce_bin_nat_op_castB_wp` (`leanTcReduceBinNatOpSpec`)
3. `reduce_pow_castB_wp` (`leanTcReducePowSpec`)
4. `reduce_shiftLeft_castB_wp` (`leanTcReduceShiftLeftSpec`)
5. `reduce_bin_nat_pred_castB_wp` (`leanTcReduceBinNatPredSpec`)
6. `reduce_nat_castB_wp` (`leanTcReduceNatSpec`)
7. `whnf_core_app_castB_wp` (`leanTcWhnfCoreApp` + `whnf_beta_loop_castB`)
8. `quot_rec_castB_wp` (`leanTcQuotReduceRecSpec`)
9. `mk_nullary_cnstr_castB_wp` (+ `mk_nullary_cnstr_castB_neSort_wp`, `0` `type_uniq`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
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
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfCastBWpRec leaked arch imports: {arch.toList}"

local macro "wcall" hext:ident h:term : tactic =>
  `(tactic| (refine UnivTcWhnfDeepWpBase.cCall_of_extSub $hext ($h) (by decide)))

public section

theorem reach_in_closed {H : LkHeapMap} {S : BitVec 64 → Prop} {a b : BitVec 64}
    (hcl : HeapClosed H S) (ha : S a) (hab : HeapReach H (fun p => p = a) b) : S b := by
  induction hab with
  | root h => exact h ▸ ha
  | step _ hedge ih => exact hcl _ _ ih hedge

theorem liveNatIn_of_tagged {H H' : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {n : Nat}
    (hsc : isTaggedScalar p = true) (h : LiveNatIn H p n) : LiveNatIn H' p n := by
  rcases h with (hsmall | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
  · exact Or.inl (Or.inl hsmall)
  · rw [(hwf p o ho).2] at hsc; cases hsc
  · cases hp

theorem handlesSafe2_of_fresh2 {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {r1 r2 : BitVec 64} (hfp0 : LiveFootprint H0 S)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2) :
    LkHandlesSafe H2 S [r1, r2] := by
  have hSafe1 : LkHandlesSafe H1 S [r1] := lkHandlesSafe_singleton_of_fresh hfp0 hfr1
  have hfp1 := liveFootprint_mono_on hfp0 hfr1.1.1
  simpa only [List.singleton_append] using hfr2.2.2 S [r1] [] hfp1
    (fun _ hp => TwoZoneReach.root (Or.inl hp))
    (fun _ hx => by simp at hx; subst hx; exact TwoZoneReach.root (Or.inr rfl)) hSafe1

theorem decDropSafe_of_fresh_keep {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {r1 r2 : BitVec 64} (hfp0 : LiveFootprint H0 S)
    (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2) :
    LkDecDropSafe H2 (HeapReach H2 (fun p => S p ∨ p = r2)) r1 := by
  have hSafe := handlesSafe2_of_fresh2 hfp0 hfr1 hfr2
  have h0 := (hSafe H2 hwf2 hnd2 (LkHeapExt.refl H2)).1
  have hEq : (fun p => S p ∨ ∃ x ∈ [r2], p = x) = (fun p => S p ∨ p = r2) := by
    funext p; simp
  rwa [hEq] at h0

theorem liveLevelsIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {us : List LkLevel} {p : BitVec 64}, S p → LiveLevelsIn H p us → LiveLevelsIn H' p us
  | [], _, _, h => h
  | _ :: _, _, hSp, ⟨hd, tl, hc, hhd, htl⟩ => by
    have hhdS : S hd := hcl _ _ hSp (Or.inl ⟨_, _, _, hc, by simp⟩)
    have htlS : S tl := hcl _ _ hSp (Or.inl ⟨_, _, _, hc, by simp⟩)
    exact ⟨hd, tl, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hSp hc,
      liveLevelIn_mono_on hm hcl hhdS hhd, liveLevelsIn_mono_on hm hcl htlS htl⟩

theorem denVOfHC_liveObj {InBound bud env oc lkenv lps v H Δ p p'}
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ p p') : LkLiveObjAtH H p :=
  UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hd.choose_spec.1

/-! ## 1. Field 1: `reduce_proj_core_castB_wp` (`leanTcReduceProjCoreSpec`) -/

private theorem reduce_proj_core_body_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H S Fr k Δ lps sn idx snN idxN inner' innerTy innerTyB cur' proj' projTy A ownC cur m0 Q}
    (hfp0 : LiveFootprint H0 S) (hSsn : S sn) (hsn0 : LiveNameIn H0 sn snN)
    (hidx : idx.toNat = idxN)
    (htrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A)
    (hown : (ownC = 1#64 ∧ BorrowStepH S H0 H ∧ S cur) ∨
      (ownC = cur ∧ FreshOwnedH H0 H S cur))
    (hm0 : invH H Fr Δ lps k m0)
    (hdCur : denVOfHC InBound bud env oc lkenv lps v H Δ cur cur')
    (hdeqCur : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' cur' innerTyB)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H0 S Fr k Δ lps proj' A Q) :
    leanTcReduceProjCoreBody Γc rt tc sn idx ownC cur Q m0 := by
  obtain ⟨curE, hdCurE, hlcCur, hcohCur, htrCur⟩ := hdCur
  let Scur : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = cur)
  have hbr0 : BorrowStepH S H0 H := hown.elim (fun h => h.2.1) (fun h => h.2.1)
  have hfpH : LiveFootprint H S := liveFootprint_mono_on hfp0 hbr0.1
  have hfpCur : LiveFootprint H Scur :=
    liveFootprint_extend_b (hl.inv_noDangling hm0) hfpH
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdCurE)
  have hSsub : ∀ p, S p → Scur p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hCurIn : Scur cur := TwoZoneReach.root (Or.inr rfl)
  have hsnH : LiveNameIn H sn snN := liveNameIn_mono_on hbr0.1 hfp0.1 hSsn hsn0
  have hDropOwn : ∀ {H1} ok ec m1, BorrowStepH Scur H H1 → invH H1 Fr Δ lps k m1 →
      cDec Γc rt ownC (fun m' => Q (ok, false, 0#64, ec, ()) m') m1 := by
    intro H1 ok ec m1 hbr1 hm1
    rcases hown with ⟨rfl, hbrA, _⟩ | ⟨hEqOwn, hfrOwn⟩
    · wcall hext (hl.dec_one_ok H1 Fr Δ lps k m1 _ hm1 fun _ m2 hm2 =>
        hQ ok false 0#64 ec H1 m2 (borrowStepH_trans hbrA (borrowStepH_anti hSsub hbr1)) hm2
          fun _ hc => by cases hc)
    · rw [hEqOwn]
      have hfr1 := freshOwnedH_comp_borrow hfp0 hSsub hCurIn
        (hl.inv_wf hm1) (hl.inv_noDangling hm1) hfrOwn hbr1
      wcall hext (hl.dec_drop_ok H1 S Fr Δ lps k cur m1 _ hm1
        (liveFootprint_mono_on hfp0 hfr1.1.1) hfr1.2.1 fun _ H2 m2 hst2 hm2 =>
        hQ ok false 0#64 ec H2 m2
          (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm1) (hl.inv_noDangling hm1)
            (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfr1 hst2)
          hm2 fun _ hc => by cases hc)
  dsimp only [leanTcReduceProjCoreBody]
  refine wcCollectArgsH hext hl hm0 hdCurE
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine wcFailH hext hl hm1 hfpCur (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m2 hbr1 hm2 => ?_
      refine wcVecFreeH hext hl (hl.vecBuf_nil Fr) hm2 fun m3 hm3 =>
        hDropOwn false ec m3 hbr1 hm3)
    (fun data sz mk mkE argEs argPtrs Fr1 m1 hmk0 hdz hszLt hbuf hsp _ hlenE hlenP hdMk hrMk
      hdenArgs hm1 => ?_)
  rw [ite_eq_right hmk0]
  have hCleanFail : ∀ ok ec H1 m2, BorrowStepH Scur H H1 → invH H1 Fr1 Δ lps k m2 →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (cDec Γc rt ownC (fun m' => Q (ok, false, 0#64, ec, ()) m')) m2 :=
    fun ok ec H1 m2 hbr1 hm2 =>
      wcVecFreeH hext hl hbuf hm2 fun m3 hm3 => hDropOwn ok ec m3 hbr1 hm3
  refine wcTagExprH hext hl hm1 hdMk fun mt h4 _ _ => ?_
  by_cases hmt : mt ≠ 4#32
  · rw [ite_eq_left hmt]; exact hCleanFail true 0#32 H m1 (borrowStepH_refl_b Scur H) hm1
  · rw [ite_eq_right hmt]
    obtain ⟨mkNmN, mkUs, rfl⟩ := h4 (Decidable.of_not_not hmt)
    refine wcGetConstNmH hext hl hm1 hdMk fun mkNm hmkNm hrmkNm => ?_
    have hmkNmS : Scur mkNm :=
      reach_in_closed hfpCur.1 (reach_in_closed hfpCur.1 hCurIn hrMk) hrmkNm
    refine wcTcGetCinfoH hext hl hm1 hfpCur hmkNmS hmkNm
      (fun ec H1 m2 hbr1 hm2 => hCleanFail false ec H1 m2 hbr1 hm2)
      (fun ci ciV H1 m2 hbr1 hm2 hci hfind => ?_)
    wcall hext (hl.cinfoIsCtor_ok H1 Fr1 Δ lps k ci ciV m2 _ hm2 hci fun isc hisc => ?_); dsimp only
    by_cases hisc0 : isc = 0#32
    · rw [ite_eq_left hisc0]; exact hCleanFail true 0#32 H1 m2 hbr1 hm2
    · rw [ite_eq_right hisc0]
      obtain ⟨cv, rfl⟩ := hisc hisc0
      wcall hext (hl.cinfoVal_ok H1 Fr1 Δ lps k ci (.ctorInfo cv) m2 _ hm2 hci
        fun cval _ hcv _ _ => ?_)
      have hcval := hcv cv rfl
      wcall hext (hl.ctorValInduct_ok H1 Fr1 Δ lps k cval cv m2 _ hm2 hcval
        fun indNm hindNm _ => ?_)
      obtain ⟨_, R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs H1 Fr1 Δ lps k m2 hm2
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      refine wcNameEqH hext hl hm2 hindNm (liveNameIn_mono_on hbr1.1 hfpCur.1 (hSsub sn hSsn) hsnH)
        fun eqN heqN => ?_; dsimp only
      by_cases heqF : eqN = false
      · rw [ite_eq_left heqF]; exact hCleanFail true 0#32 H1 m2 hbr1 hm2
      · rw [ite_eq_right heqF]
        have hcvInd : cv.induct = snN := heqN (by cases eqN <;> simp_all)
        wcall hext (hl.ctorValNparams_ok H1 Fr1 Δ lps k cval cv m2 _ hm2 hcval
          fun npObj hnpObj => ?_)
        wcall hext (hl.natToU64Sat_ok H1 Fr1 Δ lps k npObj cv.numParams m2 _ hm2 hnpObj
          fun np hnpSat => ?_); dsimp only
        by_cases hcond : idx.ult sz = true ∧ np.ult (sz - idx) = true
        · rw [ite_eq_left hcond]
          have hidxLt : idx.toNat < sz.toNat :=
            (UnivTcWhnfDeepWpBase.bv64_ult_iff idx sz).mp hcond.1
          have hnpLt : np.toNat < sz.toNat - idx.toNat := by
            have := (UnivTcWhnfDeepWpBase.bv64_ult_iff np (sz - idx)).mp hcond.2
            rwa [UnivTcWhnfDeepWpBase.bv64_sub_toNat sz idx (Nat.le_of_lt hidxLt)] at this
          have hnpNe : np ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => by
            have : np.toNat = 2 ^ 64 - 1 := by rw [h]; rfl
            omega
          have hnpEq : np.toNat = cv.numParams := hnpSat.1 hnpNe
          have hposLt : cv.numParams + idxN < sz.toNat := by omega
          have hposEq : (np + idx).toNat = cv.numParams + idxN := by
            rw [UnivTcWhnfDeepWpBase.bv64_add_toNat np idx (by omega), hnpEq, hidx]
          have hdataNe : data ≠ 0#64 := fun hd0 => by
            have hz := hdz hd0; rw [hz] at hidxLt; exact absurd hidxLt (Nat.not_lt_zero _)
          have hidxP : cv.numParams + idxN < argPtrs.length := hlenP.symm ▸ hposLt
          obtain ⟨Ra, hRa⟩ := hl.vecBuf_rd64 hbuf hm2 hdataNe hidxP
          have hmul : (np + idx) * 8#64 = BitVec.ofNat 64 ((cv.numParams + idxN) * 8) := by
            rw [UnivTcWhnfDeepWpBase.bv64_mul8_eq (np + idx) (by omega), hposEq]
          rw [← hmul] at hRa
          let argP := argPtrs[cv.numParams + idxN]'hidxP
          refine ⟨argP, Ra, hRa, ?_⟩
          have hargScur : Scur argP :=
            reach_in_closed hfpCur.1 hCurIn (hdenArgs _ hposLt).2
          have hargLive : LiveExprIn H1 argP (argEs[cv.numParams + idxN]'(hlenE.symm ▸ hposLt)) :=
            liveExprIn_mono_on hbr1.1 hfpCur.1 hargScur (hdenArgs _ hposLt).1
          have hfpCur1 := liveFootprint_mono_on hfpCur hbr1.1
          wcall hext (hl.inc_ok H1 Scur Fr1 Δ lps k argP m2 _ hm2 hfpCur1
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hargLive) fun H2 m3 hbr2 hfrArg hm3 => ?_)
          refine wcVecFreeH hext hl hbuf hm3 fun m4 hm4 => ?_
          obtain ⟨_, argVs, hlenV, htrHd, htrArgs, hcurEq⟩ :=
            UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv (hsp ▸ htrCur)
          cases htrHd with
          | const hls =>
            have hidxE : cv.numParams + idxN < argEs.length := hlenE.symm ▸ hposLt
            have hidxV : cv.numParams + idxN < argVs.length := hlenV.symm ▸ hidxE
            have hpr := hr.proj_red_sound htrP hdeqCur hprojT hls hcurEq hfind hcvInd hidxV
            have hlcArg : lkExprLC (argEs[cv.numParams + idxN]'hidxE) :=
              (lkExprLC_mkAppSpine_inv (hsp ▸ hlcCur)).2 _ hidxE
            have hcohArg : TrExprCohSub InBound bud env oc lkenv lps v Δ
                (argEs[cv.numParams + idxN]'hidxE) :=
              (trExprCohSub_mkAppSpine_inv (hsp ▸ hcohCur)).2 _ hidxE
            have hargH2 : LiveExprIn H2 argP (argEs[cv.numParams + idxN]'hidxE) :=
              liveExprIn_mono_on hbr2.1 hfpCur1.1 hargScur hargLive
            rcases hown with ⟨rfl, hbrA, _⟩ | ⟨hEqOwn, hfrOwn⟩
            · wcall hext (hl.dec_one_ok H2 Fr Δ lps k m4 _ hm4 fun _ m5 hm5 => ?_)
              have hbr01 := borrowStepH_trans hbrA (borrowStepH_anti hSsub hbr1)
              have hfrFinal : FreshOwnedH H0 H2 S argP :=
                freshOwnedH_borrow_pre hbr01 (freshOwnedH_anti hSsub hfrArg)
              exact hQ true true argP 0#32 H2 m5 hfrFinal.1 hm5 fun _ _ =>
                ⟨hfrFinal, argVs[cv.numParams + idxN]'hidxV,
                  ⟨_, hargH2, hlcArg, hcohArg, htrArgs _ hidxE⟩, hpr⟩
            · rw [hEqOwn]
              have hfrArg1 : FreshOwnedH H H2 Scur argP := freshOwnedH_borrow_pre hbr1 hfrArg
              have hfpS2 := liveFootprint_mono_on hfp0
                (borrowStepH_trans hfrOwn.1 (borrowStepH_anti hSsub hfrArg1.1)).1
              let Sarg := HeapReach H2 (fun p => S p ∨ p = argP)
              have hfpSarg : LiveFootprint H2 Sarg :=
                liveFootprint_extend_b (hl.inv_noDangling hm4) hfpS2
                  (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hargH2)
              have hDrop := decDropSafe_of_fresh_keep hfp0
                (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfrOwn hfrArg1
              wcall hext (hl.dec_drop_ok H2 Sarg Fr Δ lps k cur m4 _ hm4 hfpSarg hDrop
                fun _ H3 m5 hst3 hm5 => ?_)
              have hfrFinal : FreshOwnedH H0 H3 S argP :=
                freshOwnedH_drop_keep_other hfp0 (hl.inv_wf hm4) (hl.inv_noDangling hm4)
                  (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrOwn hfrArg1 hst3
              have hargH3 : LiveExprIn H3 argP (argEs[cv.numParams + idxN]'hidxE) :=
                liveExprIn_mono_on hst3.1 hfpSarg.1 (TwoZoneReach.root (Or.inr rfl)) hargH2
              exact hQ true true argP 0#32 H3 m5 hfrFinal.1 hm5 fun _ _ =>
                ⟨hfrFinal, argVs[cv.numParams + idxN]'hidxV,
                  ⟨_, hargH3, hlcArg, hcohArg, htrArgs _ hidxE⟩, hpr⟩
        · rw [ite_eq_right hcond]; exact hCleanFail true 0#32 H1 m2 hbr1 hm2

/-- Field 1: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_reduce_proj_core` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.reduce_proj_core_realizes` verbatim! -/
theorem reduce_proj_core_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps c sn idx snN idxN inner' innerTy innerTyB c' proj' projTy A m Q}
    (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSc : S c)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ c c')
    (hsn : LiveNameIn H sn snN) (hidx : idx.toNat = idxN)
    (hdeqC : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' c' innerTyB)
    (htrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A)
    (hWhnf : TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps proj' A Q) :
    leanTcReduceProjCoreSpec Γc (rt, tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  let Ssn : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = sn)
  have hfpSn : LiveFootprint H Ssn :=
    liveFootprint_extend_b (hl.inv_noDangling hm) hfp
      (UnivTcWhnfDeepWpBase.liveNameIn_liveObjAtH hsn)
  have hSsub : ∀ p, S p → Ssn p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSnIn : Ssn sn := TwoZoneReach.root (Or.inr rfl)
  have hQsn : ∀ ok hv r err H' m', BorrowStepH Ssn H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' Ssn r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj' r' A) →
      Q (ok, hv, r, err, ()) m' :=
    fun ok hv r err H' m' hbr hm' hres =>
      hQ ok hv r err H' m' (borrowStepH_anti hSsub hbr) hm' fun h1 h2 =>
        let ⟨hfr, r', hdr', hdeq'⟩ := hres h1 h2
        ⟨freshOwnedH_anti hSsub hfr, r', hdr', hdeq'⟩
  obtain ⟨cE, hdC, hlcC, hcohC, htrC⟩ := hd
  dsimp only [leanTcReduceProjCoreSpec]
  refine wcTagExprH hext hl hm hdC fun ct _ _ h9 => ?_
  by_cases hct : ct = 9#32
  · rw [ite_eq_left hct]
    obtain ⟨l, rfl⟩ := h9 hct
    refine wcGetLitH hext hl hm hdC fun lit hlit _ => ?_
    refine wcTagLitH hext hl hm hlit fun lt _ _ => ?_
    by_cases hlt : lt = 1#32
    · rw [ite_eq_left hlt]
      wcall hext (hl.strLitToCtor_ok H Ssn Fr Δ lps k c (.lit l) m _ hv hm hfpSn hdC
        fun scRaw H1 m1 hbr1 hm1 hsc => ?_)
      refine wcAdoptExprH hext hl hm1 (liveFootprint_mono_on hfpSn hbr1.1)
        (fun ec H2 m2 hbr2 hm2 => by
          wcall hext (hl.dec_one_ok H2 Fr Δ lps k m2 _ hm2 fun _ m3 hm3 =>
            hQsn false false 0#64 ec H2 m3 (borrowStepH_trans hbr1 hbr2) hm3
              fun hc => by cases hc))
        (fun hscNe => ?_)
      obtain ⟨hfrSc, hscRes⟩ := hsc hscNe
      obtain ⟨sc', ⟨scE, hdSc, hlcSc, hcohSc, htrSc⟩, hdeqSc⟩ :=
        hscRes c' innerTyB htrC (IsDefEqCastB.refl_r hdeqC)
      have hfpSn1 := liveFootprint_mono_on hfpSn hbr1.1
      let Ssc := HeapReach H1 (fun p => Ssn p ∨ p = scRaw)
      have hfpSsc : LiveFootprint H1 Ssc :=
        liveFootprint_extend_b (hl.inv_noDangling hm1) hfpSn1
          (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdSc)
      refine cCall_intro (hWhnf hm1 hfpSsc (TwoZoneReach.root (Or.inr rfl)) hdSc hlcSc hcohSc
        htrSc (IsDefEqCastB.refl_r hdeqSc) fun okW wc errW H2 m2 hbr2 hm2 hokW => ?_); dsimp only
      cases okW
      · simp only [↓reduceIte]
        have hfrSc2 := freshOwnedH_comp_borrow hfpSn
          (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
          (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfrSc hbr2
        wcall hext (hl.dec_drop_ok H2 Ssn Fr Δ lps k scRaw m2 _ hm2
          (liveFootprint_mono_on hfpSn hfrSc2.1.1) hfrSc2.2.1 fun _ H3 m3 hst3 hm3 => ?_)
        wcall hext (hl.dec_one_ok H3 Fr Δ lps k m3 _ hm3 fun _ m4 hm4 =>
          hQsn false false 0#64 errW H3 m4
            (freshOwnedH_drop_to_borrow hfpSn (hl.inv_wf hm2) (hl.inv_noDangling hm2)
              (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfrSc2 hst3)
            hm4 fun hc => by cases hc)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hfrWc, wc', hdWc, hdeqWc⟩ := hokW rfl
        wcall hext (hl.dec_one_ok H2 Fr Δ lps k m2 _ hm2 fun _ m3 hm3 => ?_)
        wcall hext (hl.dec_one_ok H2 Fr Δ lps k m3 _ hm3 fun _ m4 hm4 => ?_)
        have hfpSn2 := liveFootprint_mono_on hfpSn
          (borrowStepH_trans hbr1 (borrowStepH_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
            hbr2)).1
        let Swc := HeapReach H2 (fun p => Ssn p ∨ p = wc)
        have hfpSwc : LiveFootprint H2 Swc :=
          liveFootprint_extend_b (hl.inv_noDangling hm4) hfpSn2 (denVOfHC_liveObj hdWc)
        have hDropSc := decDropSafe_of_fresh_keep hfpSn
          (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfrSc hfrWc
        wcall hext (hl.dec_drop_ok H2 Swc Fr Δ lps k scRaw m4 _ hm4 hfpSwc hDropSc
          fun _ H3 m5 hst3 hm5 => ?_)
        have hfrWc3 : FreshOwnedH H H3 Ssn wc :=
          freshOwnedH_drop_keep_other hfpSn (hl.inv_wf hm4) (hl.inv_noDangling hm4)
            (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrSc hfrWc hst3
        have hdWc3 := denVOfHC_mono_on hst3.1 hfpSwc.1 (TwoZoneReach.root (Or.inr rfl)) hdWc
        exact reduce_proj_core_body_castB hr hl hext hfpSn hSnIn hsn hidx htrP hprojT
          (Or.inr ⟨rfl, hfrWc3⟩) hm5 hdWc3 (.trans hdeqC (.trans hdeqSc hdeqWc)) hQsn
    · rw [ite_eq_right hlt]
      exact reduce_proj_core_body_castB hr hl hext hfpSn hSnIn hsn hidx htrP hprojT
        (Or.inl ⟨rfl, borrowStepH_refl_b Ssn H, hSsub c hSc⟩) hm
        ⟨.lit l, hdC, hlcC, hcohC, htrC⟩ hdeqC hQsn
  · rw [ite_eq_right hct]
    exact reduce_proj_core_body_castB hr hl hext hfpSn hSnIn hsn hidx htrP hprojT
      (Or.inl ⟨rfl, borrowStepH_refl_b Ssn H, hSsub c hSc⟩) hm
      ⟨cE, hdC, hlcC, hcohC, htrC⟩ hdeqC hQsn

/-! ## 2. Fields 2–5: Binary `Nat` Deep-WP Proofs (`bin_nat_op`, `pow`, `shiftLeft`, `pred`) -/

private theorem binNat_drop2_fail_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 H3 S Fr k Δ lps arg1 arg2 e' A ec m3} {Q : Post tExpOE}
    (hfp0 : LiveFootprint H0 S)
    (hfpS1 : LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = arg1)))
    (hfr1 : FreshOwnedH H0 H1 S arg1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = arg1)) arg2)
    (hbr3 : BorrowStepH (HeapReach H2 (fun p =>
      HeapReach H1 (fun q => S q ∨ q = arg1) p ∨ p = arg2)) H2 H3)
    (hm3 : invH H3 Fr Δ lps k m3)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H0 S Fr k Δ lps e' A Q) :
    cDec Γc rt arg2 (cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m')) m3 := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = arg1)
  have hfr2' := freshOwnedH_comp_borrow hfpS1
    (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
    (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr2 hbr3
  wcall hext (hl.dec_drop_ok H3 S1 Fr Δ lps k arg2 m3 _ hm3
    (liveFootprint_mono_on hfpS1 hfr2'.1.1) hfr2'.2.1 fun _ H4 m4 hst4 hm4 => ?_)
  have hbr14 := freshOwnedH_drop_to_borrow hfpS1 (hl.inv_wf hm3) (hl.inv_noDangling hm3)
    (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr2' hst4
  have hfr1' := freshOwnedH_comp_borrow hfp0
    (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
    (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr1 hbr14
  wcall hext (hl.dec_drop_ok H4 S Fr Δ lps k arg1 m4 _ hm4
    (liveFootprint_mono_on hfp0 hfr1'.1.1) hfr1'.2.1 fun _ H5 m5 hst5 hm5 =>
    hQ false false 0#64 ec H5 m5
      (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm4) (hl.inv_noDangling hm4)
        (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfr1' hst5)
      hm5 fun hc => by cases hc)

private theorem binNat_drop2_ret_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 H3 S Fr k Δ lps arg1 arg2 rRaw rE r' e' A m3} {Q : Post tExpOE}
    (hfp0 : LiveFootprint H0 S)
    (hfpS1 : LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = arg1)))
    (hfr1 : FreshOwnedH H0 H1 S arg1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = arg1)) arg2)
    (hfrR : FreshOwnedH H2 H3 (HeapReach H2 (fun p =>
      HeapReach H1 (fun q => S q ∨ q = arg1) p ∨ p = arg2)) rRaw)
    (hm3 : invH H3 Fr Δ lps k m3)
    (hdR3 : LiveExprIn H3 rRaw rE) (hlcR : lkExprLC rE)
    (hcohR : TrExprCohSub InBound bud env oc lkenv lps v Δ rE)
    (htrR : TrExprS env lkenv lps Δ rE r')
    (hdeq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H0 S Fr k Δ lps e' A Q) :
    cDec Γc rt arg2 (cDec Γc rt arg1 (fun m' => Q (true, true, rRaw, 0#32, ()) m')) m3 := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = arg1)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1sub2 : ∀ p, S1 p → HeapReach H2 (fun q => S1 q ∨ q = arg2) p :=
    fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hfpS13 := liveFootprint_mono_on hfpS1
    (borrowStepH_trans hfr2.1 (borrowStepH_anti hS1sub2 hfrR.1)).1
  let S1r := HeapReach H3 (fun p => S1 p ∨ p = rRaw)
  have hfpS1r : LiveFootprint H3 S1r :=
    liveFootprint_extend_b (hl.inv_noDangling hm3) hfpS13
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdR3)
  have hDrop2 := decDropSafe_of_fresh_keep hfpS1 (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr2 hfrR
  wcall hext (hl.dec_drop_ok H3 S1r Fr Δ lps k arg2 m3 _ hm3 hfpS1r hDrop2
    fun _ H4 m4 hst4 hm4 => ?_)
  have hfrR4 : FreshOwnedH H1 H4 S1 rRaw :=
    freshOwnedH_drop_keep_other hfpS1 (hl.inv_wf hm3) (hl.inv_noDangling hm3)
      (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr2 hfrR hst4
  have hdR4 : LiveExprIn H4 rRaw rE :=
    liveExprIn_mono_on hst4.1 hfpS1r.1 (TwoZoneReach.root (Or.inr rfl)) hdR3
  have hfpS4 := liveFootprint_mono_on hfp0
    (borrowStepH_trans hfr1.1 (borrowStepH_anti hSsub1 hfrR4.1)).1
  let Sr := HeapReach H4 (fun p => S p ∨ p = rRaw)
  have hfpSr : LiveFootprint H4 Sr :=
    liveFootprint_extend_b (hl.inv_noDangling hm4) hfpS4
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdR4)
  have hDrop1 := decDropSafe_of_fresh_keep hfp0 (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr1 hfrR4
  wcall hext (hl.dec_drop_ok H4 Sr Fr Δ lps k arg1 m4 _ hm4 hfpSr hDrop1
    fun _ H5 m5 hst5 hm5 => ?_)
  have hfrR5 : FreshOwnedH H0 H5 S rRaw :=
    freshOwnedH_drop_keep_other hfp0 (hl.inv_wf hm4) (hl.inv_noDangling hm4)
      (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfr1 hfrR4 hst5
  have hdR5 : LiveExprIn H5 rRaw rE :=
    liveExprIn_mono_on hst5.1 hfpSr.1 (TwoZoneReach.root (Or.inr rfl)) hdR4
  exact hQ true true rRaw 0#32 H5 m5 hfrR5.1 hm5 fun _ _ =>
    ⟨hfrR5, r', ⟨rE, hdR5, hlcR, hcohR, htrR⟩, hdeq⟩

private theorem binNat_args_prefix_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e fnm a1E a2E e' A m} {Q : Post tExpOE}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnf : TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m')
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hcont : ∀ arg1 arg2 v1 v2 n1 n2 H1 H2 m2,
      LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = arg1)) →
      FreshOwnedH H H1 S arg1 →
      FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = arg1)) arg2 →
      LiveFootprint H2 (HeapReach H2 (fun p =>
        HeapReach H1 (fun q => S q ∨ q = arg1) p ∨ p = arg2)) →
      invH H2 Fr Δ lps k m2 → LiveNatIn H2 v1 n1 → LiveNatIn H2 v2 n2 →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
        (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2)) A →
      cont arg1 arg2 v1 v2 m2) :
    cGet Γc e 0#32 (fun ef => cGet Γc ef 1#32 (fun a1 =>
    cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a1, ()) (fun (ok1, arg1, err1, ()) m1 =>
      if ok1 = false then Q (false, false, 0#64, err1, ()) m1
      else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg1, ()) (fun v1 m2 =>
        if v1 = 0#64 then cDec Γc rt arg1 (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
        else cGet Γc e 1#32 (fun a2 =>
          cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a2, ())
            (fun (ok2, arg2, err2, ()) m3 =>
            if ok2 = false then
              cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, err2, ()) m') m3
            else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg2, ()) (fun v2 m4 =>
              if v2 = 0#64 then
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
              else cont arg1 arg2 v1 v2 m4) m3)) m2) m1))) m := by
  have hlc12 := (lkExprLC_app_iff _ _).mp hlc
  have hlcA1 := ((lkExprLC_app_iff _ _).mp hlc12.1).2
  have hlcA2 := hlc12.2
  have hcohA1 : TrExprCohSub InBound bud env oc lkenv lps v Δ a1E := hcoh.2.1.2.2
  have hcohA2 : TrExprCohSub InBound bud env oc lkenv lps v Δ a2E := hcoh.2.2
  cases htr with
  | app htr1 htrA2 =>
    cases htr1 with
    | app htrC htrA1 =>
      cases htrC with
      | const hls =>
        cases hls
        obtain ⟨B2, _, hf1T, ha2T⟩ := hmE.metaCast.app_inv heT
        obtain ⟨B1, _, _, ha1T⟩ := hmE.metaCast.app_inv hf1T
        refine wcGetAppFnH hext hl hm hd fun ef hdEf _ hSef => ?_
        refine wcGetAppArgH hext hl hm hdEf fun a1 hdA1 _ hSa1 => ?_
        have hSa1S : S a1 := hSa1 hfp.1 (hSef hfp.1 hSe)
        refine cCall_intro (hWhnf hm hfp hSa1S hdA1 hlcA1 hcohA1 htrA1 ha1T
          fun ok1 arg1 err1 H1 m1 hbr1 hm1 hok1 => ?_); dsimp only
        cases ok1
        · simp only [↓reduceIte]
          exact hQ false false 0#64 err1 H1 m1 hbr1 hm1 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hfr1, a1', ⟨a1E', hdA1', _, _, htrA1'⟩, hdeq1⟩ := hok1 rfl
          wcall hext (hl.exprToNatVal_ok H1 Fr Δ lps k arg1 a1E' m1 _ hm1 hdA1' fun v1 hv1 => ?_)
          dsimp only; by_cases hv10 : v1 = 0#64
          · rw [ite_eq_left hv10]
            wcall hext (hl.dec_drop_ok H1 S Fr Δ lps k arg1 m1 _ hm1
              (liveFootprint_mono_on hfp hbr1.1) hfr1.2.1 fun _ H2 m2 hst2 hm2 =>
              hQ true false 0#64 0#32 H2 m2
                (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm1) (hl.inv_noDangling hm1)
                  (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfr1 hst2)
                hm2 fun _ hc => by cases hc)
          · rw [ite_eq_right hv10]
            obtain ⟨n1, hdn1, hv1Reach, ha1Lit⟩ := hv1 hv10
            have ha1Eq : a1' = trNatLit n1 := ha1Lit a1' htrA1'
            have hfp1 := liveFootprint_mono_on hfp hbr1.1
            let S1 := HeapReach H1 (fun p => S p ∨ p = arg1)
            have hfpS1 : LiveFootprint H1 S1 :=
              liveFootprint_extend_b (hl.inv_noDangling hm1) hfp1
                (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdA1')
            have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
            have hdE1 := liveExprIn_mono_on hbr1.1 hfp.1 hSe hd
            refine wcGetAppArgH hext hl hm1 hdE1 fun a2 hdA2 _ hSa2 => ?_
            have hSa2S1 : S1 a2 := hSsub1 a2 (hSa2 hfp1.1 hSe)
            refine cCall_intro (hWhnf hm1 hfpS1 hSa2S1 hdA2 hlcA2 hcohA2 htrA2 ha2T
              fun ok2 arg2 err2 H2 m2 hbr2 hm2 hok2 => ?_); dsimp only
            cases ok2
            · simp only [↓reduceIte]
              have hfr1' := freshOwnedH_comp_borrow hfp hSsub1 (TwoZoneReach.root (Or.inr rfl))
                (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfr1 hbr2
              wcall hext (hl.dec_drop_ok H2 S Fr Δ lps k arg1 m2 _ hm2
                (liveFootprint_mono_on hfp hfr1'.1.1) hfr1'.2.1 fun _ H3 m3 hst3 hm3 =>
                hQ false false 0#64 err2 H3 m3
                  (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm2) (hl.inv_noDangling hm2)
                    (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr1' hst3)
                  hm3 fun hc => by cases hc)
            · simp only [Bool.true_eq_false, ↓reduceIte]
              obtain ⟨hfr2, a2', ⟨a2E', hdA2', _, _, htrA2'⟩, hdeq2⟩ := hok2 rfl
              wcall hext (hl.exprToNatVal_ok H2 Fr Δ lps k arg2 a2E' m2 _ hm2 hdA2'
                fun v2 hv2 => ?_)
              dsimp only; by_cases hv20 : v2 = 0#64
              · rw [ite_eq_left hv20]
                have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
                wcall hext (hl.dec_drop_ok H2 S1 Fr Δ lps k arg2 m2 _ hm2 hfpS12 hfr2.2.1
                  fun _ H3 m3 hst3 hm3 => ?_)
                have hbr13 := freshOwnedH_drop_to_borrow hfpS1 (hl.inv_wf hm2)
                  (hl.inv_noDangling hm2) (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr2 hst3
                have hfr1' := freshOwnedH_comp_borrow hfp hSsub1 (TwoZoneReach.root (Or.inr rfl))
                  (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfr1 hbr13
                wcall hext (hl.dec_drop_ok H3 S Fr Δ lps k arg1 m3 _ hm3
                  (liveFootprint_mono_on hfp hfr1'.1.1) hfr1'.2.1 fun _ H4 m4 hst4 hm4 =>
                  hQ true false 0#64 0#32 H4 m4
                    (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm3) (hl.inv_noDangling hm3)
                      (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfr1' hst4)
                    hm4 fun _ hc => by cases hc)
              · rw [ite_eq_right hv20]
                obtain ⟨n2, hdn2, _, ha2Lit⟩ := hv2 hv20
                have ha2Eq : a2' = trNatLit n2 := ha2Lit a2' htrA2'
                have hdn1_2 : LiveNatIn H2 v1 n1 := by
                  rcases hv1Reach with hsc | hr1
                  · exact liveNatIn_of_tagged (hl.inv_wf hm1) hsc hdn1
                  · exact liveNatIn_mono_on hbr2.1
                      (reach_in_closed hfpS1.1 (TwoZoneReach.root (Or.inr rfl)) hr1) hdn1
                have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
                let S2 := HeapReach H2 (fun p => S1 p ∨ p = arg2)
                have hfpS2 : LiveFootprint H2 S2 :=
                  liveFootprint_extend_b (hl.inv_noDangling hm2) hfpS12
                    (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdA2')
                have hcongr := isDefEqCastB_binNat_congr hmE heT (ha1Eq ▸ hdeq1) (ha2Eq ▸ hdeq2)
                exact hcont arg1 arg2 v1 v2 n1 n2 H1 H2 m2 hfpS1 hfr1 hfr2 hfpS2 hm2
                  hdn1_2 hdn2 hcongr

private theorem binNat_do_arith_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 S Fr k Δ lps op fnm arg1 arg2 v1 v2 n1 n2 e' A m2} {Q : Post tExpOE}
    (hfp0 : LiveFootprint H0 S)
    (hfpS1 : LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = arg1)))
    (hfr1 : FreshOwnedH H0 H1 S arg1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = arg1)) arg2)
    (hfpS2 : LiveFootprint H2 (HeapReach H2 (fun p =>
      HeapReach H1 (fun q => S q ∨ q = arg1) p ∨ p = arg2)))
    (hm2 : invH H2 Fr Δ lps k m2) (hdn1 : LiveNatIn H2 v1 n1) (hdn2 : LiveNatIn H2 v2 n2)
    (hop : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
      op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32)
    (hcongr : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2)) A)
    (hred : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2))
      (trNatLit (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2)) A)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H0 S Fr k Δ lps e' A Q) :
    mTcStPool tc (fun _ pool' =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (rt, pool', op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc tc rRaw
            (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (true, true, res, 0#32, ()) m'))))) m2 := by
  obtain ⟨_, R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs H2 Fr Δ lps k m2 hm2
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  wcall hext (hl.reduceNatBinop_ok H2 _ Fr Δ lps k op v1 v2 n1 n2 m2 _ hm2 hfpS2 hdn1 hdn2
    fun rRaw H3 m3 hbr3 hm3 hr => ?_)
  refine wcAdoptExprH hext hl hm3 (liveFootprint_mono_on hfpS2 hbr3.1)
    (fun ec H4 m4 hbr4 hm4 =>
      binNat_drop2_fail_castB hl hext hfp0 hfpS1 hfr1 hfr2 (borrowStepH_trans hbr3 hbr4) hm4 hQ)
    (fun hr0 => ?_)
  obtain ⟨hfrR, hdArith, _⟩ := hr hr0
  exact binNat_drop2_ret_castB hl hext hfp0 hfpS1 hfr1 hfr2 hfrR hm3 (hdArith hop) rfl
    (trExprCohSub_of_noProj trivial) .lit (.trans hcongr hred) hQ

/-- Field 2: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_reduce_bin_nat_op` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.reduce_bin_nat_op_realizes` verbatim! -/
theorem reduce_bin_nat_op_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps op e cs fnm a1E a2E e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hop : LkNatBinOpMatch op fnm)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnf : TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcReduceBinNatOpSpec Γc (rt, tc, op, e, cs, ()) m Q (fun _ _ _ _ => False) := by
  have hopDisj : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
      op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32 := by
    rcases hop with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  dsimp only [leanTcReduceBinNatOpSpec]
  refine binNat_args_prefix_castB hmE hl hext hm hfp hSe hd hlc hcoh htr heT hWhnf hQ
    (cont := fun arg1 arg2 v1 v2 =>
    mTcStPool tc (fun _ pool' =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (rt, pool', op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc tc rRaw
            (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res m5 =>
              if cs = true then
                cGet Γc res 0#32 (fun lit => cGet Γc lit 0#32 (fun rnat =>
                  cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (rnat, ()) (fun nb =>
                    cCall1 Γc "lk_tc_check_nat_size" t2 i32 (tc, nb, ()) (fun okS m6 =>
                      if okS = 0#32 then
                        mRd32 (tc + 72#64) (fun ec => cDec Γc rt res (cDec Γc rt arg2
                          (cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m')))) m6
                      else cDec Γc rt arg2 (cDec Γc rt arg1
                        (fun m' => Q (true, true, res, 0#32, ()) m')) m6)))) m5
              else cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m')) m5))))
    fun arg1 arg2 v1 v2 n1 n2 H1 H2 m2 hfpS1 hfr1 hfr2 hfpS2 hm2 hdn1 hdn2 hcongr => ?_
  obtain ⟨_, R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs H2 Fr Δ lps k m2 hm2
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  wcall hext (hl.reduceNatBinop_ok H2 _ Fr Δ lps k op v1 v2 n1 n2 m2 _ hm2 hfpS2 hdn1 hdn2
    fun rRaw H3 m3 hbr3 hm3 hrRaw => ?_)
  refine wcAdoptExprH hext hl hm3 (liveFootprint_mono_on hfpS2 hbr3.1)
    (fun ec H4 m4 hbr4 hm4 =>
      binNat_drop2_fail_castB hl hext hfp hfpS1 hfr1 hfr2 (borrowStepH_trans hbr3 hbr4) hm4 hQ)
    (fun hr0 => ?_)
  obtain ⟨hfrR, hdArith, _⟩ := hrRaw hr0
  have hdRes := hdArith hopDisj
  have hred := hr.natOps.nat_binop (Or.inl hop) (IsDefEqCastB.refl_r hcongr)
  have hRetOk : ∀ m6, invH H3 Fr Δ lps k m6 →
      cDec Γc rt arg2 (cDec Γc rt arg1 (fun m' => Q (true, true, rRaw, 0#32, ()) m')) m6 :=
    fun m6 hm6 => binNat_drop2_ret_castB hl hext hfp hfpS1 hfr1 hfr2 hfrR hm6 hdRes rfl
      (trExprCohSub_of_noProj trivial) .lit (.trans hcongr hred) hQ
  cases cs
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hRetOk m3 hm3
  · simp only [↓reduceIte]
    refine wcGetLitH hext hl hm3 hdRes fun lit hlit _ => ?_
    refine wcGetLitNatH hext hl hm3 hlit fun rnat hrnat => ?_
    wcall hext (hl.natSizeInBytes_ok H3 Fr Δ lps k rnat
      (UnivTcWhnfDeepWpBase.lkNatBinOpEval op n1 n2) m3 _ hm3 hrnat fun nb => ?_)
    wcall hext (hl.checkNatSize_ok H3 Fr Δ lps k nb m3 _ hm3 fun (okS, ()) m4 hm4 => ?_); dsimp only
    by_cases hok0 : okS = 0#32
    · rw [ite_eq_left hok0]
      obtain ⟨ec, Rec, hmec⟩ := hl.inv_err H3 Fr Δ lps k m4 hm4
      refine ⟨ec, Rec, hmec, ?_⟩
      wcall hext (hl.dec_drop_ok H3 _ Fr Δ lps k rRaw m4 _ hm4
        (liveFootprint_mono_on hfpS2 hfrR.1.1) hfrR.2.1 fun _ H4 m5 hst4 hm5 =>
        binNat_drop2_fail_castB hl hext hfp hfpS1 hfr1 hfr2
          (freshOwnedH_drop_to_borrow hfpS2 (hl.inv_wf hm4) (hl.inv_noDangling hm4)
            (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrR hst4)
          hm5 hQ)
    · rw [ite_eq_right hok0]; exact hRetOk m4 hm4

/-- Field 3: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_reduce_pow` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.reduce_pow_realizes` verbatim! -/
theorem reduce_pow_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e fnm a1E a2E e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hfnm : fnm = lkStrName2 "Nat" "pow")
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnf : TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcReducePowSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  subst hfnm
  dsimp only [leanTcReducePowSpec]
  refine binNat_args_prefix_castB hmE hl hext hm hfp hSe hd hlc hcoh htr heT hWhnf hQ
    (cont := fun arg1 arg2 base exp =>
    cCall1 Γc "lk_tc_get_count_arg" t2 i64 (tc, exp, ()) (fun cnt m5 =>
      let doPow (m6 : Mem 64) : Prop :=
        mTcStPool tc (fun _ pool' =>
          cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
            (rt, pool', 8#32, base, exp, ()) (fun rRaw =>
              mAdoptExpr Γc tc rRaw
                (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m')))
                (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, true, res, 0#32, ()) m'))))) m6
      if cnt = 0xFFFFFFFFFFFFFFFF#64 then
        mRd32 (tc + 72#64) (fun ec => cDec Γc rt arg2
          (cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
      else if base ≠ 1#64 ∧ base ≠ 3#64 ∧ cnt ≠ 0#64 then
        cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (base, ()) (fun bsz =>
          mRd64 (tc + 112#64) (fun maxSz m6 =>
            if (maxSz / cnt).ult bsz = true then
              mTcFail Γc tc 16#32 0#64 0#64 0#64 (fun ec =>
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m'))) m6
            else doPow m6)) m5
      else doPow m5))
    fun arg1 arg2 base exp n1 n2 H1 H2 m2 hfpS1 hfr1 hfr2 hfpS2 hm2 hdn1 hdn2 hcongr => ?_
  have hred := hr.natOps.nat_binop (Or.inr (Or.inl ⟨rfl, rfl⟩)) (IsDefEqCastB.refl_r hcongr)
  have hdoPow : ∀ m6, invH H2 Fr Δ lps k m6 →
      mTcStPool tc (fun _ pool' =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (rt, pool', 8#32, base, exp, ()) (fun rRaw =>
            mAdoptExpr Γc tc rRaw
              (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m6 := fun m6 hm6 =>
    binNat_do_arith_castB hl hext hfp hfpS1 hfr1 hfr2 hfpS2 hm6 hdn1 hdn2 (by simp) hcongr hred hQ
  wcall hext (hl.getCountArg_ok H2 Fr Δ lps k exp n2 m2 _ hm2 hdn2 fun (cnt, ()) m5 hm5 => ?_)
  dsimp only
  by_cases hcnt : cnt = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hcnt]
    obtain ⟨ec, Rec, hmec⟩ := hl.inv_err H2 Fr Δ lps k m5 hm5
    exact ⟨ec, Rec, hmec, binNat_drop2_fail_castB hl hext hfp hfpS1 hfr1 hfr2
      (borrowStepH_refl_b _ H2) hm5 hQ⟩
  · rw [ite_eq_right hcnt]
    by_cases hbig : base ≠ 1#64 ∧ base ≠ 3#64 ∧ cnt ≠ 0#64
    · rw [ite_eq_left hbig]
      wcall hext (hl.natSizeInBytes_ok H2 Fr Δ lps k base n1 m5 _ hm5 hdn1 fun bsz => ?_)
      obtain ⟨maxSz, Rm, hmM⟩ := hl.inv_nat_max H2 Fr Δ lps k m5 hm5
      refine ⟨maxSz, Rm, hmM, ?_⟩; dsimp only
      by_cases hov : (maxSz / cnt).ult bsz = true
      · rw [ite_eq_left hov]
        exact wcFailH hext hl hm5 hfpS2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun _ _ m7 hbr3 hm7 => binNat_drop2_fail_castB hl hext hfp hfpS1 hfr1 hfr2 hbr3 hm7 hQ
      · rw [ite_eq_right hov]; exact hdoPow m5 hm5
    · rw [ite_eq_right hbig]; exact hdoPow m5 hm5

/-- Field 4: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_reduce_shiftLeft` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.reduce_shiftLeft_realizes` verbatim! -/
theorem reduce_shiftLeft_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e fnm a1E a2E e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hfnm : fnm = lkStrName2 "Nat" "shiftLeft")
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnf : TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcReduceShiftLeftSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  subst hfnm
  dsimp only [leanTcReduceShiftLeftSpec]
  refine binNat_args_prefix_castB hmE hl hext hm hfp hSe hd hlc hcoh htr heT hWhnf hQ
    (cont := fun arg1 arg2 v0 sh m4 =>
    let doShl (m5 : Mem 64) : Prop :=
      mTcStPool tc (fun _ pool' =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (rt, pool', 14#32, v0, sh, ()) (fun rRaw =>
            mAdoptExpr Γc tc rRaw
              (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m5
    if v0 ≠ 1#64 then
      cCall1 Γc "lk_tc_get_count_arg" t2 i64 (tc, sh, ()) (fun cnt m5 =>
        if cnt = 0xFFFFFFFFFFFFFFFF#64 then
          mRd32 (tc + 72#64) (fun ec => cDec Γc rt arg2
            (cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
        else cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (v0, ()) (fun bsz =>
          mRd64 (tc + 112#64) (fun maxSz m6 =>
            if maxSz.ult bsz = true ∨ (maxSz - bsz).ult ((cnt >>> 3#64) + 1#64) = true then
              mTcFail Γc tc 16#32 0#64 0#64 0#64 (fun ec =>
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m'))) m6
            else doShl m6)) m5) m4
    else doShl m4)
    fun arg1 arg2 v0 sh n1 n2 H1 H2 m2 hfpS1 hfr1 hfr2 hfpS2 hm2 hdn1 hdn2 hcongr => ?_
  have hred := hr.natOps.nat_binop (Or.inr (Or.inr ⟨rfl, rfl⟩)) (IsDefEqCastB.refl_r hcongr)
  have hdoShl : ∀ m5, invH H2 Fr Δ lps k m5 →
      mTcStPool tc (fun _ pool' =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (rt, pool', 14#32, v0, sh, ()) (fun rRaw =>
            mAdoptExpr Γc tc rRaw
              (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m5 := fun m5 hm5 =>
    binNat_do_arith_castB hl hext hfp hfpS1 hfr1 hfr2 hfpS2 hm5 hdn1 hdn2 (by simp) hcongr hred hQ
  by_cases hv1 : v0 ≠ 1#64
  · rw [ite_eq_left hv1]
    wcall hext (hl.getCountArg_ok H2 Fr Δ lps k sh n2 m2 _ hm2 hdn2 fun (cnt, ()) m5 hm5 => ?_)
    dsimp only
    by_cases hcnt : cnt = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hcnt]
      obtain ⟨ec, Rec, hmec⟩ := hl.inv_err H2 Fr Δ lps k m5 hm5
      exact ⟨ec, Rec, hmec, binNat_drop2_fail_castB hl hext hfp hfpS1 hfr1 hfr2
        (borrowStepH_refl_b _ H2) hm5 hQ⟩
    · rw [ite_eq_right hcnt]
      wcall hext (hl.natSizeInBytes_ok H2 Fr Δ lps k v0 n1 m5 _ hm5 hdn1 fun bsz => ?_)
      obtain ⟨maxSz, Rm, hmM⟩ := hl.inv_nat_max H2 Fr Δ lps k m5 hm5
      refine ⟨maxSz, Rm, hmM, ?_⟩; dsimp only
      by_cases hov : maxSz.ult bsz = true ∨ (maxSz - bsz).ult ((cnt >>> 3#64) + 1#64) = true
      · rw [ite_eq_left hov]
        exact wcFailH hext hl hm5 hfpS2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun _ _ m7 hbr3 hm7 => binNat_drop2_fail_castB hl hext hfp hfpS1 hfr1 hfr2 hbr3 hm7 hQ
      · rw [ite_eq_right hov]; exact hdoShl m5 hm5
  · rw [ite_eq_right hv1]; exact hdoShl m2 hm2

/-- Field 5: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_reduce_bin_nat_pred` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.reduce_bin_nat_pred_realizes` verbatim! -/
theorem reduce_bin_nat_pred_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps op e fnm a1E a2E e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hop : LkNatPredMatch op fnm)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnf : TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcReduceBinNatPredSpec Γc (rt, tc, op, e, ()) m Q (fun _ _ _ _ => False) := by
  have hopDisj : op = 9#32 ∨ op = 10#32 := by rcases hop with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  dsimp only [leanTcReduceBinNatPredSpec]
  refine binNat_args_prefix_castB hmE hl hext hm hfp hSe hd hlc hcoh htr heT hWhnf hQ
    (cont := fun arg1 arg2 v1 v2 =>
    mTcStPool tc (fun _ pool' =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (rt, pool', op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc tc rRaw
            (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (true, true, res, 0#32, ()) m'))))))
    fun arg1 arg2 v1 v2 n1 n2 H1 H2 m2 hfpS1 hfr1 hfr2 hfpS2 hm2 hdn1 hdn2 hcongr => ?_
  obtain ⟨_, R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs H2 Fr Δ lps k m2 hm2
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  wcall hext (hl.reduceNatBinop_ok H2 _ Fr Δ lps k op v1 v2 n1 n2 m2 _ hm2 hfpS2 hdn1 hdn2
    fun rRaw H3 m3 hbr3 hm3 hrRaw => ?_)
  refine wcAdoptExprH hext hl hm3 (liveFootprint_mono_on hfpS2 hbr3.1)
    (fun ec H4 m4 hbr4 hm4 =>
      binNat_drop2_fail_castB hl hext hfp hfpS1 hfr1 hfr2 (borrowStepH_trans hbr3 hbr4) hm4 hQ)
    (fun hr0 => ?_)
  obtain ⟨hfrR, _, hdPred⟩ := hrRaw hr0
  have hred := hr.natOps.nat_pred hop (IsDefEqCastB.refl_r hcongr)
  have htrBool : TrExprS env lkenv lps Δ
      (.const (if UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
        else lkStrName2 "Bool" "false") [])
      (vBoolCtor (UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2)) := by
    cases UnivTcWhnfDeepWpBase.lkNatPredEval op n1 n2 <;> exact .const rfl
  exact binNat_drop2_ret_castB hl hext hfp hfpS1 hfr1 hfr2 hfrR hm3 (hdPred hopDisj) rfl
    (trExprCohSub_of_noProj trivial) htrBool (.trans hcongr hred) hQ

/-! ## 3. Field 6: `reduce_nat_castB_wp` (`leanTcReduceNatSpec`) -/

/-- Field 6: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_reduce_nat` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.reduce_nat_realizes` verbatim! -/
theorem reduce_nat_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnf : TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hBinNat : ∀ {H0 S0 Fr0 op x cs fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LkNatBinOpMatch op fnm →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      OptDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (rt, tc, op, x, cs, ()) m' Q'
        (fun _ _ _ _ => False))
    (hPow : ∀ {H0 S0 Fr0 x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → fnm = lkStrName2 "Nat" "pow" →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      OptDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_reduce_pow" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hShl : ∀ {H0 S0 Fr0 x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → fnm = lkStrName2 "Nat" "shiftLeft" →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      OptDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hPred : ∀ {H0 S0 Fr0 op x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LkNatPredMatch op fnm →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      OptDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (rt, tc, op, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcReduceNatSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlcE, hcohE, htrE⟩ := hd
  dsimp only [leanTcReduceNatSpec]
  wcall hext (hl.getAppNumArgs_ok H Fr Δ lps k e eE m _ hm hdE fun nargs hnargs => ?_); dsimp only
  rcases hnargs with ⟨hdE0, argEs, hsp, hlen, _⟩
  by_cases hn1 : nargs = 1#64
  · rw [ite_eq_left hn1]
    have h1 : argEs.length = 1 := by rw [hlen, hn1]; rfl
    rcases argEs with _ | ⟨aE, _ | _⟩ <;> try cases h1
    dsimp only [lkMkAppSpine, List.foldl] at hsp; subst hsp
    refine wcGetAppFnH hext hl hm hdE fun f hdF _ _ => ?_
    refine wcTagExprH hext hl hm hdF fun ft h4 _ _ => ?_
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft]
      exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
    · rw [ite_eq_right hft]
      obtain ⟨fnm, us, rfl⟩ := h4 (Decidable.of_not_not hft)
      refine wcGetConstLvlsH hext hl hm hdF fun lvls _ _ _ hlv => ?_
      by_cases hlv0 : (lvls &&& 1#64) = 0#64
      · rw [ite_eq_left hlv0]
        exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
      · rw [ite_eq_right hlv0]
        have husNil : us = [] := hlv hlv0; subst husNil
        refine wcGetConstNmH hext hl hm hdF fun fnmP hfn _ => ?_
        wcall hext (hl.nameIsNatOp_ok H Fr Δ lps k fnmP fnm m _ hm hfn
          fun op h1op _ _ _ _ => ?_); dsimp only
        by_cases hop1 : op ≠ 1#32
        · rw [ite_eq_left hop1]
          exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
        · rw [ite_eq_right hop1]
          have hsuccNm : fnm = lkStrName2 "Nat" "succ" := h1op (Decidable.of_not_not hop1)
          subst hsuccNm
          refine wcNatDepthEnterH hext hl hm hfp
            (fun H1 m1 hbr1 hm1 => wcErrCodeH hext hl hm1 (liveFootprint_mono_on hfp hbr1.1)
              fun ec H2 m2 hbr2 hm2 =>
                hQ false false 0#64 ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2
                  fun hc => by cases hc)
            (fun m7 hm7 => ?_)
          dsimp only [leanTcReduceNatSuccBody]
          have hqExitFail : ∀ ok ec H1 m', BorrowStepH S H H1 → invH H1 Fr Δ lps k m' →
              scopedNatDepthExit tc (fun m'' => Q (ok, false, 0#64, ec, ()) m'') m' :=
            fun ok ec H1 m' hbr1 hm' => wcNatDepthExitH hl hm' fun m'' hm'' =>
              hQ ok false 0#64 ec H1 m'' hbr1 hm'' fun _ hc => by cases hc
          have hlcA := ((lkExprLC_app_iff _ _).mp hlcE).2
          have hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ aE := hcohE.2.2
          cases htrE with
          | app htrS htrA =>
            cases htrS with
            | const hls =>
              cases hls
              obtain ⟨_, _, hsuccT, haT⟩ := hmE.metaCast.app_inv heT
              refine wcGetAppArgH hext hl hm7 hdE fun a hdA _ hSa => ?_
              refine cCall_intro (hWhnf hm7 hfp (hSa hfp.1 hSe) hdA hlcA hcohA htrA haT
                fun okA arg errA H1 m9 hbr1 hm9 hokA => ?_); dsimp only
              cases okA
              · simp only [↓reduceIte]; exact hqExitFail false errA H1 m9 hbr1 hm9
              · simp only [Bool.true_eq_false, ↓reduceIte]
                obtain ⟨hfrArg, a', ⟨aE', hdA', _, _, htrA'⟩, hdeqA⟩ := hokA rfl
                have hfp1 := liveFootprint_mono_on hfp hbr1.1
                wcall hext (hl.exprToNatVal_ok H1 Fr Δ lps k arg aE' m9 _ hm9 hdA'
                  fun v0 hv0 => ?_); dsimp only
                by_cases hv00 : v0 = 0#64
                · rw [ite_eq_left hv00]
                  wcall hext (hl.dec_drop_ok H1 S Fr Δ lps k arg m9 _ hm9 hfp1 hfrArg.2.1
                    fun _ H2 m11 hst2 hm11 =>
                    hqExitFail true 0#32 H2 m11
                      (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm9) (hl.inv_noDangling hm9)
                        (hl.inv_wf hm11) (hl.inv_noDangling hm11) hfrArg hst2) hm11)
                · rw [ite_eq_right hv00]
                  obtain ⟨n, hdn, _, haEq⟩ := hv0 hv00
                  have haLit : a' = trNatLit n := haEq a' htrA'
                  let S1 := HeapReach H1 (fun p => S p ∨ p = arg)
                  have hfpS1 : LiveFootprint H1 S1 :=
                    liveFootprint_extend_b (hl.inv_noDangling hm9) hfp1
                      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdA')
                  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                  have hDropArg : ∀ ec Hx mx, BorrowStepH S1 H1 Hx → invH Hx Fr Δ lps k mx →
                      cDec Γc rt arg (scopedNatDepthExit tc
                        (fun m'' => Q (false, false, 0#64, ec, ()) m'')) mx :=
                    fun ec Hx mx hbrx hmx => by
                    have hfrArgX := freshOwnedH_comp_borrow hfp hSsub1
                      (TwoZoneReach.root (Or.inr rfl)) (hl.inv_wf hmx) (hl.inv_noDangling hmx)
                      hfrArg hbrx
                    wcall hext (hl.dec_drop_ok Hx S Fr Δ lps k arg mx _ hmx
                      (liveFootprint_mono_on hfp hfrArgX.1.1) hfrArgX.2.1 fun _ Hy my hsty hmy =>
                      hqExitFail false ec Hy my
                        (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hmx) (hl.inv_noDangling hmx)
                          (hl.inv_wf hmy) (hl.inv_noDangling hmy) hfrArgX hsty) hmy)
                  obtain ⟨_, R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs H1 Fr Δ lps k m9 hm9
                  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
                  wcall hext (hl.natSucc_ok H1 S1 Fr Δ lps k v0 n m9 _ hm9 hfpS1 hdn
                    fun v1Raw H2 m11 hbr2 hm11 hv1 => ?_)
                  refine wcAdoptExprH hext hl hm11 (liveFootprint_mono_on hfpS1 hbr2.1)
                    (fun ec H3 m12 hbr3 hm12 =>
                      hDropArg ec H3 m12 (borrowStepH_trans hbr2 hbr3) hm12)
                    (fun hv10 => ?_)
                  obtain ⟨hfrV1, hdn1⟩ := hv1 hv10
                  wcall hext (hl.natSizeInBytes_ok H2 Fr Δ lps k v1Raw (n + 1) m11 _ hm11 hdn1
                    fun nb => ?_)
                  wcall hext (hl.checkNatSize_ok H2 Fr Δ lps k nb m11 _ hm11
                    fun (okS, ()) m13 hm13 => ?_); dsimp only
                  by_cases hokS : okS = 0#32
                  · rw [ite_eq_left hokS]
                    obtain ⟨ec, Rec, hmec⟩ := hl.inv_err H2 Fr Δ lps k m13 hm13
                    refine ⟨ec, Rec, hmec, ?_⟩
                    wcall hext (hl.dec_drop_ok H2 S1 Fr Δ lps k v1Raw m13 _ hm13
                      (liveFootprint_mono_on hfpS1 hbr2.1) hfrV1.2.1 fun _ H3 m14 hst3 hm14 =>
                      hDropArg ec H3 m14 (freshOwnedH_drop_to_borrow hfpS1 (hl.inv_wf hm13)
                        (hl.inv_noDangling hm13) (hl.inv_wf hm14) (hl.inv_noDangling hm14)
                        hfrV1 hst3) hm14)
                  · rw [ite_eq_right hokS]
                    wcall hext (hl.litMkNat_ok H2 S1 Fr Δ lps k v1Raw (n + 1) m13 _ hm13
                      (liveFootprint_mono_on hfpS1 hbr2.1) hdn1 hfrV1.2.1
                      fun litRaw H3 m14 hcLit hm14 hlit => ?_)
                    have ⟨hbr13, hfrLitC⟩ := consumingStep1H_comp_fresh hfpS1 (hl.inv_wf hm14)
                      (hl.inv_noDangling hm14) hfrV1 hcLit
                    refine wcAdoptExprH hext hl hm14 (liveFootprint_mono_on hfpS1 hbr13.1)
                      (fun ec H4 m15 hbr4 hm15 => by
                        wcall hext (hl.dec_one_ok H4 Fr Δ lps k m15 _ hm15 fun _ m16 hm16 =>
                          hDropArg ec H4 m16 (borrowStepH_trans hbr13 hbr4) hm16))
                      (fun hlitNe => ?_)
                    have hfrLit := hfrLitC hlitNe
                    wcall hext (hl.exprMkLit_ok H3 S1 Fr Δ lps k litRaw (.natVal (n + 1)) m14 _
                      hm14 (liveFootprint_mono_on hfpS1 hbr13.1) (hlit hlitNe) hfrLit.2.1
                      fun reRaw H4 m15 hcRe hm15 hre => ?_)
                    have ⟨hbr14, hfrReC⟩ := consumingStep1H_comp_fresh hfpS1 (hl.inv_wf hm15)
                      (hl.inv_noDangling hm15) hfrLit hcRe
                    refine wcAdoptExprH hext hl hm15 (liveFootprint_mono_on hfpS1 hbr14.1)
                      (fun ec H5 m16 hbr5 hm16 => by
                        wcall hext (hl.dec_one_ok H5 Fr Δ lps k m16 _ hm16 fun _ m17 hm17 => ?_)
                        wcall hext (hl.dec_one_ok H5 Fr Δ lps k m17 _ hm17 fun _ m18 hm18 =>
                          hDropArg ec H5 m18 (borrowStepH_trans hbr14 hbr5) hm18))
                      (fun hreNe => ?_)
                    have hfrRe := hfrReC hreNe
                    have hdRe := hre hreNe
                    wcall hext (hl.dec_one_ok H4 Fr Δ lps k m15 _ hm15 fun _ m16 hm16 => ?_)
                    wcall hext (hl.dec_one_ok H4 Fr Δ lps k m16 _ hm16 fun _ m17 hm17 => ?_)
                    have hfpS4 := liveFootprint_mono_on hfp
                      (borrowStepH_trans hbr1 (borrowStepH_anti hSsub1 hbr14)).1
                    let Sre := HeapReach H4 (fun p => S p ∨ p = reRaw)
                    have hfpSre : LiveFootprint H4 Sre :=
                      liveFootprint_extend_b (hl.inv_noDangling hm17) hfpS4
                        (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdRe)
                    have hDrop := decDropSafe_of_fresh_keep hfp
                      (hl.inv_wf hm17) (hl.inv_noDangling hm17) hfrArg hfrRe
                    wcall hext (hl.dec_drop_ok H4 Sre Fr Δ lps k arg m17 _ hm17 hfpSre hDrop
                      fun _ H5 m18 hst5 hm18 => ?_)
                    refine wcNatDepthExitH hl hm18 fun m19 hm19 => ?_
                    have hfrFinal : FreshOwnedH H H5 S reRaw :=
                      freshOwnedH_drop_keep_other hfp (hl.inv_wf hm17) (hl.inv_noDangling hm17)
                        (hl.inv_wf hm19) (hl.inv_noDangling hm19) hfrArg hfrRe hst5
                    have hdRe5 := liveExprIn_mono_on hst5.1 hfpSre.1
                      (TwoZoneReach.root (Or.inr rfl)) hdRe
                    have hcongr := hmE.metaCast.defeq_cast (.appDF hsuccT (haLit ▸ hdeqA)) heT
                    have hred := hr.natOps.nat_succ (IsDefEqCastB.refl_r hcongr)
                    exact hQ true true reRaw 0#32 H5 m19 hfrFinal.1 hm19 fun _ _ =>
                      ⟨hfrFinal, trNatLit (n + 1),
                        ⟨_, hdRe5, rfl, trExprCohSub_of_noProj trivial, .lit⟩,
                        .trans hcongr hred⟩
  · rw [ite_eq_right hn1]
    by_cases hn2 : nargs = 2#64
    · rw [ite_eq_left hn2]
      have h2 : argEs.length = 2 := by rw [hlen, hn2]; rfl
      rcases argEs with _ | ⟨a1E, _ | ⟨a2E, _ | _⟩⟩ <;> try cases h2
      dsimp only [lkMkAppSpine, List.foldl] at hsp; subst hsp
      refine wcGetAppFnH hext hl hm hdE fun ef hdEf _ _ => ?_
      refine wcGetAppFnH hext hl hm hdEf fun f hdF _ _ => ?_
      refine wcTagExprH hext hl hm hdF fun ft h4 _ _ => ?_
      by_cases hft : ft ≠ 4#32
      · rw [ite_eq_left hft]
        exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
      · rw [ite_eq_right hft]
        obtain ⟨fnm, us, rfl⟩ := h4 (Decidable.of_not_not hft)
        refine wcGetConstLvlsH hext hl hm hdF fun lvls _ _ _ hlv => ?_
        by_cases hlv0 : (lvls &&& 1#64) = 0#64
        · rw [ite_eq_left hlv0]
          exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
        · rw [ite_eq_right hlv0]
          have husNil : us = [] := hlv hlv0; subst husNil
          refine wcGetConstNmH hext hl hm hdF fun fnmP hfn _ => ?_
          wcall hext (hl.nameIsNatOp_ok H Fr Δ lps k fnmP fnm m _ hm hfn
            fun op _ hbin hpow hprd hshl => ?_); dsimp only
          by_cases hop01 : op = 0#32 ∨ op = 1#32
          · rw [ite_eq_left hop01]
            exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
          · rw [ite_eq_right hop01]
            refine wcNatDepthEnterH hext hl hm hfp
              (fun H1 m1 hbr1 hm1 => wcErrCodeH hext hl hm1 (liveFootprint_mono_on hfp hbr1.1)
                fun ec H2 m2 hbr2 hm2 =>
                  hQ false false 0#64 ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2
                    fun hc => by cases hc)
              (fun m8 hm8 => ?_)
            dsimp only [leanTcReduceNatBinBody]
            have hqExit : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
                (ok = true → hv = true → FreshOwnedH H H' S r ∧
                  ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
                    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
                scopedNatDepthExit tc (fun m'' => Q (ok, hv, r, err, ()) m'') m' :=
              fun ok hv r err H' m' hbr' hm' hres => wcNatDepthExitH hl hm' fun m'' hm'' =>
                hQ ok hv r err H' m'' hbr' hm'' hres
            by_cases hc1 : op = 2#32 ∨ op = 3#32 ∨ op = 4#32
            · rw [ite_eq_left hc1]
              have hmB := hbin (by rcases hc1 with h | h | h <;> simp [h])
              exact cCall_intro (hBinNat hm8 hfp hSe hmB hdE hlcE hcohE htrE heT hqExit)
            · rw [ite_eq_right hc1]; by_cases hc8 : op = 8#32
              · rw [ite_eq_left hc8]
                exact cCall_intro (hPow hm8 hfp hSe (hpow hc8) hdE hlcE hcohE htrE heT hqExit)
              · rw [ite_eq_right hc8]
                by_cases hc2 : op = 7#32 ∨ op = 6#32 ∨ op = 5#32 ∨ op = 11#32 ∨
                    op = 12#32 ∨ op = 13#32 ∨ op = 15#32
                · rw [ite_eq_left hc2]
                  have hmB := hbin (by rcases hc2 with h | h | h | h | h | h | h <;> simp [h])
                  exact cCall_intro (hBinNat hm8 hfp hSe hmB hdE hlcE hcohE htrE heT hqExit)
                · rw [ite_eq_right hc2]; by_cases hcP : op = 9#32 ∨ op = 10#32
                  · rw [ite_eq_left hcP]
                    exact cCall_intro (hPred hm8 hfp hSe (hprd hcP) hdE hlcE hcohE htrE heT hqExit)
                  · rw [ite_eq_right hcP]; by_cases hc14 : op = 14#32
                    · rw [ite_eq_left hc14]
                      exact cCall_intro
                        (hShl hm8 hfp hSe (hshl hc14) hdE hlcE hcohE htrE heT hqExit)
                    · rw [ite_eq_right hc14]
                      exact hqExit true false 0#64 0#32 H m8 (borrowStepH_refl_b S H) hm8
                        fun _ hc => by cases hc
    · rw [ite_eq_right hn2]
      exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc

/-! ## 4. Field 7: `whnf_core_app_castB_wp` (`leanTcWhnfCoreApp` + `leanTcWhnfBetaLoop`) -/

private theorem whnf_beta_loop_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H Fr k Δ lps sz f' cont} :
    ∀ (rem : Nat) {curF mCnt : BitVec 64} {nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo}
      {doms : List VExpr} {dom' body' : VExpr} {m : Mem 64},
      mCnt.toNat + rem = sz.toNat → sz.toNat < 2 ^ 61 →
      doms.length + 1 = mCnt.toNat →
      f' = VExpr.lams (doms ++ [dom']) body' →
      LiveExprIn H curF (.lam nm domE bodyE bi) →
      bodyE.structLooseBVarRange ≤ mCnt.toNat →
      (∀ b1 b2,
        TrExprS env lkenv lps
          ((doms ++ [dom']).foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 →
        TrExprS env lkenv lps
          ((doms ++ [dom']).foldl (fun acc d => acc.pushLam none d) Δ) bodyE b2 →
        TrExprSCohB InBound bud env oc lkenv lps v
          ((doms ++ [dom']).foldl (fun acc d => acc.pushLam none d) Δ)
          ((doms ++ [dom']).foldl (fun acc d => acc.pushLam none d) Δ) bodyE b1 b2) →
      TrExprS env lkenv lps
        ((doms ++ [dom']).foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
      invH H Fr Δ lps k m →
      (∀ curF1 mCnt1 nm1 domE1 bodyE1 bi1 (doms1 : List VExpr) body1',
        1 ≤ mCnt1.toNat → mCnt1.toNat ≤ sz.toNat → doms1.length = mCnt1.toNat →
        f' = VExpr.lams doms1 body1' →
        LiveExprIn H curF1 (.lam nm1 domE1 bodyE1 bi1) →
        bodyE1.structLooseBVarRange ≤ mCnt1.toNat →
        (∀ b1 b2,
          TrExprS env lkenv lps (doms1.foldl (fun acc d => acc.pushLam none d) Δ) bodyE1 b1 →
          TrExprS env lkenv lps (doms1.foldl (fun acc d => acc.pushLam none d) Δ) bodyE1 b2 →
          TrExprSCohB InBound bud env oc lkenv lps v
            (doms1.foldl (fun acc d => acc.pushLam none d) Δ)
            (doms1.foldl (fun acc d => acc.pushLam none d) Δ) bodyE1 b1 b2) →
        TrExprS env lkenv lps (doms1.foldl (fun acc d => acc.pushLam none d) Δ)
          bodyE1 body1' → cont curF1 mCnt1 m) →
      leanTcWhnfBetaLoop Γc sz cont (rem + 1) curF mCnt m
  | rem, curF, mCnt, nm, domE, bodyE, bi, doms, dom', body', m,
      hsum, hszLt, hdlen, hfEq, hdCur, hbvr, hcohBody, htrBody, hm, hExit => by
    dsimp only [leanTcWhnfBetaLoop]
    refine wcGetLamBodyH hext hl hm hdCur fun bodyP hdBody _ => ?_
    refine wcTagExprH hext hl hm hdBody fun bt _ h6 _ => ?_
    by_cases hcond : bt = 6#32 ∧ mCnt.ult sz = true
    · rw [ite_eq_left hcond]
      obtain ⟨nm2, domE2, bodyE2, bi2, rfl⟩ := h6 hcond.1
      have hlt : mCnt.toNat < sz.toNat := (UnivTcWhnfDeepWpBase.bv64_ult_iff mCnt sz).mp hcond.2
      cases rem with
      | zero => omega
      | succ rem' =>
        cases htrBody with
        | lam hdom2 htrBody2 =>
          rename_i dom2' body2'
          refine wcGetLamBodyH hext hl hm hdCur fun bodyP2 hdBody2 _ => ?_
          have hm1Eq : (mCnt + 1#64).toNat = mCnt.toNat + 1 :=
            UnivTcWhnfDeepWpBase.bv64_add_toNat mCnt 1#64 (by simp; omega)
          have hfEq2 : f' = VExpr.lams ((doms ++ [dom']) ++ [dom2']) body2' :=
            hfEq.trans (VExpr.lams_append (doms ++ [dom']) [dom2'] body2').symm
          have hbvr2 : bodyE2.structLooseBVarRange ≤ (mCnt + 1#64).toNat := by
            simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr; omega
          have hcoh2 : ∀ b1 b2,
              TrExprS env lkenv lps
                (((doms ++ [dom']) ++ [dom2']).foldl (fun acc d => acc.pushLam none d) Δ)
                bodyE2 b1 →
              TrExprS env lkenv lps
                (((doms ++ [dom']) ++ [dom2']).foldl (fun acc d => acc.pushLam none d) Δ)
                bodyE2 b2 →
              TrExprSCohB InBound bud env oc lkenv lps v
                (((doms ++ [dom']) ++ [dom2']).foldl (fun acc d => acc.pushLam none d) Δ)
                (((doms ++ [dom']) ++ [dom2']).foldl (fun acc d => acc.pushLam none d) Δ)
                bodyE2 b1 b2 := by
            simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
              trExprSCohB_lam_body hdom2 hcohBody
          have htr2 : TrExprS env lkenv lps
              (((doms ++ [dom']) ++ [dom2']).foldl (fun acc d => acc.pushLam none d) Δ)
              bodyE2 body2' := by
            simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using htrBody2
          exact whnf_beta_loop_castB hl hext rem' (by omega) hszLt
            (by simp [hdlen, hm1Eq]) hfEq2 hdBody2 hbvr2 hcoh2 htr2 hm hExit
    · rw [ite_eq_right hcond]
      exact hExit curF mCnt nm domE bodyE bi (doms ++ [dom']) body' (by omega) (by omega)
        (by simp [hdlen]) hfEq hdCur hbvr hcohBody htrBody

private theorem whnf_core_app_same_castB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H H2 S Fr Fr1 k Δ lps e data sz f fE1 f' fE aE e' A cr cp cache argEs revPtrs argVs same m4 Q}
    (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.app fE aE)) (hlc : lkExprLC (.app fE aE))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app fE aE))
    (htr : TrExprS env lkenv lps Δ (.app fE aE) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hdata0 : data ≠ 0#64) (hbuf : hl.VecBuf Fr data revPtrs Fr1)
    (hsp : LkExpr.app fE aE = lkMkAppSpine fE1 argEs ∨
      (∀ (i : Nat) (hi : i < argEs.length),
        lkExprLC argEs[i] ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ argEs[i]))
    (hlenE : argEs.length = sz.toNat) (hlenP : revPtrs.length = sz.toNat)
    (hlenV : argVs.length = argEs.length)
    (htrArgs : ∀ (i : Nat) (hi : i < argEs.length),
      TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hlenV.symm ▸ hi)))
    (hargDen2 : ∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H2 (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i])
    (hfrF : FreshOwnedH H H2 S f) (hm4 : invH H2 Fr1 Δ lps k m4)
    (hdF1 : LiveExprIn H2 f fE1) (hlcF1 : lkExprLC fE1)
    (hcohF1 : TrExprCohSub InBound bud env oc lkenv lps v Δ fE1)
    (htrF1 : TrExprS env lkenv lps Δ fE1 f')
    (happsEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (VExpr.apps f' argVs) A)
    (hFreeErr : ∀ {H0} ec m', BorrowStepH S H H0 → invH H0 Fr1 Δ lps k m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γc rt 1#64
        (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m')
    (hStore : ∀ {H0} r r' m', FreshOwnedH H H0 S r → invH H0 Fr Δ lps k m' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ r r' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A →
      leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache r Q m')
    (hWhnfCoreC : ∀ {H0 S0 Fr0 x x' T cr' cp' ca' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False))
    (hRedRec : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcWhnfSameCont Γc rt tc st pool e data sz f cr cp cache Q same m4 := by
  have hfp2 := liveFootprint_mono_on hfp hfrF.1.1
  let Sf := HeapReach H2 (fun p => S p ∨ p = f)
  have hfpSf : LiveFootprint H2 Sf :=
    liveFootprint_extend_b (hl.inv_noDangling hm4) hfp2
      (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdF1)
  have hSsubF : ∀ p, S p → Sf p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hFInSf : Sf f := TwoZoneReach.root (Or.inr rfl)
  dsimp only [leanTcWhnfSameCont]
  by_cases hs2 : same = 2#32
  · rw [ite_eq_left hs2]
    refine wcFailH hext hl hm4 hfpSf (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H3 m5 hbr3 hm5 => ?_
    have hfrF3 := freshOwnedH_comp_borrow hfp hSsubF hFInSf
      (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrF hbr3
    wcall hext (hl.dec_drop_ok H3 S Fr1 Δ lps k f m5 _ hm5
      (liveFootprint_mono_on hfp hfrF3.1.1) hfrF3.2.1 fun _ H4 m6 hst4 hm6 =>
      hFreeErr ec m6 (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm5) (hl.inv_noDangling hm5)
        (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrF3 hst4) hm6)
  · rw [ite_eq_right hs2]; by_cases hs0 : same ≠ 0#32
    · rw [ite_eq_left hs0]
      have hdE2 := liveExprIn_mono_on hfrF.1.1 hfp.1 hSe hd
      refine cCall_intro (hRedRec hm4 hfpSf (hSsubF e hSe) ⟨.app fE aE, hdE2, hlc, hcoh, htr⟩ heT
        fun rawRr H3 m5 hbr3 hm5 hrr => ?_)
      refine wcAdoptTcOptResH hext hl hfpSf hbr3 hm5 (fun hne => (hrr hne).1)
        (fun ec H4 m6 hbr4 hm6 => by
          have hfrF4 := freshOwnedH_comp_borrow hfp hSsubF hFInSf
            (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrF hbr4
          wcall hext (hl.dec_drop_ok H4 S Fr1 Δ lps k f m6 _ hm6
            (liveFootprint_mono_on hfp hfrF4.1.1) hfrF4.2.1 fun _ H5 m7 hst5 hm7 =>
            hFreeErr ec m7 (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm6) (hl.inv_noDangling hm6)
              (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrF4 hst5) hm7))
        (by
          have hfpSf3 := liveFootprint_mono_on hfpSf hbr3.1
          have hdE3 := liveExprIn_mono_on hbr3.1 hfpSf.1 (hSsubF e hSe) hdE2
          wcall hext (hl.inc_ok H3 Sf Fr1 Δ lps k e m5 _ hm5 hfpSf3
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdE3) fun H3i m6 hbr3i hfrE hm6 => ?_)
          have hfrE2 : FreshOwnedH H2 H3i Sf e := freshOwnedH_borrow_pre hbr3 hfrE
          have hfpS3i := liveFootprint_mono_on hfp
            (borrowStepH_trans hfrF.1 (borrowStepH_anti hSsubF hfrE2.1)).1
          let Se := HeapReach H3i (fun p => S p ∨ p = e)
          have hdE3i := liveExprIn_mono_on hbr3i.1 hfpSf3.1 (hSsubF e hSe) hdE3
          have hfpSe : LiveFootprint H3i Se :=
            liveFootprint_extend_b (hl.inv_noDangling hm6) hfpS3i
              (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdE3i)
          have hDropF := decDropSafe_of_fresh_keep hfp
            (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrF hfrE2
          wcall hext (hl.dec_drop_ok H3i Se Fr1 Δ lps k f m6 _ hm6 hfpSe hDropF
            fun _ H4 m7 hst4 hm7 => ?_)
          have hfrFinal : FreshOwnedH H H4 S e :=
            freshOwnedH_drop_keep_other hfp (hl.inv_wf hm6) (hl.inv_noDangling hm6)
              (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrF hfrE2 hst4
          refine wcVecFreeH hext hl hbuf hm7 fun m8 hm8 => ?_
          wcall hext (hl.dec_one_ok H4 Fr Δ lps k m8 _ hm8 fun _ m9 hm9 =>
            wcRecDepthExitH hl hm9 fun m10 hm10 =>
              hQ true e 0#32 H4 m10 hfrFinal.1 hm10 fun _ =>
                ⟨hfrFinal, e', ⟨.app fE aE, liveExprIn_mono_on hfrFinal.1.1 hfp.1 hSe hd,
                  hlc, hcoh, htr⟩, heT⟩))
        (fun hrrNe => ?_)
      obtain ⟨hfrRr, rr', hdRr', hdeqRr⟩ := hrr hrrNe
      have hfpSf3 := liveFootprint_mono_on hfpSf hbr3.1
      let Sfr := HeapReach H3 (fun p => Sf p ∨ p = rawRr)
      have hfpSfr : LiveFootprint H3 Sfr :=
        liveFootprint_extend_b (hl.inv_noDangling hm5) hfpSf3 (denVOfHC_liveObj hdRr')
      refine cCall_intro (hWhnfCoreC hm5 hfpSfr (TwoZoneReach.root (Or.inr rfl)) hdRr'
        (IsDefEqCastB.refl_r hdeqRr) fun okR rR errR H4 m6 hbr4 hm6 hokR => ?_)
      cases okR
      · have hfrRr4 := freshOwnedH_comp_borrow hfpSf
          (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
          (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrRr hbr4
        wcall hext (hl.dec_drop_ok H4 Sf Fr1 Δ lps k rawRr m6 _ hm6
          (liveFootprint_mono_on hfpSf hfrRr4.1.1) hfrRr4.2.1 fun _ H5 m7 hst5 hm7 => ?_)
        have hbr25 := freshOwnedH_drop_to_borrow hfpSf (hl.inv_wf hm6) (hl.inv_noDangling hm6)
          (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrRr4 hst5
        have hfrF5 := freshOwnedH_comp_borrow hfp hSsubF hFInSf
          (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrF hbr25
        wcall hext (hl.dec_drop_ok H5 S Fr1 Δ lps k f m7 _ hm7
          (liveFootprint_mono_on hfp hfrF5.1.1) hfrF5.2.1 fun _ H6 m8 hst6 hm8 => ?_)
        refine wcVecFreeH hext hl hbuf hm8 fun m9 hm9 => ?_
        wcall hext (hl.dec_one_ok H6 Fr Δ lps k m9 _ hm9 fun _ m10 hm10 =>
          wcRecDepthExitH hl hm10 fun m11 hm11 =>
            hQ false rR errR H6 m11
              (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm7) (hl.inv_noDangling hm7)
                (hl.inv_wf hm8) (hl.inv_noDangling hm8) hfrF5 hst6)
              hm11 fun hc => by cases hc)
      · obtain ⟨hfrR, rR', hdrR', hdeqR⟩ := hokR rfl
        have hfpSf4 := liveFootprint_mono_on hfpSf
          (borrowStepH_trans hbr3 (borrowStepH_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
            hbr4)).1
        let SfR := HeapReach H4 (fun p => Sf p ∨ p = rR)
        have hfpSfR : LiveFootprint H4 SfR :=
          liveFootprint_extend_b (hl.inv_noDangling hm6) hfpSf4 (denVOfHC_liveObj hdrR')
        have hDropRr := decDropSafe_of_fresh_keep hfpSf
          (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrRr hfrR
        wcall hext (hl.dec_drop_ok H4 SfR Fr1 Δ lps k rawRr m6 _ hm6 hfpSfR hDropRr
          fun _ H5 m7 hst5 hm7 => ?_)
        have hfrR5 : FreshOwnedH H2 H5 Sf rR :=
          freshOwnedH_drop_keep_other hfpSf (hl.inv_wf hm6) (hl.inv_noDangling hm6)
            (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrRr hfrR hst5
        have hdrR5 := denVOfHC_mono_on hst5.1 hfpSfR.1 (TwoZoneReach.root (Or.inr rfl)) hdrR'
        have hfpS5 := liveFootprint_mono_on hfp
          (borrowStepH_trans hfrF.1 (borrowStepH_anti hSsubF hfrR5.1)).1
        let SR := HeapReach H5 (fun p => S p ∨ p = rR)
        have hfpSR : LiveFootprint H5 SR :=
          liveFootprint_extend_b (hl.inv_noDangling hm7) hfpS5 (denVOfHC_liveObj hdrR5)
        have hDropF := decDropSafe_of_fresh_keep hfp
          (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrF hfrR5
        wcall hext (hl.dec_drop_ok H5 SR Fr1 Δ lps k f m7 _ hm7 hfpSR hDropF
          fun _ H6 m8 hst6 hm8 => ?_)
        have hfrFinal : FreshOwnedH H H6 S rR :=
          freshOwnedH_drop_keep_other hfp (hl.inv_wf hm7) (hl.inv_noDangling hm7)
            (hl.inv_wf hm8) (hl.inv_noDangling hm8) hfrF hfrR5 hst6
        have hdrR6 := denVOfHC_mono_on hst6.1 hfpSR.1 (TwoZoneReach.root (Or.inr rfl)) hdrR5
        refine wcVecFreeH hext hl hbuf hm8 fun m9 hm9 => ?_
        wcall hext (hl.dec_one_ok H6 Fr Δ lps k m9 _ hm9 fun _ m10 hm10 =>
          wcRecDepthExitH hl hm10 fun m11 hm11 =>
            hQ true rR errR H6 m11 hfrFinal.1 hm11 fun _ =>
              ⟨hfrFinal, rR', hdrR6, .trans hdeqRr hdeqR⟩)
    · rw [ite_eq_right hs0]
      wcall hext (hl.applyRevArgs_ok H2 S Fr Fr1 Δ lps k f fE1 data revPtrs argEs sz m4 _
        hbuf hm4 hfp2 hdata0 hdF1 hfrF.2.1 (hlenP.trans hlenE.symm) hargDen2 (by omega)
        fun appRaw H3 m5 hcApp hm5 happ => ?_)
      have ⟨hbr03, hfrAppC⟩ := consumingStep1H_comp_fresh hfp (hl.inv_wf hm5)
        (hl.inv_noDangling hm5) hfrF hcApp
      refine wcAdoptExprH hext hl hm5 (liveFootprint_mono_on hfp hbr03.1)
        (fun ec H4 m6 hbr4 hm6 => by
          wcall hext (hl.dec_one_ok H4 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 =>
            hFreeErr ec m7 (borrowStepH_trans hbr03 hbr4) hm7))
        (fun haNe => ?_)
      have hfrApp := hfrAppC haNe
      have hdApp : LiveExprIn H3 appRaw (lkMkAppSpine fE1 argEs) := by
        have h0 := happ haNe; rwa [hlenE, Nat.sub_self, List.drop_zero] at h0
      have hargLC : ∀ (i : Nat) (hi : i < argEs.length),
          lkExprLC argEs[i] ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ argEs[i] := by
        rcases hsp with hspEq | hdirect
        · exact fun i hi => ⟨(lkExprLC_mkAppSpine_inv (hspEq ▸ hlc)).2 i hi,
            (trExprCohSub_mkAppSpine_inv (hspEq ▸ hcoh)).2 i hi⟩
        · exact hdirect
      have hlcApp : lkExprLC (lkMkAppSpine fE1 argEs) :=
        lkExprLC_mkAppSpine hlcF1 fun i hi => (hargLC i hi).1
      have hcohApp : TrExprCohSub InBound bud env oc lkenv lps v Δ (lkMkAppSpine fE1 argEs) :=
        trExprCohSub_mkAppSpine hcohF1 fun i hi => (hargLC i hi).2
      have htrApp : TrExprS env lkenv lps Δ (lkMkAppSpine fE1 argEs) (VExpr.apps f' argVs) :=
        UnivTcWhnfDeepWpBase.trExprS_mkAppSpine hlenV htrF1 htrArgs
      have hfp3 := liveFootprint_mono_on hfp hbr03.1
      let Sa := HeapReach H3 (fun p => S p ∨ p = appRaw)
      have hfpSa : LiveFootprint H3 Sa :=
        liveFootprint_extend_b (hl.inv_noDangling hm5) hfp3
          (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdApp)
      refine cCall_intro (hWhnfCoreC hm5 hfpSa (TwoZoneReach.root (Or.inr rfl))
        ⟨_, hdApp, hlcApp, hcohApp, htrApp⟩ (IsDefEqCastB.refl_r happsEq)
        fun okA rA errA H4 m6 hbr4 hm6 hokA => ?_); dsimp only
      cases okA
      · simp only [↓reduceIte]
        have hfrApp4 := freshOwnedH_comp_borrow hfp
          (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
          (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrApp hbr4
        wcall hext (hl.dec_drop_ok H4 S Fr1 Δ lps k appRaw m6 _ hm6
          (liveFootprint_mono_on hfp hfrApp4.1.1) hfrApp4.2.1 fun _ H5 m7 hst5 hm7 => ?_)
        wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m7 _ hm7 fun _ m8 hm8 =>
          hFreeErr errA m8 (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm6) (hl.inv_noDangling hm6)
            (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrApp4 hst5) hm8)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hfrRA, rA', hdrA', hdeqA⟩ := hokA rfl
        wcall hext (hl.dec_one_ok H4 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 => ?_)
        wcall hext (hl.dec_one_ok H4 Fr1 Δ lps k m7 _ hm7 fun _ m8 hm8 => ?_)
        have hfpS4 := liveFootprint_mono_on hfp
          (borrowStepH_trans hbr03 (borrowStepH_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
            hbr4)).1
        let SrA := HeapReach H4 (fun p => S p ∨ p = rA)
        have hfpSrA : LiveFootprint H4 SrA :=
          liveFootprint_extend_b (hl.inv_noDangling hm8) hfpS4 (denVOfHC_liveObj hdrA')
        have hDropApp := decDropSafe_of_fresh_keep hfp
          (hl.inv_wf hm8) (hl.inv_noDangling hm8) hfrApp hfrRA
        wcall hext (hl.dec_drop_ok H4 SrA Fr1 Δ lps k appRaw m8 _ hm8 hfpSrA hDropApp
          fun _ H5 m9 hst5 hm9 => ?_)
        wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m9 _ hm9 fun _ m10 hm10 => ?_)
        have hfrFinal : FreshOwnedH H H5 S rA :=
          freshOwnedH_drop_keep_other hfp (hl.inv_wf hm8) (hl.inv_noDangling hm8)
            (hl.inv_wf hm10) (hl.inv_noDangling hm10) hfrApp hfrRA hst5
        have hdrA5 := denVOfHC_mono_on hst5.1 hfpSrA.1 (TwoZoneReach.root (Or.inr rfl)) hdrA'
        exact wcVecFreeH hext hl hbuf hm10 fun m11 hm11 =>
          hStore rA rA' m11 hfrFinal hm11 hdrA5 (.trans happsEq hdeqA)

/-- Field 7 (`Sort 0..8`-unconditional, **0** `BetaOneSoundCastB`!): 19-rule `IsDefEqCastB`
deep-WP soundness for `leanTcWhnfCoreApp` using beta-safe `TcCalleeWhnfCoreBetaSafeH` (avoiding
the `IsDefEqCastB.proj_coherence_prop` obstruction on `BetaOneSoundCastB`). -/
theorem whnf_core_app_castB_betaSafe_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e cr cp cache fE aE e' A m Q}
    (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.app fE aE)) (hlc : lkExprLC (.app fE aE))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app fE aE))
    (htr : TrExprS env lkenv lps Δ (.app fE aE) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnfCore : TcCalleeWhnfCoreBetaSafeH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v)
    (hWhnfCoreC : ∀ {H0 S0 Fr0 x x' T cr' cp' ca' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False))
    (hRedRec : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcWhnfCoreApp Γc rt tc st pool e cr cp cache Q m := by
  dsimp only [leanTcWhnfCoreApp]
  refine wcCollectRevArgsH hext hl hm hd
    (fun m1 hm1 => by
      dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
      refine wcFailH hext hl hm1 hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m2 hbr1 hm2 => ?_
      refine wcVecFreeH hext hl (hl.vecBuf_nil Fr) hm2 fun m3 hm3 => ?_
      wcall hext (hl.dec_one_ok H1 Fr Δ lps k m3 _ hm3 fun _ m4 hm4 =>
        wcRecDepthExitH hl hm4 fun m5 hm5 =>
          hQ false 0#64 ec H1 m5 hbr1 hm5 fun hc => by cases hc))
    (fun data sz f0 f0E argEs revPtrs Fr1 m1 hdata0 hf00 hszPos hszLt hbuf hsp hlenE hlenP hdF0
      hrF0 hdenRev hm1 => ?_)
  dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right hf00]
  have hFreeErr : ∀ {H0} ec m', BorrowStepH S H H0 → invH H0 Fr1 Δ lps k m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γc rt 1#64
        (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
    fun {H0} ec m' hbr0 hm' =>
      wcVecFreeH hext hl hbuf hm' fun m2 hm2 => by
        wcall hext (hl.dec_one_ok H0 Fr Δ lps k m2 _ hm2 fun _ m3 hm3 =>
          wcRecDepthExitH hl hm3 fun m4 hm4 =>
            hQ false 0#64 ec H0 m4 hbr0 hm4 fun hc => by cases hc)
  have hStore : ∀ {H0} r r' m', FreshOwnedH H H0 S r → invH H0 Fr Δ lps k m' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ r r' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A →
      leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache r Q m' :=
    fun {H0} r r' m' hfrR hm' hdR hdeq => by
    dsimp only [leanTcWhnfCoreCacheStore]
    by_cases hcs : cache = true ∧ cr = false ∧ cp = false
    · rw [ite_eq_left hcs]
      obtain ⟨rE, hdRE, hlcR, hcohR, htrR⟩ := hdR
      have hfp0 := liveFootprint_mono_on hfp hfrR.1.1
      let Sr := HeapReach H0 (fun p => S p ∨ p = r)
      have hfpSr : LiveFootprint H0 Sr :=
        liveFootprint_extend_b (hl.inv_noDangling hm') hfp0
          (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdRE)
      have hSsubR : ∀ p, S p → Sr p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hdE0 := liveExprIn_mono_on hfrR.1.1 hfp.1 hSe hd
      wcall hext (hl.mapInsert_ok H0 Sr Fr Δ lps k e (.app fE aE) r rE m' _ hm' hfpSr hdE0 hdRE
        ⟨hv, e', r', A, ⟨_, hdE0, hlc, hcoh, htr⟩, ⟨_, hdRE, hlcR, hcohR, htrR⟩, hdeq⟩
        fun (ins, ()) H1 m2 hbr1 hm2 => ?_); dsimp only
      have hfrR1 := freshOwnedH_comp_borrow hfp hSsubR (TwoZoneReach.root (Or.inr rfl))
        (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfrR hbr1
      have hdR1 := liveExprIn_mono_on hbr1.1 hfpSr.1 (TwoZoneReach.root (Or.inr rfl)) hdRE
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        refine wcFailH hext hl hm2 (liveFootprint_mono_on hfpSr hbr1.1)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m3 hbr2 hm3 => ?_
        have hfrR2 := freshOwnedH_comp_borrow hfp hSsubR (TwoZoneReach.root (Or.inr rfl))
          (hl.inv_wf hm3) (hl.inv_noDangling hm3) hfrR (borrowStepH_trans hbr1 hbr2)
        wcall hext (hl.dec_drop_ok H2 S Fr Δ lps k r m3 _ hm3
          (liveFootprint_mono_on hfp hfrR2.1.1) hfrR2.2.1 fun _ H3 m4 hst3 hm4 =>
          wcRecDepthExitH hl hm4 fun m5 hm5 =>
            hQ false 0#64 ec H3 m5
              (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm3) (hl.inv_noDangling hm3)
                (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfrR2 hst3)
              hm5 fun hc => by cases hc)
      · rw [ite_eq_right hi2]
        exact wcRecDepthExitH hl hm2 fun m3 hm3 =>
          hQ true r 0#32 H1 m3 hfrR1.1 hm3 fun _ =>
            ⟨hfrR1, r', ⟨rE, hdR1, hlcR, hcohR, htrR⟩, hdeq⟩
    · rw [ite_eq_right hcs]
      exact wcRecDepthExitH hl hm' fun m2 hm2 =>
        hQ true r 0#32 H0 m2 hfrR.1 hm2 fun _ => ⟨hfrR, r', hdR, hdeq⟩
  obtain ⟨f0', argVs, hlenV, htrF0, htrArgs, heEq⟩ :=
    UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv (hsp ▸ htr)
  have ⟨hlcF0, hlcArgs⟩ := lkExprLC_mkAppSpine_inv (hsp ▸ hlc)
  have ⟨hcohF0, hcohArgs⟩ := trExprCohSub_mkAppSpine_inv (hsp ▸ hcoh)
  obtain ⟨_, hf0T⟩ := hasTypeCastB_apps_head hmE (heEq ▸ heT)
  have hSf0 : S f0 := reach_in_closed hfp.1 hSe hrF0
  refine cCall_intro (hWhnfCore hm1 hfp hSf0 ⟨f0E, hdF0, hlcF0, hcohF0, htrF0⟩ hf0T
    fun okF f errF H2 m2 hbr2 hm2 hokF => ?_); dsimp only
  cases okF
  · simp only [↓reduceIte]; exact hFreeErr errF m2 hbr2 hm2
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨hfrF, f', ⟨fE1, hdF1, hlcF1, hcohF1, htrF1⟩, hdeqF, hbetaF⟩ := hokF rfl
    have happsEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
        (VExpr.apps f' argVs) A := by
      rw [heEq]; exact isDefEqCastB_apps_head hmE (heEq ▸ heT) hdeqF
    have hargDen2 : ∀ (i : Nat) (hi : i < argEs.length),
        LiveExprIn H2 (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] := fun i hi => by
      have hiSz : i < sz.toNat := hlenE ▸ hi
      have hpair := hdenRev i hiSz
      simpa only [hlenE] using liveExprIn_mono_on hbr2.1 hfp.1
        (reach_in_closed hfp.1 hSe hpair.2) hpair.1
    refine wcTagExprH hext hl hm2 hdF1 fun ft _ h6 _ => ?_
    by_cases hft : ft = 6#32
    · rw [ite_eq_left hft]
      obtain ⟨nm0, domE0, bE0, bi0, rfl⟩ := h6 hft
      cases htrF1 with
      | lam hdom0 htrB0 =>
        rename_i dom0' body0'
        have hbvr0 : bE0.structLooseBVarRange ≤ (1#64).toNat := by
          simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlcF1
          simp; omega
        have hcohB0 : ∀ b1 b2,
            TrExprS env lkenv lps (([dom0']).foldl (fun acc d => acc.pushLam none d) Δ) bE0 b1 →
            TrExprS env lkenv lps (([dom0']).foldl (fun acc d => acc.pushLam none d) Δ) bE0 b2 →
            TrExprSCohB InBound bud env oc lkenv lps v
              (([dom0']).foldl (fun acc d => acc.pushLam none d) Δ)
              (([dom0']).foldl (fun acc d => acc.pushLam none d) Δ) bE0 b1 b2 := by
          simpa using trExprSCohB_lam_body hdom0 hcohF1.1
        refine ⟨sz.toNat, ?_⟩
        rw [show sz.toNat = (sz.toNat - 1) + 1 by omega]
        refine whnf_beta_loop_castB hl hext (sz.toNat - 1) (mCnt := 1#64) (doms := [])
          (by simp; omega) hszLt rfl rfl hdF1 hbvr0 (by simpa using hcohB0) (by simpa using htrB0)
          hm2 fun curF1 mCnt1 nm1 domE1 bodyE1 bi1 doms1 body1' hm1Ge hm1Le hdl1 hf1Eq hdCur1
            hbvr1 hcohBody1 htrBody1 => ?_
        dsimp only [leanTcWhnfBetaCont]
        refine wcGetLamBodyH hext hl hm2 hdCur1 fun bodyP hbod _ => ?_
        have hsub : (sz - mCnt1) * 8#64 = BitVec.ofNat 64 ((argEs.length - mCnt1.toNat) * 8) := by
          rw [UnivTcWhnfDeepWpBase.bv64_mul8_eq (sz - mCnt1)
              (by rw [UnivTcWhnfDeepWpBase.bv64_sub_toNat sz mCnt1 hm1Le]; omega),
            UnivTcWhnfDeepWpBase.bv64_sub_toNat sz mCnt1 hm1Le, hlenE]
        rw [hsub]
        have hfp2 := liveFootprint_mono_on hfp hbr2.1
        let Sf := HeapReach H2 (fun p => S p ∨ p = f)
        have hfpSf : LiveFootprint H2 Sf :=
          liveFootprint_extend_b (hl.inv_noDangling hm2) hfp2
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdF1)
        have hSsubF : ∀ p, S p → Sf p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hFInSf : Sf f := TwoZoneReach.root (Or.inr rfl)
        wcall hext (hl.exprInstantiate_ok H2 Sf Fr Fr1 Δ lps k bodyP bodyE1 doms1 body1'
          mCnt1 data revPtrs argEs argVs m2 _ hbuf hm2 hfpSf hdata0 hbod hbvr1
          (hlenP.trans hlenE.symm) hlenV hdl1 (hlenE.symm ▸ hm1Le)
          (fun i hi => ⟨hargDen2 i hi, hlcArgs i hi, hcohArgs i hi, htrArgs i hi⟩)
          hcohBody1 htrBody1 fun instRaw H3 m3 hbr3 hm3 hinst => ?_)
        refine wcAdoptExprH hext hl hm3 (liveFootprint_mono_on hfpSf hbr3.1)
          (fun ec H4 m4 hbr4 hm4 => by
            have hfrF4 := freshOwnedH_comp_borrow hfp hSsubF hFInSf
              (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfrF (borrowStepH_trans hbr3 hbr4)
            wcall hext (hl.dec_drop_ok H4 S Fr1 Δ lps k f m4 _ hm4
              (liveFootprint_mono_on hfp hfrF4.1.1) hfrF4.2.1 fun _ H5 m5 hst5 hm5 =>
              hFreeErr ec m5 (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm4) (hl.inv_noDangling hm4)
                (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrF4 hst5) hm5))
          (fun hiNe => ?_)
        obtain ⟨hfrInst, ⟨instE, hdInst, hlcInst, hcohInst, htrInst⟩⟩ := hinst hiNe
        have hcntEq : (sz - mCnt1).toNat = argEs.length - mCnt1.toNat := by
          rw [UnivTcWhnfDeepWpBase.bv64_sub_toNat sz mCnt1 hm1Le, hlenE]
        have hargDen3 : ∀ (i : Nat) (hi : i < argEs.length),
            LiveExprIn H3 (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] := fun i hi => by
          have hiSz : i < sz.toNat := hlenE ▸ hi
          have hpair := hdenRev i hiSz
          have hbr03 := borrowStepH_trans hbr2 (borrowStepH_anti hSsubF hbr3)
          simpa only [hlenE] using liveExprIn_mono_on hbr03.1 hfp.1
            (reach_in_closed hfp.1 hSe hpair.2) hpair.1
        wcall hext (hl.applyRevArgs_ok H3 Sf Fr Fr1 Δ lps k instRaw instE data revPtrs argEs
          (sz - mCnt1) m3 _ hbuf hm3 (liveFootprint_mono_on hfpSf hbr3.1) hdata0 hdInst
          hfrInst.2.1 (hlenP.trans hlenE.symm) hargDen3 (by omega)
          fun appRaw H4 m4 hcApp hm4 happ => ?_)
        have ⟨hbr24, hfrAppC⟩ := consumingStep1H_comp_fresh hfpSf (hl.inv_wf hm4)
          (hl.inv_noDangling hm4) hfrInst hcApp
        refine wcAdoptExprH hext hl hm4 (liveFootprint_mono_on hfpSf hbr24.1)
          (fun ec H5 m5 hbr5 hm5 => by
            wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m5 _ hm5 fun _ m6 hm6 => ?_)
            have hfrF5 := freshOwnedH_comp_borrow hfp hSsubF hFInSf
              (hl.inv_wf hm6) (hl.inv_noDangling hm6) hfrF (borrowStepH_trans hbr24 hbr5)
            wcall hext (hl.dec_drop_ok H5 S Fr1 Δ lps k f m6 _ hm6
              (liveFootprint_mono_on hfp hfrF5.1.1) hfrF5.2.1 fun _ H6 m7 hst6 hm7 =>
              hFreeErr ec m7 (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm6) (hl.inv_noDangling hm6)
                (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrF5 hst6) hm7))
          (fun haNe => ?_)
        have hfrApp := hfrAppC haNe
        have hdApp0 : LiveExprIn H4 appRaw (lkMkAppSpine instE (argEs.drop mCnt1.toNat)) := by
          have h0 := happ haNe
          have hdropEq : argEs.length - (sz - mCnt1).toNat = mCnt1.toNat := by omega
          rwa [hdropEq] at h0
        have hlcDrop : ∀ (i : Nat) (hi : i < (argEs.drop mCnt1.toNat).length),
            lkExprLC (argEs.drop mCnt1.toNat)[i] := fun i hi => by
          rw [List.getElem_drop]; exact hlcArgs _ (by simp at hi; omega)
        have hcohDrop : ∀ (i : Nat) (hi : i < (argEs.drop mCnt1.toNat).length),
            TrExprCohSub InBound bud env oc lkenv lps v Δ (argEs.drop mCnt1.toNat)[i] :=
          fun i hi => by rw [List.getElem_drop]; exact hcohArgs _ (by simp at hi; omega)
        have htrApp : TrExprS env lkenv lps Δ (lkMkAppSpine instE (argEs.drop mCnt1.toNat))
            (VExpr.apps (body1'.instList (argVs.take mCnt1.toNat)) (argVs.drop mCnt1.toNat)) :=
          UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_drop hlenV mCnt1.toNat htrInst htrArgs
        have hbeta : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (VExpr.lam dom0' body0') argVs)
            (VExpr.apps (body1'.instList (argVs.take mCnt1.toNat))
              (argVs.drop mCnt1.toNat)) A := by
          have hres := hbetaF doms1 body1' argVs A hf1Eq (by omega) (IsDefEqCastB.refl_r happsEq)
          simpa only [hdl1] using hres
        have heAppEq := IsDefEqCastB.trans happsEq hbeta
        have hfpSf4 := liveFootprint_mono_on hfpSf hbr24.1
        let Sfa := HeapReach H4 (fun p => Sf p ∨ p = appRaw)
        have hfpSfa : LiveFootprint H4 Sfa :=
          liveFootprint_extend_b (hl.inv_noDangling hm4) hfpSf4
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdApp0)
        refine cCall_intro (hWhnfCoreC hm4 hfpSfa (TwoZoneReach.root (Or.inr rfl))
          ⟨_, hdApp0, lkExprLC_mkAppSpine hlcInst hlcDrop,
            trExprCohSub_mkAppSpine hcohInst hcohDrop, htrApp⟩
          (IsDefEqCastB.refl_r heAppEq) fun okB rB errB H5 m5 hbr5 hm5 hokB => ?_); dsimp only
        cases okB
        · simp only [↓reduceIte]
          have hfrApp5 := freshOwnedH_comp_borrow hfpSf
            (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
            (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrApp hbr5
          wcall hext (hl.dec_drop_ok H5 Sf Fr1 Δ lps k appRaw m5 _ hm5
            (liveFootprint_mono_on hfpSf hfrApp5.1.1) hfrApp5.2.1 fun _ H6 m6 hst6 hm6 => ?_)
          wcall hext (hl.dec_one_ok H6 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 => ?_)
          have hbr26 := freshOwnedH_drop_to_borrow hfpSf (hl.inv_wf hm5) (hl.inv_noDangling hm5)
            (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrApp5 hst6
          have hfrF6 := freshOwnedH_comp_borrow hfp hSsubF hFInSf
            (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrF hbr26
          wcall hext (hl.dec_drop_ok H6 S Fr1 Δ lps k f m7 _ hm7
            (liveFootprint_mono_on hfp hfrF6.1.1) hfrF6.2.1 fun _ H7 m8 hst7 hm8 =>
            hFreeErr errB m8 (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm7) (hl.inv_noDangling hm7)
              (hl.inv_wf hm8) (hl.inv_noDangling hm8) hfrF6 hst7) hm8)
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hfrRB, rB', hdrB', hdeqB⟩ := hokB rfl
          wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m5 _ hm5 fun _ m6 hm6 => ?_)
          wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 => ?_)
          have hfpSf5 := liveFootprint_mono_on hfpSf
            (borrowStepH_trans hbr24 (borrowStepH_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
              hbr5)).1
          let SfB := HeapReach H5 (fun p => Sf p ∨ p = rB)
          have hfpSfB : LiveFootprint H5 SfB :=
            liveFootprint_extend_b (hl.inv_noDangling hm7) hfpSf5 (denVOfHC_liveObj hdrB')
          have hDropApp := decDropSafe_of_fresh_keep hfpSf
            (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfrApp hfrRB
          wcall hext (hl.dec_drop_ok H5 SfB Fr1 Δ lps k appRaw m7 _ hm7 hfpSfB hDropApp
            fun _ H6 m8 hst6 hm8 => ?_)
          wcall hext (hl.dec_one_ok H6 Fr1 Δ lps k m8 _ hm8 fun _ m9 hm9 => ?_)
          have hfrRB6 : FreshOwnedH H2 H6 Sf rB :=
            freshOwnedH_drop_keep_other hfpSf (hl.inv_wf hm7) (hl.inv_noDangling hm7)
              (hl.inv_wf hm9) (hl.inv_noDangling hm9) hfrApp hfrRB hst6
          have hdrB6 := denVOfHC_mono_on hst6.1 hfpSfB.1 (TwoZoneReach.root (Or.inr rfl)) hdrB'
          have hfpS6 := liveFootprint_mono_on hfp
            (borrowStepH_trans hfrF.1 (borrowStepH_anti hSsubF hfrRB6.1)).1
          let SB := HeapReach H6 (fun p => S p ∨ p = rB)
          have hfpSB : LiveFootprint H6 SB :=
            liveFootprint_extend_b (hl.inv_noDangling hm9) hfpS6 (denVOfHC_liveObj hdrB6)
          have hDropF := decDropSafe_of_fresh_keep hfp
            (hl.inv_wf hm9) (hl.inv_noDangling hm9) hfrF hfrRB6
          wcall hext (hl.dec_drop_ok H6 SB Fr1 Δ lps k f m9 _ hm9 hfpSB hDropF
            fun _ H7 m10 hst7 hm10 => ?_)
          have hfrFinal : FreshOwnedH H H7 S rB :=
            freshOwnedH_drop_keep_other hfp (hl.inv_wf hm9) (hl.inv_noDangling hm9)
              (hl.inv_wf hm10) (hl.inv_noDangling hm10) hfrF hfrRB6 hst7
          have hdrB7 := denVOfHC_mono_on hst7.1 hfpSB.1 (TwoZoneReach.root (Or.inr rfl)) hdrB6
          exact wcVecFreeH hext hl hbuf hm10 fun m11 hm11 =>
            hStore rB rB' m11 hfrFinal hm11 hdrB7 (.trans heAppEq hdeqB)
    · rw [ite_eq_right hft]
      have hSame : ∀ same H2' m4,
          BorrowStepH (HeapReach H2 (fun p => S p ∨ p = f)) H2 H2' → invH H2' Fr1 Δ lps k m4 →
          leanTcWhnfSameCont Γc rt tc st pool e data sz f cr cp cache Q same m4 :=
        fun same H2' m4 hbrEq hm4 => by
        have hfp2 := liveFootprint_mono_on hfp hbr2.1
        let Sf := HeapReach H2 (fun p => S p ∨ p = f)
        have hfpSf : LiveFootprint H2 Sf :=
          liveFootprint_extend_b (hl.inv_noDangling hm2) hfp2
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdF1)
        have hSsubF : ∀ p, S p → Sf p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hFInSf : Sf f := TwoZoneReach.root (Or.inr rfl)
        have hfrF' := freshOwnedH_comp_borrow hfp hSsubF hFInSf
          (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfrF hbrEq
        have hdF1' := liveExprIn_mono_on hbrEq.1 hfpSf.1 hFInSf hdF1
        have hargDen' : ∀ (i : Nat) (hi : i < argEs.length),
            LiveExprIn H2' (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] := fun i hi => by
          have hiSz : i < sz.toNat := hlenE ▸ hi
          have hpair := hdenRev i hiSz
          simpa only [hlenE] using liveExprIn_mono_on hfrF'.1.1 hfp.1
            (reach_in_closed hfp.1 hSe hpair.2) hpair.1
        exact whnf_core_app_same_castB hl hext hfp hSe hd hlc hcoh htr heT hdata0 hbuf
          (Or.inr fun i hi => ⟨hlcArgs i hi, hcohArgs i hi⟩) hlenE hlenP hlenV htrArgs hargDen'
          hfrF' hm4 hdF1' hlcF1 hcohF1 htrF1 happsEq hFreeErr hStore hWhnfCoreC hRedRec hQ
      by_cases hfeq : f = f0
      · rw [ite_eq_left hfeq]; exact hSame 1#32 H2 m2 (borrowStepH_refl_b _ H2) hm2
      · rw [ite_eq_right hfeq]
        have hfp2 := liveFootprint_mono_on hfp hbr2.1
        let Sf := HeapReach H2 (fun p => S p ∨ p = f)
        have hfpSf : LiveFootprint H2 Sf :=
          liveFootprint_extend_b (hl.inv_noDangling hm2) hfp2
            (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdF1)
        have hdF0_2 := liveExprIn_mono_on hbr2.1 hfp.1 hSf0 hdF0
        wcall hext (hl.exprEqv_ok H2 Sf Fr1 Δ lps k f fE1 f0 f0E m2 _ hm2 hfpSf hdF1 hdF0_2
          fun (same, ()) H2' m4 hbrEq hm4 => hSame same H2' m4 hbrEq hm4)

/-! ## 5. Field 8: `quot_rec_castB_wp` (`leanTcQuotReduceRecSpec`) -/

/-- Field 8: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_quot_reduce_rec` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.quot_rec_realizes` verbatim! -/
theorem quot_rec_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e e' A m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hq : lkenv.quotInit = true)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : OptDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcQuotReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlcE, hcohE, htrE⟩ := hd
  dsimp only [leanTcQuotReduceRecSpec]
  wcall hext (hl.getAppFn_ok H Fr Δ lps k e eE m _ hm hdE fun fn hfn => ?_)
  rcases hfn with ⟨hdE0, args0, hsp0, hdFn, _, hna0⟩
  refine wcTagExprH hext hl hm hdFn fun ft h4 _ _ => ?_
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]
    exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    obtain ⟨fnNmN, us0, rfl⟩ := h4 (Decidable.of_not_not hft)
    refine wcGetConstNmH hext hl hm hdFn fun fnNm hfnNm _ => ?_
    wcall hext (hl.isQuotName_ok H Fr Δ lps k fnNm fnNmN m _ hm hfnNm fun qk _ hq2 hq3 => ?_)
    dsimp only
    by_cases hqk : qk ≠ 2#32 ∧ qk ≠ 3#32
    · rw [ite_eq_left hqk]
      exact hQ true false 0#64 0#32 H m (borrowStepH_refl_b S H) hm fun _ hc => by cases hc
    · rw [ite_eq_right hqk]
      have hqk23 : qk = 2#32 ∨ qk = 3#32 := by
        by_cases h2 : qk = 2#32
        · exact Or.inl h2
        · exact Or.inr (Decidable.of_not_not fun h3 => hqk ⟨h2, h3⟩)
      dsimp only [leanTcQuotReduceBody]
      let mkPos : BitVec 64 := if qk = 2#32 then 5#64 else 4#64
      refine wcCollectArgsH hext hl hm hdE
        (fun m5 hm5 => by
          rw [ite_eq_left rfl]
          refine wcFailH hext hl hm5 hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H1 m6 hbr1 hm6 => ?_
          exact wcVecFreeH hext hl (hl.vecBuf_nil Fr) hm6 fun m7 hm7 =>
            hQ false false 0#64 ec H1 m7 hbr1 hm7 fun hc => by cases hc)
        (fun data sz hdP hdE1 argEs argPtrs Fr1 m5 hhd0 hdz hszLt hbuf hsp1 hna1 hlenE hlenP
          hdHd _ hdenArgs hm5 => ?_)
      rw [ite_eq_right hhd0]
      have hFreeFail : ∀ ok ec H1 m', BorrowStepH S H H1 → invH H1 Fr1 Δ lps k m' →
          cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
            (fun m'' => Q (ok, false, 0#64, ec, ()) m'') m' := fun ok ec H1 m' hbr1 hm' =>
        wcVecFreeH hext hl hbuf hm' fun m'' hm'' =>
          hQ ok false 0#64 ec H1 m'' hbr1 hm'' fun _ hc => by cases hc
      by_cases hsz : mkPos.ult sz = false
      · rw [ite_eq_left hsz]; exact hFreeFail true 0#32 H m5 (borrowStepH_refl_b S H) hm5
      · rw [ite_eq_right hsz]
        have hmpLt : mkPos.toNat < sz.toNat := by
          have : mkPos.ult sz = true := by cases h : mkPos.ult sz <;> simp_all
          exact (UnivTcWhnfDeepWpBase.bv64_ult_iff mkPos sz).mp this
        have hmpPos : 4 ≤ mkPos.toNat ∧ mkPos.toNat ≤ 5 := by
          rcases hqk23 with h2 | h3
          · simp [mkPos, h2]
          · have hne2 : qk ≠ 2#32 := by rw [h3]; decide
            simp [mkPos, hne2]
        have hdataNe : data ≠ 0#64 := fun hd0 => by
          have hz := hdz hd0; rw [hz] at hmpLt; exact absurd hmpLt (Nat.not_lt_zero _)
        have ⟨hhdEq, _⟩ := UnivTcWhnfDeepWpBase.lkMkAppSpine_inj (fun _ _ h => by cases h) hna1
          (hsp0.symm.trans hsp1)
        subst hhdEq
        obtain ⟨_, argVs, hlenV, htrHd, htrArgs, heEq⟩ :=
          UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv (hsp1 ▸ htrE)
        have ⟨_, hlcArgs⟩ := lkExprLC_mkAppSpine_inv (hsp1 ▸ hlcE)
        have ⟨_, hcohArgs⟩ := trExprCohSub_mkAppSpine_inv (hsp1 ▸ hcohE)
        cases htrHd with
        | const hls =>
          rename_i fnUs'
          have hmpP : mkPos.toNat < argPtrs.length := hlenP.symm ▸ hmpLt
          have hmpE : mkPos.toNat < argEs.length := hlenE.symm ▸ hmpLt
          have hmpV : mkPos.toNat < argVs.length := hlenV.symm ▸ hmpE
          obtain ⟨Tmaj, hmajT⟩ := hasTypeCastB_apps_arg hmE (heEq ▸ heT) mkPos.toNat hmpV
          obtain ⟨Rmaj, hRmaj⟩ := hl.vecBuf_rd64 hbuf hm5 hdataNe hmpP
          have hmulMp : mkPos * 8#64 = BitVec.ofNat 64 (mkPos.toNat * 8) :=
            UnivTcWhnfDeepWpBase.bv64_mul8_eq mkPos (by omega)
          rw [← hmulMp] at hRmaj
          refine ⟨argPtrs[mkPos.toNat]'hmpP, Rmaj, hRmaj, ?_⟩
          have hSmp : S (argPtrs[mkPos.toNat]'hmpP) :=
            reach_in_closed hfp.1 hSe (hdenArgs _ hmpLt).2
          refine cCall_intro (hWhnf hm5 hfp hSmp
            ⟨argEs[mkPos.toNat]'hmpE, (hdenArgs _ hmpLt).1, hlcArgs _ hmpE, hcohArgs _ hmpE,
              htrArgs _ hmpE⟩ hmajT fun rawMk H1 m6 hbr1 hm6 hmk => ?_)
          refine wcAdoptTcResH hext hl hfp hbr1 hm6 (fun hne => (hmk hne).1)
            (fun ec H2 m7 hbr2 hm7 => hFreeFail false ec H2 m7 hbr2 hm7)
            (fun hmkNe => ?_)
          obtain ⟨hfrMk, mk', ⟨mkE, hdMkE, hlcMk, hcohMk, htrMkE⟩, hdeqMk⟩ := hmk hmkNe
          have hfp1 := liveFootprint_mono_on hfp hbr1.1
          let Smk := HeapReach H1 (fun p => S p ∨ p = rawMk)
          have hfpSmk : LiveFootprint H1 Smk :=
            liveFootprint_extend_b (hl.inv_noDangling hm6) hfp1
              (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdMkE)
          have hSsubMk : ∀ p, S p → Smk p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hMkIn : Smk rawMk := TwoZoneReach.root (Or.inr rfl)
          have hDecFreeFail : ∀ ok ec H2 m', BorrowStepH Smk H1 H2 → invH H2 Fr1 Δ lps k m' →
              cDec Γc rt rawMk (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                (fun m'' => Q (ok, false, 0#64, ec, ()) m'')) m' :=
            fun ok ec H2 m' hbr2 hm' => by
            have hfrMk2 := freshOwnedH_comp_borrow hfp hSsubMk hMkIn
              (hl.inv_wf hm') (hl.inv_noDangling hm') hfrMk hbr2
            wcall hext (hl.dec_drop_ok H2 S Fr1 Δ lps k rawMk m' _ hm'
              (liveFootprint_mono_on hfp hfrMk2.1.1) hfrMk2.2.1 fun _ H3 m'' hst3 hm'' =>
              hFreeFail ok ec H3 m''
                (freshOwnedH_drop_to_borrow hfp (hl.inv_wf hm') (hl.inv_noDangling hm')
                  (hl.inv_wf hm'') (hl.inv_noDangling hm'') hfrMk2 hst3) hm'')
          wcall hext (hl.getAppFn_ok H1 Fr1 Δ lps k rawMk mkE m6 _ hm6 hdMkE fun mkFn hmkFn => ?_)
          rcases hmkFn with ⟨mkHdE, mkArgs0, hmkSp0, hdMkFn, _, hmkNa0⟩
          refine wcTagExprH hext hl hm6 hdMkFn fun mt h4m _ _ => ?_
          by_cases hmt : mt ≠ 4#32
          · rw [ite_eq_left hmt]; exact hDecFreeFail true 0#32 H1 m6 (borrowStepH_refl_b Smk H1) hm6
          · rw [ite_eq_right hmt]
            obtain ⟨mkNmN, mkUs, rfl⟩ := h4m (Decidable.of_not_not hmt)
            refine wcGetConstNmH hext hl hm6 hdMkFn fun mkNm hmkNm _ => ?_
            wcall hext (hl.isQuotName_ok H1 Fr1 Δ lps k mkNm mkNmN m6 _ hm6 hmkNm
              fun mq hq1 _ _ => ?_); dsimp only
            by_cases hmq : mq ≠ 1#32
            · rw [ite_eq_left hmq]
              exact hDecFreeFail true 0#32 H1 m6 (borrowStepH_refl_b Smk H1) hm6
            · rw [ite_eq_right hmq]
              have hmkNmEq : mkNmN = lkStrName2 "Quot" "mk" := hq1 (Decidable.of_not_not hmq)
              subst hmkNmEq
              wcall hext (hl.getAppNumArgs_ok H1 Fr1 Δ lps k rawMk mkE m6 _ hm6 hdMkE
                fun ma hma => ?_); dsimp only
              by_cases hma3 : ma ≠ 3#64
              · rw [ite_eq_left hma3]
                exact hDecFreeFail true 0#32 H1 m6 (borrowStepH_refl_b Smk H1) hm6
              · rw [ite_eq_right hma3]
                rcases hma with ⟨mkHd1, mkArgs1, hmkSp1, hmkLen1, hmkNa1⟩
                have ⟨hmkH, _⟩ := UnivTcWhnfDeepWpBase.lkMkAppSpine_inj (fun _ _ h => by cases h)
                  hmkNa1 (hmkSp0.symm.trans hmkSp1)
                subst hmkH
                have hlen3 : mkArgs1.length = 3 := by
                  rw [hmkLen1, Decidable.of_not_not hma3]; rfl
                rcases mkArgs1 with _ | ⟨αME, _ | ⟨rME, _ | ⟨aME, _ | _⟩⟩⟩ <;> try cases hlen3
                dsimp only [lkMkAppSpine, List.foldl] at hmkSp1
                have h3P : 3 < argPtrs.length := by omega
                have h3E : 3 < argEs.length := by omega
                obtain ⟨Rf, hRf⟩ := hl.vecBuf_rd64 hbuf hm6 hdataNe h3P
                refine ⟨argPtrs[3]'h3P, Rf, hRf, ?_⟩
                refine wcGetAppArgH hext hl hm6 (hmkSp1 ▸ hdMkE) fun aP hdA _ hSaP => ?_
                have hS3 : S (argPtrs[3]'h3P) :=
                  reach_in_closed hfp.1 hSe (hdenArgs 3 (by omega)).2
                have hdF3_1 : LiveExprIn H1 (argPtrs[3]'h3P) (argEs[3]'h3E) :=
                  liveExprIn_mono_on hbr1.1 hfp.1 hS3 (hdenArgs 3 (by omega)).1
                wcall hext (hl.inc_ok H1 Smk Fr1 Δ lps k (argPtrs[3]'h3P) m6 _ hm6 hfpSmk
                  (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdF3_1)
                  fun H1a m13 hbr1a hfrF3 hm13 => ?_)
                have hfpSmk1a := liveFootprint_mono_on hfpSmk hbr1a.1
                let Smk1 := HeapReach H1a (fun p => Smk p ∨ p = argPtrs[3]'h3P)
                have hdF3_1a := liveExprIn_mono_on hbr1a.1 hfpSmk.1 (hSsubMk _ hS3) hdF3_1
                have hfpSmk1 : LiveFootprint H1a Smk1 :=
                  liveFootprint_extend_b (hl.inv_noDangling hm13) hfpSmk1a
                    (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdF3_1a)
                have hdA_1a := liveExprIn_mono_on hbr1a.1 hfpSmk.1 (hSaP hfpSmk.1 hMkIn) hdA
                wcall hext (hl.inc_ok H1a Smk1 Fr1 Δ lps k aP m13 _ hm13 hfpSmk1
                  (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdA_1a)
                  fun H1b m14 hbr1b hfrAP hm14 => ?_)
                have hbr1_1b := borrowStepH_trans hbr1a
                  (borrowStepH_anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hbr1b)
                have hfpSmk1b := liveFootprint_mono_on hfpSmk hbr1_1b.1
                have hdF3_1b := liveExprIn_mono_on hbr1_1b.1 hfpSmk.1 (hSsubMk _ hS3) hdF3_1
                have hdA_1b := liveExprIn_mono_on hbr1_1b.1 hfpSmk.1 (hSaP hfpSmk.1 hMkIn) hdA
                wcall hext (hl.exprMkApp_ok H1b Smk Fr1 Δ lps k (argPtrs[3]'h3P) aP
                  (argEs[3]'h3E) aME m14 _ hm14 hfpSmk1b hdF3_1b hdA_1b
                  (handlesSafe2_of_fresh2 hfpSmk hfrF3 hfrAP)
                  fun rRaw H2 m15 hcApp hm15 hrApp => ?_)
                have ⟨hbr12, hfrRC⟩ := consuming2To1H_comp_fresh2 hfpSmk (hl.inv_wf hm15)
                  (hl.inv_noDangling hm15) hfrF3 hfrAP hcApp
                refine wcAdoptExprH hext hl hm15 (liveFootprint_mono_on hfpSmk hbr12.1)
                  (fun ec H3 m16 hbr3 hm16 =>
                    hDecFreeFail false ec H3 m16 (borrowStepH_trans hbr12 hbr3) hm16)
                  (fun hrNe => ?_)
                have hfrR := hfrRC hrNe
                have hdFA := hrApp hrNe
                obtain ⟨_, mkVs, hmkLenV, htrMkHd, htrMkArgs, hmkEq⟩ :=
                  UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv (argEs := [αME, rME, aME])
                    (hmkSp1 ▸ htrMkE)
                have hlcAM : lkExprLC aME := ((lkExprLC_app_iff _ _).mp (hmkSp1 ▸ hlcMk)).2
                have hcohAM : TrExprCohSub InBound bud env oc lkenv lps v Δ aME :=
                  (hmkSp1 ▸ hcohMk).2.2
                cases htrMkHd with
                | const hmkLs =>
                  rcases mkVs with _ | ⟨αM', _ | ⟨rM', _ | ⟨aM', _ | _⟩⟩⟩ <;> try cases hmkLenV
                  have htrAM : TrExprS env lkenv lps Δ aME aM' := htrMkArgs 2 (by simp)
                  have h3V : 3 < argVs.length := by omega
                  have htrFA : TrExprS env lkenv lps Δ (.app (argEs[3]'h3E) aME)
                      (.app (argVs[3]'h3V) aM') := .app (htrArgs 3 h3E) htrAM
                  have hlcFA : lkExprLC (.app (argEs[3]'h3E) aME) :=
                    (lkExprLC_app_iff _ _).mpr ⟨hlcArgs 3 h3E, hlcAM⟩
                  have hcohFA : TrExprCohSub InBound bud env oc lkenv lps v Δ
                      (.app (argEs[3]'h3E) aME) :=
                    trExprCohSub_app (hcohArgs 3 h3E) hcohAM
                  have hCoreRed : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
                      (VExpr.apps (.app (argVs[3]'h3V) aM')
                        (argVs.drop (mkPos.toNat + 1))) A := by
                    have hsplit : argVs = argVs.take (mkPos.toNat + 1) ++
                        argVs.drop (mkPos.toNat + 1) :=
                      (List.take_append_drop (mkPos.toNat + 1) argVs).symm
                    have hT0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                        (VExpr.apps (VExpr.apps (.const (lkNameToVName fnNmN) fnUs')
                          (argVs.take (mkPos.toNat + 1))) (argVs.drop (mkPos.toNat + 1))) A := by
                      rw [← VExpr.apps_append, ← hsplit, ← heEq]; exact heT
                    obtain ⟨Tpre, hTpre⟩ := hasTypeCastB_apps_head hmE hT0
                    have hPreRed : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                        (VExpr.apps (.const (lkNameToVName fnNmN) fnUs')
                          (argVs.take (mkPos.toNat + 1)))
                        (.app (argVs[3]'h3V) aM') Tpre := by
                      rcases hqk23 with h2 | h3
                      · have hfnLift : fnNmN = lkStrName2 "Quot" "lift" := hq2 h2
                        have hmp5 : mkPos.toNat = 5 := by simp [mkPos, h2]
                        have hlen6 : (argVs.take (mkPos.toNat + 1)).length = 6 := by
                          simp [List.length_take]; omega
                        rcases htk : argVs.take (mkPos.toNat + 1) with
                          _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩ <;>
                          try (rw [htk] at hlen6; cases hlen6)
                        have hv3 : v3 = argVs[3]'h3V := by
                          have := congrArg (fun l => l[3]?) htk
                          simp [List.getElem?_eq_getElem h3V, hmp5] at this; exact this.symm
                        have hv5 : v5 = argVs[mkPos.toNat]'hmpV := by
                          have := congrArg (fun l => l[5]?) htk
                          simp [hmp5, List.getElem?_eq_getElem (hmp5 ▸ hmpV)] at this
                          simpa [hmp5] using this.symm
                        subst hfnLift; rw [htk] at hTpre; rw [hv3] at hTpre ⊢
                        exact hr.quot_lift_red_sound hq hTpre (hv5 ▸ hmkEq ▸ hdeqMk)
                      · have hne2 : qk ≠ 2#32 := by rw [h3]; decide
                        have hfnInd : fnNmN = lkStrName2 "Quot" "ind" := hq3 h3
                        have hmp4 : mkPos.toNat = 4 := by simp [mkPos, hne2]
                        have hlen5 : (argVs.take (mkPos.toNat + 1)).length = 5 := by
                          simp [List.length_take]; omega
                        rcases htk : argVs.take (mkPos.toNat + 1) with
                          _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;>
                          try (rw [htk] at hlen5; cases hlen5)
                        have hv3 : v3 = argVs[3]'h3V := by
                          have := congrArg (fun l => l[3]?) htk
                          simp [List.getElem?_eq_getElem h3V, hmp4] at this; exact this.symm
                        have hv4 : v4 = argVs[mkPos.toNat]'hmpV := by
                          have := congrArg (fun l => l[4]?) htk
                          simp [hmp4, List.getElem?_eq_getElem (hmp4 ▸ hmpV)] at this
                          simpa [hmp4] using this.symm
                        subst hfnInd; rw [htk] at hTpre; rw [hv3] at hTpre ⊢
                        exact hr.quot_ind_red_sound hq hTpre (hv4 ▸ hmkEq ▸ hdeqMk)
                    have hApp := isDefEqCastB_apps_head hmE hT0 hPreRed
                    rwa [← VExpr.apps_append, ← hsplit, ← heEq] at hApp
                  let ea : BitVec 64 := mkPos + 1#64
                  have heaEq : ea.toNat = mkPos.toNat + 1 :=
                    UnivTcWhnfDeepWpBase.bv64_add_toNat mkPos 1#64 (by simp; omega)
                  have hDecFreeRet : ∀ {H3} res resE res' m',
                      FreshOwnedH H1 H3 Smk res → invH H3 Fr1 Δ lps k m' →
                      LiveExprIn H3 res resE → lkExprLC resE →
                      TrExprCohSub InBound bud env oc lkenv lps v Δ resE →
                      TrExprS env lkenv lps Δ resE res' →
                      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' res' A →
                      cDec Γc rt rawMk (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                        (fun m'' => Q (true, true, res, 0#32, ()) m'')) m' :=
                    fun {H3} res resE res' m' hfrRes hm' hdRes hlcRes hcohRes htrRes hdeqRes => by
                    have hfpS3 := liveFootprint_mono_on hfp
                      (borrowStepH_trans hbr1 (borrowStepH_anti hSsubMk hfrRes.1)).1
                    let Sres := HeapReach H3 (fun p => S p ∨ p = res)
                    have hfpSres : LiveFootprint H3 Sres :=
                      liveFootprint_extend_b (hl.inv_noDangling hm') hfpS3
                        (UnivTcWhnfDeepWpBase.liveExprIn_liveObjAtH hdRes)
                    have hDropMk := decDropSafe_of_fresh_keep hfp
                      (hl.inv_wf hm') (hl.inv_noDangling hm') hfrMk hfrRes
                    wcall hext (hl.dec_drop_ok H3 Sres Fr1 Δ lps k rawMk m' _ hm' hfpSres hDropMk
                      fun _ H4 m'' hst4 hm'' => ?_)
                    have hfrFinal : FreshOwnedH H H4 S res :=
                      freshOwnedH_drop_keep_other hfp (hl.inv_wf hm') (hl.inv_noDangling hm')
                        (hl.inv_wf hm'') (hl.inv_noDangling hm'') hfrMk hfrRes hst4
                    have hdRes4 := liveExprIn_mono_on hst4.1 hfpSres.1
                      (TwoZoneReach.root (Or.inr rfl)) hdRes
                    exact wcVecFreeH hext hl hbuf hm'' fun m''' hm''' =>
                      hQ true true res 0#32 H4 m''' hfrFinal.1 hm''' fun _ _ =>
                        ⟨hfrFinal, res', ⟨resE, hdRes4, hlcRes, hcohRes, htrRes⟩, hdeqRes⟩
                  by_cases hea : ea.ult sz = true
                  · rw [ite_eq_left hea]
                    have heaLt : ea.toNat < sz.toNat :=
                      (UnivTcWhnfDeepWpBase.bv64_ult_iff ea sz).mp hea
                    have hcntEq : (sz - ea).toNat = sz.toNat - ea.toNat :=
                      UnivTcWhnfDeepWpBase.bv64_sub_toNat sz ea (Nat.le_of_lt heaLt)
                    have hbr02 := borrowStepH_trans hbr1 (borrowStepH_anti hSsubMk hbr12)
                    wcall hext (hl.mkAppSlice_ok H2 Smk Fr Fr1 Δ lps k rRaw
                      (.app (argEs[3]'h3E) aME) data argPtrs argEs ea (sz - ea) m15 _
                      hbuf hm15 (liveFootprint_mono_on hfpSmk hbr12.1)
                      (fun hd0 => absurd hd0 hdataNe) hdFA hfrR.2.1 (hlenP.trans hlenE.symm)
                      (fun i hi => liveExprIn_mono_on hbr02.1 hfp.1
                        (reach_in_closed hfp.1 hSe (hdenArgs i (hlenE ▸ hi)).2)
                        (hdenArgs i (hlenE ▸ hi)).1) (by omega)
                      fun r2 H3 m16 hcSl hm16 hr2 => ?_)
                    have ⟨hbr13, hfr2C⟩ := consumingStep1H_comp_fresh hfpSmk (hl.inv_wf hm16)
                      (hl.inv_noDangling hm16) hfrR hcSl
                    dsimp only; by_cases hr2Eq : r2 = 0#64
                    · rw [ite_eq_left hr2Eq]
                      refine wcFailH hext hl hm16 (liveFootprint_mono_on hfpSmk hbr13.1)
                        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H4 m17 hbr4 hm17 => ?_
                      wcall hext (hl.dec_one_ok H4 Fr1 Δ lps k m17 _ hm17 fun _ m18 hm18 =>
                        hDecFreeFail false ec H4 m18 (borrowStepH_trans hbr13 hbr4) hm18)
                    · rw [ite_eq_right hr2Eq]
                      wcall hext (hl.dec_one_ok H3 Fr1 Δ lps k m16 _ hm16 fun _ m17 hm17 => ?_)
                      have htakeAll : (argEs.drop ea.toNat).take (sz - ea).toNat =
                          argEs.drop (mkPos.toNat + 1) := by
                        rw [heaEq, List.take_of_length_le (by simp [hlenE, hcntEq, heaEq])]
                      have hlcDrop : ∀ (i : Nat) (hi : i < (argEs.drop (mkPos.toNat + 1)).length),
                          lkExprLC (argEs.drop (mkPos.toNat + 1))[i] := fun i hi => by
                        rw [List.getElem_drop]; exact hlcArgs _ (by simp at hi; omega)
                      have hcohDrop : ∀ (i : Nat) (hi : i < (argEs.drop (mkPos.toNat + 1)).length),
                          TrExprCohSub InBound bud env oc lkenv lps v Δ
                            (argEs.drop (mkPos.toNat + 1))[i] := fun i hi => by
                        rw [List.getElem_drop]; exact hcohArgs _ (by simp at hi; omega)
                      exact hDecFreeRet r2 _ _ m17 (hfr2C hr2Eq) hm17 (htakeAll ▸ hr2 hr2Eq)
                        (lkExprLC_mkAppSpine hlcFA hlcDrop)
                        (trExprCohSub_mkAppSpine hcohFA hcohDrop)
                        (UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_drop hlenV (mkPos.toNat + 1)
                          htrFA htrArgs) hCoreRed
                  · rw [ite_eq_right hea]
                    have heaGe : sz.toNat ≤ ea.toNat :=
                      (UnivTcWhnfDeepWpBase.bv64_ult_false_iff ea sz).mp
                        (by cases h : ea.ult sz <;> simp_all)
                    have hdropNil : argVs.drop (mkPos.toNat + 1) = [] :=
                      List.drop_eq_nil_of_le (by omega)
                    rw [hdropNil] at hCoreRed
                    exact hDecFreeRet rRaw _ (.app (argVs[3]'h3V) aM') m15 hfrR hm15 hdFA
                      hlcFA hcohFA htrFA hCoreRed


/-! ## 6. Field 9: `mk_nullary_cnstr_castB_wp` (`leanTcMkNullaryCnstrSpec`) -/

/-- Strengthened Field 9 also certifying `∀ uE, lkStripMData ncE ≠ .sort uE` (used by
`to_cnstr_when_K_castB_sortSafe_wp` to guarantee `TcInferPreCastB` on `nc` with ZERO `hSortBound`).
-/
theorem mk_nullary_cnstr_castB_neSort_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv ty np ty' w m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSty : S ty)
    (hkTgt : IsKTargetInEnv env lkenv H iv np) (hhead : HeadIsIndValH H ty iv)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ ty ty') (hBw : InBound (w.eval v))
    (htyT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w))
    (hQ : ∀ ok hv nc err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S nc ∧
        ∃ ncE nc' T,
          LiveExprIn H' nc ncE ∧ lkExprLC ncE ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
          TrExprS env lkenv lps Δ ncE nc' ∧
          (∀ uE, lkStripMData ncE ≠ .sort uE) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
          (∀ e' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
            InBound (w'.eval v) →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' nc' ty')) →
      Q (ok, hv, nc, err, ()) m') :
    leanTcMkNullaryCnstrSpec Γc (rt, tc, iv, ty, np, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨indV, decl, df, hiv, hfindInd, hnp, hdp, hdefs, hkDef⟩ := hkTgt
  obtain ⟨indV2, hiv2, usH, argsH, hdTyH⟩ := hhead
  have hnmEq := liveInductValIn_name_eq (hl.inv_wf hm) hiv2 hiv
  obtain ⟨tyE, hdTy, hlcTy, hcohTy, htrTy⟩ := hd
  have htyEq : tyE = lkMkAppSpine (.const indV.toConstantVal.name usH) argsH := by
    rw [← hnmEq]; exact liveExprIn_func (hl.inv_wf hm) hdTy hdTyH
  dsimp only [leanTcMkNullaryCnstrSpec]
  refine wcCollectArgsH hext hl hm hdTy
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine wcFailH hext hl hm1 hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m2 hbr1 hm2 => ?_
      exact wcVecFreeH hext hl (hl.vecBuf_nil Fr) hm2 fun m3 hm3 =>
        hQ false false 0#64 ec H1 m3 hbr1 hm3 fun hc => by cases hc)
    (fun data sz d dE argEs argPtrs Fr1 m1 hd0 hdz hszLt hbuf hsp hna hlenE hlenP hdD hrD
      hdenArgs hbf => ?_)
  rw [ite_eq_right hd0]
  have hFreeNone : ∀ (ok : Bool) (ec : BitVec 32) H' m', BorrowStepH S H H' →
      invH H' Fr1 Δ lps k m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q (ok, false, 0#64, ec, ()) m'') m' := fun ok ec H' m' hbr' hm' =>
    wcVecFreeH hext hl hbuf hm' fun m'' hm'' =>
      hQ ok false 0#64 ec H' m'' hbr' hm'' fun _ hc => by cases hc
  have ⟨hdEeq, _⟩ := UnivTcWhnfDeepWpBase.lkMkAppSpine_inj (fun _ _ h => by cases h) hna
    (htyEq.symm.trans hsp)
  subst hdEeq
  refine wcTagExprH hext hl hbf hdD fun dt _ _ _ => ?_
  by_cases hdt : dt ≠ 4#32
  · rw [ite_eq_left hdt]; exact hFreeNone true 0#32 H m1 (borrowStepH_refl_b S H) hbf
  · rw [ite_eq_right hdt]
    wcall hext (hl.inductValCtors_ok H Fr1 Δ lps k iv indV m1 _ hbf hiv
      fun ctors hcs hrcs _ => ?_); dsimp only
    by_cases hcEmpty : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hcEmpty]; exact hFreeNone true 0#32 H m1 (borrowStepH_refl_b S H) hbf
    · rw [ite_eq_right hcEmpty]
      obtain ⟨ctorNm, hctorsEq, hKprop⟩ := hr.k_target_rule hfindInd hdp hdefs hkDef
      rw [hctorsEq] at hcs
      wcall hext (hl.listHead_ok H Fr1 Δ lps k ctors ctorNm [] m1 _ hbf hcs
        fun cn hcn hrcn => ?_)
      refine wcGetConstLvlsH hext hl hbf hdD fun lvls hlvls hdb hrlvls _ => ?_
      have hScn : S cn := reach_in_closed hfp.1 (reach_in_closed hfp.1 hSiv hrcs) hrcn
      have hSlvls : S lvls := reach_in_closed hfp.1 (reach_in_closed hfp.1 hSty hrD) hrlvls
      wcall hext (hl.inc_ok H S Fr1 Δ lps k cn m1 _ hbf hfp
        (UnivTcWhnfDeepWpBase.liveNameIn_liveObjAtH hcn) fun H2 m2 hbr2 hfrCn hm2 => ?_)
      have hfp2 := liveFootprint_mono_on hfp hbr2.1
      let Scn := HeapReach H2 (fun p => S p ∨ p = cn)
      have hcn2 := liveNameIn_mono_on hbr2.1 hfp.1 hScn hcn
      have hfpScn : LiveFootprint H2 Scn :=
        liveFootprint_extend_b (hl.inv_noDangling hm2) hfp2
          (UnivTcWhnfDeepWpBase.liveNameIn_liveObjAtH hcn2)
      have hlvls2 := liveLevelsIn_mono_on hbr2.1 hfp.1 hSlvls hlvls
      wcall hext (hl.inc_ok H2 Scn Fr1 Δ lps k lvls m2 _ hm2 hfpScn
        (UnivTcWhnfDeepWpBase.liveLvlsIn_liveObjAtH hlvls2) fun H3 m3 hbr3 hfrLv hm3 => ?_)
      have hbr03 := borrowStepH_trans hbr2
        (borrowStepH_anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hbr3)
      have hfp3 := liveFootprint_mono_on hfp hbr03.1
      wcall hext (hl.exprMkConst_ok H3 S Fr1 Δ lps k cn ctorNm lvls usH m3 _ hm3 hfp3
        (liveNameIn_mono_on hbr03.1 hfp.1 hScn hcn)
        (liveLevelsIn_mono_on hbr03.1 hfp.1 hSlvls hlvls) hdb
        (handlesSafe2_of_fresh2 hfp hfrCn hfrLv) fun cRaw H4 m4 hcConst hm4 hc => ?_)
      have ⟨hbr04, hfrCC⟩ := consuming2To1H_comp_fresh2 hfp (hl.inv_wf hm4)
        (hl.inv_noDangling hm4) hfrCn hfrLv hcConst
      refine wcAdoptExprH hext hl hm4 (liveFootprint_mono_on hfp hbr04.1)
        (fun ec H5 m5 hbr5 hm5 => hFreeNone false ec H5 m5 (borrowStepH_trans hbr04 hbr5) hm5)
        (fun hcNe0 => ?_)
      have hfrC := hfrCC hcNe0
      have hdC4 := hc hcNe0
      obtain ⟨_, argVs, hlenV, htrHd, htrArgs, htyVeq⟩ :=
        UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_inv (hsp ▸ htrTy)
      have ⟨_, hlcArgs⟩ := lkExprLC_mkAppSpine_inv (hsp ▸ hlcTy)
      have ⟨_, hcohArgs⟩ := trExprCohSub_mkAppSpine_inv (hsp ▸ hcohTy)
      cases htrHd with
      | const hls =>
        rename_i us'
        obtain ⟨hnpLe, htyProp, T, hncT⟩ := hKprop hls hBw (htyVeq ▸ htyT)
        let cnt : BitVec 64 := if np.ult sz = true then np else sz
        have hcntEq : cnt.toNat = indV.numParams := by
          by_cases hlt : np.ult sz = true
          · simp [cnt, hlt, hnp]
          · have hge : sz.toNat ≤ np.toNat :=
              (UnivTcWhnfDeepWpBase.bv64_ult_false_iff np sz).mp
                (by cases h : np.ult sz <;> simp_all)
            have : sz.toNat = indV.numParams := by omega
            simp [cnt, hlt, this]
        wcall hext (hl.mkAppSlice_ok H4 S Fr Fr1 Δ lps k cRaw (.const ctorNm usH) data argPtrs
          argEs 0#64 cnt m4 _ hbuf hm4 (liveFootprint_mono_on hfp hbr04.1)
          (fun hd0 => List.eq_nil_of_length_eq_zero (by rw [hlenE, hdz hd0]; rfl))
          hdC4 hfrC.2.1 (hlenP.trans hlenE.symm)
          (fun i hi => liveExprIn_mono_on hbr04.1 hfp.1
            (reach_in_closed hfp.1 hSty (hdenArgs i (hlenE ▸ hi)).2) (hdenArgs i (hlenE ▸ hi)).1)
          (by simp [hcntEq]; omega) fun r H5 m5 hcSl hm5 hrSl => ?_)
        have ⟨hbr05, hfrRC⟩ := consumingStep1H_comp_fresh hfp (hl.inv_wf hm5)
          (hl.inv_noDangling hm5) hfrC hcSl
        dsimp only; by_cases hrZ : r = 0#64
        · rw [ite_eq_left hrZ]
          refine wcFailH hext hl hm5 (liveFootprint_mono_on hfp hbr05.1)
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H6 m6 hbr6 hm6 => ?_
          wcall hext (hl.dec_one_ok H6 Fr1 Δ lps k m6 _ hm6 fun _ m7 hm7 =>
            hFreeNone false ec H6 m7 (borrowStepH_trans hbr05 hbr6) hm7)
        · rw [ite_eq_right hrZ]
          have hfrR := hfrRC hrZ
          have hdR5 := hrSl hrZ
          wcall hext (hl.dec_one_ok H5 Fr1 Δ lps k m5 _ hm5 fun _ m6 hm6 => ?_)
          refine wcVecFreeH hext hl hbuf hm6 fun m7 hm7 =>
            hQ true true r 0#32 H5 m7 hfrR.1 hm7 fun _ _ => ⟨hfrR, ?_⟩
          have hlcTk : ∀ (i : Nat) (hi : i < ((argEs.drop 0).take cnt.toNat).length),
              lkExprLC ((argEs.drop 0).take cnt.toNat)[i] := fun i hi => by
            simp only [List.drop_zero, List.getElem_take]
            exact hlcArgs i (by simp at hi; omega)
          have hcohTk : ∀ (i : Nat) (hi : i < ((argEs.drop 0).take cnt.toNat).length),
              TrExprCohSub InBound bud env oc lkenv lps v Δ
                ((argEs.drop 0).take cnt.toNat)[i] := fun i hi => by
            simp only [List.drop_zero, List.getElem_take]
            exact hcohArgs i (by simp at hi; omega)
          have htrNc : TrExprS env lkenv lps Δ
              (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
              (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take indV.numParams)) := by
            simpa only [hcntEq, List.drop_zero] using
              UnivTcWhnfDeepWpBase.trExprS_mkAppSpine_slice hlenV 0 cnt.toNat (.const hls) htrArgs
          exact ⟨_, _, T, hdR5, lkExprLC_mkAppSpine rfl hlcTk,
            trExprCohSub_mkAppSpine (trExprCohSub_of_noProj trivial) hcohTk, htrNc,
            lkStripMData_mkAppSpine_const_ne_sort ctorNm usH _, hncT,
            isDefEqCastB_of_proofIrrel_nullary (htyVeq.symm ▸ htyProp) hncT⟩

/-- Field 9: 19-rule `IsDefEqCastB` deep-WP soundness for `lean__tc_mk_nullary_cnstr` matching
`UnivTcFullCicCic2.TcLowerDeepInvH.mk_nullary_cnstr_realizes` verbatim (`0` `type_uniq`)! -/
theorem mk_nullary_cnstr_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps iv ty np ty' w m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSty : S ty)
    (hkTgt : IsKTargetInEnv env lkenv H iv np) (hhead : HeadIsIndValH H ty iv)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ ty ty') (hBw : InBound (w.eval v))
    (htyT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w))
    (hQ : ∀ ok hv nc err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S nc ∧
        ∃ ncE nc' T,
          LiveExprIn H' nc ncE ∧ lkExprLC ncE ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
          TrExprS env lkenv lps Δ ncE nc' ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
          (∀ e' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
            InBound (w'.eval v) →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' nc' ty')) →
      Q (ok, hv, nc, err, ()) m') :
    leanTcMkNullaryCnstrSpec Γc (rt, tc, iv, ty, np, ()) m Q (fun _ _ _ _ => False) :=
  mk_nullary_cnstr_castB_neSort_wp hr hl hext hm hfp hSiv hSty hkTgt hhead hd hBw htyT
    fun ok hv nc err H' m' hbr hm' hres => hQ ok hv nc err H' m' hbr hm' fun h1 h2 =>
      let ⟨hfr, ncE, nc', T, hdNc, hlc, hcoh, htr, _, hT, hK⟩ := hres h1 h2
      ⟨hfr, ncE, nc', T, hdNc, hlc, hcoh, htr, hT, hK⟩

/-- Field 7 verbatim corollary matching `UnivTcFullCicCic2.TcLowerDeepInvH.whnf_core_app_realizes`
given an explicit `BetaOneSoundCastB` witness (note: see `obstruct_betaOneSoundCastB_unsat` for
why `TcEnvMetaCastCore.IsDefEqCastB.proj_coherence_prop` makes `BetaOneSoundCastB` false on
unpatched 19-rule `IsDefEqCastB`, while `whnf_core_app_castB_betaSafe_wp` needs `0` `hbeta`!). -/
theorem whnf_core_app_castB_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hbeta : BetaOneSoundCastB InBound bud env oc v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e cr cp cache fE aE e' A m Q}
    (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.app fE aE)) (hlc : lkExprLC (.app fE aE))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app fE aE))
    (htr : TrExprS env lkenv lps Δ (.app fE aE) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnfCore : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, x, cr', cp', ()) m' Q'
        (fun _ _ _ _ => False))
    (hWhnfCoreC : ∀ {H0 S0 Fr0 x x' T cr' cp' ca' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False))
    (hRedRec : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcWhnfCoreApp Γc rt tc st pool e cr cp cache Q m :=
  whnf_core_app_castB_betaSafe_wp hmE hl hext hv hm hfp hSe hd hlc hcoh htr heT
    (fun hm' hfp' hS' hd' hT' hQ' => hWhnfCore hm' hfp' hS' hd' hT'
      fun ok r err H1 m'' hbr1 hm1 hok => hQ' ok r err H1 m'' hbr1 hm1 fun h1 =>
        let ⟨hfr, r', hdr', hdeq⟩ := hok h1
        ⟨hfr, r', hdr', hdeq, fun doms body' argVs B hEq hle hTA => by
          have hsp := (List.take_append_drop doms.length argVs).symm
          have hlenT : doms.length = (argVs.take doms.length).length := by
            simp [List.length_take, hle]
          have hres := isDefEqCastB_beta_many_extra hmE hbeta hlenT (by rwa [← hEq, ← hsp])
          rwa [← hEq, ← hsp] at hres⟩)
    hWhnfCoreC hRedRec hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 reach_in_closed
#assert_std3 liveNatIn_of_tagged
#assert_std3 handlesSafe2_of_fresh2
#assert_std3 decDropSafe_of_fresh_keep
#assert_std3 liveLevelsIn_mono_on
#assert_std3 denVOfHC_liveObj
#assert_std3 reduce_proj_core_castB_wp
#assert_std3 reduce_bin_nat_op_castB_wp
#assert_std3 reduce_pow_castB_wp
#assert_std3 reduce_shiftLeft_castB_wp
#assert_std3 reduce_bin_nat_pred_castB_wp
#assert_std3 reduce_nat_castB_wp
#assert_std3 whnf_core_app_castB_betaSafe_wp
#assert_std3 whnf_core_app_castB_wp
#assert_std3 quot_rec_castB_wp
#assert_std3 mk_nullary_cnstr_castB_neSort_wp
#assert_std3 mk_nullary_cnstr_castB_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec
