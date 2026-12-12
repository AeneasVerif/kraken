/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers

/-!
# FrameCalc WP Proof for `lia_load_prob_fast` (`GrindCheckers.Cutsat.ProofsFastLoad`)

Proves (`set_option framecalc.check true`, `<= std3`):
- `fast_zero_and_accum_terms_wp`: shared Mode 0 coefficient-zeroing + term-accumulation loop WP
  reused by both `lia_load_prob_fast_wp` and `lia_branch_fast_wp`.
- `lia_load_prob_fast_wp`: Mode 0 problem wire loader contract.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

private theorem fl_sep_pmf_pfm {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (A ⋆ C ⋆ (B ⋆ R)) m := by
  rwa [← sep_assoc B C R, sep_comm B C, sep_assoc C B R, ← sep_assoc A C (B ⋆ R)] at h

private theorem fl_sep_pfm_pmf {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by
  rwa [sep_assoc A C (B ⋆ R), ← sep_assoc C B R, sep_comm C B, sep_assoc B C R,
    ← sep_assoc A B (C ⋆ R), ← sep_assoc (A ⋆ B) C R] at h

/-! ## 1. `decodeFastFact` Coefficient Update Helper -/

private theorem decodeFastFact_coeffs_set_coeff (fs : List (BitVec 64))
    (nVars stride idx vr : Nat) (v : BitVec 64)
    (hvr : vr < nVars) (hbound : idx * stride + 3 + vr < fs.length) :
    (decodeFastFact (fs.set (idx * stride + 3 + vr) v) nVars stride idx).coeffs =
      (decodeFastFact fs nVars stride idx).coeffs.set vr v.toInt := by
  apply List.ext_getElem
  · simp [decodeFastFact]
  · intro k hk1 _
    simp only [decodeFastFact, List.length_map, List.length_range] at hk1
    by_cases heq : k = vr
    · subst heq
      simp [decodeFastFact, List.getD_eq_getElem?_getD, hbound]
    · simp only [decodeFastFact, List.getElem_map, List.getElem_range,
        List.getElem_set_ne (Ne.symm heq)]
      rw [getD0_set_ne _ _ _ _ (by omega)]

/-! ## 2. Shared Zero + Term-Accumulation Loop WP (`lia_load_prob_fast` & `lia_branch_fast`) -/

c0_subexpr_slice! computable fastZeroAccumSlice from lia_branch_fast_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1]
  cut [raw exitExpr at [body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]]

/-- Shared WP for zeroing `nVars` `i64` coefficients at `idx * stride + 3` and accumulating
`nTerms` `(vr, cf)` wire pairs from `bufPtr` starting at `offInit` with overflow checks. -/
public theorem fast_zero_and_accum_terms_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bufPtr facts : BitVec 64} {bufWs fs0 fs3 : List (BitVec 64)} {R : Mem 64 → Prop}
    {m3 : Mem 64} {nVars idx stride offStart : Nat}
    {nvBv nTerms offInit baseBv : BitVec 64}
    {exitExpr : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hnvBv : nvBv.toNat = nVars) (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hbufLt : bufWs.length < 2 ^ 58)
    (hoffInit : offInit.toNat = offStart)
    (hntBnd : offStart + 2 * nTerms.toNat ≤ bufWs.length)
    (hbaseEq : baseBv.toNat = idx * stride)
    (hbaseBnd : idx * stride + stride ≤ fs0.length)
    (hfs3Len : fs3.length = fs0.length)
    (hfs3Pres : ∀ j, j < idx →
      decodeFastFact fs3 nVars stride j = decodeFastFact fs0 nVars stride j)
    (hm3 : (array64 bufPtr bufWs ⋆ array64 facts fs3 ⋆ R) m3)
    (hFail : ∀ fsT mT, fsT.length = fs0.length →
      (array64 bufPtr bufWs ⋆ array64 facts fsT ⋆ R) mT → Q (0#64, ()) mT)
    (hExit : ∀ (offEnd tEnd : BitVec 64) (fsT : List (BitVec 64)) (mT : Mem 64),
      fsT.length = fs0.length →
      (array64 bufPtr bufWs ⋆ array64 facts fsT ⋆ R) mT →
      offEnd.toNat = offStart + 2 * nTerms.toNat →
      (∀ j, j < idx →
        decodeFastFact fsT nVars stride j = decodeFastFact fs0 nVars stride j) →
      fsT.getD (idx * stride) 0#64 = fs3.getD (idx * stride) 0#64 →
      fsT.getD (idx * stride + 1) 0#64 = fs3.getD (idx * stride + 1) 0#64 →
      fsT.getD (idx * stride + 2) 0#64 = fs3.getD (idx * stride + 2) 0#64 →
      (∀ u, u < nVars → fsT.getD (idx * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64) →
      (parseTermsW bufWs offStart nTerms.toNat).all (fun p => decide (p.1 < nVars)) = true →
      (∀ ctx, dotEval ctx (decodeFastFact fsT nVars stride idx).coeffs =
        evalTermsList ctx 0 (parseTermsW bufWs offStart nTerms.toNat)) →
      wp Γ Q X (exitExpr (offEnd, tEnd, ())) mT) :
    wp Γ Q X (fastZeroAccumSlice bufPtr facts nvBv nTerms offInit baseBv exitExpr) m3 := by
  have hfsMax : fs0.length ≤ 2 ^ 61 :=
    hfs3Len ▸ array64_length_le_pow61 (sep_assoc_r3 (sep_rot2 hm3))
  delta fastZeroAccumSlice
  let I_zero : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v, ()⟩ mZ =>
    ∃ fsZ : List (BitVec 64),
      fsZ.length = fs0.length ∧
      (array64 bufPtr bufWs ⋆ array64 facts fsZ ⋆ R) mZ ∧
      v.toNat ≤ nVars ∧
      (∀ j, j < idx → decodeFastFact fsZ nVars stride j = decodeFastFact fs0 nVars stride j) ∧
      fsZ.getD (idx * stride) 0#64 = fs3.getD (idx * stride) 0#64 ∧
      fsZ.getD (idx * stride + 1) 0#64 = fs3.getD (idx * stride + 1) 0#64 ∧
      fsZ.getD (idx * stride + 2) 0#64 = fs3.getD (idx * stride + 2) 0#64 ∧
      ∀ u, u < v.toNat → fsZ.getD (idx * stride + 3 + u) 0#64 = 0#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_zero
    (fun Jz hJz => hJz (0#64, ()) m3
      ⟨fs3, hfs3Len, hm3, Nat.zero_le _, hfs3Pres, rfl, rfl, rfl,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jz ⟨v, ⟨⟩⟩ mZ ⟨fsZ, hfsZLen, hmZ, hvLe, hZPres, hZk, hZd, hZc, hZ0⟩ hZRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hvLt0 => ?_) (fun hvGe => ?_)
  · have hvLt : v.toNat < nVars := hnvBv ▸ (by dsimp only at hvLt0; exact hvLt0)
    have hpos : baseBv.toNat + v.toNat + 3 = idx * stride + 3 + v.toNat := by wnf_omega
    have hv1 : (v + 1).toNat = v.toNat + 1 := bv64_add1_toNat v (by wnf_omega)
    clear hm3 hfs3Pres hfs3Len
    sym =>
      fsteps
      · tactic => rw [hv1]; wnf_omega
      · tactic =>
          rename_i mZ1 fsZ1 fsZ1Eq hfsZ1 hmZ1
          have hEq : fsZ1 = fsZ.set (idx * stride + 3 + v.toNat) 0#64 := by rw [fsZ1Eq, hpos]
          refine ⟨fsZ1, hfsZ1.trans hfsZLen, sep_assoc_l3 hmZ1, hv1 ▸ hvLt, ?_, ?_, ?_, ?_, ?_⟩
          · intro j hj
            rw [hEq, decodeFastFact_set_ge _ _ _ idx _ _ hstrEq (by wnf_omega) j hj]
            exact hZPres j hj
          · rw [hEq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hZk
          · rw [hEq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hZd
          · rw [hEq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hZc
          · intro u hu; rw [hv1] at hu; rw [hEq]
            by_cases heq : u = v.toNat
            · subst heq; exact getD0_set_self _ _ _ (by wnf_omega)
            · rw [getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hZ0 u (by wnf_omega)
  · have hvEq : v.toNat = nVars :=
      Nat.le_antisymm hvLe (hnvBv ▸ (by dsimp only at hvGe; exact hvGe))
    have hdot0 : ∀ ctx, dotEval ctx (decodeFastFact fsZ nVars stride idx).coeffs =
        evalTermsList ctx 0 (parseTermsW bufWs offStart 0) := fun ctx => by
      simp only [parseTermsW, evalTermsList]
      refine dotEval_zero_of_forall _ _ fun u hu => ?_
      simp only [decodeFastFact, List.length_map, List.length_range] at hu
      simp only [decodeFastFact, List.getElem_map, List.getElem_range]
      rw [hZ0 u (hvEq ▸ hu)]; rfl
    have hNe0 : ∀ u, u < nVars → fsZ.getD (idx * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64 :=
      fun u hu => by rw [hZ0 u (hvEq ▸ hu)]; decide
    let I_term : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨offT, t, ()⟩ mT =>
      ∃ fsT : List (BitVec 64), fsT.length = fs0.length ∧
        (array64 bufPtr bufWs ⋆ array64 facts fsT ⋆ R) mT ∧
        t.toNat ≤ nTerms.toNat ∧ offT.toNat = offStart + 2 * t.toNat ∧
        (∀ j, j < idx → decodeFastFact fsT nVars stride j = decodeFastFact fs0 nVars stride j) ∧
        fsT.getD (idx * stride) 0#64 = fs3.getD (idx * stride) 0#64 ∧
        fsT.getD (idx * stride + 1) 0#64 = fs3.getD (idx * stride + 1) 0#64 ∧
        fsT.getD (idx * stride + 2) 0#64 = fs3.getD (idx * stride + 2) 0#64 ∧
        (∀ u, u < nVars → fsT.getD (idx * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64) ∧
        (parseTermsW bufWs offStart t.toNat).all (fun p => decide (p.1 < nVars)) = true ∧
        ∀ ctx, dotEval ctx (decodeFastFact fsT nVars stride idx).coeffs =
          evalTermsList ctx 0 (parseTermsW bufWs offStart t.toNat)
    clear hm3 hfs3Pres hZ0 hvLe hvGe hvEq hZRec Jz v
    refine wp_while_record_mem id (fun p => nTerms.toNat - p.2.1.toNat) I_term
      (fun Jt hJt => hJt (offInit, 0#64, ()) mZ
        ⟨fsZ, hfsZLen, hmZ, Nat.zero_le _, hoffInit.trans (Nat.add_zero _).symm,
          hZPres, hZk, hZd, hZc, hNe0, rfl, hdot0⟩) ?_
    rintro Jt ⟨offT, t, ⟨⟩⟩ mT ⟨fsT, hfsTLen, hmT, htLe, hoffT,
      hTPres, hTk, hTd, hTc, hTNe, hTall, hTdot⟩ hTRec
    dsimp only [Blocks.get, id_eq]
    refine wp_ult_jnz (fun htLt0 => ?_) (fun htGe0 => ?_)
    · have htLt : t.toNat < nTerms.toNat := by dsimp only at htLt0; exact htLt0
      have htBnd : offT.toNat + 2 ≤ bufWs.length := by wnf_omega
      have ht1 : (t + 1).toNat = t.toNat + 1 := bv64_add1_toNat t (by wnf_omega)
      have ho2 : (offT + 2).toNat = offT.toNat + 2 := bv64_add_k_toNat offT 2 (by wnf_omega)
      clear hmZ hZPres hZk hZd hZc hNe0 hdot0 hfsZLen
      sym =>
        fsteps
        · tactic => exact hFail fsT mT hfsTLen hmT
        · tactic => exact hFail fsT mT hfsTLen hmT
        · tactic => exact hFail fsT mT hfsTLen hmT
        · tactic => exact hFail fsT mT hfsTLen hmT
        · tactic => rw [ht1]; wnf_omega
        · tactic =>
            rename_i mT1 fsT1 fsT1Eq hfsT1 hmT1
            let vr := bufWs[offT.toNat]'(by wnf_omega)
            let cf := bufWs[offT.toNat + 1]'(by wnf_omega)
            have hvrLt : bufWs[offT.toNat].toNat < nVars := by wnf_omega
            have hvrBnd : idx * stride + 3 + vr.toNat < fsT.length := by
              dsimp only [vr]; wnf_omega
            have hdv : baseBv.toNat + bufWs[offT.toNat].toNat + 3 =
                idx * stride + 3 + vr.toNat := by dsimp only [vr]; wnf_omega
            have hget : fsT[baseBv.toNat + bufWs[offT.toNat].toNat + 3]'(by wnf_omega) =
                fsT[idx * stride + 3 + vr.toNat]'hvrBnd := by congr 1
            let cur := fsT[idx * stride + 3 + vr.toNat]'hvrBnd
            have hovf : (((fsT[baseBv.toNat + bufWs[offT.toNat].toNat + 3]'(by wnf_omega) ^^^
                (fsT[baseBv.toNat + bufWs[offT.toNat].toNat + 3]'(by wnf_omega) + cf)) &&&
                (cf ^^^ (fsT[baseBv.toNat + bufWs[offT.toNat].toNat + 3]'(by wnf_omega) +
                  cf))) >>> 63#64) = 0#64 := by assumption
            have hsumInt : (cur + cf).toInt = cur.toInt + cf.toInt := by
              rw [hget] at hovf; exact bv64_add_no_ovf_toInt cur cf hovf
            have hsumNe' : cur + cf ≠ 0x8000000000000000#64 := by
              have hne : fsT[baseBv.toNat + bufWs[offT.toNat].toNat + 3]'(by wnf_omega) + cf ≠
                  0x8000000000000000#64 := by assumption
              dsimp only [cur]; rwa [hget] at hne
            have hEq : fsT1 = fsT.set (idx * stride + 3 + vr.toNat) (cur + cf) := by
              rw [fsT1Eq, hget, hdv]
            refine ⟨fsT1, hfsT1.trans hfsTLen, sep_assoc_l3 hmT1, ht1 ▸ htLt,
              by rw [ho2, ht1, hoffT]; wnf_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j hj
              rw [hEq, decodeFastFact_set_ge _ _ _ idx _ _ hstrEq (by wnf_omega) j hj]
              exact hTPres j hj
            · rw [hEq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hTk
            · rw [hEq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hTd
            · rw [hEq, getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hTc
            · intro u hu; rw [hEq]
              by_cases heq : u = vr.toNat
              · subst heq; rw [getD0_set_self _ _ _ hvrBnd]; exact hsumNe'
              · rw [getD0_set_ne _ _ _ _ (by wnf_omega)]; exact hTNe u hu
            · rw [ht1, parseTermsW_succ_right, List.all_append, hTall, ← hoffT,
                getD0_eq_getElem bufWs _ (by wnf_omega)]
              simp [List.all_cons, hvrLt]
            · intro ctx
              rw [ht1, parseTermsW_succ_right, evalTermsList_append, ← hoffT,
                getD0_eq_getElem bufWs offT.toNat (by wnf_omega),
                getD0_eq_getElem bufWs (offT.toNat + 1) (by wnf_omega),
                ← hTdot ctx, hEq,
                decodeFastFact_coeffs_set_coeff _ nVars stride idx vr.toNat _ hvrLt hvrBnd,
                hsumInt]
              have hgetC : (decodeFastFact fsT nVars stride idx).coeffs.getD vr.toNat 0 =
                  cur.toInt := by
                unfold decodeFastFact; dsimp only
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hvrLt,
                  Option.map_some, Option.getD_some, getD0_eq_getElem fsT _ hvrBnd]
              rw [← hgetC]
              exact dotEval_set_add ctx (decodeFastFact fsT nVars stride idx).coeffs
                vr.toNat cf.toInt (by rw [decodeFastFact_coeffs_length]; exact hvrLt)
    · have htEq : t.toNat = nTerms.toNat :=
        Nat.le_antisymm htLe (by dsimp only at htGe0; exact htGe0)
      exact hExit offT t fsT mT hfsTLen hmT (htEq ▸ hoffT) hTPres hTk hTd hTc hTNe
        (htEq ▸ hTall) (htEq ▸ hTdot)

/-! ## 3. `lia_load_prob_fast_wp` -/

/-- WP proof for `lia_load_prob_fast(prob, pwords, meta, facts)`. -/
public theorem lia_load_prob_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaLoadProbFastSpec xs m Q X → Func.wp Γ lia_load_prob_fast_body xs m Q X := by
  rintro ⟨prob, pwords, mPtr, facts, ⟨⟩⟩ m Q X
    ⟨ps, ms, fs, R, hpwords, hps2, hpsLt, hmagic, hnvEq, hnhEq, hmsLen,
      hnvLe, hnhLe, hmfLe, hstrEq, hfsLen, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat
  let nHyps := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  obtain ⟨hms0, _, hms1, _, _, _, hms5, _, _⟩ := fast_meta_idx ms hmsLen
  have hFail : ∀ fs' m', fs'.length = fs.length →
      (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun fs' m' hfl hm' => hQ 0#64 fs' m' (Or.inl rfl) hfl hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_load_prob_fast_body
  sym =>
    fsteps
    · tactic =>
        let I_outer : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨off, i, ()⟩ mCur =>
          ∃ (fsCur : List (BitVec 64)) (hypsCur : List LiaHyp),
            fsCur.length = fs.length ∧
            (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fsCur ⋆ R) mCur ∧
            i.toNat ≤ nHyps ∧ off.toNat ≤ ps.length ∧
            parseHypsW ps nVars 2 i.toNat = some (hypsCur, off.toNat) ∧
            hypsCur.length = i.toNat ∧
            ∀ (ctx : Context), (∀ h ∈ hypsCur, h.holds ctx) →
              ∀ idx, idx < i.toNat → (decodeFastFact fsCur nVars stride idx).holds ctx
        refine wp_while_record_mem id (fun p => nHyps - p.2.1.toNat) I_outer
          (fun J hJ => hJ (2#64, 0#64, ()) m
            ⟨fs, [], rfl, hm, Nat.zero_le _, hps2, rfl, rfl,
              fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
        rintro J ⟨off, i, ⟨⟩⟩ mCur ⟨fsCur, hypsCur, hfsCurLen, hmCur, hiLe, hoffLe, hparse,
          hhypsLen, hholdsCur⟩ hRec
        dsimp only [Blocks.get, id_eq]
        clear hm
        sym =>
          fsteps_nogrp
          · tactic => exact hFail fsCur mCur hfsCurLen hmCur
          · tactic => exact hFail fsCur mCur hfsCurLen hmCur
          · tactic => exact hFail fsCur mCur hfsCurLen hmCur
          · tactic =>
              have hiLt : i.toNat < nHyps := by
                have h := ‹i.toNat < (ms[1]'_).toNat›; simpa [hms1, nHyps] using h
              have hiMf : i.toNat < maxFacts := Nat.lt_of_lt_of_le hiLt hnhLe
              have hoff3 : off.toNat + 3 ≤ ps.length := by wnf_omega
              let hw0 := ps[off.toNat]'(by omega)
              let kind := hw0 &&& 255#64
              let nTerms := hw0 >>> 8#64
              let c := ps[off.toNat + 1]'(by omega)
              let d := ps[off.toNat + 2]'(by omega)
              have ⟨hkMod, hntDiv⟩ := hw0_kind_nterms hw0
              have hps0 : hw0 = ps.getD off.toNat 0#64 :=
                (getD0_eq_getElem ps _ (by omega)).symm
              have hps1 : c = ps.getD (off.toNat + 1) 0#64 :=
                (getD0_eq_getElem ps _ (by omega)).symm
              have hps2' : d = ps.getD (off.toNat + 2) 0#64 :=
                (getD0_eq_getElem ps _ (by omega)).symm
              have hkindEq : kind.toNat = (ps.getD off.toNat 0#64).toNat % 256 :=
                hps0 ▸ hkMod
              have hntEq : nTerms.toNat = (ps.getD off.toNat 0#64).toNat / 256 :=
                hps0 ▸ hntDiv
              have hkindLe : kind.toNat ≤ 2 := by dsimp only [kind, hw0]; wnf_omega
              have hslot := fast_slot_mul_props i
                (ms[5]'(by omega)) nVars i.toNat maxFacts stride fsCur.length
                hnvLe hmfLe hstrEq hiMf (hfsCurLen.trans hfsLen) rfl (by rw [hms5])
              have hbaseEq := hslot.1; have hbaseBnd := hslot.2.1
              have hms5N : (ms[5]'(by omega)).toNat = stride := congrArg BitVec.toNat hms5
              refine gc_wp_join_tup _ _ (fun _ mJ => mCur = mJ ∧ (kind.toNat = 2 → 0 < d.toNat))
                ?_ ?_
              · rintro ⟨⟩ mJ ⟨rfl, hdivOk⟩
                sym =>
                  fsteps_nogrp
                  · tactic => exact hFail fsCur mCur hfsCurLen hmCur
                  · tactic => exact hFail fsCur mCur hfsCurLen hmCur
                  · tactic =>
                      rename_i m1 fs1 fs1Eq hfs1 hm1 m2 fs2 fs2Eq hfs2 hm2 m3 fs3 fs3Eq hfs3 hm3
                      have hlt58 : off.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hpsLt
                      have hntLe : nTerms.toNat ≤ 0x0fffffff := by
                        dsimp only [nTerms, hw0]; wnf_omega
                      have hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length := by
                        have hovf : ¬ pwords.toNat <
                            (off.toNat + BitVec.toNat (3 : BitVec 64) +
                              BitVec.toNat (2 : BitVec 64) * (ps[off.toNat]'(by omega) >>>
                                OfNat.ofNat 8).toNat) % 2 ^ 64 := by assumption
                        change ¬ pwords.toNat < (off.toNat + 3 + 2 * nTerms.toNat) % 2 ^ 64 at hovf
                        have hbd : 2 ^ 58 + 3 + 2 * 0x0fffffff < 2 ^ 64 := by decide
                        rw [Nat.mod_eq_of_lt (by omega), hpwords] at hovf
                        exact Nat.le_of_not_lt hovf
                      have hfs3Len : fs3.length = fs.length :=
                        hfs3.trans (hfs2.trans (hfs1.trans hfsCurLen))
                      have hfs3Eq : fs3 = ((fsCur.set (i.toNat * stride) kind).set
                          (i.toNat * stride + 1) d).set (i.toNat * stride + 2) c := by
                        rw [fs3Eq, fs2Eq, fs1Eq, hms5N]
                      have hfs3Pres : ∀ idx, idx < i.toNat →
                          decodeFastFact fs3 nVars stride idx =
                            decodeFastFact fsCur nVars stride idx := fun idx hidx => by
                        rw [hfs3Eq,
                          decodeFastFact_set_ge _ _ _ i.toNat _ _ hstrEq
                            (Nat.le_add_right _ 2) idx hidx,
                          decodeFastFact_set_ge _ _ _ i.toNat _ _ hstrEq
                            (Nat.le_add_right _ 1) idx hidx,
                          decodeFastFact_set_ge _ _ _ i.toNat _ _ hstrEq
                            (Nat.le_refl _) idx hidx]
                      have hfs3Hdr : fs3.getD (i.toNat * stride) 0#64 = kind ∧
                          fs3.getD (i.toNat * stride + 1) 0#64 = d ∧
                          fs3.getD (i.toNat * stride + 2) 0#64 = c := by
                        rw [hfs3Eq]
                        refine ⟨?_, ?_, ?_⟩
                        · rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
                            getD0_set_self _ _ _ (by omega)]
                        · rw [getD0_set_ne _ _ _ _ (by omega),
                            getD0_set_self _ _ _ (by simp; omega)]
                        · rw [getD0_set_self _ _ _ (by simp; omega)]
                      generalize hbaseV : i * ms[5]'(by omega) = baseBv at hbaseEq ⊢
                      refine fast_zero_and_accum_terms_wp
                        (bufPtr := prob) (facts := facts) (R := array64 mPtr ms ⋆ R)
                        (bufWs := ps) (fs0 := fsCur) (fs3 := fs3) (m3 := m3)
                        (idx := i.toNat) (offStart := off.toNat + 3)
                        (nvBv := ms[0]'(by omega)) (nTerms := nTerms)
                        (offInit := off + 3#64) (baseBv := baseBv)
                        (by rw [hms0]) hnvLe hstrEq hpsLt
                        (bv64_add_k_toNat off 3 (by omega))
                        hntBnd hbaseEq hbaseBnd (hfs3.trans (hfs2.trans hfs1)) hfs3Pres
                        (fl_sep_pmf_pfm hm3)
                        (fun fsT mT hfl hmT =>
                          hFail fsT mT (hfl.trans hfsCurLen) (fl_sep_pfm_pmf hmT))
                        ?_
                      intro offT _tEnd fsT mT hlenT hmT hoffT hTPres hTk hTd hTc _hTNe hTall hTdot
                      let hNew : LiaHyp :=
                        ⟨(ps.getD off.toNat 0#64).toNat % 256,
                         (ps.getD (off.toNat + 2) 0#64).toNat,
                         (ps.getD (off.toNat + 1) 0#64).toInt,
                         parseTermsW ps (off.toNat + 3) ((ps.getD off.toNat 0#64).toNat / 256)⟩
                      have h1parse :
                          parseHypsW ps nVars off.toNat 1 = some ([hNew], offT.toNat) := by
                        have h := parseHypsW_one ps nVars off.toNat hoff3
                          (by rw [← hkindEq]; exact hkindLe)
                          (fun hk2 => by rw [← hps2']; exact hdivOk (hkindEq.trans hk2))
                          (by rw [← hntEq]; exact hntBnd) (by rw [← hntEq]; exact hTall)
                        simpa [hNew, hoffT, hntEq] using h
                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                      refine hRec (offT, i + 1#64, ()) mT (by dsimp only; rw [hi1]; omega)
                        ⟨fsT, hypsCur ++ [hNew], hlenT.trans hfsCurLen, fl_sep_pfm_pmf hmT,
                          hi1 ▸ hiLt, hoffT ▸ hntBnd,
                          hi1 ▸ parseHypsW_append ps nVars i.toNat 1 2 off.toNat offT.toNat
                            hypsCur [hNew] hparse h1parse,
                          by simp [hhypsLen, hi1], ?_⟩
                      intro ctx hAll idx hidx
                      rw [hi1] at hidx
                      by_cases hlt : idx < i.toNat
                      · rw [hTPres idx hlt]
                        exact hholdsCur ctx (fun h hh => hAll h (List.mem_append_left _ hh)) idx hlt
                      · rw [show idx = i.toNat by omega]
                        refine fact_holds_of_hyp ctx (decodeFastFact fsT nVars stride i.toNat) hNew
                          (by unfold decodeFastFact; dsimp only [hNew]
                              rw [hTk, hfs3Hdr.1, hkindEq])
                          (by dsimp only [hNew]; rw [← hkindEq]; exact hkindLe)
                          (by dsimp only [hNew]; intro hk2; rw [← hps2']
                              exact hdivOk (hkindEq.trans hk2))
                          (by unfold decodeFastFact; dsimp only [hNew]
                              rw [hTd, hfs3Hdr.2.1, hps2'])
                          (by unfold decodeFastFact; dsimp only [hNew]; rw [hTc, hfs3Hdr.2.2, hps1])
                          (by dsimp only [hNew]; rw [← hntEq]; exact hTdot ctx)
                          (hAll hNew (List.mem_append_right _ (by simp)))
              · intro Jd hJd
                sym =>
                  fsteps
                  · tactic => exact hFail fsCur mCur hfsCurLen hmCur
                  · tactic =>
                      have hdNe : d ≠ 0#64 := by assumption
                      exact hJd () mCur ⟨rfl, fun _ => bv64_pos_of_ne0 hdNe⟩
                  · tactic =>
                      have hkNe : kind ≠ 2#64 := by assumption
                      exact hJd () mCur ⟨rfl, fun hk2 =>
                        absurd (BitVec.eq_of_toNat_eq (hk2.trans rfl)) hkNe⟩
          · tactic =>
              have hiGe : nHyps ≤ i.toNat := by
                have h := ‹¬ i.toNat < (ms[1]'_).toNat›
                exact Nat.le_of_not_lt (by simpa [hms1, nHyps] using h)
              have hiEq : i.toNat = nHyps := Nat.le_antisymm hiLe hiGe
              refine hQ 1#64 fsCur mCur (Or.inr rfl) hfsCurLen hmCur fun _ =>
                ⟨hypsCur, parseProbW_of_hyps ps nVars nHyps hypsCur off.toNat hps2 hmagic
                  hnvEq hnhEq (hiEq ▸ hparse), hhypsLen.trans hiEq,
                  fun ctx hall idx hidx => hholdsCur ctx hall idx (hiEq ▸ hidx)⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
