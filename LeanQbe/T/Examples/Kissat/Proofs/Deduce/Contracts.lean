/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_reset_analyzed
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_literal
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_reason
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_binary_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_on_the_fly_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_deduce_first_uip_clause
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Deduce` (`Proofs.Deduce.Contracts`)

Provides `ArrContract` / `M6ArrContract` representations, canonical `toSpec.Le` bridges, and
widened `onFootprint` theorems for all `7` `Spec.Deduce` operations (`reset_analyzed`,
`analyze_literal`, `analyze_reason`, `on_the_fly_subsume`, `binary_on_the_fly_strengthen`,
`large_on_the_fly_strengthen`, `deduce_first_uip_clause`) (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Deduce

/-! ## 1. Nodup Witnesses -/

public theorem anaLitArrs_nodup : anaLitArrs.Nodup := by decide
public theorem resetAnaArrs_nodup : resetAnaArrs.Nodup := by decide
public theorem otfsSubsumeArrs_nodup : otfsSubsumeArrs.Nodup := by decide
public theorem otfsBinArrs_nodup : otfsBinArrs.Nodup := by decide
public theorem otfsLargeArrs_nodup : otfsLargeArrs.Nodup := by decide
public theorem analyzeRsnArrs_nodup : analyzeRsnArrs.Nodup := by decide
public theorem deduceArrs_nodup : deduceArrs.Nodup := by decide

/-! ## 2. Mark, Analysis & Subsume Contracts -/

/-- Canonical `ArrContract` for `kissat_reset_analyzed(h)` (`2` arrays). -/
@[expose] public def resetAnalyzedC : ArrContract [i64] [] Unit where
  hp   := fun (hp, ()) => hp
  arrs := resetAnaArrs
  pre  := fun _ _ h vs => ResetAnaOk h vs
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    h' = h.set_min_clr_len 0#64 ∧
    vs'.work_stk1 = vs.work_stk1 ∧
    vs'.mark.length = h.max_vars.toNat ∧
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → vs'.mark[v]?.getD 0#8 = 0#8) ∧
    (∀ i < h.min_clr_len.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat →
      vs'.mark[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#8 = 0#8) ∧
    (AnaMarksCov h vs.mark vs.work_stk1 → MrkZero h vs'.mark)

public theorem resetAnalyzedC_le : resetAnalyzedC.toSpec.Le resetAnalyzedSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [resetAnalyzedC] at hm hPost
  refine ⟨h, vs, R, hok, hm, ?_⟩
  intro mrk' m' h' vs' hlen hzero hcov hmzero hm'
  exact hPost () h' vs' m' ⟨rfl, rfl, rfl, hlen, hzero, hcov, hmzero⟩ hm'

public theorem resetAnalyzedC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : resetAnaArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (resetAnalyzedC.onFootprint big F W).Le resetAnalyzedSpec := by
  arr_widen resetAnalyzedC using resetAnalyzedC_le

/-- Canonical `ArrContract` for `kissat_analyze_literal(h, lit, skip_var)` (`4` arrays). -/
@[expose] public def analyzeLiteralC : ArrContract [i64, i32, i32] [.bool] Unit where
  hp   := fun (hp, _, _, ()) => hp
  arrs := anaLitArrs
  pre  := fun _ _ h vs =>
    AnaLitOk h vs ∧ AnaMarksCov h vs.mark vs.work_stk1 ∧ h.tmp_cnt.toNat + 1 < 2 ^ 64
  post := fun (_, lit, skip_var, ()) _ h vs (ok, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ mcl' tc' tl' ant' res', h' = anaLitHdr h mcl' tc' tl' ant' res') ∧
    vs'.level = vs.level ∧
    AnaLitOk h' vs' ∧ AnaMarksCov h' vs'.mark vs'.work_stk1 ∧
    h.tmp_len.toNat ≤ h'.tmp_len.toNat ∧ h'.tmp_len.toNat ≤ h.tmp_len.toNat + 1 ∧
    h'.tmp_len.toNat ≤ h.cur_vars.toNat ∧ h.tmp_cnt.toNat ≤ h'.tmp_cnt.toNat ∧
    h'.ant_sz = h.ant_sz +
      (if lit.toNat / 2 < h.cur_vars.toNat ∧
          0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
       then 1#64 else 0#64) ∧
    h'.res_sz = h.res_sz +
      (if lit.toNat / 2 < h.cur_vars.toNat ∧
          vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          vs'.mark[lit.toNat / 2]?.getD 0#8 ≠ 0#8
       then 1#64 else 0#64) ∧
    h'.tmp_cnt = h.tmp_cnt +
      (if lit.toNat / 2 < h.cur_vars.toNat ∧
          vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          vs'.mark[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
       then 1#64 else 0#64) ∧
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
      vs'.mark[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) ∧
    (∀ k < h.tmp_len.toNat, vs'.tmp_lits[k]? = vs.tmp_lits[k]?) ∧
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → vs'.mark[v]?.getD 0#8 ≠ 0#8 →
      lit.toNat / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
      0 < (vs.level[v]?.getD 0#32).toNat ∧
      (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) ∧
    (∀ j, h.tmp_len.toNat ≤ j → j < h'.tmp_len.toNat →
      (vs'.tmp_lits[j]?.getD 0#32).toNat = lit.toNat ∧ lit.toNat / 2 < h.cur_vars.toNat ∧
      lit.toNat / 2 ≠ skip_var.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
      0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
      (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      vs'.mark[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
    (ok = true → lit.toNat / 2 < h.cur_vars.toNat ∧
      (lit.toNat / 2 ≠ skip_var.toNat →
        (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
          vs'.mark[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
        (vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 →
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
          (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
            h'.tmp_cnt = h.tmp_cnt + 1#64) ∧
          (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat →
            h'.tmp_len = h.tmp_len + 1#64 ∧ vs'.tmp_lits[h.tmp_len.toNat]? = some lit))))

public theorem analyzeLiteralC_le : analyzeLiteralC.toSpec.Le analyzeLiteralSpec := by
  rintro ⟨hp, lit, skip_var, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, ⟨hok, hcov, htc⟩, hm, _, hPost⟩
  dsimp [analyzeLiteralC] at hm hPost
  refine ⟨h, vs, R, hok, hcov, htc, hm, ?_⟩
  intro ok mrk' tmp' ws1' tc' tl' mcl' ant' res' m' h' vs'
    hok' hcov' htl1 htl2 htl3 htc' hant hres htc_eq hmrk_p htmp_p hnew hj hok_imp hm'
  exact hPost (ok, ()) h' vs' m'
    ⟨rfl, ⟨mcl', tc', tl', ant', res', rfl⟩, rfl, hok', hcov',
      htl1, htl2, htl3, htc', hant, hres, htc_eq, hmrk_p, htmp_p, hnew, hj, hok_imp⟩ hm'

public theorem analyzeLiteralC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : anaLitArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (analyzeLiteralC.onFootprint big F W).Le analyzeLiteralSpec := by
  arr_widen analyzeLiteralC using analyzeLiteralC_le

/-- Canonical `ArrContract` for `kissat_on_the_fly_subsume` (`1` array). -/
@[expose] public def otfsSubsumeC :
    ArrContract [i64, i32, i64, i64, .bool] [] (CNF Nat × List (List Nat) × Nat) where
  hp   := fun (hp, _, _, _, _, ()) => hp
  arrs := otfsSubsumeArrs
  pre  := fun (_, new_confl, old_ctype, old_cref, to_bin, ()) (F0, F_cur, cut) h vs =>
    OtfsSubsumeOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
    (old_ctype = 2#64 → old_cref ≠ 0xFFFFFFFF#64 →
      old_cref.toNat ∈ arenaClauseRefs h vs.arena ∧
      (to_bin = false → new_confl.toNat ∈ arenaClauseRefs h vs.arena) ∧
      ∀ idx < h.trail_end.toNat,
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
        (idx < cut ∨ (vs.level[v]?.getD 0#32).toNat < h.cur_level.toNat) →
        rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ old_cref.toNat)
  post := fun (_, _, old_ctype, old_cref, _, ()) (F0, F_cur, cut) h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ ag' nr' ni', h' = otfsSubsumeHdr h ag' nr' ni') ∧
    OtfsSubsumeOk h' vs' ∧ DeduceCutCoreInvW F0 F_cur cut h' vs' ∧
    arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena ∧
    ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r ∧
      ((old_ctype = 2#64 → r ≠ old_cref.toNat) →
        arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r)

public theorem otfsSubsumeC_le : otfsSubsumeC.toSpec.Le otfsSubsumeSpec := by
  rintro ⟨hp, nc, oct, ocr, tb, ⟨⟩⟩ m Q X
    ⟨⟨F0, F_cur, cut⟩, h, vs, R, ⟨hok, hinv, hold⟩, hm, _, hPost⟩
  dsimp [otfsSubsumeC] at hm hPost
  refine ⟨F0, F_cur, cut, h, vs, R, hok, hinv, hold, hm, ?_⟩
  intro arena' ag' ni' nr' m' h' vs' hok' hinv' hrefs hlits hm'
  exact hPost () h' vs' m' ⟨rfl, ⟨ag', nr', ni', rfl⟩, hok', hinv', hrefs, hlits⟩ hm'

public theorem otfsSubsumeC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : otfsSubsumeArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (otfsSubsumeC.onFootprint big F W).Le otfsSubsumeSpec := by
  arr_widen otfsSubsumeC using otfsSubsumeC_le

/-! ## 3. OTFS Strengthen Contracts (`binary`, `large`) -/

/-- Canonical `ArrContract` for `kissat_binary_on_the_fly_strengthen` (`7` arrays). -/
@[expose] public def binaryOtfsC :
    ArrContract [i64, i32, i32] [.bool] (CNF Nat × List (List Nat) × Nat × Nat) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := otfsBinArrs
  pre  := fun (_, cref, uip, ()) (F0, F_cur, cut, idx_u) h vs =>
    OtfsBinOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
    cref.toNat ∈ arenaClauseRefs h vs.arena ∧
    arenaClauseGarb vs.arena cref.toNat = false ∧
    uip.toNat < 2 * h.cur_vars.toNat ∧ idx_u < cut ∧
    (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat ∧
    vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref ∧
    (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat ∧
    ∀ f0 f1 : BitVec 32,
      f0.toNat ∈ arenaClauseLits vs.arena cref.toNat →
      f1.toNat ∈ arenaClauseLits vs.arena cref.toNat →
      f0 ≠ uip → f1 ≠ uip → f0 ≠ f1 →
      0 < (vs.level[f0.toNat / 2]?.getD 0#32).toNat →
      0 < (vs.level[f1.toNat / 2]?.getD 0#32).toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat])
  post := fun (_, cref, _, ()) (F0, F_cur, _, idx_u) h vs (ok, ()) h' vs' =>
    h.CfgEq h' ∧
    OtfsBinHdrPres h h' ∧ OtfsBinOk h' vs' ∧
    vs'.level = vs.level ∧
    DeduceCutCoreInvW F0 F_cur idx_u h' vs' ∧
    arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena ∧
    vs'.glue_used[23]? = vs.glue_used[23]? ∧
    (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') ∧
    (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r) ∧
    (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs')

public theorem binaryOtfsC_le : binaryOtfsC.toSpec.Le binaryOtfsSpec := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X
    ⟨⟨F0, F_cur, cut, idx_u⟩, h, vs, R,
      ⟨hok, hinv, hcr, hgarb, huip, hidx, htrl, hrsn, hlvl, hent⟩, hm, _, hPost⟩
  dsimp [binaryOtfsC] at hm hPost
  refine ⟨F0, F_cur, cut, idx_u, h, vs, R,
    hok, hinv, hcr, hgarb, huip, hidx, htrl, hrsn, hlvl, hent, hm, ?_⟩
  intro ok h' flags' arena' wvec' wstk' wsort' gu' m' vs'
    hpres hok' hinv' hrefs hgu hsw hngarb hok_imp hm'
  exact hPost (ok, ()) h' vs' m'
    ⟨hpres.cfg, hpres, hok', rfl, hinv', hrefs, hgu, hsw, hngarb, hok_imp⟩ hm'

public theorem binaryOtfsC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : otfsBinArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (binaryOtfsC.onFootprint big F W).Le binaryOtfsSpec := by
  arr_widen binaryOtfsC using binaryOtfsC_le

/-- Canonical `ArrContract` for `kissat_large_on_the_fly_strengthen` (`7` arrays). -/
@[expose] public def largeOtfsC :
    ArrContract [i64, i32, i32] [.bool] (CNF Nat × List (List Nat) × Nat × Nat) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := otfsLargeArrs
  pre  := fun (_, cref, uip, ()) (F0, F_cur, cut, idx_u) h vs =>
    OtfsLargeOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
    SparseWatchLargePairs0 h vs ∧
    cref.toNat ∈ arenaClauseRefs h vs.arena ∧
    arenaClauseGarb vs.arena cref.toNat = false ∧
    uip.toNat < 2 * h.cur_vars.toNat ∧ idx_u < cut ∧
    (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat ∧
    vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref ∧
    (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vs.arena cref.toNat).filter fun l =>
        decide (l ≠ uip.toNat ∧ (0 < (vs.level[l / 2]?.getD 0#32).toNat ∨
          l = (vs.arena[cref.toNat + 3]?.getD 0#32).toNat ∨
          l = (vs.arena[cref.toNat + 4]?.getD 0#32).toNat))))
  post := fun (_, cref, _, ()) (F0, F_cur, _, idx_u) h vs (ok, ()) h' vs' =>
    h.CfgEq h' ∧
    OtfsLargeHdrPres h h' ∧ OtfsLargeOk h' vs' ∧
    vs'.level = vs.level ∧
    DeduceCutCoreInvW F0 F_cur idx_u h' vs' ∧
    arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena ∧
    vs'.glue_used[23]? = vs.glue_used[23]? ∧
    SparseWatchLargePairs0 h' vs' ∧
    (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r) ∧
    (ok = true →
      cref.toNat ∈ arenaClauseRefs h' vs'.arena ∧
      arenaClauseGarb vs'.arena cref.toNat = false ∧
      ∀ l ∈ arenaClauseLits vs'.arena cref.toNat,
        vs'.values[l]?.getD 0#8 = 0xFF#8 ∧
        ((vs'.level[l / 2]?.getD 0#32).toNat = h'.cur_level.toNat →
          ∃ m < idx_u, (vs'.trail[m]?.getD 0#32).toNat = l ^^^ 1))

public theorem largeOtfsC_le : largeOtfsC.toSpec.Le largeOtfsSpec := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X
    ⟨⟨F0, F_cur, cut, idx_u⟩, h, vs, R,
      ⟨hok, hinv, hsw0, hcr, hgarb, huip, hidx, htrl, hrsn, hlvl, hent⟩, hm, _, hPost⟩
  dsimp [largeOtfsC] at hm hPost
  refine ⟨F0, F_cur, cut, idx_u, h, vs, R,
    hok, hinv, hsw0, hcr, hgarb, huip, hidx, htrl, hrsn, hlvl, hent, hm, ?_⟩
  intro ok h' flags' arena' wvec' wstk' wsort' gu' m' vs'
    hpres hok' hinv' hrefs hgu hsw' hngarb hok_imp hm'
  exact hPost (ok, ()) h' vs' m'
    ⟨hpres.cfg, hpres, hok', rfl, hinv', hrefs, hgu, hsw', hngarb, hok_imp⟩ hm'

public theorem largeOtfsC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : otfsLargeArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (largeOtfsC.onFootprint big F W).Le largeOtfsSpec := by
  arr_widen largeOtfsC using largeOtfsC_le

/-! ## 4. `M6ArrContract` Operations (`analyze_reason`, `deduce_first_uip_clause`) -/

/-- Canonical `M6ArrContract` for `kissat_analyze_reason(h, rsn, skip_var)` (`7` arrays + `M6`). -/
@[expose] public def analyzeReasonC :
    M6ArrContract [i64, i32, i32] [.bool] (CNF Nat × List (List Nat) × Nat) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := analyzeRsnArrs
  pre  := fun (hp, rsn, _, ()) (F0, F_cur, cut) h ext vs =>
    M6Geom hp ext ∧ AnalyzeRsnOk h vs ∧ DeduceCutCoreInvW F0 F_cur cut h vs ∧
    AnaMarksCov h vs.mark vs.work_stk1 ∧
    h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64 ∧
    (rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs h vs.arena)
  post := fun (hp, rsn, skip_var, ()) (F0, F_cur, cut) h ext vs (ok, ()) h' ext' vs' =>
    h.CfgEq h' ∧
    (∃ mcl' tc' tl' ant' res', h' = anaLitHdr h mcl' tc' tl' ant' res') ∧
    vs'.level = vs.level ∧ vs'.frame_trail = vs.frame_trail ∧
    M6Geom hp ext' ∧ M6ExtW2aRel ext ext' ∧
    AnalyzeRsnOk h' vs' ∧ DeduceCutCoreInvW F0 F_cur cut h' vs' ∧
    AnaMarksCov h' vs'.mark vs'.work_stk1 ∧
    h.tmp_len.toNat ≤ h'.tmp_len.toNat ∧ h'.tmp_len.toNat ≤ h.cur_vars.toNat ∧
    h.tmp_cnt.toNat ≤ h'.tmp_cnt.toNat ∧
    arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena ∧
    (∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r) ∧
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
      vs'.mark[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) ∧
    (∀ k < h.tmp_len.toNat, vs'.tmp_lits[k]? = vs.tmp_lits[k]?) ∧
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → vs'.mark[v]?.getD 0#8 ≠ 0#8 →
      ∃ l ∈ rsnLits vs.arena rsn,
        l / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
        0 < (vs.level[v]?.getD 0#32).toNat ∧
        (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) ∧
    (∀ j, h.tmp_len.toNat ≤ j → j < h'.tmp_len.toNat →
      let l := (vs'.tmp_lits[j]?.getD 0#32).toNat
      l ∈ rsnLits vs.arena rsn ∧ l < 2 * h.cur_vars.toNat ∧
      l / 2 ≠ skip_var.toNat ∧ vs.mark[l / 2]?.getD 0#8 = 0#8 ∧
      0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
      (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      vs'.mark[l / 2]?.getD 0#8 ≠ 0#8) ∧
    (∀ j1 j2, h.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < h'.tmp_len.toNat →
      (vs'.tmp_lits[j1]?.getD 0#32).toNat / 2 ≠ (vs'.tmp_lits[j2]?.getD 0#32).toNat / 2) ∧
    (h'.tmp_cnt.toNat - h.tmp_cnt.toNat = ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (vs'.mark[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length) ∧
    (h'.res_sz = h.res_sz + BitVec.ofNat 64 ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) &&
        decide (vs'.mark[w]?.getD 0#8 ≠ 0#8)).length) ∧
    (ok = true → rsn ≠ 0xFFFFFFFF#32 ∧
      h'.ant_sz = h.ant_sz + BitVec.ofNat 64 ((rsnLits vs.arena rsn).countP fun l =>
        decide (l / 2 < h.cur_vars.toNat ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
          (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)) ∧
      ∀ l ∈ rsnLits vs.arena rsn, l / 2 < h.cur_vars.toNat ∧
        (l / 2 ≠ skip_var.toNat →
          (0 < (vs.level[l / 2]?.getD 0#32).toNat → vs'.mark[l / 2]?.getD 0#8 ≠ 0#8) ∧
          (vs.mark[l / 2]?.getD 0#8 = 0#8 →
            (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
            (0 < (vs.level[l / 2]?.getD 0#32).toNat →
              (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
              ∃ j, h.tmp_len.toNat ≤ j ∧ j < h'.tmp_len.toNat ∧
                (vs'.tmp_lits[j]?.getD 0#32).toNat / 2 = l / 2))))

public theorem analyzeReasonC_le : analyzeReasonC.toSpec.Le analyzeReasonSpec := by
  rintro ⟨hp, rsn, skip_var, ⟨⟩⟩ m Q X
    ⟨⟨F0, F_cur, cut⟩, h, ext, vs, R, ⟨hm6, hok, hinv, hcov, htc, hrsn⟩, hm, _, hPost⟩
  dsimp [analyzeReasonC] at hm hPost
  refine ⟨F0, F_cur, cut, h, ext, vs, R, hm6, hok, hinv, hcov, htc, hrsn, hm, ?_⟩
  intro ok mrk' tmp' mclr' arena' ws1' tc' tl' mcl' ant' res' ext' m' h' vs'
    hm6' hrel hok' hinv' hcov' htl1 htl2 htc' hrefs hcls hmrk htmp hnew hj hnodup htc_eq
    hres_eq hok_imp hm'
  exact hPost (ok, ()) h' ext' vs' m'
    ⟨rfl, ⟨mcl', tc', tl', ant', res', rfl⟩, rfl, rfl, hm6', hrel, hok', hinv', hcov',
      htl1, htl2, htc', hrefs, hcls, hmrk, htmp, hnew, hj, hnodup, htc_eq, hres_eq,
      hok_imp⟩ hm'

public theorem analyzeReasonC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → List (BitVec 64) → ArrVals → Prop}
    (hsub : analyzeRsnArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (analyzeReasonC.onFootprint big F W).Le analyzeReasonSpec := by
  m6_arr_widen analyzeReasonC using analyzeReasonC_le

/-- Canonical `M6ArrContract` for `kissat_deduce_first_uip_clause(h)` (`14` arrays + `M6`). -/
@[expose] public def deduceFirstUipC :
    M6ArrContract [i64] [i64] (CNF Nat × List (List Nat) × Nat) where
  hp   := fun (hp, ()) => hp
  arrs := deduceArrs
  pre  := fun (hp, ()) (F0, F_cur, cut) h ext vs =>
    DeduceCutInvW F0 F_cur cut hp h ext vs ∧
    SparseWatchLargePairs0 h vs ∧
    0 < h.cur_level.toNat ∧ DeduceConflictOkCut F_cur cut h vs
  post := fun (hp, ()) (F0, F_cur, _) h ext vs (r, ()) h' ext' vs' =>
    h.CfgEq h' ∧
    DeduceHdrFrame h h' ∧ M6Geom hp ext' ∧ M6ExtW2aRel ext ext' ∧
    DeduceLengthsOk h' vs' ∧
    arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena ∧
    vs'.glue_used[23]? = vs.glue_used[23]? ∧
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) ∧
    (r = 20#64 → F0.Unsat ∧ DeduceOtfsInvW F0 F_cur hp h' ext' vs') ∧
    (r = 0#64 → DeduceOtfsInvW F0 F_cur hp h' ext' vs') ∧
    (r = 1#64 → DeduceOtfsInvW F0 F_cur hp h' ext' vs' ∧
      1 ≤ h'.tmp_len.toNat ∧ h'.tmp_len.toNat ≤ h'.cur_vars.toNat ∧
      ((vs'.tmp_lits.take h'.tmp_len.toNat).map fun x => x.toNat / 2).Nodup ∧
      (∀ k < h'.tmp_len.toNat, let l := (vs'.tmp_lits[k]?.getD 0#32).toNat
        l < 2 * h'.cur_vars.toNat ∧ vs'.values[l]?.getD 0#8 = 0xFF#8) ∧
      (∀ k, 1 ≤ k → k < h'.tmp_len.toNat →
        let lv := (vs'.level[(vs'.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
        0 < lv ∧ lv < h'.cur_level.toNat) ∧
      (vs'.level[(vs'.tmp_lits[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        h'.cur_level.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((vs'.tmp_lits.take h'.tmp_len.toNat).map BitVec.toNat))) ∧
    (r = 2#64 → ∃ cut' ≤ h'.trail_end.toNat,
      DeduceCutInvW F0 F_cur cut' hp h' ext' vs' ∧
      SparseWatchLargePairs0 h' vs' ∧
      DeduceConflictOkCut F_cur cut' h' vs')

public theorem deduceFirstUipC_le : deduceFirstUipC.toSpec.Le deduceFirstUipSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨F0, F_cur, cut⟩, h, ext, vs, R, ⟨hinv, hsw, hcl, hcon⟩, hm, _, hPost⟩
  dsimp [deduceFirstUipC] at hm hPost
  refine ⟨F0, F_cur, cut, h, ext, vs, R, hinv, hsw, hcl, hcon, hm, ?_⟩
  intro r h' ext' vs' m' hfr hm6 hrel hlen _ hrefs hgu hret h20 h0 h1 h2 hm'
  exact hPost (r, ()) h' ext' vs' m'
    ⟨hfr.cfg, hfr, hm6, hrel, hlen, hrefs, hgu, hret, h20, h0, h1, h2⟩ hm'

public theorem deduceFirstUipC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {W : FullHdr → List (BitVec 64) → ArrVals → Prop}
    (hsub : deduceArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (deduceFirstUipC.onFootprint big F W).Le deduceFirstUipSpec := by
  m6_arr_widen deduceFirstUipC using deduceFirstUipC_le

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
