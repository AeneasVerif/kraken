/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_failed_literal
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.FailedLitSteps1
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_analyze_failed_literal`
(`Proofs.Analyze.kissat_analyze_failed_literal`)

Proves:
- `kissat_analyze_failed_literal_wp_framed`: parametric FrameCalc WP proof parameterized by an
  extra header-dependent frame `F : BitVec 64 → FullHdr → Mem 64 → Prop` invariant under
  `CfgEq ∧ cur_vars_eq ∧ wlen_eq`.
- `kissat_analyze_failed_literal_wp`: instantiation at `F = analyzeEmpFrame` matching
  `Spec.Analyze.anaFailedLitSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Helpers for Early Exit & Unit Recording -/

private theorem fl_early_ret {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} {R : Mem 64 → Prop} {Q : Post [i64]}
    {m : Mem 64} (hExtRefl : ∀ e, ExtRel e e)
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hQ : ∀ r h' ext' vs' m', FailedLitPostRel ExtRel F0 F_cur hp h h' ext ext' vs vs' r →
      (FailedLitMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hm : (FlFocusMem hp h h ext vs ⋆ F hp h ⋆ R) m) : Q (0#64, ()) m :=
  hQ 0#64 h ext vs m
    { cfg_eq := rfl, m6 := hpre.m6, ext_w2a := hExtRefl ext
      lengths := hpre.lengths, ret_cases := Or.inl rfl
      cur_vars_eq := rfl, arena_len_eq := rfl, wlen_eq := rfl, fuel_eq := rfl
      probing_eq := rfl, dense_mode_eq := rfl, oom_eq := rfl, extend_len_eq := rfl
      first_reducible_eq := rfl, arena_eq := rfl, frame_dec_eq := rfl, mrk_zero := hpre.mrk_zero
      cur_level_le := Nat.le_refl _, on_20 := (fun h => by cases h)
      on_0 := fun _ => hpre.core.toFailedLitOtfsCoreInvW, on_1 := (fun h => by cases h) }
    (by rwa [← flFocusMem_eq_failedLitMem rfl])

private theorem fl_unit_push_ok {F_cur : List (List Nat)} {cut : Nat}
    {hp ucnt t' : BitVec 64} {h h_lp : FullHdr} {ext : List (BitVec 64)} {vs vs_lp : ArrVals}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {lit' : BitVec 32} {m2 : Mem 64}
    (hok_lp : FailedStateOk h h_lp vs vs_lp cut)
    (huc_lt : ucnt.toNat < h.cur_vars.toNat) (huc_tmp : ucnt.toNat < vs_lp.tmp_lits.length)
    (hlit'_lt : lit'.toNat < 2 * h.cur_vars.toNat)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hmrk_t'_0 : vs_lp.mark[lit'.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hunres_1 : 1 = (flIdxs vs_lp.mark vs.trail (t'.toNat + 1)).length)
    (hact_t'_0 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (flLits vs_lp.mark vs.trail (t'.toNat + 1))))
    (htmp_ok : ∀ k < ucnt.toNat, (vs_lp.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_lp.tmp_lits[k]?.getD 0#32).toNat]))
    (hm2 : (Eq (h_lp.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      array (t := i8) h.values vs_lp.values ⋆ array (t := i8) h.mark vs_lp.mark ⋆
      array (t := i32) h.level vs_lp.level ⋆ array (t := i32) h.reason vs_lp.reason ⋆
      array (t := i32) h.trail vs_lp.trail ⋆
      array (t := i32) h.tmp_lits (vs_lp.tmp_lits.set ucnt.toNat (lit' ^^^ 1#32)) ⋆
      array (t := i32) h.frame_dec vs_lp.frame_dec ⋆ array (t := i32) h.arena vs_lp.arena ⋆
      array (t := i32) h.work_stk1 vs_lp.work_stk1 ⋆ ArrSet h failedLitRestTags vs_lp ⋆
      F hp h_lp ⋆ R) m2) :
    let vs2 : ArrVals := { vs_lp with tmp_lits := vs_lp.tmp_lits.set ucnt.toNat (lit' ^^^ 1#32) }
    FailedStateOk h h_lp vs vs2 cut ∧ (ucnt + 1#64).toNat ≤ h.cur_vars.toNat ∧
    (∀ k < (ucnt + 1#64).toNat, (vs2.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs2.tmp_lits[k]?.getD 0#32).toNat])) ∧
    (FlFocusMem hp h h_lp ext vs2 ⋆ F hp h_lp ⋆ R) m2 := by
  intro vs2
  have hmv_lp : h_lp.max_vars = h.max_vars := by rw [hok_lp.hdr]; rfl
  have hunit_to : (lit' ^^^ 1#32).toNat = lit'.toNat ^^^ 1 := by rw [BitVec.toNat_xor]; rfl
  have hunit_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [(lit' ^^^ 1#32).toNat]) := by
    have hsng := flLits_eq_singleton_of_len1 (by rw [htrl_t']; exact hmrk_t'_0) hunres_1.symm
    rw [hsng, htrl_t'] at hact_t'_0; rwa [hunit_to]
  have hunit_lt : (lit' ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
    rw [hunit_to]; exact litNeg_lt_two_mul hlit'_lt
  have huc1 : (ucnt + 1#64).toNat = ucnt.toNat + 1 := bv64_add1_toNat_lt huc_lt
  have hok2 := fl_stateOk_set_tmp hok_lp
    (tmp' := vs_lp.tmp_lits.set ucnt.toNat (lit' ^^^ 1#32))
    (by rw [List.length_set, hok_lp.len.tmp_lits_len, hmv_lp])
  have htmp2 : ∀ k < (ucnt + 1#64).toNat,
      (vs2.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs2.tmp_lits[k]?.getD 0#32).toNat]) := by
    intro k hk; rw [huc1] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · dsimp only [vs2]; rw [List.getElem?_set_ne (by omega)]; exact htmp_ok k hlt
    · dsimp only [vs2]; rw [List.getElem?_set_self huc_tmp, Option.getD_some]
      exact ⟨hunit_lt, hunit_ent⟩
  refine ⟨hok2, by omega, htmp2, ?_⟩
  dsimp only [FlFocusMem, vs2]; rw [flRest_set_tmp]; exact hm2

private def FlAfterUnit (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64) (h h_lp : FullHdr)
    (ext : List (BitVec 64)) (vs vs_lp : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (ucnt' : BitVec 64) (brk' : Bool) (m2 : Mem 64) : Prop :=
  ∃ h1 vs1, brk' = false ∧ FailedStateOk h h1 vs vs1 cut ∧
    vs1.mark = vs_lp.mark ∧ h1.min_clr_len = h_lp.min_clr_len ∧
    vs1.work_stk1 = vs_lp.work_stk1 ∧ ucnt'.toNat ≤ h.cur_vars.toNat ∧
    (∀ k < ucnt'.toNat, (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs1.tmp_lits[k]?.getD 0#32).toNat])) ∧
    (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m2

/-! ## 2. Main Framed & Pure WP Proofs -/

private theorem fl_nf_entails {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {failed : BitVec 32} (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hcl1 : h.cur_level.toNat = 1) (hfl_lt : failed.toNat < 2 * h.cur_vars.toNat)
    (hfl_val : failed.toNat < vs.values.length) (hfv_lvl : failed.toNat / 2 < vs.level.length)
    (hfv_rsn : failed.toNat / 2 < vs.reason.length)
    (hns : ¬ BitVec.sle ((vs.values[failed.toNat]'hfl_val).signExtend 32) 0#32 = true)
    (hlv1 : vs.level[failed.toNat / 2]'hfv_lvl = 1#32)
    (hrsn : vs.reason[failed.toNat / 2]'hfv_rsn = 0xFFFFFFFF#32) :
    (failed ^^^ 1#32).toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(failed ^^^ 1#32).toNat]) := by
  have hfl_val1 : vs.values[failed.toNat]?.getD 0#8 = 1#8 := by
    have hdom := hpre.core.vals_domain failed.toNat hfl_lt
    rw [List.getElem?_eq_getElem hfl_val, Option.getD_some] at hdom ⊢
    exact bv8_eq1_of_not_sle0 hdom hns
  have hfl_lvl1 : (vs.level[failed.toNat / 2]?.getD 0#32).toNat = 1 := by
    rw [List.getElem?_eq_getElem hfv_lvl, Option.getD_some, hlv1]; rfl
  have hfl_rsn : vs.reason[failed.toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hfv_rsn, Option.getD_some]; exact hrsn
  have himp := fl_trail_imp hpre.core hcl1 hfl_val1 hfl_lt hfl_lvl1 hfl_rsn
  have hnf_to : (failed ^^^ 1#32).toNat = failed.toNat ^^^ 1 := by rw [BitVec.toNat_xor]; rfl
  rw [hnf_to]
  exact ⟨litNeg_lt_two_mul hfl_lt,
    failedLit_not_failed_of_confl hpre.core hcl1 hpre.conflict_ok himp⟩

private theorem fl_rsn_cut_info {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {t' : BitVec 64} {lit' : BitVec 32} (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hok1 : FailedStateOk h h1 vs vs1 cut) (ht'_te : t'.toNat < h.trail_end.toNat)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hlit'_lt : lit'.toNat < 2 * h.cur_vars.toNat)
    (hmrk_t' : vs1.mark[lit'.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hlv_rsn : lit'.toNat / 2 < vs1.reason.length)
    (hrsn_ne_raw : vs1.reason[lit'.toNat / 2]'hlv_rsn ≠ 0xFFFFFFFF#32) :
    vs1.reason[lit'.toNat / 2]'hlv_rsn = vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 ∧
    t'.toNat < cut ∧
    (if (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then
      let ot := (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat
      ot < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit'.toNat, ot]) ∧
      (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t'.toNat, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
          (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[lit'.toNat / 2]?.getD 0#32).toNat)
     else
      let cref := (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat
      cref ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena cref = false ∧
      ∀ l ∈ arenaClauseLits vs.arena cref, l = lit'.toNat ∨
        ((vs.level[l / 2]?.getD 0#32).toNat = 0 ∧ vs.values[l]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t'.toNat, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1 ∧
          (vs.level[l / 2]?.getD 0#32).toNat ≤ (vs.level[lit'.toNat / 2]?.getD 0#32).toNat) := by
  have hrsn_eq1 : vs1.reason = vs.reason := by rw [hok1.vals]
  have hrsn_val : vs1.reason[lit'.toNat / 2]'hlv_rsn =
      vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 := by
    have h1' : lit'.toNat / 2 < vs.reason.length := by rw [← hrsn_eq1]; exact hlv_rsn
    rw [List.getElem?_eq_getElem h1', Option.getD_some]
    exact fl_list_getElem_congr hrsn_eq1 hlv_rsn h1' rfl
  have hrsn_ne : vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
    hrsn_val ▸ hrsn_ne_raw
  have ht'_cut : t'.toNat < cut := by
    obtain ⟨_, m_c, hm_cut, hm_eq'⟩ :=
      hok1.mb (lit'.toNat / 2) (Nat.div_lt_of_lt_mul hlit'_lt) hmrk_t'
    have htm := hpre.core.trail_vars_nodup t'.toNat m_c ht'_te
      (Nat.lt_of_lt_of_le hm_cut hpre.core.cut_le) (by rw [htrl_t', hm_eq'])
    omega
  have hri := hpre.core.reason_inv_cut t'.toNat ht'_cut (by rwa [htrl_t'])
  rw [htrl_t'] at hri
  exact ⟨hrsn_val, ht'_cut, hri⟩

private noncomputable def flUnitPushExpr (pTmpLits cv unres ucnt t' : BitVec 64) (done err' : Bool)
    (unit lit' : BitVec 32) (Jexit : Cont [i64, i64, .bool, i64, i32, .bool])
    (Jafter : Cont [i64, i32, .bool]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var unres, .imm 1, ())) fun b0 =>
  .jnz (.var b0.fst)
    (.let_ (Op.mk (.xor i32) (.var lit', .imm 1, ())) fun x0 =>
     .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var ucnt, .var cv, ())) fun b1 =>
     .jnz (.var b1.fst)
       (.let_ (Op.mk (.mul i64) (.var ucnt, .imm 4, ())) fun o1 =>
        .let_ (Op.mk (.add i64) (.var pTmpLits, .var o1.fst, ())) fun p1 =>
        .store (t := i32) (.var x0.fst) (.var p1.fst)
          (.let_ (Op.mk (.add i64) (.var ucnt, .imm 1, ())) fun u1 =>
           .jump Jafter (.var u1.fst, .var x0.fst, .var err', ())))
       (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var x0.fst, .imm true, ())))
    (.jump Jafter (.var ucnt, .var unit, .var err', ()))

private theorem fl_unit_push_wp {Γ Q X} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h_lp : FullHdr} {ext : List (BitVec 64)} {vs vs_lp : ArrVals}
    {R : Mem 64 → Prop} {unres ucnt t' : BitVec 64} {done err' : Bool}
    {unit lit' : BitVec 32} {m1 : Mem 64}
    {Jexit : Cont [i64, i64, .bool, i64, i32, .bool]} {Jafter : Cont [i64, i32, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hok_lp : FailedStateOk h h_lp vs vs_lp cut)
    (ht'_te : t'.toNat ≤ h.trail_end.toNat) (he_f : err' = false)
    (hlit'_lt : lit'.toNat < 2 * h.cur_vars.toNat)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hmrk_t'_0 : vs_lp.mark[lit'.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hunres_t'_0 : unres.toNat = (flIdxs vs_lp.mark vs.trail (t'.toNat + 1)).length)
    (hact_t'_0 :
      (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits vs_lp.mark vs.trail (t'.toNat + 1))))
    (hucnt_le : ucnt.toNat ≤ h.cur_vars.toNat)
    (htmp_ok : ∀ k < ucnt.toNat, (vs_lp.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_lp.tmp_lits[k]?.getD 0#32).toNat]))
    (hm1 : (FlFocusMem hp h h_lp ext vs_lp ⋆ F hp h_lp ⋆ R) m1)
    (hJexit : ∀ u uc dn tt un er mf,
      FlLoopInv F_cur cut hp h ext vs F R u uc dn tt er mf → Jexit (u, uc, dn, tt, un, er, ()) mf)
    (hJafter : ∀ uc' un' br' mf,
      FlAfterUnit F_cur cut hp h h_lp ext vs vs_lp F R uc' br' mf →
      Jafter (uc', un', br', ()) mf) :
    wp Γ Q X (flUnitPushExpr h.tmp_lits h.cur_vars unres ucnt t' done err' unit lit'
      Jexit Jafter) m1 := by
  have hmv_lt := hpre.lengths.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.lengths.cur_vars_le
  dsimp only [flUnitPushExpr, FlFocusMem] at hm1 ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hu1 : unres.toNat = 1 := by
          have h1 : unres = 1#64 := by assumption
          rw [h1]; rfl
        have huc_lt : ucnt.toNat < h.cur_vars.toNat := by assumption
        have hmv_lp : h_lp.max_vars = h.max_vars := by rw [hok_lp.hdr]; rfl
        have huc_tmp : ucnt.toNat < vs_lp.tmp_lits.length := by
          rw [hok_lp.len.tmp_lits_len, hmv_lp]; omega
        have huc_mod4 : (ucnt * 4#64).toNat % 4 = 0 := fl_bv64_mul4_mod4 (by omega)
        have huc_div4 : (ucnt * 4#64).toNat / 4 = ucnt.toNat := bv64_mul4_div4_mul (by omega)
        dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m2 pk_t hpt _ hm2
            have hpt1 : pk_t = vs_lp.tmp_lits.set ucnt.toNat (lit' ^^^ 1#32) := by
              rw [hpt, huc_div4]
            rw [hpt1] at hm2
            obtain ⟨hok2, huc2, htmp2, hm2'⟩ :=
              fl_unit_push_ok (hp := hp) (ext := ext) (F := F) (R := R) (m2 := m2) hok_lp
                huc_lt huc_tmp hlit'_lt htrl_t' hmrk_t'_0 (hu1 ▸ hunres_t'_0)
                hact_t'_0 htmp_ok (by framecalc)
            exact ⟨h_lp, _, he_f, hok2, rfl, rfl, rfl, huc2, htmp2, hm2'⟩
    · ftactic =>
        exact ⟨h_lp, vs_lp, hok_lp, by omega, hucnt_le, htmp_ok, fun h => by simp at h, hm1⟩
    · ftactic =>
        exact ⟨h_lp, vs_lp, he_f, hok_lp, rfl, rfl, rfl, hucnt_le, htmp_ok, hm1⟩

/-- Parametric framed `Func.wp` proof for `Src.Analyze.kissat_analyze_failed_literal_body`. -/
public theorem kissat_analyze_failed_literal_wp_framed (Γ : Env)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {P_w : List (List Nat) → FullHdr → List (BitVec 32) → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hPw_hdr : ∀ F_cur h1 h2 ar, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars →
      h2.arena_len = h1.arena_len → h2.wlen = h1.wlen → h2.oom = h1.oom →
      P_w F_cur h1 ar → P_w F_cur h2 ar)
    (hReset : ∀ a m Q X, flResetSpecWith F a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X)
    (hBump : ∀ a m Q X, flBumpSpecWith F ExtRel a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hBt : ∀ a m Q X, flBacktrack0SpecWith F P_w a m Q X →
      Γ "kissat_backtrack_without_updating_phases" [i64, i64] [] a m Q X)
    (hAssign : ∀ a m Q X, flAssign0SpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hTick : ∀ a m Q X, flHdrVoidSpecWith F [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, flHdrVoidSpecWith F [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X) :
    ∀ a m Q X, failedLitCallSpecWith F P_w ExtRel a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_failed_literal_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, cut, h, ext, vs, R, hpre, hPw, hm0, hQ⟩
  have hmv_lt := hpre.lengths.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.lengths.cur_vars_le; have hte_le := hpre.lengths.trail_end_le
  have hw0 := hpre.core
  unfold Func.wp Src.Analyze.kissat_analyze_failed_literal_body
  rw [← flFocusMem_eq_failedLitMem rfl] at hm0
  dsimp only [FlFocusMem] at hm0
  sym =>
    fsteps_nogrp
    · ftactic => exact fl_early_ret hExtRefl hpre hQ hm0
    · ftactic => exact fl_early_ret hExtRefl hpre hQ hm0
    · ftactic =>
        have hcl1 : h.cur_level.toNat = 1 := by
          have h1 : h.cur_level = 1#64 := by assumption
          rw [h1]; rfl
        have hcv_pos : 0 < h.cur_vars.toNat := by
          have : h.cur_vars ≠ 0#64 := by assumption
          exact Nat.pos_of_ne_zero fun hz => this (BitVec.eq_of_toNat_eq hz)
        have hfd1_len : 1 < vs.frame_dec.length := by rw [hpre.lengths.frame_dec_len]; omega
        dsimp only
        sym =>
          fsteps_nogrp
          · ftactic => exact fl_early_ret hExtRefl hpre hQ hm0
          · ftactic =>
              let failed := vs.frame_dec[1]'hfd1_len
              let fv := failed >>> (1 : BitVec 32)
              let nf := failed ^^^ 1#32
              have hfv_to : fv.toNat = failed.toNat / 2 := fl_bv32_lshr1 failed
              have hfv_lt : fv.toNat < h.cur_vars.toNat := by
                have hnge : ¬ h.cur_vars.toNat ≤ fv.toNat % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by have := fv.isLt; omega)] at hnge
                omega
              have hfl_lt : failed.toNat < 2 * h.cur_vars.toNat := by omega
              have hfl_val : failed.toNat < vs.values.length := by
                rw [hpre.lengths.values_len]; omega
              have hfv_lvl : failed.toNat / 2 < vs.level.length := by
                rw [hpre.lengths.level_len]; omega
              have hfv_rsn : failed.toNat / 2 < vs.reason.length := by
                rw [hpre.lengths.reason_len]; omega
              have hfv_addr := fl_bv32_zext64_mul4 fv
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic => exact fl_early_ret hExtRefl hpre hQ hm0
                · ftactic => exact fl_early_ret hExtRefl hpre hQ hm0
                · ftactic => exact fl_early_ret hExtRefl hpre hQ hm0
                · ftactic =>
                    rename_i m_s0 hm_s0
                    have hns : ¬ BitVec.sle ((vs.values[failed.toNat]'hfl_val).signExtend 32)
                        0#32 = true := by
                      have hns0 : BitVec.sle ((vs.values[failed.toNat]'hfl_val).signExtend 32)
                          0#32 = false := by assumption
                      rw [hns0]; decide
                    have hlv1 : vs.level[failed.toNat / 2]'hfv_lvl = 1#32 := by
                      have h1 : vs.level[fv.toNat]'(by rw [hfv_to]; exact hfv_lvl) = 1#32 := by
                        assumption
                      simpa only [hfv_to] using h1
                    have hrsn : vs.reason[failed.toNat / 2]'hfv_rsn = 0xFFFFFFFF#32 := by
                      have h1 : vs.reason[fv.toNat]'(by rw [hfv_to]; exact hfv_rsn) =
                          0xFFFFFFFF#32 := by assumption
                      simpa only [hfv_to] using h1
                    obtain ⟨hnf_lt, hnf_ent⟩ := fl_nf_entails hpre hcl1 hfl_lt hfl_val hfv_lvl
                      hfv_rsn hns hlv1 hrsn
                    let h0 := h.set_min_clr_len 0#64
                    have hok0 : FailedStateOk h h0 vs vs cut :=
                      fl_stateOk_init hpre.lengths hpre.mrk_zero
                    have hF_0 : F hp h = F hp h0 := hF hp h h0 rfl rfl rfl
                    have hm_s0' : (FlFocusMem hp h h0 ext vs ⋆ F hp h0 ⋆ R) m_s0 := by
                      rw [← hF_0]; dsimp only [FlFocusMem, h0]; framecalc
                    clear hm0 hm_s0
                    refine wp_join_group (ts := [i64, .bool])
                      (fun (un, dn, ()) m1 => FlSeedPost F_cur cut hp h ext vs F R un dn m1)
                      (fun _ (unres0, done0, ()) m_sd ⟨h_sd, vs_sd, hun0_le, hok_sd, hact_sd,
                          hm_sd⟩ => by
                        rw [Blocks.get_here]
                        have hte_sd : h_sd.trail_end = h.trail_end := by rw [hok_sd.hdr]; rfl
                        dsimp only [FlFocusMem] at hm_sd
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := [i64, i64, .bool, i64, i32, .bool])
                              (fun (u, uc, dn, t, _, er, ()) mf =>
                                FlLoopInv F_cur cut hp h ext vs F R u uc dn t er mf)
                              (fun _ (unres_f, ucnt_f, done_f, t_f, unit_f, err_f, ()) m_f
                                  ⟨h_f, vs_f, hok_f, _, hucnt_le, htmp_f, _, hm_f⟩ =>
                                fl_post_loop_wp hExtRefl hF hPw_hdr hReset hBump hBt hAssign hTick
                                  hEma hpre hPw hcl1 hnf_lt hnf_ent hQ hok_f hucnt_le htmp_f hm_f)
                              (fun Jexit hJexit => by
                                refine wp_loop_inv (ts := [i64, i64, .bool, i64, i32, .bool])
                                  (fun (u, uc, dn, t, _, er, ()) m1 =>
                                    FlLoopInv F_cur cut hp h ext vs F R u uc dn t er m1)
                                  (fun (_, _, dn, t, _, er, ()) _ =>
                                    2 * t.toNat + if dn || er then 0 else 1)
                                  (by
                                    intro _ _
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact ⟨h_sd, vs_sd, hok_sd,
                                          by rw [hte_sd]; exact Nat.le_refl _,
                                          Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _),
                                          fun _ hnd => hte_sd.symm ▸ hact_sd hnd, hm_sd⟩)
                                  (by
                                    rintro _ ⟨unres, ucnt, done, t, unit, err, ⟨⟩⟩ m1
                                      ⟨h_lp, vs_lp, hok_lp, ht_le, hucnt_le, htmp_ok, hact_ok,
                                        hm1⟩ _
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨h_lp, vs_lp, hok_lp, ht_le, hucnt_le, htmp_ok,
                                            hact_ok, hm1⟩
                                      · ftactic =>
                                          exact ⟨h_lp, vs_lp, hok_lp, ht_le, hucnt_le, htmp_ok,
                                            hact_ok, hm1⟩
                                      · ftactic =>
                                          have hdone_f : done = false := by assumption
                                          have herr_f : err = false := by assumption
                                          obtain ⟨hunres_len, hact_ent⟩ :=
                                            hact_ok (by simp [herr_f]) (by simp [hdone_f])
                                          have hunres_bd : unres.toNat ≤ h.cur_vars.toNat :=
                                            Nat.le_trans (hunres_len ▸ flIdxs_length_le _ _ _)
                                              (by omega)
                                          refine wp_join_group (ts := [i64, .bool, i32])
                                            (fun (t', err', lit', ()) m_f => m_f = m1 ∧
                                              if err' then t'.toNat ≤ t.toNat
                                              else t'.toNat < t.toNat ∧
                                                (vs.trail[t'.toNat]?.getD 0#32).toNat =
                                                  lit'.toNat ∧
                                                lit'.toNat < 2 * h.cur_vars.toNat ∧
                                                vs_lp.mark[lit'.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
                                                unres.toNat = (flIdxs vs_lp.mark vs.trail
                                                  (t'.toNat + 1)).length ∧
                                                (cnfOfClauses F_cur).EntailsClause (cnfClause
                                                  (flLits vs_lp.mark vs.trail (t'.toNat + 1))))
                                            (fun _ (t', err', lit', ()) m_f ⟨hm_eq, hfind⟩ => by
                                              subst m_f; rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have he : err' = true := by assumption
                                                    rw [ite_eq_left he] at hfind
                                                    exact ⟨h_lp, vs_lp, hok_lp, by omega, hucnt_le,
                                                      htmp_ok, fun h => by simp at h, hm1⟩
                                                · ftactic =>
                                                    have he_f : err' = false := by assumption
                                                    rw [ite_eq_right (he_f ▸ Bool.false_ne_true)]
                                                      at hfind
                                                    have hff : lit' = 0xFFFFFFFF#32 := by assumption
                                                    have h1 := congrArg BitVec.toNat hff
                                                    change lit'.toNat = 4294967295 at h1
                                                    have h2 := hfind.2.2.1; omega
                                                · ftactic =>
                                                    have he_f : err' = false := by assumption
                                                    rw [ite_eq_right (he_f ▸ Bool.false_ne_true)]
                                                      at hfind
                                                    obtain ⟨ht'_lt, htrl_t', hlit'_lt, hmrk_t'_0,
                                                      hunres_t'_0, hact_t'_0⟩ := hfind
                                                    refine wp_join_group (ts := [i64, i32, .bool])
                                                      (fun (uc', _, br', ()) m2 =>
                                                        FlAfterUnit F_cur cut hp h h_lp ext vs
                                                          vs_lp F R uc' br' m2)
                                                      (fun _ (ucnt', unit', brk', ()) m2
                                                          ⟨h1, vs1, _, hok1, hmrk1_eq, _, _,
                                                            hucnt'_le, htmp_ok', hm2⟩ => by
                                                        rw [Blocks.get_here]
                                                        have hmv_1 : h1.max_vars = h.max_vars := by
                                                          rw [hok1.hdr]; rfl
                                                        have hmrk_t' := hmrk1_eq.symm ▸ hmrk_t'_0
                                                        have hmrk_t'_trl : vs1.mark[(vs.trail[
                                                            t'.toNat]?.getD 0#32).toNat / 2]?.getD
                                                            0#8 ≠ 0#8 := htrl_t'.symm ▸ hmrk_t'
                                                        have hunres_t' :=
                                                          hmrk1_eq.symm ▸ hunres_t'_0
                                                        have hact_t' := hmrk1_eq.symm ▸ hact_t'_0
                                                        have hlv_to :
                                                            (lit' >>> (1 : BitVec 32)).toNat =
                                                              lit'.toNat / 2 := fl_bv32_lshr1 lit'
                                                        have hlv_rsn : lit'.toNat / 2 <
                                                            vs1.reason.length := by
                                                          rw [hok1.len.reason_len, hmv_1]; omega
                                                        have hlv_addr :=
                                                          fl_bv32_zext64_mul4
                                                            (lit' >>> (1 : BitVec 32))
                                                        let rsn32 := vs1.reason[lit'.toNat /
                                                          2]'hlv_rsn
                                                        have hrsn_get :
                                                            vs1.reason[(lit' >>>
                                                              (1 : BitVec 32)).toNat]'(by
                                                              rw [hlv_to]; exact hlv_rsn) =
                                                            rsn32 := by simp only [hlv_to, rsn32]
                                                        dsimp only [FlFocusMem] at hm2
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              exact ⟨h1, vs1, hok1, by omega,
                                                                hucnt'_le, htmp_ok',
                                                                fun h => by simp at h, hm2⟩
                                                          · ftactic =>
                                                              have hrsn_ne_raw :
                                                                  rsn32 ≠ 0xFFFFFFFF#32 := by
                                                                rw [← hrsn_get]; assumption
                                                              obtain ⟨hrsn_val, ht'_cut, hri⟩ :=
                                                                fl_rsn_cut_info hpre hok1
                                                                  (by omega) htrl_t' hlit'_lt
                                                                  hmrk_t' hlv_rsn hrsn_ne_raw
                                                              have hunres_t'_s : unres.toNat =
                                                                  (flIdxs vs1.mark vs.trail
                                                                    t'.toNat).length + 1 := by
                                                                rw [flIdxs_succ_marked hmrk_t'_trl,
                                                                  List.length_cons] at hunres_t'
                                                                exact hunres_t'
                                                              refine wp_join_group
                                                                (ts := [i64, .bool, .bool])
                                                                (fun (u', d', e', ()) m3 =>
                                                                  FlRsnPost F_cur cut t'.toNat hp h
                                                                    ext vs vs1.tmp_lits F R u' d'
                                                                    e' m3)
                                                                (fun _ (unres', done', err'', ())
                                                                    m3 ⟨h3, vs3, hok3, htmp3,
                                                                      hrsn_ok, hm3⟩ => by
                                                                  rw [Blocks.get_here]
                                                                  have htmp3' :=
                                                                    htmp3.symm ▸ htmp_ok'
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        have hd : done' = true :=
                                                                          by assumption
                                                                        exact ⟨h3, vs3, hok3,
                                                                          by omega, hucnt'_le,
                                                                          htmp3',
                                                                          fun _ hd' => by
                                                                            simp [hd] at hd', hm3⟩
                                                                    · ftactic =>
                                                                        have he : err'' = true :=
                                                                          by assumption
                                                                        exact ⟨h3, vs3, hok3,
                                                                          by omega, hucnt'_le,
                                                                          htmp3',
                                                                          fun he' => by
                                                                            simp [he] at he', hm3⟩
                                                                    · ftactic =>
                                                                        have hd : done' = false :=
                                                                          by assumption
                                                                        have he : err'' = false :=
                                                                          by assumption
                                                                        rw [hdone_f, herr_f, hd, he]
                                                                        simp; omega
                                                                    · ftactic =>
                                                                        have hd : done' = false :=
                                                                          by assumption
                                                                        have he : err'' = false :=
                                                                          by assumption
                                                                        obtain ⟨hu', hent3⟩ :=
                                                                          hrsn_ok (by simp [he])
                                                                            (by simp [hd])
                                                                        have hsub :
                                                                            (unres' - 1).toNat =
                                                                              unres'.toNat - 1 := by
                                                                          have : (1 : BitVec
                                                                              64).toNat = 1 := rfl
                                                                          bv_omega
                                                                        exact ⟨h3, vs3, hok3,
                                                                          by omega, hucnt'_le,
                                                                          htmp3',
                                                                          fun _ _ =>
                                                                            ⟨by omega, hent3⟩, hm3⟩)
                                                                (fun Jrsn hJrsn => by
                                                                  sym =>
                                                                    fstep
                                                                    fstep
                                                                    fstep
                                                                    · ftactic =>
                                                                        have hbin : (rsn32 &&&
                                                                            0x80000000#32) ≠
                                                                            0#32 := by assumption
                                                                        rw [← hrsn_val,
                                                                          ite_eq_left hbin] at hri
                                                                        obtain ⟨hot_lt, hent_bin,
                                                                          hbin_src⟩ := hri
                                                                        exact fl_rsn_bin_wp hF hpre
                                                                          hcl1 hok1
                                                                          (Nat.lt_of_lt_of_le
                                                                            ht'_lt ht_le)
                                                                          ht'_cut htrl_t'
                                                                          hmrk_t'_trl hunres_t'_s
                                                                          hunres_bd hact_t'
                                                                          hucnt'_le htmp_ok'
                                                                          ⟨hot_lt, hent_bin,
                                                                            hbin_src.elim Or.inl
                                                                              fun ⟨m_ot, hm_ot_lt,
                                                                                hm_ot_eq, _⟩ =>
                                                                              Or.inr ⟨m_ot,
                                                                                hm_ot_lt,
                                                                                hm_ot_eq⟩⟩ hm2
                                                                          (fun u uc dn tt un er mf
                                                                            hst => hJexit (u, uc,
                                                                              dn, tt, un, er, ())
                                                                              mf hst)
                                                                          (fun u' dn' er' m3 hst =>
                                                                            hJrsn (u', dn', er',
                                                                              ()) m3 hst)
                                                                    · ftactic =>
                                                                        have hlg : (rsn32 &&&
                                                                            0x80000000#32) =
                                                                            0#32 := by assumption
                                                                        rw [ite_eq_right (fun h =>
                                                                          absurd (hrsn_val ▸ hlg)
                                                                            h)] at hri
                                                                        obtain ⟨href, hng, hall⟩ :=
                                                                          hri
                                                                        exact fl_rsn_large_wp hF
                                                                          hpre hcl1 hok1
                                                                          (Nat.lt_of_lt_of_le
                                                                            ht'_lt ht_le)
                                                                          ht'_cut htrl_t'
                                                                          hmrk_t'_trl hunres_t'_s
                                                                          hact_t'
                                                                          (congrArg BitVec.toNat
                                                                            hrsn_val)
                                                                          href hng
                                                                          (fun l hl =>
                                                                            (hall l hl).elim Or.inl
                                                                              fun h => h.elim
                                                                                (fun h0 => Or.inr
                                                                                  (Or.inl h0))
                                                                                fun ⟨m', hm', heq',
                                                                                  _⟩ => Or.inr
                                                                                  (Or.inr ⟨m', hm',
                                                                                    heq'⟩))
                                                                          hm2
                                                                          (fun u' dn' er' m3 hst =>
                                                                            hJrsn (u', dn', er',
                                                                              ()) m3 hst)))
                                                      (fun Jafter hJafter => by
                                                        exact fl_unit_push_wp hpre hok_lp
                                                          (Nat.le_of_lt
                                                            (Nat.lt_of_lt_of_le ht'_lt ht_le))
                                                          he_f hlit'_lt htrl_t' hmrk_t'_0
                                                          hunres_t'_0 hact_t'_0 hucnt_le htmp_ok hm1
                                                          (fun u uc dn tt un er mf hst =>
                                                            hJexit (u, uc, dn, tt, un, er, ()) mf
                                                              hst)
                                                          (fun uc' un' br' mf hst =>
                                                            hJafter (uc', un', br', ()) mf hst)))
                                            (fun Jfind hJfind =>
                                              fl_find_lit_wp hpre hok_lp ht_le herr_f hunres_len
                                                hact_ent hm1
                                                (fun t' err' lit' mf heq hf =>
                                                  hJfind (t', err', lit', ()) mf ⟨heq, hf⟩)))))
                      (fun Jseed hJseed => by
                        dsimp only [FlFocusMem] at hm_s0'
                        sym =>
                          fstep
                          fstep
                          fstep
                          fstep
                          · ftactic =>
                              have hct1 : h.confl_type = 1#64 := by
                                have h1 : h0.confl_type = 1#64 := by assumption
                                exact h1
                              exact fl_seed_bin_wp hF hpre hcl1 hct1 rfl hok0 hm_s0'
                                (fun un dn m1 hst => hJseed (un, dn, ()) m1 hst)
                          · ftactic =>
                              have hct_ne : h.confl_type ≠ 1#64 := by
                                have h1 : h0.confl_type ≠ 1#64 := by assumption
                                exact h1
                              exact fl_seed_large_wp hF hpre hcl1 hct_ne rfl hok0 hm_s0'
                                (fun un dn m1 hst => hJseed (un, dn, ()) m1 hst))

/-- Pure small-footprint `Func.wp` proof for `Src.Analyze.kissat_analyze_failed_literal_body`
against `Spec.Analyze.anaFailedLitSpec`. -/
public theorem kissat_analyze_failed_literal_wp (Γ : Env)
    (hReset : ∀ a m Q X, resetAnalyzedSpec a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X)
    (hBump : ∀ a m Q X, bumpAnalyzedSpec a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hBt : ∀ a m Q X, Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec a m Q X →
      Γ "kissat_backtrack_without_updating_phases" [i64, i64] [] a m Q X)
    (hAssign : ∀ a m Q X, assignAtLevel0Spec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hTick : ∀ a m Q X, hdrScratchVoidSpec [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, hdrScratchVoidSpec [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X) :
    ∀ a m Q X, anaFailedLitSpec a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_failed_literal_body a m Q X :=
  fun a m Q X hspec =>
    kissat_analyze_failed_literal_wp_framed Γ (F := analyzeEmpFrame)
      (P_w := fun _ _ _ => True) (ExtRel := M6ExtW2aRel) M6ExtW2aRel.refl
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ h => h)
      (fun a m Q X hs => hReset a m Q X
        (flResetSpecWith_of_spec (fun _ _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hBump a m Q X
        (flBumpSpecWith_of_spec (fun _ _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hBt a m Q X
        (flBacktrack0SpecWith_of_rawSpec (fun _ _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hAssign a m Q X
        (flAssign0SpecWith_of_spec (fun _ _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hTick a m Q X
        (flHdrVoidSpecWith_of_spec (fun _ _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hEma a m Q X
        (flHdrVoidSpecWith_of_spec (fun _ _ _ _ _ _ => rfl) a m Q X hs))
      a m Q X (failedLitSpec_le_framed a m Q X hspec)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
