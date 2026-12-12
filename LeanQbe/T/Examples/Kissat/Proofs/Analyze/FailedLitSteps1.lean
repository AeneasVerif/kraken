/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.FailedLitSeed
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc Helpers for `kissat_analyze_failed_literal` — Part 1 (`FailedLitSteps1.lean`)

Provides:
- `FlLoopInv`, `FlRsnPost`: shared loop/reason postcondition predicates.
- `flFindLitExpr` & `fl_find_lit_wp` (marked trail literal scan).
- `flRsnBinExpr` & `fl_rsn_bin_wp` (binary reason resolution step).
- `flRsnLargeExpr` & `fl_rsn_large_wp` (large-clause reason resolution loop).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Shared Loop / Reason Predicates & Push Step Helper -/

/-- Shared main-loop / exit-join invariant for `kissat_analyze_failed_literal`. -/
@[expose] public def FlLoopInv (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (unres ucnt : BitVec 64) (done : Bool) (t : BitVec 64) (err : Bool) (m1 : Mem 64) : Prop :=
  ∃ h1 vs1, FailedStateOk h h1 vs vs1 cut ∧
    t.toNat ≤ h.trail_end.toNat ∧ ucnt.toNat ≤ h.cur_vars.toNat ∧
    (∀ k < ucnt.toNat, (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs1.tmp_lits[k]?.getD 0#32).toNat])) ∧
    (!err → !done → unres.toNat = (flIdxs vs1.mark vs.trail t.toNat).length ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits vs1.mark vs.trail t.toNat))) ∧
    (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m1

/-- Shared reason-branch join predicate (`Jrsn`) for binary and large-clause reason resolution. -/
@[expose] public def FlRsnPost (F_cur : List (List Nat)) (cut t' : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (tmp1 : List (BitVec 32))
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (u' : BitVec 64) (dn' er' : Bool) (m3 : Mem 64) : Prop :=
  ∃ h3 vs3, FailedStateOk h h3 vs vs3 cut ∧ vs3.tmp_lits = tmp1 ∧
    (!er' → !dn' → u'.toNat = (flIdxs vs3.mark vs.trail t').length + 1 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits vs3.mark vs.trail t'))) ∧
    (FlFocusMem hp h h3 ext vs3 ⋆ F hp h3 ⋆ R) m3

private def FlRsnBox (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m

private def FlRsnPushTail (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ array (t := i8) h.values vs1.values ⋆
    array (t := i32) h.reason vs1.reason ⋆ array (t := i32) h.trail vs1.trail ⋆
    array (t := i32) h.tmp_lits vs1.tmp_lits ⋆ array (t := i32) h.frame_dec vs1.frame_dec ⋆
    ArrSet h failedLitRestTags vs1 ⋆ F hp h1 ⋆ R

private def FlRsnScanTail (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i32) h.work_stk1 vs1.work_stk1 ⋆
    FlRsnPushTail hp h h1 ext vs1 F R

private theorem flRsnBox_to_push {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlRsnBox hp h h1 ext vs1 F R m) :
    (Eq (h1.At hp) ⋆ array (t := i8) h.mark vs1.mark ⋆ array (t := i32) h.level vs1.level ⋆
      array (t := i32) h.work_stk1 vs1.work_stk1 ⋆
      (array (t := i32) h.arena vs1.arena ⋆ FlRsnPushTail hp h h1 ext vs1 F R)) m := by
  unfold FlRsnBox FlFocusMem at hm; unfold FlRsnPushTail; exact by framecalc using hm

private theorem flRsnBox_to_aml {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlRsnBox hp h h1 ext vs1 F R m) :
    (array (t := i32) h.arena vs1.arena ⋆ array (t := i32) h.level vs1.level ⋆
      array (t := i8) h.mark vs1.mark ⋆ FlRsnScanTail hp h h1 ext vs1 F R) m := by
  unfold FlRsnBox FlFocusMem at hm; unfold FlRsnScanTail FlRsnPushTail; exact by framecalc using hm

private theorem fl_rsn_lit_step {F0 : CNF Nat} {F_cur : List (List Nat)} {cut t' : Nat}
    {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {q : BitVec 32} {m : Mem 64}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hw : FailedLitCutCoreInvW F0 F_cur cut h vs) (hcl1 : h.cur_level.toNat = 1)
    (hok : FailedStateOk h h1 vs vs1 cut) (ht'_le : t' ≤ h.trail_end.toNat)
    (hq_lt : q.toNat < 2 * h.cur_vars.toNat)
    (hmrk0 : vs1.mark[q.toNat / 2]?.getD 0#8 = 0#8)
    (hlvl_pos : 0 < (vs.level[q.toNat / 2]?.getD 0#32).toNat)
    (hq_t : ∃ mt < t', (vs.trail[mt]?.getD 0#32).toNat = q.toNat ^^^ 1)
    (hq_c : ∃ mc < cut, (vs.trail[mc]?.getD 0#32).toNat = q.toNat ^^^ 1)
    (hm : (Eq ((h1.set_min_clr_len (h1.min_clr_len + 1)).At hp) ⋆
      array (t := i8) h.mark (vs1.mark.set (q.toNat / 2) 1#8) ⋆
      array (t := i32) h.level vs1.level ⋆
      array (t := i32) h.work_stk1 (vs1.work_stk1.set h1.min_clr_len.toNat (q >>> 1)) ⋆
      (array (t := i32) h.arena vs1.arena ⋆ FlRsnPushTail hp h h1 ext vs1 F R)) m) :
    let h2 := h1.set_min_clr_len (h1.min_clr_len + 1#64)
    let vs2 : ArrVals :=
      { vs1 with mark := vs1.mark.set (q.toNat / 2) 1#8,
                 work_stk1 := vs1.work_stk1.set h1.min_clr_len.toNat (q >>> 1) }
    FailedStateOk h h2 vs vs2 cut ∧
    (flIdxs vs2.mark vs.trail t').length = (flIdxs vs1.mark vs.trail t').length + 1 ∧
    (∀ l ∈ flLits vs1.mark vs.trail t', l ∈ flLits vs2.mark vs.trail t') ∧
    ((cnfOfClauses F_cur).EntailsClause (cnfClause [q.toNat ^^^ 1]) ∨
      q.toNat ∈ flLits vs2.mark vs.trail t') ∧
    FlRsnBox hp h h2 ext vs2 F R m := by
  intro h2 vs2
  obtain ⟨_, hok2, hlen2, hpres2, hin2⟩ :=
    fl_push_step hw hcl1 hok ht'_le hq_lt hmrk0 hlvl_pos hq_t hq_c
  have hF12 : F hp h1 = F hp h2 := hF hp h1 h2 rfl rfl rfl
  refine ⟨hok2, hlen2, hpres2, hin2, ?_⟩
  unfold FlRsnPushTail at hm
  rw [hF12] at hm
  unfold FlRsnBox FlFocusMem
  dsimp only [vs2, h2]
  rw [flRest_set_mark_ws1]
  exact by framecalc using hm

/-! ## 2. Trail Scan Helper (`flFindLitExpr`, `fl_find_lit_wp`) -/

@[expose] public noncomputable def flFindLitExpr (pMark pTrail cv t : BitVec 64) (err : Bool)
    (Jfind : Cont [i64, .bool, i32]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .group (sig := [[i64]]) (fun J64 => .cons (fun tc =>
    .jnz (.imm true)
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var tc.fst, .imm 0, ())) fun b0 =>
       .jnz (.var b0.fst) (.jump Jfind (.var tc.fst, .imm true, .imm 4294967295, ()))
         (.let_ (op64 (.sub i64) (.var tc.fst) (.imm 1)) fun tc1 =>
          .let_ (op64 (.mul i64) (.var tc1.fst) (.imm 4)) fun off =>
          .let_ (op64 (.add i64) (.var pTrail) (.var off.fst)) fun pa =>
          .load i32 (.var pa.fst) fun tl =>
          .let_ (Op.mk (.lshr i32) (.var tl, .imm 1, ())) fun tv =>
          .let_ (Op.mk (.zext 32 64) (.var tv.fst, ())) fun ztv =>
          .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var ztv.fst, .var cv, ())) fun boob =>
          .jnz (.var boob.fst) (.jump Jfind (.var tc1.fst, .imm true, .imm 4294967295, ()))
            (.let_ (Op.mk (.zext 32 64) (.var tv.fst, ())) fun ztv2 =>
             .let_ (op64 (.add i64) (.var pMark) (.var ztv2.fst)) fun pm =>
             .load i8 (.var pm.fst) fun mk =>
             .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
             .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
             .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
             .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var zm.fst, .var zt.fst, ())) fun bnz =>
             .jnz (.var bnz.fst) (.jump Jfind (.var tc1.fst, .var err, .var tl, ()))
               (.jump J64.fst (.var tc1.fst, ())))))
      (.jump Jfind (.var tc.fst, .var err, .imm 4294967295, ()))) .nil)
    fun J64 => .jump J64.fst (.var t, ())

public theorem fl_find_lit_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp unres t : BitVec 64} {h h_lp : FullHdr} {ext : List (BitVec 64)} {vs vs_lp : ArrVals}
    {R : Mem 64 → Prop} {err : Bool} {m1 : Mem 64} {Jfind : Cont [i64, .bool, i32]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs)
    (hok_lp : FailedStateOk h h_lp vs vs_lp cut) (ht_le : t.toNat ≤ h.trail_end.toNat)
    (herr_f : err = false)
    (hunres_len : unres.toNat = (flIdxs vs_lp.mark vs.trail t.toNat).length)
    (hact_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (flLits vs_lp.mark vs.trail t.toNat)))
    (hm1 : (FlFocusMem hp h h_lp ext vs_lp ⋆ F hp h_lp ⋆ R) m1)
    (hJfind : ∀ (t' : BitVec 64) (err' : Bool) (lit' : BitVec 32) (m_f : Mem 64), m_f = m1 →
      (if err' then t'.toNat ≤ t.toNat
       else t'.toNat < t.toNat ∧ (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat ∧
         lit'.toNat < 2 * h.cur_vars.toNat ∧ vs_lp.mark[lit'.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
         unres.toNat = (flIdxs vs_lp.mark vs.trail (t'.toNat + 1)).length ∧
         (cnfOfClauses F_cur).EntailsClause
           (cnfClause (flLits vs_lp.mark vs.trail (t'.toNat + 1)))) →
      Jfind (t', err', lit', ()) m_f) :
    wp Γ Q X (flFindLitExpr h.mark h.trail h.cur_vars t err Jfind) m1 := by
  have hmv_lt := hpre.lengths.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.lengths.cur_vars_le; have hte_le := hpre.lengths.trail_end_le
  have hmv_lp : h_lp.max_vars = h.max_vars := by rw [hok_lp.hdr]; rfl
  have htrl_lp : vs_lp.trail = vs.trail := by rw [hok_lp.vals]
  obtain ⟨R_find, hm_find⟩ : ∃ R_find : Mem 64 → Prop,
      (array (t := i32) h.trail vs_lp.trail ⋆ array (t := i8) h.mark vs_lp.mark ⋆ R_find) m1 :=
    ⟨_, by dsimp only [FlFocusMem] at hm1; exact by framecalc using hm1⟩
  clear hm1
  dsimp only [flFindLitExpr]
  refine wp_loop_inv (ts := [i64])
    (fun (tc, ()) m_w => tc.toNat ≤ t.toNat ∧
      flIdxs vs_lp.mark vs.trail tc.toNat = flIdxs vs_lp.mark vs.trail t.toNat ∧ m_w = m1)
    (fun (tc, ()) _ => tc.toNat)
    (by
      intro _ _
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨Nat.le_refl _, rfl, rfl⟩)
    (by
      rintro _ ⟨tc, ⟨⟩⟩ m_w ⟨htc_le, hfl_eq, hm_eq⟩ _
      rw [Blocks.get_here]
      subst m_w
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic => simp only [↓reduceIte]; exact htc_le
        · ftactic =>
            have htc_pos : 0 < tc.toNat := by
              have hne : tc ≠ 0 := by assumption
              exact Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
            have htc1_to : (tc - 1).toNat = tc.toNat - 1 := by
              have : (1 : BitVec 64).toNat = 1 := rfl; bv_omega
            have htc1_te : (tc - 1).toNat < h.trail_end.toNat := by omega
            have htc1_trl : (tc - 1).toNat < vs_lp.trail.length := by
              rw [hok_lp.len.trail_len, hmv_lp]; omega
            have hml_lp : vs_lp.mark.length = h.max_vars.toNat := hmv_lp ▸ hok_lp.len.mark_len
            have htc1_mod4 : ((tc - 1) * 4#64).toNat % 4 = 0 :=
              fl_bv64_mul4_mod4 (by omega)
            have htc1_div4 : ((tc - 1) * 4#64).toNat / 4 = (tc - 1).toNat :=
              bv64_mul4_div4_mul (by omega)
            let tl := vs_lp.trail[(tc - 1).toNat]'htc1_trl
            have htl_get : vs_lp.trail[((tc - 1) * 4#64).toNat / 4]'(by
                rw [htc1_div4]; exact htc1_trl) = tl := by simp only [htc1_div4, tl]
            have htl_eq : (vs.trail[(tc - 1).toNat]?.getD 0#32).toNat = tl.toNat := by
              have h1 : (tc - 1).toNat < vs.trail.length := by rw [← htrl_lp]; exact htc1_trl
              rw [List.getElem?_eq_getElem h1, Option.getD_some]
              exact congrArg BitVec.toNat (fl_list_getElem_congr htrl_lp htc1_trl h1 rfl).symm
            have htl_lt : tl.toNat < 2 * h.cur_vars.toNat := by
              rw [← htl_eq]; exact hpre.core.trail_lits_lt (tc - 1).toNat htc1_te
            have htv_to : (tl >>> (1 : BitVec 32)).toNat = tl.toNat / 2 := fl_bv32_lshr1 tl
            have htv_z64 : ((tl >>> (1 : BitVec 32)).setWidth 64).toNat = tl.toNat / 2 := by
              rw [BitVec.toNat_setWidth, htv_to, Nat.mod_eq_of_lt (by omega)]
            have htv_mrk : tl.toNat / 2 < vs_lp.mark.length := by omega
            sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic => simp only [↓reduceIte]; omega
              · ftactic => rfl
              · ftactic =>
                  have hmrk_nz : vs_lp.mark[tl.toNat / 2]?.getD 0#8 ≠ 0#8 := by
                    have h1 : BitVec.setWidth 32 (vs_lp.mark[(vs_lp.trail[((tc - 1) *
                        4#64).toNat / 4]'(by rw [htc1_div4]; exact htc1_trl) >>>
                        (1 : BitVec 32)).toNat]'(by
                        rw [htl_get, htv_to]; exact htv_mrk)) ≠ 0#32 := by assumption
                    rw [List.getElem?_eq_getElem htv_mrk, Option.getD_some]
                    intro hz; exact h1 (by simp only [htl_get, htv_to, hz]; rfl)
                  have htl_get' : vs_lp.trail[((tc - 1#64) * 4#64).toNat / 4]'(by
                      change ((tc - 1) * 4#64).toNat / 4 < _; rw [htc1_div4]; exact htc1_trl) =
                      tl := htl_get
                  rw [htl_get', herr_f]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hsub1 : (tc - 1).toNat + 1 = tc.toNat := by omega
                  exact ⟨by omega, htl_eq, htl_lt, hmrk_nz,
                    by rw [hsub1, hfl_eq]; exact hunres_len,
                    by rw [hsub1, flLits_congr_idxs hfl_eq]; exact hact_ent⟩
              · ftactic => omega
              · ftactic =>
                  have hmrk0 : vs_lp.mark[(vs.trail[(tc - 1).toNat]?.getD 0#32).toNat /
                      2]?.getD 0#8 = 0#8 := by
                    have h1 : BitVec.setWidth 32 (vs_lp.mark[(vs_lp.trail[((tc - 1) *
                        4#64).toNat / 4]'(by rw [htc1_div4]; exact htc1_trl) >>>
                        (1 : BitVec 32)).toNat]'(by
                        rw [htl_get, htv_to]; exact htv_mrk)) = 0#32 := by assumption
                    rw [htl_eq, List.getElem?_eq_getElem htv_mrk, Option.getD_some]
                    exact (bv8_zext32_eq0_iff _).mp (by simpa only [htl_get, htv_to] using h1)
                  have hfl_next : flIdxs vs_lp.mark vs.trail (tc - 1).toNat =
                      flIdxs vs_lp.mark vs.trail t.toNat := by
                    have hun : ∀ j, (tc - 1).toNat ≤ j → j < tc.toNat →
                        vs_lp.mark[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8 :=
                      fun j hj1 hj2 => by
                        obtain rfl : j = (tc - 1).toNat := by omega
                        exact hmrk0
                    exact (flIdxs_eq_of_unmarked_above (by omega) hun).symm.trans hfl_eq
                  exact ⟨by omega, hfl_next, rfl⟩)

/-! ## 3. Binary Reason Branch (`flRsnBinExpr`, `fl_rsn_bin_wp`) -/

@[expose] public noncomputable def flRsnBinExpr (hp pMark pLevel pWs1 cv unres ucnt t' : BitVec 64)
    (done brk : Bool) (nf unit' rsn : BitVec 32)
    (Jexit : Cont [i64, i64, .bool, i64, i32, .bool])
    (Jrsn : Cont [i64, .bool, .bool]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .let_ (Op.mk (.and i32) (.var rsn, .imm 2147483647, ())) fun ot =>
  .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ot.fst, .var nf, ())) fun eqnf =>
  .jnz (.var eqnf.fst)
    (.jump Jexit (.var unres, .var ucnt, .imm true, .var t', .var unit', .var brk, ()))
    (.let_ (Op.mk (.lshr i32) (.var ot.fst, .imm 1, ())) fun ov =>
     .let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun zov =>
     .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var zov.fst, .var cv, ())) fun oob =>
     .jnz (.var oob.fst)
       (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var unit', .imm true, ()))
       (.group (sig := [[i64]]) (fun _ => .cons (fun u =>
           .jump Jrsn (.var u.fst, .var done, .var brk, ())) .nil) fun J86 =>
         .let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun x1 =>
         .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
         .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
         .load i32 (.var x3.fst) fun lv =>
         .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv, .imm 0, ())) fun x4 =>
         .jnz (.var x4.fst)
           (.let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun y1 =>
            .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
            .load i8 (.var y2.fst) fun mk =>
            .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
            .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
            .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
            .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ())) fun eqm =>
            .jnz (.var eqm.fst)
              (.let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun d1 =>
               .let_ (op64 (.add i64) (.var pMark) (.var d1.fst)) fun d2 =>
               .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
               .store (t := i8) (.var t1.fst) (.var d2.fst)
                 (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                     .let_ (op64 (.add i64) (.var unres) (.imm 1)) fun u1 =>
                     .jump J86.fst (.var u1.fst, ())) .nil) fun J102 =>
                   .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m1 =>
                   .load i64 (.var m1.fst) fun lm1 =>
                   .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var lm1, .var cv, ())) fun b2 =>
                   .jnz (.var b2.fst)
                     (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m2 =>
                      .load i64 (.var m2.fst) fun lm2 =>
                      .let_ (op64 (.mul i64) (.var lm2) (.imm 4)) fun w1 =>
                      .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst)) fun w2 =>
                      .store (t := i32) (.var ov.fst) (.var w2.fst)
                        (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m3 =>
                         .load i64 (.var m3.fst) fun lm3 =>
                         .let_ (op64 (.add i64) (.var lm3) (.imm 1)) fun lm4 =>
                         .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m4 =>
                         .store (t := i64) (.var lm4.fst) (.var m4.fst) (.jump J102.fst ())))
                     (.jump J102.fst ())))
              (.jump J86.fst (.var unres, ())))
           (.jump J86.fst (.var unres, ()))))

public theorem fl_rsn_bin_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp unres ucnt' t' : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {done brk : Bool} {nf lit' unit' rsn32 : BitVec 32} {m2 : Mem 64}
    {Jexit : Cont [i64, i64, .bool, i64, i32, .bool]} {Jrsn : Cont [i64, .bool, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hok1 : FailedStateOk h h1 vs vs1 cut)
    (ht'_lt : t'.toNat < h.trail_end.toNat) (ht'_cut : t'.toNat < cut)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hmrk_t'_trl : vs1.mark[(vs.trail[t'.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hunres_t'_s : unres.toNat = (flIdxs vs1.mark vs.trail t'.toNat).length + 1)
    (hunres_bd : unres.toNat ≤ h.cur_vars.toNat)
    (hact_t' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (flLits vs1.mark vs.trail (t'.toNat + 1))))
    (hucnt'_le : ucnt'.toNat ≤ h.cur_vars.toNat)
    (htmp_ok' : ∀ k < ucnt'.toNat, (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs1.tmp_lits[k]?.getD 0#32).toNat]))
    (hri : (rsn32 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit'.toNat, (rsn32 &&& 0x7FFFFFFF#32).toNat]) ∧
      (((vs.level[(rsn32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[(rsn32 &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 = 0xFF#8) ∨
        ∃ m_ot < t'.toNat,
          (vs.trail[m_ot]?.getD 0#32).toNat = (rsn32 &&& 0x7FFFFFFF#32).toNat ^^^ 1))
    (hm2 : (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m2)
    (hJexit : ∀ u uc dn tt un er mf,
      FlLoopInv F_cur cut hp h ext vs F R u uc dn tt er mf → Jexit (u, uc, dn, tt, un, er, ()) mf)
    (hJrsn : ∀ u' dn' er' m3,
      FlRsnPost F_cur cut t'.toNat hp h ext vs vs1.tmp_lits F R u' dn' er' m3 →
      Jrsn (u', dn', er', ()) m3) :
    wp Γ Q X (flRsnBinExpr hp h.mark h.level h.work_stk1 h.cur_vars unres ucnt' t' done brk
      nf unit' rsn32 Jexit Jrsn) m2 := by
  have hmv_lt := hpre.lengths.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.lengths.cur_vars_le; have hw0 := hpre.core
  have hmv_1 : h1.max_vars = h.max_vars := by rw [hok1.hdr]; rfl
  have hlvl_1 : vs1.level = vs.level := by rw [hok1.vals]
  have hll_1 : vs1.level.length = h.max_vars.toNat := hmv_1 ▸ hok1.len.level_len
  have hml_1 : vs1.mark.length = h.max_vars.toNat := hmv_1 ▸ hok1.len.mark_len
  have hwl_1 : vs1.work_stk1.length = 2 * h.max_vars.toNat := hmv_1 ▸ hok1.len.work_stk1_len
  obtain ⟨hot_lt, hent_bin, hot_src⟩ := hri
  let ot32 := rsn32 &&& 0x7FFFFFFF#32
  have hot_zero : (vs.level[ot32.toNat / 2]?.getD 0#32).toNat = 0 →
      vs.values[ot32.toNat]?.getD 0#8 = 0xFF#8 := fun _ =>
    hot_src.elim (fun h => h.2) fun ⟨m, hm, heq⟩ =>
      (hw0.vals_neg_iff _ hot_lt).mpr (by rw [← heq]; exact hw0.trail_vals_true m (by omega))
  have h7f : (2147483647 : BitVec 32) = 0x7FFFFFFF#32 := rfl
  have hov_lt : ot32.toNat / 2 < h.cur_vars.toNat := Nat.div_lt_of_lt_mul hot_lt
  have hov_to : (ot32 >>> (1 : BitVec 32)).toNat = ot32.toNat / 2 := fl_bv32_lshr1 ot32
  have hov_z64 : ((ot32 >>> (1 : BitVec 32)).setWidth 64).toNat = ot32.toNat / 2 := by
    rw [BitVec.toNat_setWidth, hov_to, Nat.mod_eq_of_lt (by omega)]
  have hov_lvl : ot32.toNat / 2 < vs1.level.length := by omega
  have hov_mrk : ot32.toNat / 2 < vs1.mark.length := by omega
  have hov_addr := fl_bv32_zext64_mul4 (ot32 >>> (1 : BitVec 32))
  have hm2_b : FlRsnBox hp h h1 ext vs1 F R m2 := hm2
  clear hm2
  dsimp only [flRsnBinExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact ⟨h1, vs1, hok1, by omega, hucnt'_le, htmp_ok', fun _ hd => by simp at hd, hm2_b⟩
    · ftactic =>
        refine wp_join_group (ts := [i64])
          (fun (unres_b, ()) m3 => ∃ h_b vs_b, FailedStateOk h h_b vs vs_b cut ∧
            vs_b.tmp_lits = vs1.tmp_lits ∧
            unres_b.toNat = (flIdxs vs_b.mark vs.trail t'.toNat).length + 1 ∧
            (∀ l ∈ flLits vs1.mark vs.trail t'.toNat, l ∈ flLits vs_b.mark vs.trail t'.toNat) ∧
            ((cnfOfClauses F_cur).EntailsClause (cnfClause [ot32.toNat ^^^ 1]) ∨
              ot32.toNat ∈ flLits vs_b.mark vs.trail t'.toNat) ∧
            FlRsnBox hp h h_b ext vs_b F R m3)
          (fun _ (unres_b, ()) m3 ⟨h_b, vs_b, hok_b, htmp_b, hunres_b, hpres_b, hot_in, hm3⟩ => by
            clear hm2_b
            rw [Blocks.get_here]
            have hent_b : (cnfOfClauses F_cur).EntailsClause
                (cnfClause (flLits vs_b.mark vs.trail t'.toNat)) := by
              refine fl_resolve_step hmrk_t'_trl hact_t' hpres_b (by simpa [htrl_t'] using hent_bin)
                fun q hq => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl
              · exact Or.inl htrl_t'.symm
              · exact Or.inr hot_in
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨h_b, vs_b, hok_b, htmp_b, fun _ _ => ⟨hunres_b, hent_b⟩, hm3⟩)
          (fun _ _ => by
            have hm2_p := flRsnBox_to_push hm2_b
            rw [h7f]; change wp _ _ _ _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  clear hm2_b
                  rename_i pk_m hpm _ _
                  have hlvl_pos : 0 < (vs.level[ot32.toNat / 2]?.getD 0#32).toNat := by
                    have h1' : 0 < (vs1.level[(ot32 >>> (1 : BitVec 32)).toNat]'(by
                        rw [hov_to]; exact hov_lvl)).toNat := by assumption
                    rw [← hlvl_1, List.getElem?_eq_getElem hov_lvl, Option.getD_some]
                    simpa only [hov_to] using h1'
                  obtain ⟨m_ot, hm_ot_lt, hm_ot_eq⟩ :=
                    hot_src.elim (fun h => absurd h.1 (Nat.ne_of_gt hlvl_pos)) id
                  have hmrk0 : vs1.mark[ot32.toNat / 2]?.getD 0#8 = 0#8 := by
                    have h1' : BitVec.setWidth 32 (vs1.mark[(ot32 >>> (1 : BitVec 32)).toNat]'(by
                        rw [hov_to]; exact hov_mrk)) = 0#32 := by assumption
                    rw [List.getElem?_eq_getElem hov_mrk, Option.getD_some]
                    exact (bv8_zext32_eq0_iff _).mp (by simpa only [hov_to] using h1')
                  have hmcl_lt : h1.min_clr_len.toNat < h.cur_vars.toNat :=
                    (fl_push_step hw0 hcl1 hok1 (by omega) hot_lt hmrk0 hlvl_pos
                      ⟨m_ot, hm_ot_lt, hm_ot_eq⟩ ⟨m_ot, by omega, hm_ot_eq⟩).1
                  have hmcl_ws : h1.min_clr_len.toNat < vs1.work_stk1.length := by omega
                  have hmcl_mod4 : (h1.min_clr_len * 4#64).toNat % 4 = 0 :=
                    fl_bv64_mul4_mod4 (by omega)
                  have hmcl_div4 : (h1.min_clr_len * 4#64).toNat / 4 = h1.min_clr_len.toNat :=
                    bv64_mul4_div4_mul (by omega)
                  refine wp_join_group (ts := [])
                    (fun () m3 => ∃ h_b vs_b, FailedStateOk h h_b vs vs_b cut ∧
                      vs_b.tmp_lits = vs1.tmp_lits ∧
                      (unres + 1).toNat = (flIdxs vs_b.mark vs.trail t'.toNat).length + 1 ∧
                      (∀ l ∈ flLits vs1.mark vs.trail t'.toNat,
                        l ∈ flLits vs_b.mark vs.trail t'.toNat) ∧
                      ((cnfOfClauses F_cur).EntailsClause (cnfClause [ot32.toNat ^^^ 1]) ∨
                        ot32.toNat ∈ flLits vs_b.mark vs.trail t'.toNat) ∧
                      FlRsnBox hp h h_b ext vs_b F R m3)
                    (fun _ ⟨⟩ m3 hst => by
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic => exact hst)
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i pk_w hpw _ _ m3 hm3
                          have hpm1 : pk_m = vs1.mark.set (ot32.toNat / 2) 1#8 := by
                            rw [hpm]; congr 1
                          have hpw1 : pk_w = vs1.work_stk1.set h1.min_clr_len.toNat
                              (ot32 >>> 1) := by
                            rw [hpw, hmcl_div4]
                          rw [hpm1, hpw1] at hm3
                          obtain ⟨hok2, hlen2, hpres2, hot_in, hm3'⟩ :=
                            fl_rsn_lit_step (hp := hp) (ext := ext) (R := R) (m := m3)
                              hF hw0 hcl1 hok1 (by omega) hot_lt hmrk0 hlvl_pos
                              ⟨m_ot, hm_ot_lt, hm_ot_eq⟩ ⟨m_ot, by omega, hm_ot_eq⟩
                              (by framecalc)
                          have hu1 : (unres + 1).toNat = unres.toNat + 1 := by
                            have : (1 : BitVec 64).toNat = 1 := rfl; bv_omega
                          exact ⟨_, _, hok2, rfl, by rw [hu1, hunres_t'_s, hlen2],
                            hpres2, hot_in, hm3'⟩)
              · ftactic =>
                  have hmrk_nz : vs1.mark[ot32.toNat / 2]?.getD 0#8 ≠ 0#8 := by
                    have h1' : BitVec.setWidth 32 (vs1.mark[(ot32 >>> (1 : BitVec 32)).toNat]'(by
                        rw [hov_to]; exact hov_mrk)) ≠ 0#32 := by assumption
                    rw [List.getElem?_eq_getElem hov_mrk, Option.getD_some]
                    intro hz; exact h1' (by simp only [hov_to, hz]; rfl)
                  have hot_in := fl_mark_lit_skip (mrk := vs1.mark) (t := t'.toNat)
                    (q := ot32.toNat) hw0 hcl1 (by omega) hot_lt hot_zero
                    (fun hlpos =>
                      let ⟨m_ot, hm_ot_lt, hm_ot_eq⟩ :=
                        hot_src.elim (fun h => absurd h.1 (Nat.ne_of_gt hlpos)) id
                      ⟨hmrk_nz, m_ot, hm_ot_lt, hm_ot_eq⟩)
                  exact ⟨h1, vs1, hok1, rfl, hunres_t'_s, fun _ hl => hl, hot_in, hm2_b⟩
              · ftactic =>
                  have hlvl0 : (vs.level[ot32.toNat / 2]?.getD 0#32).toNat = 0 := by
                    have h1' : ¬ 0 < (vs1.level[(ot32 >>> (1 : BitVec 32)).toNat]'(by
                        rw [hov_to]; exact hov_lvl)).toNat := by assumption
                    rw [← hlvl_1, List.getElem?_eq_getElem hov_lvl, Option.getD_some]
                    simp only [hov_to] at h1'; omega
                  have hot_in := fl_mark_lit_skip (mrk := vs1.mark) (t := t'.toNat)
                    (q := ot32.toNat) hw0 hcl1 (by omega) hot_lt hot_zero (fun hp => by omega)
                  exact ⟨h1, vs1, hok1, rfl, hunres_t'_s, fun _ hl => hl, hot_in, hm2_b⟩)

/-! ## 4. Large-Clause Reason Branch (`flRsnLargeExpr`, `fl_rsn_large_wp`) -/

@[expose] public noncomputable def flRsnLargeExpr (hp pMark pLevel pArena pWs1 cv unres ucnt t'
    : BitVec 64)
    (done brk : Bool) (nf lit' unit' rsn : BitVec 32)
    (Jexit : Cont [i64, i64, .bool, i64, i32, .bool])
    (Jrsn : Cont [i64, .bool, .bool]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun z1 =>
  .let_ (op64 (.add i64) (.var z1.fst) (.imm 3)) fun r3 =>
  .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pa1 =>
  .load i64 (.var pa1.fst) fun al1 =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var r3.fst, .var al1, ())) fun b0 =>
  .jnz (.var b0.fst)
    (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var unit', .imm true, ()))
    (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun z2 =>
     .let_ (op64 (.add i64) (.var z2.fst) (.imm 2)) fun r2 =>
     .let_ (op64 (.mul i64) (.var r2.fst) (.imm 4)) fun off2 =>
     .let_ (op64 (.add i64) (.var pArena) (.var off2.fst)) fun p2 =>
     .load i32 (.var p2.fst) fun rsz =>
     .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var rsz, .imm 3, ())) fun b1 =>
     .jnz (.var b1.fst)
       (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var unit', .imm true, ()))
       (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun z3 =>
        .let_ (op64 (.add i64) (.var z3.fst) (.imm 3)) fun r3' =>
        .let_ (Op.mk (.zext 32 64) (.var rsz, ())) fun zsz =>
        .let_ (op64 (.add i64) (.var r3'.fst) (.var zsz.fst)) fun rsz3 =>
        .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pa2 =>
        .load i64 (.var pa2.fst) fun al2 =>
        .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var rsz3.fst, .var al2, ())) fun b2 =>
        .jnz (.var b2.fst)
          (.jump Jexit (.var unres, .var ucnt, .var done, .var t', .var unit', .imm true, ()))
          (.group (sig := [[i64, .bool, .bool, i32]]) (fun _ => .cons (fun p =>
              .jump Jrsn (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, ())) .nil) fun J99 =>
            .group (sig := [[i64, i32]]) (fun J100 => .cons (fun p =>
              .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.snd.fst, .var rsz, ())) fun cmp =>
              .jnz (.var cmp.fst)
                (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun a1 =>
                 .let_ (op64 (.add i64) (.var a1.fst) (.imm 3)) fun a2 =>
                 .let_ (Op.mk (.zext 32 64) (.var p.snd.fst, ())) fun a3 =>
                 .let_ (op64 (.add i64) (.var a2.fst) (.var a3.fst)) fun a4 =>
                 .let_ (op64 (.mul i64) (.var a4.fst) (.imm 4)) fun a5 =>
                 .let_ (op64 (.add i64) (.var pArena) (.var a5.fst)) fun a6 =>
                 .load i32 (.var a6.fst) fun ot =>
                 .group (sig := [[i64, .bool, .bool]]) (fun _ => .cons (fun q =>
                     .let_ (Op.mk (.add i32) (.var p.snd.fst, .imm 1, ())) fun j1 =>
                     .jump J100.fst (.var q.fst, .var j1.fst, ())) .nil) fun J111 =>
                   .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var ot, .var lit', ())) fun nel =>
                   .jnz (.var nel.fst)
                     (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ot, .var nf, ())) fun eqnf =>
                      .jnz (.var eqnf.fst)
                        (.jump J99.fst (.var p.fst, .imm true, .var brk, .var p.snd.fst, ()))
                        (.let_ (Op.mk (.lshr i32) (.var ot, .imm 1, ())) fun ov =>
                         .let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun zov =>
                         .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var zov.fst, .var cv, ()))
                           fun oob =>
                         .jnz (.var oob.fst)
                           (.jump J99.fst
                             (.var p.fst, .var done, .imm true, .var p.snd.fst, ()))
                           (.group (sig := [[i64]]) (fun _ => .cons (fun u =>
                               .jump J111.fst (.var u.fst, .var done, .var brk, ())) .nil)
                             fun J117 =>
                             .let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun x1 =>
                             .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
                             .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
                             .load i32 (.var x3.fst) fun lv =>
                             .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv, .imm 0, ())) fun x4 =>
                             .jnz (.var x4.fst)
                               (.let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun y1 =>
                                .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
                                .load i8 (.var y2.fst) fun mk =>
                                .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
                                .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
                                .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
                                .let_ (Op.mk (.cmp .eq i32 .bool rfl)
                                    (.var zm.fst, .var zt.fst, ()))
                                  fun eqm =>
                                .jnz (.var eqm.fst)
                                  (.let_ (Op.mk (.zext 32 64) (.var ov.fst, ())) fun d1 =>
                                   .let_ (op64 (.add i64) (.var pMark) (.var d1.fst)) fun d2 =>
                                   .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
                                   .store (t := i8) (.var t1.fst) (.var d2.fst)
                                     (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                                         .let_ (op64 (.add i64) (.var p.fst) (.imm 1)) fun u1 =>
                                         .jump J117.fst (.var u1.fst, ())) .nil) fun J133 =>
                                       .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m1 =>
                                       .load i64 (.var m1.fst) fun lm1 =>
                                       .let_ (Op.mk (.cmp .ult i64 .bool rfl)
                                           (.var lm1, .var cv, ()))
                                         fun b3 =>
                                       .jnz (.var b3.fst)
                                         (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m2 =>
                                          .load i64 (.var m2.fst) fun lm2 =>
                                          .let_ (op64 (.mul i64) (.var lm2) (.imm 4)) fun w1 =>
                                          .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst))
                                            fun w2 =>
                                          .store (t := i32) (.var ov.fst) (.var w2.fst)
                                            (.let_ (op64 (.add i64) (.var hp) (.imm 272))
                                              fun m3 =>
                                             .load i64 (.var m3.fst) fun lm3 =>
                                             .let_ (op64 (.add i64) (.var lm3) (.imm 1)) fun lm4 =>
                                             .let_ (op64 (.add i64) (.var hp) (.imm 272))
                                               fun m4 =>
                                             .store (t := i64) (.var lm4.fst) (.var m4.fst)
                                               (.jump J133.fst ())))
                                         (.jump J133.fst ())))
                                  (.jump J117.fst (.var p.fst, ())))
                               (.jump J117.fst (.var p.fst, ())))))
                     (.jump J111.fst (.var p.fst, .var done, .var brk, ())))
                (.jump J99.fst (.var p.fst, .var done, .var brk, .var p.snd.fst, ()))) .nil)
            fun J100 => .jump J100.fst (.var unres, .imm 0, ()))))

public theorem fl_rsn_large_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp unres ucnt' t' : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {done brk : Bool} {nf lit' unit' rsn32 : BitVec 32} {m2 : Mem 64}
    {Jexit : Cont [i64, i64, .bool, i64, i32, .bool]} {Jrsn : Cont [i64, .bool, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hok1 : FailedStateOk h h1 vs vs1 cut)
    (ht'_lt : t'.toNat < h.trail_end.toNat) (ht'_cut : t'.toNat < cut)
    (htrl_t' : (vs.trail[t'.toNat]?.getD 0#32).toNat = lit'.toNat)
    (hmrk_t'_trl : vs1.mark[(vs.trail[t'.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hunres_t'_s : unres.toNat = (flIdxs vs1.mark vs.trail t'.toNat).length + 1)
    (hact_t' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (flLits vs1.mark vs.trail (t'.toNat + 1))))
    (hrsn_eq : rsn32.toNat = (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (href : (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena
      (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = false)
    (hall : ∀ l ∈ arenaClauseLits vs.arena
        (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat,
      l = lit'.toNat ∨
      ((vs.level[l / 2]?.getD 0#32).toNat = 0 ∧ vs.values[l]?.getD 0#8 = 0xFF#8) ∨
      ∃ m_ot < t'.toNat, (vs.trail[m_ot]?.getD 0#32).toNat = l ^^^ 1)
    (hm2 : (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m2)
    (hJrsn : ∀ u' dn' er' m3,
      FlRsnPost F_cur cut t'.toNat hp h ext vs vs1.tmp_lits F R u' dn' er' m3 →
      Jrsn (u', dn', er', ()) m3) :
    wp Γ Q X (flRsnLargeExpr hp h.mark h.level h.arena h.work_stk1 h.cur_vars unres ucnt' t'
      done brk nf lit' unit' rsn32 Jexit Jrsn) m2 := by
  have hmv_lt := hpre.lengths.max_vars_lt; have hac_lt := hpre.lengths.arena_cap_lt
  unfold dimacsBound at hmv_lt hac_lt
  have hcv_le := hpre.lengths.cur_vars_le; have hte_le := hpre.lengths.trail_end_le
  have hal_le := hpre.lengths.arena_len_le
  have hw0 := hpre.core; have hwf := hw0.arena.refs_wf _ href
  have har1 : vs1.arena = vs.arena := by rw [hok1.vals]
  have hal1 : h1.arena_len = h.arena_len := by rw [hok1.hdr]; rfl
  obtain ⟨hr2_lt, hrsz_eq, hrsn_bd, hlits_len⟩ :=
    fl_arena_clause_sz hpre.lengths hok1.len har1 hal1 hrsn_eq
      ⟨hwf.1, hwf.2.1, Nat.le_trans hwf.2.2.1 hwf.2.2.2.1⟩
  have hr2_to : (rsn32.setWidth 64 + 2#64).toNat = rsn32.toNat + 2 := by
    have h1' : (rsn32.setWidth 64).toNat = rsn32.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := rsn32.isLt; omega)]
    rw [BitVec.toNat_add, h1', show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hr2_mod4 : ((rsn32.setWidth 64 + 2#64) * 4#64).toNat % 4 = 0 :=
    fl_bv64_mul4_mod4 (by rw [hr2_to]; omega)
  have hr2_div4 : ((rsn32.setWidth 64 + 2#64) * 4#64).toNat / 4 =
      (rsn32.setWidth 64 + 2#64).toNat := bv64_mul4_div4_mul (by rw [hr2_to]; omega)
  have hr3_to : (rsn32.setWidth 64 + 3#64).toNat = rsn32.toNat + 3 := by
    have h1' : (rsn32.setWidth 64).toNat = rsn32.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := rsn32.isLt; omega)]
    rw [BitVec.toNat_add, h1', show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  let rsz := vs1.arena[(rsn32.setWidth 64 + 2#64).toNat]'hr2_lt
  have hrsz_get : vs1.arena[((rsn32.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
      rw [hr2_div4]; exact hr2_lt) = rsz := by simp only [hr2_div4, rsz]
  have hrsz_ge3 : 3 ≤ rsz.toNat := by dsimp only [rsz]; rw [hrsz_eq]; exact hwf.2.1
  have hrsz_le : rsn32.toNat + 3 + rsz.toNat ≤ h.arena_len.toNat := by
    dsimp only [rsz]; rw [hrsz_eq, hrsn_eq]; have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hm2_b : FlRsnBox hp h h1 ext vs1 F R m2 := hm2
  clear hm2
  have hm2_p := flRsnBox_to_push hm2_b
  dsimp only [flRsnLargeExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hc
        have hidx : (rsn32.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            (rsn32.setWidth 64 + 2#64).toNat := by rw [hr2_to]; omega
        simp only [hidx] at hc
        change h1.arena_len.toNat < (rsn32.toNat + BitVec.toNat (3 : BitVec 64) + rsz.toNat) %
          2 ^ 64 at hc
        have : BitVec.toNat (3 : BitVec 64) = 3 := rfl
        rw [hal1] at hc; omega
    · ftactic =>
        clear hm2_p
        refine wp_join_group (ts := [i64, .bool, .bool, i32])
          (fun (u', d', e', _, ()) m3 =>
            FlRsnPost F_cur cut t'.toNat hp h ext vs vs1.tmp_lits F R u' d' e' m3)
          (fun _ (u', d', e', _, ()) m3 hst => by
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => exact hst)
          (fun _ _ => by
            refine wp_loop_inv (ts := [i64, i32])
              (fun (uj, j, ()) m3 => ∃ hj vsj, j.toNat ≤ rsz.toNat ∧
                FailedStateOk h hj vs vsj cut ∧ vsj.tmp_lits = vs1.tmp_lits ∧
                uj.toNat = (flIdxs vsj.mark vs.trail t'.toNat).length + 1 ∧
                (∀ l ∈ flLits vs1.mark vs.trail t'.toNat,
                  l ∈ flLits vsj.mark vs.trail t'.toNat) ∧
                (∀ q ∈ (arenaClauseLits vs.arena rsn32.toNat).take j.toNat,
                  q = lit'.toNat ∨ (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
                  q ∈ flLits vsj.mark vs.trail t'.toNat) ∧
                FlRsnBox hp h hj ext vsj F R m3)
              (fun (_, j, ()) _ => rsz.toNat - j.toNat)
              (by
                intro _ _
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨h1, vs1, Nat.zero_le _, hok1, rfl, hunres_t'_s,
                      fun _ hl => hl, fun _ hq => by simp at hq, hm2_b⟩)
              (by
                rintro _ ⟨uj, j, ⟨⟩⟩ m3 ⟨hj, vsj, hj_le, hokj, htmpj, huj_eq, hpresj, hcovj, hm3⟩ _
                clear hm2_b
                rw [Blocks.get_here]
                have har_j : vsj.arena = vs.arena := by rw [hokj.vals]
                have hmv_j : hj.max_vars = h.max_vars := by rw [hokj.hdr]; rfl
                have hlvl_j : vsj.level = vs.level := by rw [hokj.vals]
                have hll_j : vsj.level.length = h.max_vars.toNat := hmv_j ▸ hokj.len.level_len
                have hml_j : vsj.mark.length = h.max_vars.toNat := hmv_j ▸ hokj.len.mark_len
                have hwl_j : vsj.work_stk1.length = 2 * h.max_vars.toNat :=
                  hmv_j ▸ hokj.len.work_stk1_len
                have huj_bd : uj.toNat ≤ h.cur_vars.toNat + 1 := by
                  rw [huj_eq]
                  exact Nat.le_trans (Nat.succ_le_succ (flIdxs_length_le _ _ _)) (by omega)
                have hm3_aml := flRsnBox_to_aml hm3
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hj_lt : j.toNat < rsz.toNat := by
                        have : j.toNat < (vs1.arena[((rsn32.setWidth 64 + 2#64) *
                            4#64).toNat / 4]'(by rw [hr2_div4]; exact hr2_lt)).toNat := by
                          assumption
                        simpa only [hrsz_get] using this
                      have hj_csz : j.toNat < arenaClauseSize vs.arena
                          (vs.reason[lit'.toNat / 2]?.getD 0xFFFFFFFF#32).toNat :=
                        hrsz_eq ▸ hj_lt
                      obtain ⟨hot_ar, hot_ll, hot_get, hot_mem⟩ :=
                        fl_arena_clause_lit hpre.lengths hokj.len har_j hrsn_eq hrsn_bd hj_csz
                      have ha_to : (rsn32.setWidth 64 + 3#64 + j.setWidth 64).toNat =
                          rsn32.toNat + 3 + j.toNat := by
                        have hj64 : (j.setWidth 64).toNat = j.toNat := by
                          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
                        rw [BitVec.toNat_add, hr3_to, hj64, Nat.mod_eq_of_lt (by omega)]
                      have ha_mod4 : ((rsn32.setWidth 64 + 3#64 + j.setWidth 64) *
                          4#64).toNat % 4 = 0 :=
                        fl_bv64_mul4_mod4 (by rw [ha_to]; omega)
                      have ha_div4 : ((rsn32.setWidth 64 + 3#64 + j.setWidth 64) *
                          4#64).toNat / 4 =
                          (rsn32.setWidth 64 + 3#64 + j.setWidth 64).toNat :=
                        bv64_mul4_div4_mul (by rw [ha_to]; omega)
                      let ot32 := vsj.arena[(rsn32.setWidth 64 + 3#64 +
                        j.setWidth 64).toNat]'hot_ar
                      have hot_ar_get :
                          vsj.arena[((rsn32.setWidth 64 + 3#64 + j.setWidth 64) *
                            4#64).toNat / 4]'(by rw [ha_div4]; exact hot_ar) = ot32 := by
                        simp only [ha_div4, ot32]
                      have hot_lt : ot32.toNat < 2 * h.cur_vars.toNat :=
                        hw0.arena.lits_lt _ href hng _ hot_mem
                      have hot_ll' : j.toNat < (arenaClauseLits vs.arena rsn32.toNat).length := by
                        rw [hrsn_eq]; exact hot_ll
                      have hot_get' :
                          (arenaClauseLits vs.arena rsn32.toNat)[j.toNat]'hot_ll' = ot32.toNat := by
                        simpa only [hrsn_eq] using hot_get
                      have hj1_to : (j + 1).toNat = j.toNat + 1 := bv32_add1_toNat hj_lt rsz.isLt
                      dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i64, .bool, .bool])
                            (fun (uj', _, _, ()) m4 => ∃ hj' vsj',
                              FailedStateOk h hj' vs vsj' cut ∧ vsj'.tmp_lits = vs1.tmp_lits ∧
                              (∀ l ∈ flLits vs1.mark vs.trail t'.toNat,
                                l ∈ flLits vsj'.mark vs.trail t'.toNat) ∧
                              uj'.toNat = (flIdxs vsj'.mark vs.trail t'.toNat).length + 1 ∧
                              (∀ q ∈ (arenaClauseLits vs.arena rsn32.toNat).take (j.toNat + 1),
                                q = lit'.toNat ∨
                                (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
                                q ∈ flLits vsj'.mark vs.trail t'.toNat) ∧
                              FlRsnBox hp h hj' ext vsj' F R m4)
                            (fun _ (uj', _, _, ()) m4 ⟨hj', vsj', hokj', htmpj', hpresj', huj',
                                hcovj1, hm4⟩ => by
                              clear hm3 hm3_aml
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic => omega
                                ftactic =>
                                  exact ⟨hj', vsj', by omega, hokj', htmpj', huj', hpresj',
                                    by simpa only [hj1_to] using hcovj1, hm4⟩)
                            (fun _ _ => by
                              simp only [hot_ar_get]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact ⟨hj, vsj, hokj, htmpj, fun _ hd => by simp at hd, hm3⟩
                                · ftactic =>
                                    rename_i hc
                                    have hlshr : (ot32 >>> (1 : BitVec 32)).toNat =
                                        ot32.toNat / 2 := fl_bv32_lshr1 ot32
                                    change h.cur_vars.toNat ≤
                                      (ot32 >>> (1 : BitVec 32)).toNat % 2 ^ 64 at hc
                                    rw [hlshr, Nat.mod_eq_of_lt (by omega)] at hc; omega
                                · ftactic =>
                                    have hot_ne : ot32.toNat ≠ lit'.toNat := fun he =>
                                      (by assumption : ot32 ≠ lit') (BitVec.eq_of_toNat_eq he)
                                    have hot_src := (hall ot32.toNat hot_mem).resolve_left hot_ne
                                    have hot_zero : (vs.level[ot32.toNat / 2]?.getD 0#32).toNat =
                                        0 → vs.values[ot32.toNat]?.getD 0#8 = 0xFF#8 := fun _ =>
                                      hot_src.elim (fun h => h.2) fun ⟨m, hm, heq⟩ =>
                                        (hw0.vals_neg_iff _ hot_lt).mpr
                                          (by rw [← heq]; exact hw0.trail_vals_true m (by omega))
                                    have ha_mod : (rsn32.toNat + 3 + j.toNat) % 2 ^ 64 =
                                        (rsn32.setWidth 64 + 3#64 + j.setWidth 64).toNat := by
                                      rw [ha_to]; omega
                                    have hov_lt := Nat.div_lt_of_lt_mul hot_lt
                                    have hov_to : (ot32 >>> (1 : BitVec 32)).toNat =
                                        ot32.toNat / 2 := fl_bv32_lshr1 ot32
                                    have hov_lvl : ot32.toNat / 2 < vsj.level.length := by omega
                                    have hov_mrk : ot32.toNat / 2 < vsj.mark.length := by omega
                                    have hov_addr := fl_bv32_zext64_mul4 (ot32 >>> (1 : BitVec 32))
                                    refine wp_join_group (ts := [i64])
                                      (fun (uj', ()) m4 => ∃ hj' vsj',
                                        FailedStateOk h hj' vs vsj' cut ∧
                                        vsj'.tmp_lits = vs1.tmp_lits ∧
                                        (∀ l ∈ flLits vs1.mark vs.trail t'.toNat,
                                          l ∈ flLits vsj'.mark vs.trail t'.toNat) ∧
                                        uj'.toNat =
                                          (flIdxs vsj'.mark vs.trail t'.toNat).length + 1 ∧
                                        (∀ q ∈ (arenaClauseLits vs.arena rsn32.toNat).take
                                            (j.toNat + 1),
                                          q = lit'.toNat ∨
                                          (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
                                          q ∈ flLits vsj'.mark vs.trail t'.toNat) ∧
                                        FlRsnBox hp h hj' ext vsj' F R m4)
                                      (fun _ (uj', ()) m4 hst => by
                                        clear hm3 hm3_aml
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact hst)
                                      (fun _ _ => by
                                        clear hm3_aml
                                        have hm3_p := flRsnBox_to_push hm3
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              clear hm3
                                              rename_i hclv _ pk_m hpm _ _
                                              have hlvl_pos :
                                                  0 < (vs.level[ot32.toNat / 2]?.getD 0#32).toNat :=
                                                by
                                                  simp only [ha_mod] at hclv
                                                  change 0 < (vsj.level[(ot32 >>>
                                                    (1 : BitVec 32)).toNat]'(by
                                                    rw [hov_to]; exact hov_lvl)).toNat at hclv
                                                  rw [← hlvl_j, List.getElem?_eq_getElem hov_lvl,
                                                    Option.getD_some]
                                                  simpa only [hov_to] using hclv
                                              obtain ⟨m_ot, hm_ot_lt, hm_ot_eq⟩ :=
                                                hot_src.elim (fun h => by omega) id
                                              have hmrk0 :
                                                  vsj.mark[ot32.toNat / 2]?.getD 0#8 = 0#8 := by
                                                have hcmk : BitVec.setWidth 32
                                                    (vsj.mark[(vsj.arena[(rsn32.toNat + 3 +
                                                      j.toNat) % 2 ^ 64]'(by
                                                      rw [ha_mod]; exact hot_ar) >>>
                                                      (1 : BitVec 32)).toNat]'(by
                                                      simp only [ha_mod]; rw [hov_to]
                                                      exact hov_mrk)) = 0#32 := by assumption
                                                simp only [ha_mod] at hcmk
                                                change BitVec.setWidth 32 (vsj.mark[(ot32 >>>
                                                  (1 : BitVec 32)).toNat]'(by
                                                  rw [hov_to]; exact hov_mrk)) = 0#32 at hcmk
                                                rw [List.getElem?_eq_getElem hov_mrk,
                                                  Option.getD_some]
                                                exact (bv8_zext32_eq0_iff _).mp
                                                  (by simpa only [hov_to] using hcmk)
                                              have hmcl_lt :
                                                  hj.min_clr_len.toNat < h.cur_vars.toNat :=
                                                (fl_push_step hw0 hcl1 hokj (by omega) hot_lt
                                                  hmrk0 hlvl_pos ⟨m_ot, hm_ot_lt, hm_ot_eq⟩
                                                  ⟨m_ot, by omega, hm_ot_eq⟩).1
                                              have hmcl_ws :
                                                  hj.min_clr_len.toNat < vsj.work_stk1.length := by
                                                omega
                                              have hmcl_mod4 :
                                                  (hj.min_clr_len * 4#64).toNat % 4 = 0 :=
                                                fl_bv64_mul4_mod4 (by omega)
                                              have hmcl_div4 :
                                                  (hj.min_clr_len * 4#64).toNat / 4 =
                                                    hj.min_clr_len.toNat :=
                                                bv64_mul4_div4_mul (by omega)
                                              refine wp_join_group (ts := [])
                                                (fun () m4 => ∃ hj' vsj',
                                                  FailedStateOk h hj' vs vsj' cut ∧
                                                  vsj'.tmp_lits = vs1.tmp_lits ∧
                                                  (∀ l ∈ flLits vs1.mark vs.trail t'.toNat,
                                                    l ∈ flLits vsj'.mark vs.trail t'.toNat) ∧
                                                  (uj + 1).toNat =
                                                    (flIdxs vsj'.mark vs.trail
                                                      t'.toNat).length + 1 ∧
                                                  (∀ q ∈ (arenaClauseLits vs.arena
                                                      rsn32.toNat).take (j.toNat + 1),
                                                    q = lit'.toNat ∨
                                                    (cnfOfClauses F_cur).EntailsClause
                                                      (cnfClause [q ^^^ 1]) ∨
                                                    q ∈ flLits vsj'.mark vs.trail t'.toNat) ∧
                                                  FlRsnBox hp h hj' ext vsj' F R m4)
                                                (fun _ ⟨⟩ m4 hst => by
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => exact hst)
                                                (fun _ _ => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      rename_i pk_w hpw _ _ m4 hm4
                                                      have hpm1 : pk_m =
                                                          vsj.mark.set (ot32.toNat / 2) 1#8 := by
                                                        rw [hpm]; congr 1
                                                      have hpw1 : pk_w = vsj.work_stk1.set
                                                          hj.min_clr_len.toNat (ot32 >>> 1) := by
                                                        rw [hpw, hmcl_div4]
                                                      rw [hpm1, hpw1] at hm4
                                                      obtain ⟨hok2, hlen2, hpres2, hot_in,
                                                          hm4'⟩ :=
                                                        fl_rsn_lit_step (hp := hp) (ext := ext)
                                                          (R := R) (m := m4) hF hw0 hcl1 hokj
                                                          (by omega) hot_lt hmrk0 hlvl_pos
                                                          ⟨m_ot, hm_ot_lt, hm_ot_eq⟩
                                                          ⟨m_ot, by omega, hm_ot_eq⟩
                                                          (by framecalc)
                                                      have hpres_all := fun l hl =>
                                                        hpres2 l (hpresj l hl)
                                                      have hcovj2 := fun q hq =>
                                                        (hcovj q hq).elim Or.inl fun h =>
                                                          Or.inr (h.elim Or.inl fun hm =>
                                                            Or.inr (hpres2 q hm))
                                                      have hcov2 := fl_take_succ_list _
                                                        hot_ll' _ hcovj2 (by
                                                          rw [hot_get']
                                                          exact hot_in.elim
                                                            (fun h0 => Or.inr (Or.inl h0))
                                                            (fun hm => Or.inr (Or.inr hm)))
                                                      have huj1 : (uj + 1).toNat =
                                                          uj.toNat + 1 := by
                                                        have : (1 : BitVec 64).toNat = 1 := rfl
                                                        bv_omega
                                                      exact ⟨_, _, hok2, htmpj, hpres_all,
                                                        by rw [huj1, huj_eq, hlen2],
                                                        hcov2, hm4'⟩)
                                          · ftactic =>
                                              have hmrk_nz :
                                                  vsj.mark[ot32.toNat / 2]?.getD 0#8 ≠ 0#8 := by
                                                have hcmk : BitVec.setWidth 32
                                                    (vsj.mark[(vsj.arena[(rsn32.toNat + 3 +
                                                      j.toNat) % 2 ^ 64]'(by
                                                      rw [ha_mod]; exact hot_ar) >>>
                                                      (1 : BitVec 32)).toNat]'(by
                                                      simp only [ha_mod]; rw [hov_to]
                                                      exact hov_mrk)) ≠ 0#32 := by assumption
                                                simp only [ha_mod] at hcmk
                                                change BitVec.setWidth 32 (vsj.mark[(ot32 >>>
                                                  (1 : BitVec 32)).toNat]'(by
                                                  rw [hov_to]; exact hov_mrk)) ≠ 0#32 at hcmk
                                                rw [List.getElem?_eq_getElem hov_mrk,
                                                  Option.getD_some]
                                                intro hz
                                                exact hcmk (by simp only [hov_to, hz]; rfl)
                                              have hot_in := fl_mark_lit_skip (mrk := vsj.mark)
                                                (t := t'.toNat) (q := ot32.toNat) hw0 hcl1
                                                (by omega) hot_lt hot_zero
                                                (fun _ =>
                                                  let ⟨m_ot, hm_ot_lt, hm_ot_eq⟩ :=
                                                    hot_src.elim (fun h => by omega) id
                                                  ⟨hmrk_nz, m_ot, hm_ot_lt, hm_ot_eq⟩)
                                              have hcov2 := fl_take_succ_list _ hot_ll' _ hcovj
                                                (hot_get' ▸ hot_in.elim
                                                  (fun h0 => Or.inr (Or.inl h0))
                                                  (fun hm => Or.inr (Or.inr hm)))
                                              exact ⟨hj, vsj, hokj, htmpj, hpresj, huj_eq,
                                                hcov2, hm3⟩
                                          · ftactic =>
                                              have hlvl0 :
                                                  (vs.level[ot32.toNat / 2]?.getD 0#32).toNat =
                                                    0 := by
                                                have hclv : ¬ 0 < (vsj.level[(vsj.arena[(rsn32.toNat
                                                    + 3 + j.toNat) % 2 ^ 64]'(by
                                                    rw [ha_mod]; exact hot_ar) >>>
                                                    (1 : BitVec 32)).toNat]'(by
                                                    simp only [ha_mod]; rw [hov_to]
                                                    exact hov_lvl)).toNat := by assumption
                                                simp only [ha_mod] at hclv
                                                change ¬ 0 < (vsj.level[(ot32 >>>
                                                  (1 : BitVec 32)).toNat]'(by
                                                  rw [hov_to]; exact hov_lvl)).toNat at hclv
                                                rw [← hlvl_j, List.getElem?_eq_getElem hov_lvl,
                                                  Option.getD_some]
                                                simp only [hov_to] at hclv; omega
                                              have hot_in := fl_mark_lit_skip (mrk := vsj.mark)
                                                (t := t'.toNat) (q := ot32.toNat) hw0 hcl1
                                                (by omega) hot_lt hot_zero (fun hp => by omega)
                                              have hcov2 := fl_take_succ_list _ hot_ll' _ hcovj
                                                (hot_get' ▸ hot_in.elim
                                                  (fun h0 => Or.inr (Or.inl h0))
                                                  (fun hm => Or.inr (Or.inr hm)))
                                              exact ⟨hj, vsj, hokj, htmpj, hpresj, huj_eq,
                                                hcov2, hm3⟩)
                                · ftactic =>
                                    have hot_eq : ot32.toNat = lit'.toNat :=
                                      congrArg BitVec.toNat (by assumption : ot32 = lit')
                                    have hcov2 := fl_take_succ_list _ hot_ll' _ hcovj
                                      (hot_get' ▸ Or.inl hot_eq)
                                    exact ⟨hj, vsj, hokj, htmpj, hpresj, huj_eq, hcov2, hm3⟩)
                  · ftactic =>
                      have hj_nge : ¬ j.toNat < rsz.toNat := by
                        have : ¬ j.toNat < (vs1.arena[((rsn32.setWidth 64 + 2#64) *
                            4#64).toNat / 4]'(by rw [hr2_div4]; exact hr2_lt)).toNat := by
                          assumption
                        simpa only [hrsz_get] using this
                      have hj_eq : j.toNat = rsz.toNat := by omega
                      have htake_all : (arenaClauseLits vs.arena rsn32.toNat).take j.toNat =
                          arenaClauseLits vs.arena rsn32.toNat := by
                        rw [hj_eq, hrsz_eq, hrsn_eq, ← hlits_len]; exact List.take_length
                      rw [htake_all] at hcovj
                      have hent_cl := hw0.arena.entails _ href hng
                      rw [← hrsn_eq] at hent_cl
                      have hent_j := fl_resolve_step hmrk_t'_trl hact_t' hpresj hent_cl
                        (by simpa only [htrl_t'] using hcovj)
                      exact ⟨hj, vsj, hokj, htmpj, fun _ _ => ⟨huj_eq, hent_j⟩, hm3⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
