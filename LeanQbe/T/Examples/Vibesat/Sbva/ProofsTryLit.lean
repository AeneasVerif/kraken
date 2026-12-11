/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Ref
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitWp
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `vibesat_sbva_try_literal` FrameCalc WP Soundness Proof (`Vibesat.Sbva.ProofsTryLit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Sbva.ProofsTryLit

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Vibesat.Sbva.Src LeanQbe.T.Examples.Vibesat.Sbva.Spec
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

section
open LeanQbe.T.Examples.Kissat.Proofs.Factor

private c0_subexpr_slice! sbvaRow0LoopSub from vibesat_sbva_try_literal_body at
  [to_jnz 3, jnzF, body 0, to_jnz, jnzF, to_group] cut [raw kAfter at [body 0, body 0]]
private c0_subexpr_slice! sbvaLargeScanSub from vibesat_sbva_try_literal_body at
  [to_jnz 3, jnzF, body 0, to_jnz, jnzF, to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
  cut [raw kExit at [body 0]]
private c0_subexpr! sbvaStepLoopSub from vibesat_sbva_try_literal_body at
  [to_jnz 3, jnzF, body 0, to_jnz, jnzF, to_group, body 0, body 0, body 0, to_jnz, jnzF, to_group]
private c0_subexpr! sbvaPickPostSub from sbvaStepLoopSub at
  [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_call "kissat_factor_pick_candidate", callSkip]
private c0_subexpr! sbvaAfterFilterSub from sbvaPickPostSub at
  [to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzF, to_call "kissat_factor_filter_row", callSkip]

private noncomputable def sbvaAfterFilterExpr := @sbvaAfterFilterSub
private noncomputable def sbvaPickPostExpr := @sbvaPickPostSub

private noncomputable def sbvaStepBodyExpr (hp : Val i64) (f0 : Val i32) (cap : Val i64)
    (sc : Val i32) (lmPtr scrPtr initLits elimBound : Val i64)
    (Js Js_1 : Tup Cont [[i32, i32, i32, i32, i64]])
    (bump_bv step cur_qn best_k : Val i32) (best_red : Val i64) (row_off : Val i32) :
    Expr Val Cont [Ty.bool] :=
  Expr.call (as := [i64, i32, i32, i64]) (bs := [i32]) "vibesat_sbva_scan_candidates"
    (Arg.var hp, Arg.var row_off, Arg.var cur_qn, Arg.var initLits, ()) fun p_71 =>
  Expr.call (as := [i64, i32, i32]) (bs := [i32]) "kissat_factor_pick_candidate"
    (Arg.var hp, Arg.var p_71.fst, Arg.var f0, ()) fun p_72 =>
  sbvaPickPostExpr hp cap sc lmPtr scrPtr elimBound Js Js_1 bump_bv step cur_qn best_k best_red
    row_off p_72.fst

private theorem sb_set4_props {sb0 pk1 pk2 pk3 pk4 : List (BitVec 32)} {cap i0 i1 i2 i3 : Nat}
    {v0 v1 v2 v3 : BitVec 32} (h0 : sb0.length = cap) (hl1 : pk1.length = sb0.length)
    (he1 : pk1 = sb0.set i0 v0) (he2 : pk2 = pk1.set i1 v1)
    (he3 : pk3 = pk2.set i2 v2) (he4 : pk4 = pk3.set i3 v3)
    (hlt : i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < cap) :
    pk4.length = cap ∧ pk4[i0]? = some v0 ∧ pk4[i1]? = some v1 ∧ pk4[i2]? = some v2 ∧
      pk4[i3]? = some v3 ∧
      ∀ idx, idx ≠ i0 → idx ≠ i1 → idx ≠ i2 → idx ≠ i3 → pk4[idx]? = sb0[idx]? := by
  have _ := hl1; subst he1 he2 he3 he4
  refine ⟨by simp [h0], ?_, ?_, ?_, ?_, fun idx n0 n1 n2 n3 => ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [h0]; omega)]
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [h0]; omega)]
  · rw [List.getElem?_set_self (by simp [h0]; omega)]
  · rw [List.getElem?_set_ne n3.symm, List.getElem?_set_ne n2.symm,
      List.getElem?_set_ne n1.symm, List.getElem?_set_ne n0.symm]

private theorem clear_rest_congr_lm (h : FullHdr) (vs : ArrVals) (lm : List (BitVec 8)) :
    ArrSet h tryLitClearRest (vs.set .lit_mark lm) = ArrSet h tryLitClearRest vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | exact absurd ha (by decide) | simp only [arrset_simp]

private theorem clear_rest_congr_sb (h : FullHdr) (vs : ArrVals) (sb : List (BitVec 32)) :
    ArrSet h tryLitClearRest (vs.set .scratch_buf sb) = ArrSet h tryLitClearRest vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | exact absurd ha (by decide) | simp only [arrset_simp]

private theorem clear_rest_congr_both (h : FullHdr) (vs : ArrVals) (lm : List (BitVec 8))
    (sb : List (BitVec 32)) :
    ArrSet h tryLitClearRest ((vs.set .scratch_buf sb).set .lit_mark lm) =
      ArrSet h tryLitClearRest vs :=
  (clear_rest_congr_lm h _ lm).trans (clear_rest_congr_sb h vs sb)

private theorem sbvaLargeScan_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {valPtr arPtr : BitVec 64} {values : List (BitVec 8)} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {f0 cr csz : BitVec 32}
    {kExit : Tup Val [i32, Ty.bool, Ty.bool] → Expr Val Cont [Ty.bool]}
    (hcr : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hlits : ∀ k (_ : k < csz.toNat), (ar[cr.toNat + 3 + k]'(by omega)).toNat < values.length)
    (hm : (array (t := i8) valPtr values ⋆ array (t := i32) arPtr ar ⋆ R) m)
    (hk : ∀ (j : BitVec 32) (has_f0 sat : Bool),
      (sat = false → has_f0 = true → ∃ k < csz.toNat, ar[cr.toNat + 3 + k]? = some f0) →
      wp Γ Q X (kExit (j, has_f0, sat, ())) m) :
    wp Γ Q X (sbvaLargeScanSub f0 valPtr arPtr cr csz kExit) m := by
  dsimp only [sbvaLargeScanSub, cLet, cLd]
  apply wp_while_break_state (α := BitVec 32 × Bool) (β := BitVec 32 × Bool × Bool)
    (fun (j, hf, sat) => (j, hf, sat, ()))
    (fun (_, hf, sat) m' => m' = m ∧
      (sat = false → hf = true → ∃ k < csz.toNat, ar[cr.toNat + 3 + k]? = some f0))
    (fun (j, hf) => (j, hf, ())) (fun (j, _) => csz.toNat - j.toNat)
    (fun (j, hf) m' => m' = m ∧ j.toNat ≤ csz.toNat ∧
      (hf = true → ∃ k < j.toNat, ar[cr.toNat + 3 + k]? = some f0))
  · rintro B ⟨j, hf, sat⟩ _ ⟨rfl, hpost⟩; exact hk j hf sat hpost
  · rintro B L ⟨j, hf⟩ m' hB hL ⟨rfl, hj_le, hhf⟩
    rw [Blocks.get_here]; dsimp only; have _ := cr.isLt; have _ := csz.isLt; have _ := j.isLt
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < csz.toNat := hc
          have hadd2 : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 j).toNat =
              cr.toNat + 3 + j.toNat := by
            have h1 : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
              rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp; omega
            rw [BitVec.toNat_add, h1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          have hmul : ((BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 j) * 4#64).toNat =
              4 * (cr.toNat + 3 + j.toNat) := by rw [BitVec.toNat_mul, hadd2]; simp; omega
          have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          have hlit_j : (BitVec.setWidth 64
              (ar[cr.toNat + j.toNat + 3]'(by omega))).toNat < values.length := by
            have h2 := Nat.lt_trans (ar[cr.toNat + j.toNat + 3]'(by omega)).isLt
              (by decide : 2 ^ 32 < 2 ^ 64)
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h2]
            simpa [Nat.add_right_comm] using hlits j.toNat hj_lt
          sym =>
            fsteps_nogrp
            · ftactic => exact hB (j, hf, true) m' ⟨rfl, fun h => Bool.noConfusion h⟩
            · ftactic =>
                apply wp_join_state (α := Bool) (fun nhf => (nhf, ()))
                  (fun nhf m'' => m'' = m' ∧
                    (nhf = true → ∃ k < j.toNat + 1, ar[cr.toNat + 3 + k]? = some f0))
                · rintro J2 nhf m'' ⟨hm'', hnhf⟩; rw [Blocks.get_here]; dsimp only
                  sym => fsteps_nogrp; · ftactic =>
                    exact hL (j + 1#32, nhf) m'' (by dsimp; omega)
                      ⟨hm'', by rw [hj1]; exact hj_lt, by rw [hj1]; exact hnhf⟩
                · intro J2 _; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ⟨rfl, fun _ => ⟨j.toNat, by omega, by
                          rw [List.getElem?_eq_getElem (by omega)]
                          congr 1; simpa only [Nat.add_right_comm] using hc⟩⟩
                    · ftactic =>
                        exact ⟨rfl, fun hhf' =>
                          let ⟨k, hk_lt, hk_eq⟩ := hhf hhf'; ⟨k, by omega, hk_eq⟩⟩
      · ftactic =>
          have hj_eq : j = csz := BitVec.eq_of_toNat_eq (Nat.le_antisymm hj_le (by omega))
          subst hj_eq; exact hB (j, hf, false) m' ⟨rfl, fun _ => hhf⟩
  · intro _ _ _ hL; exact hL (0#32, false) m ⟨rfl, Nat.zero_le _, fun h => Bool.noConfusion h⟩

private theorem sbvaRow0Loop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {valPtr arPtr stkPtr scrPtr off0 sz0 : BitVec 64}
    {hdr_sz row0_max f0 : BitVec 32} {sc : Nat}
    {kAfter : Tup Val [i64, i32, i64] → Expr Val Cont [Ty.bool]}
    (hhdr : hdr_sz.toNat = 4 * sc) (hscr : 4 * sc + row0_max.toNat ≤ vs.scratch_buf.length)
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorTryLitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs) (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hoff_sz : off0.toNat + sz0.toNat ≤ vs.watch_stk.length)
    (hws : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
      vs.arena vs.watch_stk f0.toNat off0.toNat sz0.toNat)
    (hm : (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
      array (t := i32) stkPtr vs.watch_stk ⋆ array (t := i32) scrPtr vs.scratch_buf ⋆ R) m)
    (hk : ∀ (wi : BitVec 64) (r0n : BitVec 32) (fticks : BitVec 64) (sb : List (BitVec 32))
        (m' : Mem 64),
      r0n.toNat ≤ row0_max.toNat → sb.length = vs.scratch_buf.length →
      TryLitRow0Inv F_cur h (vs.set .scratch_buf sb) f0.toNat sc r0n.toNat →
      (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
        array (t := i32) stkPtr vs.watch_stk ⋆ array (t := i32) scrPtr sb ⋆ R) m' →
      wp Γ Q X (kAfter (wi, r0n, fticks, ())) m') :
    wp Γ Q X (sbvaRow0LoopSub f0 valPtr stkPtr arPtr scrPtr hdr_sz row0_max off0 sz0 kAfter) m := by
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hmv_lt := hb.max_vars_lt; have hcv_le := hb.cur_vars_le; have hal_le := hb.arena_len_le
  have hac_lt := hb.arena_cap_lt; have hsc_lt := hb.scratch_cap_lt; have hwc_lt := hb.wcap_lt
  unfold dimacsBound at hmv_lt hac_lt hwc_lt hsc_lt; dsimp only [sbvaRow0LoopSub, cLet, cLd, cSt]
  apply wp_while_state (α := BitVec 64 × BitVec 32 × BitVec 64 × List (BitVec 32))
    (fun (wi, r0n, fticks, _) => (wi, r0n, fticks, ())) (fun (wi, _, _, _) => sz0.toNat - wi.toNat)
    (fun (wi, r0n, _, sb) m' => wi.toNat ≤ sz0.toNat ∧ r0n.toNat ≤ row0_max.toNat ∧
      sb.length = vs.scratch_buf.length ∧
      FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk f0.toNat
        (off0.toNat + wi.toNat) (sz0.toNat - wi.toNat) ∧
      TryLitRow0Inv F_cur h (vs.set .scratch_buf sb) f0.toNat sc r0n.toNat ∧
      (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
        array (t := i32) stkPtr vs.watch_stk ⋆ array (t := i32) scrPtr sb ⋆ R) m')
  · intro J hJ; sym => fsteps_nogrp; · ftactic =>
      exact hJ (0#64, 0#32, 0#64, vs.scratch_buf) m ⟨Nat.zero_le _, Nat.zero_le _, rfl,
        by simpa only [BitVec.toNat_zero, Nat.add_zero, Nat.sub_zero] using hws,
        tryLitRow0Inv_zero, hm⟩
  · rintro J ⟨wi, r0n, fticks, sb⟩ m' ⟨hwi_le, hr0n_le, hsb, hws_wi, hinv, hm'⟩ hrec
    rw [Blocks.get_here]; apply wp_join0 (fun m'' => m'' = m')
    · intro _ m'' hm_eq; subst hm_eq; rw [Blocks.get_here]
      exact hk wi r0n fticks sb m'' hr0n_le hsb hinv hm'
    · intro J1 _; sym =>
        fsteps_nogrp
        · ftactic =>
            have hr0n_lt : r0n.toNat < row0_max.toNat := hc
            have hwi_lt : wi.toNat < sz0.toNat := by assumption
            have hoff_wi : (off0 + wi).toNat = off0.toNat + wi.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have hstk_idx : (off0 + wi).toNat < vs.watch_stk.length := by rw [hoff_wi]; omega
            have hwi1 : (wi + 1#64).toNat = wi.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by have := sz0.isLt; omega)]
            have h_idx_sb : (BitVec.setWidth 64 (hdr_sz + r0n)).toNat = 4 * sc + r0n.toNat := by
              rw [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), hhdr,
                Nat.mod_eq_of_lt (by omega)]
            have hr0n1 : (r0n + 1#32).toNat = r0n.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by have := row0_max.isLt; omega)]
            let w0 := vs.watch_stk[(off0 + wi).toNat]'hstk_idx
            have hw0_get : vs.watch_stk[off0.toNat + wi.toNat]? = some w0 := by
              rw [List.getElem?_eq_getElem (by omega)]; congr 1; simp only [w0, hoff_wi]
            let RPost : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun (r0n', sb') m'' =>
              r0n'.toNat ≤ row0_max.toNat ∧ sb'.length = vs.scratch_buf.length ∧
              TryLitRow0Inv F_cur h (vs.set .scratch_buf sb') f0.toNat sc r0n'.toNat ∧
              (array (t := i8) valPtr vs.values ⋆ array (t := i32) arPtr vs.arena ⋆
                array (t := i32) stkPtr vs.watch_stk ⋆ array (t := i32) scrPtr sb' ⋆ R) m''
            have hnoop : RPost (r0n, sb) m' := ⟨hr0n_le, hsb, hinv, hm'⟩
            apply wp_join_state (α := BitVec 32 × List (BitVec 32))
              (fun (r0n', _) => (r0n', ())) RPost
            · rintro J2 ⟨r0n', sb'⟩ m'' ⟨hr0n', hsb', hinv', hm''⟩
              rw [Blocks.get_here]; sym => fsteps_nogrp; · ftactic =>
                exact hrec (wi + 1#64, r0n', fticks + 1#64, sb') m''
                  (by dsimp; rw [Nat.mod_eq_of_lt (by have := sz0.isLt; omega)]; omega)
                  ⟨by rw [hwi1]; exact hwi_lt, hr0n', hsb', by
                    have hnext := if hb0 : w0 &&& 2147483648#32 = 0#32
                      then (tryLit_rowEntry_occ hws_wi (by omega) hw0_get hb0).2.2
                      else (tryLit_rowEntry_bin hws_wi (by omega) hw0_get hb0).2.2
                    simpa only [hwi1, Nat.add_assoc, Nat.sub_sub] using hnext, hinv', hm''⟩
            · intro J2 hJ2; sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbin : w0 &&& 2147483648#32 ≠ 0#32 := by simpa [w0, hoff_wi] using hc
                    have hbin_ok := tryLit_rowEntry_bin hws_wi (by omega) hw0_get hbin
                    sym => fsteps_nogrp; · ftactic =>
                      have hpush := tryLitRow0Inv_push (vs := vs.set .scratch_buf sb) (sc := sc)
                        (r0n := r0n.toNat) (w := w0) (by simp [arrset_simp, hsb, hsb_len])
                        (by omega) hinv hbin_ok.2.1
                      exact hJ2 (r0n + 1#32, sb.set (4 * sc + r0n.toNat) w0) _
                        ⟨by rw [hr0n1]; exact hr0n_lt, by simp [hsb],
                          by rw [hr0n1]; simpa [arrset_simp] using hpush, by
                            rename_i pk_sb hpk_eq _ hm''
                            rw [hpk_eq] at hm''; simpa [hhdr, w0, hoff_wi, sep_assoc] using hm''⟩
                · ftactic =>
                    have hocc : w0 &&& 2147483648#32 = 0#32 := by simpa [w0, hoff_wi] using hc
                    have hocc_ok := tryLit_rowEntry_occ hws_wi (by omega) hw0_get hocc
                    have href_wf := hw.arena.refs_wf w0.toNat hocc_ok.2.1
                    have hcr2_lt : w0.toNat + 2 < vs.arena.length := by omega
                    have hw0_al : w0.toNat < vs.arena.length := by omega
                    have hcsz_eq : arenaClauseSize vs.arena w0.toNat =
                        (vs.arena[w0.toNat + 2]'hcr2_lt).toNat := by
                      simp [arenaClauseSize, List.getElem?_eq_getElem hcr2_lt]
                    have hw0_add2 : (BitVec.setWidth 64 w0 + 2#64).toNat = w0.toNat + 2 := by
                      rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp; omega
                    sym => fsteps_nogrp; · ftactic =>
                      apply wp_join_state1 (α := BitVec 32 × List (BitVec 32)) (·.1) RPost
                      · rintro J3 ⟨r0n', sb'⟩ m'' hp; rw [Blocks.get_here]
                        sym => fsteps_nogrp; · ftactic => exact hJ2 (r0n', sb') m'' hp
                      · intro J3 hJ3; sym =>
                          fsteps_nogrp
                          · ftactic =>
                              let cfl := vs.arena[w0.toNat]'hw0_al
                              let csz := vs.arena[w0.toNat + 2]'hcr2_lt
                              have hcsz_le5 : csz.toNat ≤ 5 := by
                                simpa [csz, hw0_add2, w0, hoff_wi] using hc
                              have hw_al' : (vs.watch_stk[off0.toNat + wi.toNat]'(by omega)).toNat <
                                  vs.arena.length := by simpa [w0, hoff_wi] using hw0_al
                              have hfl_eq : cfl &&& (524288#32 ||| 4194304#32) = 0#32 := by
                                have hfl0 : (vs.arena[(vs.watch_stk[off0.toNat + wi.toNat]'(by
                                    omega)).toNat]'hw_al') &&& 4718592#32 = 0#32 := by assumption
                                simpa [cfl, w0, hoff_wi] using hfl0
                              have hcsz_ge3 : 3 ≤ csz.toNat := by
                                change 3 ≤ (vs.arena[w0.toNat + 2]'hcr2_lt).toNat
                                rw [← hcsz_eq]; exact href_wf.2.1
                              have hcr_bnd' : w0.toNat + 3 + csz.toNat ≤ vs.arena.length := by
                                have : w0.toNat + 3 + (vs.arena[w0.toNat + 2]'hcr2_lt).toNat ≤
                                    h.arena_len.toNat := by rw [← hcsz_eq]; omega
                                change w0.toNat + 3 +
                                  (vs.arena[w0.toNat + 2]'hcr2_lt).toNat ≤ _; omega
                              have hgarb_f : arenaClauseGarb vs.arena w0.toNat = false := by
                                simp [arenaClauseGarb, arenaHdr, List.getElem?_eq_getElem hw0_al]
                                exact tryLit_cfl_garb_false hfl_eq
                              have hlits_lt : ∀ k (_ : k < csz.toNat),
                                  (vs.arena[w0.toNat + 3 + k]'(by omega)).toNat <
                                    vs.values.length := fun k hk => by
                                have hmem : (vs.arena[w0.toNat + 3 + k]'(by omega)).toNat ∈
                                    arenaClauseLits vs.arena w0.toNat := by
                                  rw [arenaClauseLits]
                                  refine List.mem_map.mpr ⟨_, List.mem_iff_getElem.mpr
                                    ⟨k, by simp only [List.length_take, List.length_drop]
                                           have : k < arenaClauseSize vs.arena w0.toNat := by
                                             simpa [csz, hcsz_eq] using hk
                                           omega,
                                      by simp only [List.getElem_take, List.getElem_drop]⟩, rfl⟩
                                have := hw.arena.lits_lt w0.toNat hocc_ok.2.1 hgarb_f _ hmem; omega
                              refine sbvaLargeScan_wp (ar := vs.arena)
                                (by simpa only [csz, w0, hoff_wi] using hcr_bnd')
                                (by simpa only [csz, w0, hoff_wi] using hlits_lt)
                                (by simpa only [sep_assoc] using hm') ?_
                              intro j has_f0 sat hscan_post
                              apply wp_join_state1 (α := BitVec 32 × List (BitVec 32)) (·.1) RPost
                              · rintro J4 ⟨r0n', sb'⟩ m'' hp; rw [Blocks.get_here]
                                sym => fsteps_nogrp; · ftactic => exact hJ3 (r0n', sb') m'' hp
                              · intro J4 hJ4; sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hJ4 (r0n, sb) m' hnoop
                                  · ftactic =>
                                      have hf0_in := hscan_post (by assumption) (by simpa using hc)
                                      have hres := tryLit_large_entry_ok (cfl := cfl) (csz := csz)
                                        hw.arena hnod (by omega) hocc_ok.2.1 hocc
                                        (by simp [csz, List.getElem?_eq_getElem hcr2_lt])
                                        (by simp [cfl, List.getElem?_eq_getElem hw0_al])
                                        hfl_eq hcsz_ge3 hcsz_le5
                                        (let ⟨k, hk, hk_eq⟩ := hf0_in
                                         ⟨k, by simpa only [csz, w0, hoff_wi] using hk,
                                          by simp only [w0, hoff_wi, hk_eq]; rfl⟩)
                                      have hpush := tryLitRow0Inv_push
                                        (vs := vs.set .scratch_buf sb) (sc := sc)
                                        (r0n := r0n.toNat) (w := w0)
                                        (by simp [arrset_simp, hsb, hsb_len]) (by omega) hinv hres
                                      exact hJ4 (r0n + 1#32, sb.set (4 * sc + r0n.toNat) w0) _
                                        ⟨by rw [hr0n1]; exact hr0n_lt, by simp [hsb],
                                          by rw [hr0n1]; simpa [arrset_simp] using hpush, by
                                            rename_i pk_sb hpk_eq _ hm''; rw [hpk_eq] at hm''
                                            simpa [hhdr, w0, hoff_wi, sep_assoc] using hm''⟩
                                  · ftactic => exact hJ4 (r0n, sb) m' hnoop
                          · ftactic => exact hJ3 (r0n, sb) m' hnoop
                          · ftactic => exact hJ3 (r0n, sb) m' hnoop
        · ftactic => exact rfl
        · ftactic => exact rfl

private structure TryLitExitInv (F0 : CNF Nat) (F_cur : List (List Nat)) (h h_0 : FullHdr)
    (vs : ArrVals) (hp : BitVec 64) (sc : BitVec 32) (R : Mem 64 → Prop)
    (bump_bv step best_k : BitVec 32) (h_e : FullHdr) (vs_e : ArrVals) (m' : Mem 64) : Prop where
  is_ant : h_e = h.set_ant_sz h_e.ant_sz
  hb : FactorHdrBounds h_e
  hlen : ArrLensOk h_e factorTryLitArrs vs_e
  hw : FactorWitnessInv F0 F_cur h_e vs_e
  hnod : ArenaVarsNodup h_e.arena_len.toNat vs_e.arena
  hmrk : MrkZero h_e vs_e
  hdm : h_e.dense_mode ≠ 0#64
  hlv : h_e.cur_level = 0#64
  har_refs : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
    r ∈ arenaClauseRefs vs_e.arena h_e.arena_len.toNat
  hgu : vs_e.glue_used = vs.glue_used
  hlmp : h_e.lit_mark = h_0.lit_mark
  hscp : h_e.scratch_buf = h_0.scratch_buf
  hscc : h_e.scratch_cap = h_0.scratch_cap
  hstep1 : 1 ≤ step.toNat
  hstep_sc : step.toNat ≤ sc.toNat
  hblo : 4 * sc.toNat ≤ bump_bv.toNat
  hbhi : bump_bv.toNat ≤ h_e.scratch_cap.toNat
  hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat)
  hcl : TryLitClearInv h_e vs_e 0 step.toNat
  hmat : FactorBvaMatrixInv F_cur h_e vs_e step.toNat bump_bv.toNat
  hlay : FactorBvaLayout h_e vs_e step.toNat
  hm : (Eq (h_e.At hp) ⋆ ArrSet h_e factorTryLitArrs vs_e ⋆ R) m'

private theorem sbvaAfterFilter_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h h_0 h_s h_f : FullHdr} {vs vs_p : ArrVals}
    {R : Mem 64 → Prop} {m_p m_f : Mem 64} {hp elimBound best_red : BitVec 64}
    {sc bump_bv step cur_qn best_k max_new best_lit new_qn : BitVec 32} {sb_f : List (BitVec 32)}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_f : h_f = h_s.set_ant_sz h_f.ant_sz)
    (hInv_p : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_s vs_p m_p)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat) (hsc_le : sc.toNat ≤ 4096)
    (hstep_lt : step.toNat < sc.toNat) (hcnt_p : TryLitCountedInv h_s vs_p step.toNat)
    (hbest_lt : best_lit.toNat < 2 * h_s.cur_vars.toNat)
    (hbump2_le : bump_bv.toNat + 2 * max_new.toNat ≤ h_s.scratch_cap.toNat)
    (hpar_eq : (bump_bv + max_new).toNat = bump_bv.toNat + max_new.toNat)
    (hcur_qn_nat : (vs_p.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat =
      (vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32).toNat)
    (hcur_le : new_qn.toNat ≤ (vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32).toNat)
    (hsb_len : sb_f.length = h_s.scratch_cap.toNat) (hnqn_le : new_qn.toNat ≤ max_new.toNat)
    (hsb_pres : ∀ idx < h_s.scratch_cap.toNat,
      ¬(bump_bv.toNat ≤ idx ∧ idx < bump_bv.toNat + max_new.toNat) →
      ¬((bump_bv + max_new).toNat ≤ idx ∧ idx < (bump_bv + max_new).toNat + max_new.toNat) →
      sb_f[idx]? = vs_p.scratch_buf[idx]?)
    (hnm : ∀ nm < new_qn.toNat,
      have sc_n := factorStepsCap h_s.scratch_cap.toNat
      have pi := (sb_f[bump_bv.toNat + max_new.toNat + nm]?.getD 0#32).toNat
      have nw := sb_f[bump_bv.toNat + nm]?.getD 0#32
      pi < (vs_p.scratch_buf[2 * sc_n + (step.toNat - 1)]?.getD 0#32).toNat ∧
        ∃ res, (∀ x ∈ res, x < 2 * h_s.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
          FactorRowEntryOk F_cur h_s.cur_vars.toNat h_s.arena_len.toNat vs_p.arena
            (vs_p.scratch_buf[step.toNat - 1]?.getD 0#32).toNat
            (vs_p.scratch_buf[(vs_p.scratch_buf[sc_n + (step.toNat - 1)]?.getD
              0#32).toNat + pi]?.getD 0#32) res ∧
          FactorRowEntryOk F_cur h_s.cur_vars.toNat h_s.arena_len.toNat vs_p.arena
            best_lit.toNat nw res ∧
          (∀ t < step.toNat, (cnfOfClauses F_cur).EntailsClause
            (cnfClause ((vs_p.scratch_buf[t]?.getD 0#32).toNat :: res))) ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit.toNat :: res)))
    (hm_f : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs
      ((vs_p.set .lit_mark (vs_p.lit_mark.set best_lit.toNat 1#8)).set .scratch_buf sb_f) ⋆ R) m_f)
    (hJs : ∀ b s cq bk br h_x vs_x m',
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m' → Js (b, s, cq, bk, br, ()) m')
    (hJs1 : ∀ b s cq bk br h_x vs_x m', sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m' → Js_1 (b, s, cq, bk, br, ()) m') :
    wp Γ Q X (sbvaAfterFilterExpr sc h_s.lit_mark h_s.scratch_buf elimBound (Js, ()) (Js_1, ())
      bump_bv step best_k best_red best_lit (bump_bv + max_new) new_qn) m_f := by
  have _ := cur_qn
  rcases hInv_p with ⟨h_ant_s, hb_s, hlen_p, hw_p, hnod_p, hmrk_p, hdm_s, hlv_s, har_p, hgu_p,
    hlmp_s, hscp_s, hscc_s, hstep1, _, hblo, hbhi, hbk, _, hmat_p, hlay_p, _⟩
  unfold sbvaAfterFilterExpr
  let lm1 := vs_p.lit_mark.set best_lit.toNat 1#8
  let vs_f0 := vs_p.set .scratch_buf sb_f
  let vs_f := (vs_p.set .lit_mark lm1).set .scratch_buf sb_f
  have h_is_ant_f : h_f = h.set_ant_sz h_f.ant_sz := by rw [h_is_f, h_ant_s]; rfl
  have h_cfg_f : h_s.CfgEq h_f := by rw [h_is_f]; exact FullHdr.CfgEq.refl h_s
  have hb_f : FactorHdrBounds h_f := by rw [h_is_f]; exact { hb_s with }
  have hmv_sf : h_f.max_vars = h_s.max_vars := by rw [h_is_f]; rfl
  have hcv_sf : h_f.cur_vars = h_s.cur_vars := by rw [h_is_f]; rfl
  have hsc_sf : h_f.scratch_cap = h_s.scratch_cap := by rw [h_is_f]; rfl
  have hal_sf : h_f.arena_len = h_s.arena_len := by rw [h_is_f]; rfl
  have hlm_sf : h_s.lit_mark = h_f.lit_mark := by rw [h_is_f]; rfl
  have hsb_sf : h_s.scratch_buf = h_f.scratch_buf := by rw [h_is_f]; rfl
  have hlm_p_len : vs_p.lit_mark.length = 2 * h_s.max_vars.toNat := hlen_p .lit_mark (by decide)
  have hlm1_len : lm1.length = 2 * h_s.max_vars.toNat := by
    dsimp [lm1]; rw [List.length_set]; exact hlm_p_len
  have hlen_f : ArrLensOk h_f factorTryLitArrs vs_f := tryLit_arrLensOk_congr_hdr h_cfg_f
    (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hsb_len)
      (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlm1_len) hlen_p))
  have hw_f : FactorWitnessInv F0 F_cur h_f vs_f := by
    rw [h_is_f]
    exact tryLit_witnessInv_congr_ws hw_p hlv_s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hnod_f : ArenaVarsNodup h_f.arena_len.toNat vs_f.arena := by rw [hal_sf]; exact hnod_p
  have hmrk_f : MrkZero h_f vs_f := by rw [h_is_f]; exact tryLit_mrkZero_of_eq_arr rfl rfl hmrk_p
  have hdm_f : h_f.dense_mode ≠ 0#64 := by rw [h_is_f]; exact hdm_s
  have hlv_f : h_f.cur_level = 0#64 := by rw [h_is_f]; exact hlv_s
  have har_f : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_f.arena h_f.arena_len.toNat := by rw [hal_sf]; exact har_p
  have hlmp_f := hlm_sf.symm.trans hlmp_s; have hscp_f := hsb_sf.symm.trans hscp_s
  have hscc_f := hsc_sf.trans hscc_s
  have hsb_below : ∀ idx < bump_bv.toNat, sb_f[idx]? = vs_p.scratch_buf[idx]? := fun idx hi =>
    hsb_pres idx (by omega) (by omega) (by rw [hpar_eq]; omega)
  have hcnt_f0 : TryLitCountedInv h_f vs_f0 step.toNat :=
    tryLitCountedInv_congr_scan hcv_sf hmv_sf (fun r _ => hsb_below r (by omega)) rfl hcnt_p
  have ⟨hmat_p', hlay_p'⟩ := tryLit_bvaMatrix_preserve_ge hmat_p hlay_p hsb_below
  have hmat_f := tryLit_bvaMatrix_congr hsc_sf hcv_sf hal_sf rfl rfl hmat_p'
  have hlay_f := tryLit_bvaLayout_congr hsc_sf rfl hlay_p'
  have hsc_s : factorStepsCap h_s.scratch_cap.toNat = sc.toNat := by rw [hscc_s, ← hsc_def]
  have hmv_lt := hb_f.max_vars_lt; have hsc_lt := hb_f.scratch_cap_lt
  unfold dimacsBound at hmv_lt hsc_lt
  have hlm_f_len : vs_f.lit_mark.length = 2 * h_f.max_vars.toNat := hlen_f .lit_mark (by decide)
  have h_bl_lm : best_lit.toNat < lm1.length := by
    rw [hlm1_len]; have := hb_s.cur_vars_le; omega
  have hidx1' : (sc + step).toNat = sc.toNat + step.toNat := by
    simpa [BitVec.ofNat_toNat] using
      tryLit_bv32_idx_mul_props (sc := sc.toNat) (k := 1) (s := step.toNat)
        hsc_le (by decide) (by omega)
  have hidx2 : (2#32 * sc + step).toNat = 2 * sc.toNat + step.toNat := by
    simpa [BitVec.ofNat_toNat] using
      tryLit_bv32_idx_mul_props (sc := sc.toNat) (k := 2) (s := step.toNat)
        hsc_le (by decide) (by omega)
  have hidx3 : (3#32 * sc + step).toNat = 3 * sc.toNat + step.toNat := by
    simpa [BitVec.ofNat_toNat] using
      tryLit_bv32_idx_mul_props (sc := sc.toNat) (k := 3) (s := step.toNat)
        hsc_le (by decide) (by omega)
  rw [tryLit_split_clear_eq, clear_rest_congr_sb, clear_rest_congr_lm] at hm_f
  change (Eq (h_f.At hp) ⋆ (array (t := i8) h_f.lit_mark lm1 ⋆
    (array (t := i32) h_f.scratch_buf sb_f ⋆ ArrSet h_f tryLitClearRest vs_p)) ⋆ R) m_f at hm_f
  rw [hlm_sf, hsb_sf]; dsimp only [sbvaAfterFilterSub, cLet, cLd, cSt]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i clr_lm hclr_lm hclr_len hm_clr; let vs_clr := vs_f.set .lit_mark clr_lm
        have hclr_len' : clr_lm.length = 2 * h_f.max_vars.toNat := by
          simpa [hlm1_len, hlm_p_len, hmv_sf] using hclr_len
        have hcl_clr : TryLitClearInv h_f vs_clr 0 step.toNat := by
          have hraw := tryLitClearInv_set_zero hb_f
            (by simpa [vs_f0, arrset_simp, hmv_sf] using hlm_p_len)
            (by rw [hcv_sf]; exact hbest_lt) hcnt_f0
          have hclr_eq : clr_lm = vs_p.lit_mark.set best_lit.toNat 0#8 := by
            simpa [lm1, List.set_set] using hclr_lm
          simpa [vs_clr, vs_f, vs_f0, arrset_simp, hclr_eq] using hraw
        refine hJs bump_bv step new_qn best_k best_red h_f vs_clr _
          ⟨h_is_ant_f, hb_f,
            tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hclr_len') hlen_f,
            tryLit_witnessInv_congr_ws hw_f hlv_f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              rfl, hnod_f, tryLit_mrkZero_of_eq_arr rfl rfl hmrk_f, hdm_f, hlv_f, har_f, hgu_p,
            hlmp_f, hscp_f, hscc_f, hstep1, by omega, hblo, by rw [hsc_sf]; omega, hbk, hcl_clr,
            tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl hmat_f,
            tryLit_bvaLayout_congr rfl rfl hlay_f, ?_⟩
        rw [tryLit_split_clear_eq, clear_rest_congr_lm, clear_rest_congr_sb, clear_rest_congr_lm]
        change (Eq (h_f.At hp) ⋆ (array (t := i8) h_f.lit_mark clr_lm ⋆
          (array (t := i32) h_f.scratch_buf sb_f ⋆ ArrSet h_f tryLitClearRest vs_p)) ⋆ R) _
        simpa only [FullHdr.At, sep_assoc] using hm_clr
    · ftactic =>
        rename_i pk_sb1 hpk_sb1 hl1 _ _ pk_sb2 hpk_sb2 hl2 _ _ pk_sb3 hpk_sb3 hl3 _ m_5
          pk_sb4 hpk_sb4 hl4 hm_5
        have hnqn_ge2 : 2 ≤ new_qn.toNat := by have := hc; simp at this; omega
        have hstep1_eq : (step + 1#32).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := sc.isLt; omega)]
        let par_off := bump_bv + max_new; have hsc_fs_nat := congrArg BitVec.toNat hsc_sf
        have hnext_bump : (par_off + new_qn).toNat =
            bump_bv.toNat + max_new.toNat + new_qn.toNat := by
          rw [BitVec.toNat_add, hpar_eq, Nat.mod_eq_of_lt (by omega)]
        let vs_next := vs_f.set .scratch_buf pk_sb4
        have hm_next : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs vs_next ⋆ R) m_5 := by
          rw [tryLit_split_clear_eq, clear_rest_congr_sb, clear_rest_congr_sb, clear_rest_congr_lm]
          change (Eq (h_f.At hp) ⋆ (array (t := i8) h_f.lit_mark lm1 ⋆
            (array (t := i32) h_f.scratch_buf pk_sb4 ⋆ ArrSet h_f tryLitClearRest vs_p)) ⋆ R) m_5
          simpa only [FullHdr.At, sep_assoc] using hm_5
        obtain ⟨hpk4_len, hp0, hp1_raw, hp2_raw, hp3_raw, hpres4⟩ :=
          sb_set4_props hsb_len hl1 hpk_sb1 hpk_sb2 hpk_sb3 hpk_sb4 (by omega)
        have hsb_next_pres : ∀ idx < bump_bv.toNat, idx ≠ step.toNat →
            idx ≠ factorStepsCap h_s.scratch_cap.toNat + step.toNat →
            idx ≠ 2 * factorStepsCap h_s.scratch_cap.toNat + step.toNat →
            idx ≠ 3 * factorStepsCap h_s.scratch_cap.toNat + step.toNat →
            pk_sb4[idx]? = vs_p.scratch_buf[idx]? := fun idx hbi n0 n1 n2 n3 => by
          rw [hsc_s] at n1 n2 n3; exact (hpres4 idx n0 n1 n2 n3).trans (hsb_below idx hbi)
        have hp1 : pk_sb4[factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
            some (BitVec.ofNat 32 bump_bv.toNat) := by
          rw [hsc_s, hp1_raw]; exact congrArg some (BitVec.eq_of_toNat_eq
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bump_bv.isLt]))
        have hp2 : pk_sb4[2 * factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
            some (BitVec.ofNat 32 new_qn.toNat) := by
          rw [hsc_s, hp2_raw]; exact congrArg some (BitVec.eq_of_toNat_eq
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt new_qn.isLt]))
        have hp3 : pk_sb4[3 * factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
            some (BitVec.ofNat 32 (bump_bv.toNat + max_new.toNat)) := by
          rw [hsc_s, hp3_raw]; exact congrArg some (BitVec.eq_of_toNat_eq
            (by rw [hpar_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
        have ⟨hmat_raw, hlay_raw⟩ := tryLit_bvaMatrix_step (F_cur := F_cur) (h := h_s) (vs := vs_p)
          (step := step.toNat) (bump := bump_bv.toNat) (max_new := max_new.toNat)
          (new_qn := new_qn.toNat) (best_lit := best_lit) (sb_f := sb_f) (sb' := pk_sb4)
          hmat_p hlay_p (by rw [hsc_s]; exact hstep_lt) hbump2_le hnqn_ge2 hnqn_le
          (by simpa only [hcur_qn_nat] using hcur_le) hbest_lt hb_s hnm hsb_next_pres
          (fun idx _ _ => hpres4 idx (by omega) (by omega) (by omega) (by omega)) hp0 hp1 hp2 hp3
        have hmat_next :
            FactorBvaMatrixInv F_cur h_f vs_next (step.toNat + 1) (par_off + new_qn).toNat := by
          rw [hnext_bump]; exact tryLit_bvaMatrix_congr hsc_sf hcv_sf hal_sf rfl rfl hmat_raw
        have hcnt_next : TryLitCountedInv h_f vs_next (step.toNat + 1) :=
          tryLitCountedInv_congr_scan (vs' := vs_next) hcv_sf hmv_sf
            (fun _ _ => by simp [vs_next, vs_f, arrset_simp])
            (by simp [vs_next, vs_f, arrset_simp, lm1])
            (tryLitCountedInv_step hb_s hlm_p_len hbest_lt
              (fun r _ => hsb_next_pres r (by omega) (by omega) (by rw [hsc_s]; omega)
                (by rw [hsc_s]; omega) (by rw [hsc_s]; omega)) hp0 hcnt_p)
        have hcur_next : new_qn =
            vs_next.scratch_buf[2 * sc.toNat + ((step + 1#32).toNat - 1)]?.getD 0#32 := by
          rw [hstep1_eq, Nat.add_sub_cancel]
          change new_qn = pk_sb4[2 * sc.toNat + step.toNat]?.getD 0#32
          rw [← hsc_s, hp2]; simp [Option.getD]
        apply wp_join_state (α := BitVec 32 × BitVec 64) (fun (bk', br') => (bk', br', ()))
          (fun (bk', _) m'' =>
            (bk' = 0#32 ∨ (1 ≤ bk'.toNat ∧ bk'.toNat < (step + 1#32).toNat)) ∧ m'' = m_5)
        · rintro Js_3 ⟨bk', br'⟩ _ ⟨hbk', rfl⟩; rw [Blocks.get_here]; sym =>
            fsteps_nogrp; · ftactic =>
              exact hJs1 (par_off + new_qn) (step + 1#32) new_qn bk' br' h_f vs_next m_5
                (by simp only [hstep1_eq]; omega) hcur_next (by rw [hstep1_eq]; exact hcnt_next)
                ⟨h_is_ant_f, hb_f,
                  tryLit_arrLensOk_set
                    (by simp only [arrset_simp]; exact hsc_fs_nat ▸ hpk4_len) hlen_f,
                  tryLit_witnessInv_congr_ws hw_f hlv_f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    rfl rfl rfl,
                  hnod_f, tryLit_mrkZero_of_eq_arr rfl rfl hmrk_f, hdm_f, hlv_f, har_f, hgu_p,
                  hlmp_f, hscp_f, hscc_f, by rw [hstep1_eq]; omega, by rw [hstep1_eq]; omega,
                  by rw [hnext_bump]; omega, by rw [hnext_bump, hsc_fs_nat]; omega, hbk',
                  by rw [hstep1_eq]; exact tryLitClearInv_of_counted hb_f hcnt_next,
                  by rw [hstep1_eq]; exact hmat_next,
                  by rw [hstep1_eq]; exact tryLit_bvaLayout_congr hsc_sf rfl hlay_raw, hm_next⟩
        · intro Js_3 hJs_3; clear hm_f hm_5 hm_next hmat_p hmat_raw hmat_next hlay_p hlay_raw hnm
          exact tryLitBestRed_wp hstep1 (by have := sc.isLt; omega) hbk
            (fun bk br hbk' => hJs_3 (bk, br) m_5 ⟨hbk', rfl⟩)

private theorem scan_rest_congr (h_e : FullHdr) (ant_s : BitVec 64) (vs_e : ArrVals)
    (ar_s ws_s ws1_s ws2_s : List (BitVec 32)) :
    ArrSet (h_e.set_ant_sz ant_s)
      (List.filter (fun t => !decide (t ∈ factorScanArrs)) factorTryLitArrs)
      ((((vs_e.set .arena ar_s).set .wsort ws_s).set .work_stk1 ws1_s).set .work_stk2 ws2_s) =
    ArrSet h_e (List.filter (fun t => !decide (t ∈ factorScanArrs)) factorTryLitArrs) vs_e := by
  rw [ArrSet.congr_hdr (FullHdr.CfgEq.refl h_e : (h_e.set_ant_sz ant_s).CfgEq h_e)]
  exact ArrSet.congr_vals fun a ha => by
    cases a <;> first | exact absurd ha (by decide) | simp only [arrset_simp]

private theorem pick_rest_congr (h_s : FullHdr) (vs_sg : ArrVals) (ws_p : List (BitVec 32)) :
    ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs)) factorTryLitArrs)
      (vs_sg.set .wsort ws_p) =
    ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs)) factorTryLitArrs)
      vs_sg :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | exact absurd ha (by decide) | simp only [arrset_simp]

private theorem scan_vals_proj {vs_e vs_sg : ArrVals} {ar_s ws_s ws1_s ws2_s : List (BitVec 32)}
    (heq : (((vs_e.set .arena ar_s).set .wsort ws_s).set .work_stk1 ws1_s).set
      .work_stk2 ws2_s = vs_sg) :
    let vs_a := vs_e.set .arena ar_s
    vs_sg.arena = ar_s ∧ vs_sg.arena = vs_a.arena ∧ vs_sg.scratch_buf = vs_e.scratch_buf ∧
      vs_sg.lit_mark = vs_e.lit_mark ∧ vs_sg.glue_used = vs_e.glue_used ∧ vs_sg.mark = vs_e.mark ∧
      vs_sg.watch_vec = vs_a.watch_vec ∧ vs_sg.watch_stk = vs_a.watch_stk ∧
        vs_sg.trail = vs_a.trail ∧
      vs_sg.values = vs_a.values ∧ vs_sg.level = vs_a.level ∧ vs_sg.trail_pos = vs_a.trail_pos ∧
      vs_sg.reason = vs_a.reason := by
  subst heq; simp only [arrset_simp, and_self]

private theorem sbvaStepBody_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h h_0 h_e : FullHdr} {vs vs_e : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64} {hp initLits elimBound best_red : BitVec 64}
    {sc f0 bump_bv step cur_qn best_k row_off : BitVec 32}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096) (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat)
    (hstep_lt : step.toNat < sc.toNat)
    (hcur_qn : cur_qn = vs_e.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hrow_d : row_off = vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hcnt_e : TryLitCountedInv h_e vs_e step.toNat)
    (hInv : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
    (hJs : ∀ b s cq bk br h_x vs_x m_x,
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x → Js (b, s, cq, bk, br, ()) m_x)
    (hJs1 : ∀ b s cq bk br h_x vs_x m_x, sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js_1 (b, s, cq, bk, br, ()) m_x) :
    wp Γ Q X (sbvaStepBodyExpr hp f0 h_0.scratch_cap sc h_0.lit_mark h_0.scratch_buf initLits
      elimBound (Js, ()) (Js_1, ()) bump_bv step cur_qn best_k best_red row_off) m' := by
  unfold sbvaStepBodyExpr
  rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e,
    hgu_e, hlmp, hscp, hscc, hstep1, _, hblo, hbhi, hbk, _, hmat, hlay, hm'⟩
  have h_m_sc : (Eq (h_e.At hp) ⋆ ArrSet h_e factorScanArrs vs_e ⋆
      (ArrSet h_e (List.filter (fun t => !decide (t ∈ factorScanArrs))
        factorTryLitArrs) vs_e ⋆ R)) m' := by
    rw [tryLitArrs_split_scan h_e vs_e] at hm'; simpa only [sep_assoc] using hm'
  have hrow_m := hmat.2.2.2.2.2 (step.toNat - 1) (by omega)
  have hsc_e : factorStepsCap h_e.scratch_cap.toNat = sc.toNat := by rw [hscc, ← hsc_def]
  have h_ro_nat : (vs_e.scratch_buf[factorStepsCap h_e.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat := by rw [hsc_e, ← hrow_d]
  have h_qn_nat : (vs_e.scratch_buf[2 * factorStepsCap h_e.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat := by rw [hsc_e, ← hcur_qn]
  refine wp_call_of_spec _ _ (hScan (hp, row_off, cur_qn, initLits, ()) m' _ _
    ⟨F_cur, h_e, vs_e, (ArrSet h_e (List.filter (fun t => !decide (t ∈ factorScanArrs))
        factorTryLitArrs) vs_e ⋆ R),
      hb_e, arrLensOk_subset factorScanArrs_sub_tryLit hlen_e, hw_e.arena, hw_e.watches,
      hlv_e, hdm_e,
      tryLitCountedInv_to_scan_pre hcnt_e,
      (by have h1 := hrow_m.2.2.2.1; rw [h_ro_nat, h_qn_nat] at h1; omega),
      fun i hi => by
        have ⟨res, _, _, hr, _, _⟩ := hrow_m.2.2.2.2.2 i (by rw [h_qn_nat]; exact hi)
        rw [h_ro_nat] at hr; unfold FactorRowEntryOk at hr; unfold FactorScanEntryOk
        by_cases hf : vs_e.scratch_buf[row_off.toNat + i]?.getD 0#32 &&& 2147483648#32 ≠ 0#32
        · simp only [eq_true hf, ite_true] at hr ⊢; exact hr.1
        · simp only [eq_false hf, ite_false] at hr ⊢; exact ⟨hr.1, hr.2.1⟩, h_m_sc, ?_⟩)
  intro ncntd ar_s ws_s ws1_s ws2_s ant_s m_s h_s vs_s hlen_s har_pt_s hncnt_le hws1_s hm_s
  have h_is_ant_s : h_s = h.set_ant_sz h_s.ant_sz := by
    change h_e.set_ant_sz ant_s = _; rw [h_ant]; rfl
  have hb_s : FactorHdrBounds h_s := { hb_e with }
  have hlen_s_tl : ArrLensOk h_s factorTryLitArrs vs_s :=
    tryLit_arrLensOk_congr_hdr (FullHdr.CfgEq.refl h_e)
      (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlen_s .work_stk2 (by decide))
        (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlen_s .work_stk1 (by decide))
          (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlen_s .wsort (by decide))
            (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlen_s .arena (by decide))
              hlen_e))))
  have ⟨har_refs_es, hw_ar, hnod_ar, hmat_ar⟩ := tryLit_scan_ar_preserve hb_e
    (hlen_e .arena (by decide)) (hlen_s .arena (by decide)) hw_e hnod_e hmat har_pt_s
  have hm_s_p : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_s ⋆ R) m_s := by
    rw [tryLitArrs_split_scan h_s vs_s, scan_rest_congr]; simpa only [sep_assoc] using hm_s
  rw [tryLitArrs_split_pick h_s vs_s] at hm_s_p
  refine wp_call_of_spec _ _ (hPick (hp, ncntd, f0, ()) m_s _ _
    ⟨h_s, vs_s, (ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs))
        factorTryLitArrs) vs_s ⋆ R),
      hb_s.max_vars_lt, hb_s.cur_vars_le, arrLensOk_subset factorPickCandArrs_sub_tryLit hlen_s_tl,
      by have : h_e.cur_vars = h_0.cur_vars := by rw [h_ant, h_is_ant0]; rfl
         change f0.toNat < 2 * h_e.cur_vars.toNat; rwa [this],
      hncnt_le, fun i hi => by
        have hws1_eq : vs_s.work_stk1 = ws1_s := by dsimp only [vs_s]; simp only [arrset_simp]
        rw [hws1_eq]; exact (hws1_s i hi).2, by simpa only [sep_assoc] using hm_s_p, ?_⟩)
  intro best_lit ws_p m_p vs_p hws_p hbest hm_p; dsimp only [vs_p] at hm_p ⊢
  generalize hvs_s_gen : vs_s = vs_sg at hlen_s_tl hm_p ⊢
  obtain ⟨hs_ar', hs_ar, hs_sb, hs_lm, hs_gu, hs_mk, hs_wv, hs_wk, hs_tr, hs_vl, hs_lv, hs_tp,
    hs_rs⟩ := scan_vals_proj hvs_s_gen
  clear hlen_s hm_s hm_s_p hvs_s_gen hm' h_m_sc
  let vs_pg := vs_sg.set .wsort ws_p
  have hlen_p : ArrLensOk h_s factorTryLitArrs vs_pg :=
    tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hws_p) hlen_s_tl
  have hm_p_tl : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_pg ⋆ R) m_p := by
    rw [tryLitArrs_split_pick h_s vs_pg, pick_rest_congr]; simpa only [sep_assoc] using hm_p
  clear hm_p
  have hw_p : FactorWitnessInv F0 F_cur h_s vs_pg := tryLit_witnessInv_congr_ws
    (tryLit_witnessInv_congr_ws hw_ar hlv_e rfl rfl rfl rfl rfl hs_ar hs_wv hs_wk hs_tr hs_vl hs_lv
      hs_tp hs_rs) hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcnt_p : TryLitCountedInv h_s vs_pg step.toNat :=
    tryLitCountedInv_congr_scan rfl rfl (fun _ _ => rfl) rfl
      (tryLitCountedInv_congr_scan rfl rfl
        (fun r _ => by change vs_sg.scratch_buf[r]? = _; rw [hs_sb]) hs_lm hcnt_e)
  have hmat_p : FactorBvaMatrixInv F_cur h_s vs_pg step.toNat bump_bv.toNat :=
    tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl (tryLit_bvaMatrix_congr rfl rfl rfl hs_ar hs_sb
      hmat_ar)
  have h_ro_p : (vs_pg.scratch_buf[factorStepsCap h_s.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat := by
    change (vs_sg.scratch_buf[_]?.getD 0#32).toNat = _; rw [hs_sb]; exact h_ro_nat
  have h_qn_p : (vs_pg.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat := by
    change (vs_sg.scratch_buf[_]?.getD 0#32).toNat = _; rw [hs_sb]; exact h_qn_nat
  have hcur_p : cur_qn = vs_pg.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32 := by
    change cur_qn = vs_sg.scratch_buf[_]?.getD 0#32; rw [hs_sb]; exact hcur_qn
  have hnod_p : ArenaVarsNodup h_s.arena_len.toNat vs_pg.arena := by
    change ArenaVarsNodup _ vs_sg.arena; rw [hs_ar']; exact hnod_ar
  have hInv_p : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_s vs_pg m_p :=
    ⟨h_is_ant_s, hb_s, hlen_p, hw_p, hnod_p,
      tryLit_mrkZero_of_eq_arr rfl rfl (tryLit_mrkZero_of_eq_arr rfl hs_mk hmrk_e),
      hdm_e, hlv_e,
      fun r hr => by change r ∈ arenaClauseRefs vs_sg.arena _; rw [hs_ar']
                     exact har_refs_es r (har_e r hr),
      hs_gu.trans hgu_e, hlmp, hscp, hscc, hstep1, by omega, hblo, hbhi, hbk,
      tryLitClearInv_of_counted hb_s hcnt_p, hmat_p,
      tryLit_bvaLayout_congr rfl rfl (tryLit_bvaLayout_congr rfl hs_sb hlay), hm_p_tl⟩
  have hlmp_s : h_s.lit_mark = h_0.lit_mark := hlmp
  have hscp_s : h_s.scratch_buf = h_0.scratch_buf := hscp
  have hscc_s : h_s.scratch_cap = h_0.scratch_cap := hscc
  rw [← hlmp_s, ← hscp_s, ← hscc_s]; unfold sbvaPickPostExpr
  have h_ex_p := hJs bump_bv step cur_qn best_k best_red h_s vs_pg m_p hInv_p
  dsimp only [sbvaPickPostSub, cLet, cLd]
  sym =>
    fsteps_nogrp
    · ftactic => exact h_ex_p
    · ftactic => exact h_ex_p
    · ftactic =>
        have hbest_lt : best_lit.toNat < 2 * h_s.cur_vars.toNat := by
          rcases hbest with rfl | h_lt; exact absurd rfl hc; exact h_lt
        let cap32 := BitVec.truncate 32 h_s.scratch_cap
        have hcap_lt32 : h_s.scratch_cap.toNat < 2 ^ 32 := by
          have := hb_s.scratch_cap_lt; unfold dimacsBound at this; omega
        have hcap32_nat : cap32.toNat = h_s.scratch_cap.toNat := by
          simp only [cap32, BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcap_lt32]
        have hcap64_eq : BitVec.zeroExtend 64 cap32 = h_s.scratch_cap := BitVec.eq_of_toNat_eq (by
          simp [BitVec.toNat_setWidth, hcap32_nat,
            Nat.mod_eq_of_lt (Nat.lt_trans hcap_lt32 (by decide : 2 ^ 32 < 2 ^ 64))])
        have harith := tryLit_step_cap_arith (cap := cap32) (bump := bump_bv) (cur_qn := cur_qn)
          (by rw [hcap32_nat]; exact hbhi) (by rw [hcap32_nat]; exact hcap_lt32)
        dsimp only at harith
        let rem := BitVec.truncate 32 (h_s.scratch_cap - BitVec.zeroExtend 64 bump_bv) >>> 1#32
        rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 cap32 - BitVec.zeroExtend 64 bump_bv) >>>
          1#32 = rem by rw [hcap64_eq]] at harith
        apply wp_join_state1 (fun x : BitVec 32 => x)
          (fun max_new m'' =>
            max_new.toNat = min ((h_s.scratch_cap.toNat - bump_bv.toNat) / 2) cur_qn.toNat ∧
              m'' = m_p)
        · rintro Js2 max_new _ ⟨hmax_nat, rfl⟩; rw [Blocks.get_here]; sym =>
            fsteps_nogrp
            · ftactic => exact h_ex_p
            · ftactic =>
                have hmax_ge2 : 2 ≤ max_new.toNat :=
                  Nat.not_lt.mp (by simpa [show (2#32 : BitVec 32).toNat = 2 from rfl] using hc)
                let par_off := bump_bv + max_new
                have hbump2_le : bump_bv.toNat + 2 * max_new.toNat ≤ h_s.scratch_cap.toNat := by
                  omega
                have hpar_eq : par_off.toNat = bump_bv.toNat + max_new.toNat := by
                  dsimp only [par_off]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hmv_lt := hb_s.max_vars_lt; unfold dimacsBound at hmv_lt
                have hlm_len : vs_pg.lit_mark.length = 2 * h_s.max_vars.toNat :=
                  hlen_p .lit_mark (by decide)
                have h_bl_lm : best_lit.toNat < vs_pg.lit_mark.length := by
                  have := hb_s.cur_vars_le; omega
                rw [tryLit_split_clear_eq] at hm_p_tl
                sym => fsteps_nogrp; · ftactic =>
                  rename_i m_m lm1 hlm1 hlm1_len hm_m; let vs_m := vs_pg.set .lit_mark lm1
                  have hlen_m : ArrLensOk h_s factorTryLitArrs vs_m := tryLit_arrLensOk_set
                    (by simp only [arrset_simp]; exact hlm1_len.trans hlm_len) hlen_p
                  have hm_p_f : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_m ⋆ R) m_m := by
                    rw [tryLit_split_clear_eq, clear_rest_congr_lm]
                    dsimp only [vs_m, ArrVals.set]; simpa only [sep_assoc] using hm_m
                  rw [tryLitArrs_split_filter h_s vs_m] at hm_p_f
                  have hpre_flt := tryLitCountedInv_to_filter_pre_mark hb_s hlm_len hbest_lt hcnt_p
                  have hsc_s : factorStepsCap h_s.scratch_cap.toNat = sc.toNat := hsc_e
                  refine wp_call_of_spec _ _
                    (hFilter (hp, row_off, bump_bv, par_off, cur_qn, best_lit, ()) _ _ _
                      ⟨F_cur, h_s, vs_m, step.toNat, bump_bv.toNat,
                        (ArrSet h_s (List.filter (fun t => !decide (t ∈ factorFilterRowArrs))
                          factorTryLitArrs) vs_m ⋆ R),
                        hb_s, arrLensOk_subset factorFilterRowArrs_sub_tryLit hlen_m, hw_p.arena,
                        hw_p.watches, hnod_p, hlv_e, hdm_e, (by rw [hsc_s]; exact hsc_pos), hstep1,
                        (by rw [hsc_s]; exact hstep_lt), h_ro_p.symm, h_qn_p.symm, rfl,
                        (by rw [hpar_eq]; omega), (by rw [hpar_eq, Nat.add_sub_cancel_left]; omega),
                        hbest_lt, hmat_p, by simpa [vs_m, arrset_simp, hlm1] using hpre_flt.1,
                        by simpa [vs_m, arrset_simp, hlm1] using hpre_flt.2,
                        by simpa only [sep_assoc] using hm_p_f, ?_⟩)
                  intro new_qn sb_f ant_f m_f h_f vs_f max_new_n hsb_f_len hnqn_le hsb_pres hnm hm_f
                  have hmax_eq : max_new_n = max_new.toNat := by
                    dsimp only [max_new_n]; rw [hpar_eq]; omega
                  rw [hmax_eq] at hnqn_le hsb_pres
                  have hm_f_tl : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs
                      ((vs_pg.set .lit_mark (vs_pg.lit_mark.set best_lit.toNat 1#8)).set
                        .scratch_buf sb_f) ⋆ R) m_f := by
                    have hvs_eq : vs_m.set .scratch_buf sb_f =
                        (vs_pg.set .lit_mark (vs_pg.lit_mark.set best_lit.toNat 1#8)).set
                          .scratch_buf sb_f := by simp [vs_m, hlm1]
                    rw [← hvs_eq, tryLitArrs_split_filter h_f (vs_m.set .scratch_buf sb_f)]
                    have hr : ArrSet h_f (List.filter (fun t =>
                          !decide (t ∈ factorFilterRowArrs)) factorTryLitArrs)
                          (vs_m.set .scratch_buf sb_f) =
                        ArrSet h_s (List.filter (fun t =>
                          !decide (t ∈ factorFilterRowArrs)) factorTryLitArrs) vs_m := by
                      rw [ArrSet.congr_hdr (FullHdr.CfgEq.refl h_s)]
                      exact ArrSet.congr_vals fun a ha => by
                        cases a <;> first | exact absurd ha (by decide) | rfl
                    rw [hr]; simpa only [vs_f, sep_assoc] using hm_f
                  change wp Γ Q X (sbvaAfterFilterExpr sc h_s.lit_mark h_s.scratch_buf elimBound
                    (Js, ()) (Js_1, ()) bump_bv step best_k best_red best_lit par_off new_qn) m_f
                  exact sbvaAfterFilter_wp (cur_qn :=
                    cur_qn) rfl hInv_p hsc_def hsc_le hstep_lt hcnt_p
                    hbest_lt hbump2_le hpar_eq (by rw [hsc_s])
                    (by
                      rw [← hcur_p]
                      exact Nat.le_trans hnqn_le
                        (by rw [hmax_nat]; exact Nat.min_le_right _ _))
                    hsb_f_len hnqn_le
                    (fun idx h1 h2 h3 =>
                      hsb_pres idx h1 h2 (by simpa only [par_off, hpar_eq] using h3))
                    (fun nm hnm' => by
                      have h_it := hnm nm hnm'; dsimp only; rw [h_qn_p, h_ro_p]
                      simpa only [vs_m, arrset_simp, par_off, hpar_eq] using h_it)
                    hm_f_tl hJs hJs1
        · intro Js2 _; dsimp only; sym =>
            fsteps_nogrp
            · ftactic => have := hc; exact ⟨by omega, rfl⟩
            · ftactic => refine ⟨?_, rfl⟩; change rem.toNat = _; have := hc
                         rw [harith.1, hcap32_nat]; omega

private theorem sbvaStepLoop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h h_0 : FullHdr} {vs vs_0 : ArrVals}
    {R : Mem 64 →
      Prop} {m_0 : Mem 64} {hp initLits elimBound : BitVec 64} {sc f0 bump0 r0n0 : BitVec 32}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz) (hb_0 : FactorHdrBounds h_0)
    (hlen_0 : ArrLensOk h_0 factorTryLitArrs vs_0) (hw_0 : FactorWitnessInv F0 F_cur h_0 vs_0)
    (hnod_0 : ArenaVarsNodup h_0.arena_len.toNat vs_0.arena) (hmrk_0 : MrkZero h_0 vs_0)
    (hdm_0 : h_0.dense_mode ≠ 0#64) (hlv_0 : h_0.cur_level = 0#64)
    (h_ar_eq : vs_0.arena = vs.arena) (h_gu_eq : vs_0.glue_used = vs.glue_used)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat) (hsc_pos : 1 ≤ sc.toNat)
    (hsc_le : sc.toNat ≤ 4096) (h4sc_le : 4 * sc.toNat ≤ h_0.scratch_cap.toNat)
    (hbump0_lo : 4 * sc.toNat ≤ bump0.toNat) (hbump0_hi : bump0.toNat ≤ h_0.scratch_cap.toNat)
    (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat) (hcnt_0 : TryLitCountedInv h_0 vs_0 1)
    (hmat_0 : FactorBvaMatrixInv F_cur h_0 vs_0 1 bump0.toNat) (hlay_0 : FactorBvaLayout h_0 vs_0 1)
    (hcur_0 : r0n0 = vs_0.scratch_buf[2 * sc.toNat]?.getD 0#32)
    (hm_0 : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_0 ⋆ R) m_0)
    (hQ : ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
        bva' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorTryLitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h'.cur_level = 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat → vs'.glue_used[23]? = vs.glue_used[23]? →
        (ok = true → h'.cur_vars.toNat = h.cur_vars.toNat + 1 ∧
          ∃ k, FactorBvaCommittedOk h' vs' k) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (sbvaStepLoopSub hp f0 h_0.scratch_cap sc h_0.lit_mark h_0.scratch_buf initLits
      r0n0 elimBound bump0) m_0 := by
  let proj : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 64 × FullHdr × ArrVals →
      Tup Val [i32, i32, i32, i32, i64] := fun (b, s, cq, bk, br, _, _) => (b, s, cq, bk, br, ())
  dsimp only [sbvaStepLoopSub, cLet, cLd, cSt]
  apply wp_join_state proj
    (fun (b, s, _, bk, _, h_e, vs_e) m' =>
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_e vs_e m')
  · rintro J ⟨bump_bv, step, _, best_k, _, h_e, vs_e⟩ m'
      ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e, hlmp, hscp, hscc,
        _, hstep_sc, _, _, hbk, hcl, hmat, hlay, hm'⟩
    rw [Blocks.get_here, ← hlmp, ← hscp]
    refine tryLitClearCommit_wp hCommit h_ant hb_e hlen_e hw_e hnod_e hmrk_e hdm_e hlv_e
      (fun r hr => by
        have hal_eq : h_e.arena_len = h.arena_len := by rw [h_ant]; rfl
        rw [← hal_eq]; exact har_e r hr)
      hgu_e (by rw [hscc, ← hsc_def]) hstep_sc
        (by rw [hscc]; exact h4sc_le) hcl hbk hmat hlay hm' ?_
    intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
      vs' m'' _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu' hok hm''
    exact hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
      vs' m'' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu'
      (fun hok' => ⟨(hok hok').1, best_k.toNat, (hok hok').2⟩) hm''
  · intro Js hJs
    apply wp_while_state proj (fun (_, step, _, _, _, _, _) => sc.toNat - step.toNat)
      (fun (bump_bv, step, cur_qn, best_k, _, h_e, vs_e) m' =>
        cur_qn = vs_e.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32 ∧
        TryLitCountedInv h_e vs_e step.toNat ∧
        TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
    · intro Js1 hJs1; sym => fsteps_nogrp; · ftactic =>
        exact hJs1 (bump0, 1#32, r0n0, 0#32, 0#64, h_0, vs_0) m_0 ⟨by simpa using hcur_0, hcnt_0,
          ⟨h_is_ant0, hb_0, hlen_0, hw_0, hnod_0, hmrk_0, hdm_0, hlv_0,
            fun r hr => by
              have hal0 : h_0.arena_len = h.arena_len := by rw [h_is_ant0]; rfl
              rw [hal0, h_ar_eq]; exact hr,
            h_gu_eq, rfl, rfl, rfl, by decide, hsc_pos, hbump0_lo, hbump0_hi, Or.inl rfl,
            tryLitClearInv_of_counted hb_0 hcnt_0, hmat_0, hlay_0, hm_0⟩⟩
    · rintro Js1 ⟨bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e⟩ m' ⟨hcur_qn, hcnt_e,
        hInv⟩ hrec
      rw [Blocks.get_here, ← hInv.hlmp, ← hInv.hscp, ← hInv.hscc]; dsimp only [proj]
      have hmv_lt := hInv.hb.max_vars_lt; have hsc_lt := hInv.hb.scratch_cap_lt
      unfold dimacsBound at hmv_lt hsc_lt
      have hsb_len : vs_e.scratch_buf.length = h_e.scratch_cap.toNat :=
        hInv.hlen .scratch_buf (by decide)
      have h_sb_idx : (sc + step - 1#32).toNat = sc.toNat + step.toNat - 1 := by
        simpa [BitVec.ofNat_toNat, Nat.add_sub_assoc hInv.hstep1] using
          tryLit_bv32_sub1_idx hsc_le hInv.hstep1 hInv.hstep_sc
      have h_sb_lt : (sc + step - 1#32).toNat < vs_e.scratch_buf.length := by
        have := hInv.hblo; have := hInv.hbhi; have := hInv.hstep1; have := hInv.hstep_sc
        rw [h_sb_idx, hsb_len]; omega
      have hm'_cl := hInv.hm; rw [tryLit_split_clear_eq] at hm'_cl
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hstep_lt : step.toNat < sc.toNat := by assumption
            clear hm'_cl; rw [hInv.hlmp, hInv.hscp, hInv.hscc]
            have h_sb_lt' : sc.toNat + step.toNat - 1 < vs_e.scratch_buf.length :=
              h_sb_idx ▸ h_sb_lt
            have hidx_nat : sc.toNat + step.toNat - 1 = sc.toNat + (step.toNat - 1) := by
              have := hInv.hstep1; omega
            have hrow_d : vs_e.scratch_buf[sc.toNat + step.toNat - 1]'h_sb_lt' =
                vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32 := by
              simp only [hidx_nat, List.getElem?_eq_getElem (hidx_nat ▸ h_sb_lt'), Option.getD]
            change wp Γ Q X (sbvaStepBodyExpr hp f0 h_0.scratch_cap sc h_0.lit_mark h_0.scratch_buf
              initLits elimBound (Js, ()) (Js1, ()) bump_bv step cur_qn best_k best_red
              (vs_e.scratch_buf[sc.toNat + step.toNat - 1]'h_sb_lt')) m'
            exact sbvaStepBody_wp hScan hPick hFilter h_is_ant0 hsc_def hsc_pos hsc_le hf0
              hstep_lt hcur_qn hrow_d hcnt_e hInv
              (fun b s cq bk br h_x vs_x m_x hx => hJs (b, s, cq, bk, br, h_x, vs_x) m_x hx)
              (fun b s cq bk br h_x vs_x m_x hmeas hcq hcnt_x hx =>
                hrec (b, s, cq, bk, br, h_x, vs_x) m_x hmeas ⟨hcq, hcnt_x, hx⟩)
        all_goals (ftactic =>
          clear hm'_cl; exact hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv)

public theorem vibesat_sbva_try_literal_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec) :
    ∀ a m Q X, factorTryLiteralSpec a m Q X → Func.wp Γ vibesat_sbva_try_literal_body a m Q X := by
  rintro ⟨hp, f0, init_cv, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hnod, hmrk, hlm_zero, hdm, hf0, hm, hQ⟩
  have hfail_ant : ∀ (asz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h_a := h.set_ant_sz asz'
      ArrLensOk h_a factorTryLitArrs vs' → FactorWitnessInv F0 F_cur h_a vs' →
      vs'.arena = vs.arena → vs'.glue_used = vs.glue_used → MrkZero h_a vs' → LmZero h_a vs' →
      (Eq (h_a.At hp) ⋆ ArrSet h_a factorTryLitArrs vs' ⋆ R) m' → Q (false, ()) m' :=
    fun asz' vs' m' hlen' hw' har' hgu' hmrk' hlm' hm' => by
      have h_as := tryLit_hdr_after_ant h asz'
      exact hQ false h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end
        h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
        h.inconsistent h.oom h.bva_cnt asz' h.res_sz vs' m'
        (h_as ▸ ({ hb with } : FactorHdrBounds (h.set_ant_sz asz'))) (h_as ▸ hlen')
        ⟨F_cur, h_as ▸ hw'⟩ (h_as ▸ (har'.symm ▸ hnod : ArenaVarsNodup _ vs'.arena))
        (h_as ▸ hmrk') (h_as ▸ hlm') (by rw [← h_as]; exact hdm) (Nat.le_refl _) (Nat.le_refl _)
        (fun _ hr =>
          by rw [← h_as]; change _ ∈ arenaClauseRefs vs'.arena h.arena_len.toNat; rwa [har'])
        (Nat.le_refl _) (by rw [hgu']) (fun hb_f => Bool.noConfusion hb_f) (h_as ▸ hm')
  have hfail : Q (false, ()) m := hfail_ant h.ant_sz vs m hlen hw rfl rfl hmrk hlm_zero hm
  unfold Func.wp vibesat_sbva_try_literal_body
  sym =>
    fsteps_nogrp; · tactic =>
      refine wp_call_of_spec _ _ (hCap (h.scratch_cap, ()) m _ X ?_)
      unfold factorStepsCapSpec; dsimp only
      generalize hsc_bv : BitVec.ofNat 32 (factorStepsCap h.scratch_cap.toNat) = sc
      sym =>
        fsteps_nogrp
        · ftactic => exact hfail
        · ftactic => exact hfail
        · ftactic =>
            have hsc_lt32 := Nat.lt_of_le_of_lt (factorStepsCap_le_4096 h.scratch_cap.toNat)
              (by decide : 4096 < 2 ^ 32)
            have hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat := by
              rw [← hsc_bv]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt32]
            have hsc_pos : 1 ≤ sc.toNat := by
              rcases Nat.eq_zero_or_pos sc.toNat with hz | hp_sc
              · exact absurd (BitVec.eq_of_toNat_eq (by simpa using hz)) hc
              · exact hp_sc
            have hmv_lt := hb.max_vars_lt; have hcv_le := hb.cur_vars_le
            have hsc_lt := hb.scratch_cap_lt; have hwc_lt := hb.wcap_lt
            have hac_lt := hb.arena_cap_lt
            unfold dimacsBound at hmv_lt hsc_lt hwc_lt hac_lt
            have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
            have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
              hlen .watch_vec (by decide)
            have hstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
            have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
              hlen .scratch_buf (by decide)
            have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
            rw [tryLit_split_row0_eq h vs] at hm
            sym =>
              fsteps_nogrp
              · ftactic => exact hfail
              · ftactic =>
                  have ⟨hshl_e, hshl_o⟩ := tryLit_bv32_shl1_props (x := f0)
                    (n := 2 * h.cur_vars.toNat) hf0 (by omega)
                  have hlc : ∀ P Q S : Mem 64 → Prop, (P ⋆ (Q ⋆ S)) = (Q ⋆ (P ⋆ S)) :=
                    fun P Q S => by rw [← sep_assoc, sep_comm P Q, sep_assoc]
                  have hm_r0 : (array (t := i8) h.values vs.values ⋆ array (t :=
                    i32) h.arena vs.arena ⋆
                      array (t := i32) h.watch_stk vs.watch_stk ⋆
                      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                        ArrSet h tryLitRow0Rest vs ⋆ R)) m := by
                    let p_ew := Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec
                    simp only [sep_assoc] at hm ⊢
                    rw [hlc (Eq (h.At hp)) (array (t := i8) h.values vs.values),
                      ← sep_assoc (Eq (h.At hp)) (array (t := i32) h.watch_vec vs.watch_vec),
                      hlc p_ew (array (t := i32) h.arena vs.arena),
                      hlc p_ew (array (t := i32) h.watch_stk vs.watch_stk),
                      hlc p_ew (array (t := i32) h.scratch_buf vs.scratch_buf)] at hm
                    dsimp only [p_ew] at hm; simpa only [sep_assoc] using hm
                  clear hm
                  apply wp_join_state1 (fun x : BitVec 64 => x)
                    (fun initLits m'' => initLits.toNat ≤ 2 * h.cur_vars.toNat ∧ m'' = m)
                  · rintro Js initLits _ ⟨hinit_le, rfl⟩; rw [Blocks.get_here]; sym =>
                      fsteps_nogrp
                      · ftactic => exact hfail
                      · ftactic =>
                          rcases tryLit_row0Max_props hb (by omega) with
                            ⟨hsc_le, hhdr32, _, h4sc_le, _, _, hrm_le⟩
                          have hhdr_sc : (sc <<< 2#32).toNat = 4 * sc.toNat := by
                            rw [hsc_def, ← hsc_bv]; exact hhdr32
                          have hrm_sc : 4 * sc.toNat + (BitVec.truncate 32
                              ((h.scratch_cap - BitVec.zeroExtend 64 (sc <<< 2#32)) / 3#64)).toNat ≤
                              h.scratch_cap.toNat := by
                                rw [hsc_def]; simpa only [hsc_bv] using hrm_le
                          have ⟨_, hws_f0⟩ := tryLit_watch_bounds_of_inv hw.watches hf0
                            (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by
                              omega))
                          refine sbvaRow0Loop_wp hhdr_sc
                            (by rw [hsb_len]; exact hrm_sc) hb hlen hw hnod
                            (by dsimp only; simp only [BitVec.toNat_setWidth]
                                have := hb.wlen_le; omega)
                            hws_f0 hm_r0 ?_
                          intro wi r0n fticks sb m_r0 hr0n_le hsb_r0_len hinv_r0 hm_r0_out
                          let vs_r0 := vs.set .scratch_buf sb
                          have hm_r0_tl : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs_r0 ⋆
                            R) m_r0 := by
                            rw [tryLit_split_row0_eq h vs_r0, show ArrSet h tryLitRow0Rest vs_r0 =
                              ArrSet h tryLitRow0Rest vs from ArrSet.congr_vals fun a ha => by
                                cases a <;> first | exact absurd ha (by decide) | rfl]
                            dsimp only [vs_r0, ArrVals.set]
                            let p_ew := Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec
                            simp only [sep_assoc] at hm_r0_out ⊢
                            rw [← sep_assoc (Eq (h.At hp)) (array (t :=
                              i32) h.watch_vec vs.watch_vec),
                              hlc (array (t := i32) h.scratch_buf sb) p_ew,
                              hlc (array (t := i32) h.watch_stk vs.watch_stk) p_ew,
                              hlc (array (t := i32) h.arena vs.arena) p_ew] at hm_r0_out
                            dsimp only [p_ew] at hm_r0_out; simp only [sep_assoc] at hm_r0_out
                            rwa [hlc (array (t :=
                              i8) h.values vs.values) (Eq (h.At hp))] at hm_r0_out
                          clear hm_r0 hm_r0_out
                          have hrm_le' : 4 * sc.toNat + r0n.toNat ≤ h.scratch_cap.toNat :=
                            Nat.le_trans (Nat.add_le_add_left
                              (by simpa [BitVec.truncate,
                                BitVec.zeroExtend] using hr0n_le) _) hrm_sc
                          have hlv := hw.cur_level_zero
                          have hr0_sb_len : vs_r0.scratch_buf.length = h.scratch_cap.toNat :=
                            hsb_r0_len.trans hsb_len
                          have hf0_lm : (BitVec.setWidth 64 f0).toNat < vs_r0.lit_mark.length := by
                            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                            change _ < vs.lit_mark.length; omega
                          have hlen_r0 : ArrLensOk h factorTryLitArrs vs_r0 :=
                            tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hr0_sb_len) hlen
                          have hmrk_r0 : MrkZero h vs_r0 := tryLit_mrkZero_of_eq_arr rfl rfl hmrk
                          have hlm_r0 : LmZero h vs_r0 := tryLit_lmZero_of_eq_arr rfl rfl hlm_zero
                          have hsc_le' : sc.toNat ≤ 4096 := hsc_def ▸ hsc_le
                          have hidx2 : (2#32 * sc).toNat = 2 * sc.toNat := by
                            simpa [BitVec.ofNat_toNat] using
                              tryLit_bv32_idx_mul_props hsc_le' (k := 2) (s :=
                                0) (by decide) (by omega)
                          have hidx3 : (3#32 * sc).toNat = 3 * sc.toNat := by
                            simpa [BitVec.ofNat_toNat] using
                              tryLit_bv32_idx_mul_props hsc_le' (k := 3) (s :=
                                0) (by decide) (by omega)
                          apply wp_join_state1 (fun x : BitVec 64 => x) (fun _ m'' => m'' = m_r0)
                          · rintro Js' asz' _ rfl; rw [Blocks.get_here]
                            let h_0 := h.set_ant_sz asz'
                            have hb_0 : FactorHdrBounds h_0 := { hb with }
                            have hlen_0 := tryLit_arrLensOk_congr_hdr (FullHdr.CfgEq.refl h) hlen_r0
                            have hw_0 : FactorWitnessInv F0 F_cur h_0 vs_r0 :=
                              tryLit_witnessInv_congr_ws hw hlv rfl rfl rfl rfl rfl rfl rfl rfl
                                rfl rfl rfl rfl rfl
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i m_ant hm_ant
                                  exact hfail_ant asz' vs_r0 m_ant hlen_0 hw_0 rfl rfl hmrk_r0
                                    hlm_r0
                                    (by
                                      rw [tryLit_arrSet_congr_set_ant]
                                      simpa only [sep_assoc] using hm_ant)
                              · ftactic =>
                                  rename_i m_ant hm_ant
                                  have h_r0n_ge2 := Nat.not_lt.mp
                                    (by simpa [show (2#32 : BitVec 32).toNat = 2 from rfl] using hc)
                                  have hm_ant_tl :
                                      (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_r0 ⋆
                                        R) m_ant := by
                                    rw [tryLit_arrSet_congr_set_ant]
                                    simpa only [sep_assoc] using hm_ant
                                  rw [tryLit_split_clear_eq] at hm_ant_tl
                                  have h_lm0_eq : h_0.lit_mark = h.lit_mark := rfl
                                  have h_sc0_eq : h_0.scratch_buf = h.scratch_buf := rfl
                                  have h_cp0_eq : h_0.scratch_cap = h.scratch_cap := rfl
                                  rw [← h_lm0_eq, ← h_sc0_eq, ← h_cp0_eq]; clear hm_r0_tl hm_ant
                                  sym => fsteps_nogrp; · ftactic =>
                                    rename_i _ pk_sb1 hpk1 hl1 _ _ pk_sb2 hpk2 _ _ _ pk_sb3 hpk3 _ _
                                      _
                                      pk_sb4 hpk4 _ _ m_0 pk_lm hpk_lm hlm5 hm_0_raw
                                    let vs_0 := (vs_r0.set .scratch_buf pk_sb4).set .lit_mark pk_lm
                                    have hm_0 :
                                        (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_0 ⋆
                                          R) m_0 := by
                                      rw [tryLit_split_clear_eq, clear_rest_congr_both]
                                      dsimp only [vs_0, ArrVals.set]
                                      simpa only [sep_assoc] using hm_0_raw
                                    obtain ⟨hpk4_len, hs0, hs1_raw, hs2_raw, _, hpres0⟩ :=
                                      sb_set4_props hr0_sb_len hl1 hpk1 hpk2 hpk3 hpk4 (by omega)
                                    have hlen_0' : ArrLensOk h_0 factorTryLitArrs vs_0 :=
                                      tryLit_arrLensOk_set
                                        (by simp only [arrset_simp]; exact hlm5.trans hlm_len)
                                        (tryLit_arrLensOk_set
                                          (by simp only [arrset_simp]; exact hpk4_len) hlen_0)
                                    have hs1 : pk_sb4[sc.toNat]? =
                                        some (BitVec.ofNat 32 (4 * sc.toNat)) := by
                                      rw [hs1_raw]; exact congrArg some (BitVec.eq_of_toNat_eq
                                        (by change (sc <<< 2#32).toNat = _
                                            rw [hhdr_sc, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega)]))
                                    have hr0nbv : r0n = BitVec.ofNat 32 r0n.toNat :=
                                      BitVec.eq_of_toNat_eq
                                      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r0n.isLt])
                                    have hs2 : pk_sb4[2 * sc.toNat]? =
                                        some (BitVec.ofNat 32 r0n.toNat) :=
                                      hs2_raw.trans (congrArg some hr0nbv)
                                    obtain ⟨hmat_0_raw, hlay_0_raw⟩ :=
                                      tryLit_row0_init_matrix (F_cur := F_cur)
                                        hb (by omega) hsc_def (by omega) h_r0n_ge2 hf0
                                        (by simpa [hsc_def] using hinv_r0) hs0 hs1 hs2
                                        (fun _ _ =>
                                          hpres0 _ (by omega) (by omega) (by omega) (by omega))
                                    have hbump0_eq : ((sc <<< 2#32) + r0n).toNat =
                                        4 * sc.toNat + r0n.toNat := by
                                      rw [BitVec.toNat_add, hhdr_sc, Nat.mod_eq_of_lt (by omega)]
                                    let vs_lm := (vs_r0.set .scratch_buf pk_sb4).set .lit_mark
                                      (vs_r0.lit_mark.set f0.toNat 1#8)
                                    refine sbvaStepLoop_wp hScan hPick hFilter hCommit rfl hb_0
                                      hlen_0'
                                      (tryLit_witnessInv_congr_ws hw_0 hlv rfl rfl rfl rfl rfl rfl
                                        rfl rfl
                                        rfl rfl rfl rfl rfl)
                                      hnod (tryLit_mrkZero_of_eq_arr rfl rfl hmrk_r0) hdm hlv rfl
                                        rfl
                                      hsc_def hsc_pos hsc_le'
                                      (by change 4 * sc.toNat ≤ h.scratch_cap.toNat; omega)
                                      (by change 4 * sc.toNat ≤ ((sc <<< 2#32) + r0n).toNat
                                          rw [hbump0_eq]; omega)
                                      (by change ((sc <<< 2#32) + r0n).toNat ≤ _
                                          rw [hbump0_eq]; exact hrm_le') hf0
                                      (tryLitCountedInv_congr_scan (vs := vs_lm) (vs' :=
                                        vs_0) rfl rfl
                                        (fun _ _ => rfl) hpk_lm
                                        (tryLitCountedInv_init hlm_r0 hb_0 hlm_len hf0 hs0))
                                      (by change FactorBvaMatrixInv F_cur h_0 vs_0 1
                                            ((sc <<< 2#32) + r0n).toNat
                                          rw [hbump0_eq]
                                          exact tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl
                                            hmat_0_raw)
                                      (tryLit_bvaLayout_congr rfl rfl hlay_0_raw)
                                      (by change r0n = pk_sb4[2 * sc.toNat]?.getD 0#32
                                          rw [hs2]; exact hr0nbv) hm_0 ?_
                                    intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf'
                                      ql'
                                      inc' oom' bva' asz'' rsz' vs_fin m_fin h1 h2 h3 h4 h5 h6 h7 h8
                                        _ h9
                                      h10 h11 h12 hgu' h13 hm_fin
                                    exact hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf'
                                      ql'
                                      inc' oom' bva' asz'' rsz' vs_fin m_fin h2 h3 h4 h5 h6 h7 h8 h9
                                        h10
                                      h11 h12 hgu' (fun hok => ⟨by
                                        have := (h13 hok).1; dsimp [h1] at *
                                        omega, (h13 hok).2⟩) hm_fin
                          · intro Js' _; dsimp only; sym => fsteps_nogrp <;> · ftactic => exact rfl
                  · intro Js _; dsimp only
                    have hle := tryLit_initLits_le init_cv h.cur_vars (by omega)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          simp only [ite_eq_left
                            (show init_cv ≤ h.cur_vars from by assumption)] at hle
                          dsimp only [HShiftLeft.hShiftLeft] at hle ⊢
                          exact ⟨by simp only [BitVec.toNat_ofNat] at hle ⊢; exact hle, rfl⟩
                      · ftactic =>
                          simp only [ite_eq_right
                            (show ¬init_cv ≤ h.cur_vars from by assumption)] at hle
                          dsimp only [HShiftLeft.hShiftLeft] at hle ⊢
                          exact ⟨by simp only [BitVec.toNat_ofNat] at hle ⊢; exact hle, rfl⟩

end

end LeanQbe.T.Examples.Vibesat.Sbva.ProofsTryLit
