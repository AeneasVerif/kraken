/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Ref
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
public import LeanQbe.T.Examples.Vibesat.Sbva.ProofsVig
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_connect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_extended
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_nosort
import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitWp
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopWp
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# End-to-End FrameCalc WP Soundness Proofs for `SBVA` (`Vibesat.Sbva.Proofs`)

Proves (`<= std3`, `0` sorry) all `8` SBVA 3-hop structured BVA functions in `Vibesat.Sbva.Src`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Sbva.Proofs

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Probe LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Probe
open LeanQbe.T.Examples.Vibesat.Sbva.Src LeanQbe.T.Examples.Vibesat.Sbva.Spec
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

section
open LeanQbe.T.Examples.Kissat.Proofs.Factor

/-! ## 1a. `vibesat_sbva_try_literal` WP Proof -/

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
  · rintro B L ⟨j, hf⟩ m' hB hL ⟨hm_eq, hj_le, hhf⟩
    subst hm_eq; rw [Blocks.get_here]; dsimp only
    have _ := cr.isLt; have _ := csz.isLt; have _ := j.isLt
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
          have hlit_j : (BitVec.setWidth 64 (ar[cr.toNat + j.toNat + 3]'(by omega))).toNat <
              values.length := by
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
                · intro J2 _
                  sym =>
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
    (hk : ∀ (wi : BitVec 64) (r0n : BitVec 32) (fticks : BitVec 64)
        (sb : List (BitVec 32)) (m' : Mem 64),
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
  unfold dimacsBound at hmv_lt hac_lt hwc_lt hsc_lt
  dsimp only [sbvaRow0LoopSub, cLet, cLd, cSt]
  apply wp_while_state (α := BitVec 64 × BitVec 32 × BitVec 64 × List (BitVec 32))
    (fun (wi, r0n, fticks, _) => (wi, r0n, fticks, ())) (fun (wi, _, _, _) => sz0.toNat - wi.toNat)
    (fun (wi, r0n, _, sb) m' =>
      wi.toNat ≤ sz0.toNat ∧ r0n.toNat ≤ row0_max.toNat ∧ sb.length = vs.scratch_buf.length ∧
      FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
        vs.arena vs.watch_stk f0.toNat (off0.toNat + wi.toNat) (sz0.toNat - wi.toNat) ∧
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
    · intro J1 _
      sym =>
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
            · intro J2 hJ2
              sym =>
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
                    sym =>
                      fsteps_nogrp; · ftactic =>
                        apply wp_join_state1 (α := BitVec 32 × List (BitVec 32)) (·.1) RPost
                        · rintro J3 ⟨r0n', sb'⟩ m'' hp; rw [Blocks.get_here]
                          sym => fsteps_nogrp; · ftactic => exact hJ2 (r0n', sb') m'' hp
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                let cfl := vs.arena[w0.toNat]'hw0_al
                                let csz := vs.arena[w0.toNat + 2]'hcr2_lt
                                have hcsz_le5 : csz.toNat ≤ 5 := by
                                  simpa [csz, hw0_add2, w0, hoff_wi] using hc
                                have hw_al' :
                                    (vs.watch_stk[off0.toNat + wi.toNat]'(by omega)).toNat <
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
                                  change w0.toNat + 3 + (vs.arena[w0.toNat + 2]'hcr2_lt).toNat ≤ _
                                  omega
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
                                  have := hw.arena.lits_lt w0.toNat hocc_ok.2.1 hgarb_f _ hmem
                                  omega
                                refine sbvaLargeScan_wp (ar := vs.arena)
                                  (by simpa only [csz, w0, hoff_wi] using hcr_bnd')
                                  (by simpa only [csz, w0, hoff_wi] using hlits_lt)
                                  (by simpa only [sep_assoc] using hm') ?_
                                intro j has_f0 sat hscan_post
                                apply wp_join_state1 (α := BitVec 32 × List (BitVec 32)) (·.1) RPost
                                · rintro J4 ⟨r0n', sb'⟩ m'' hp; rw [Blocks.get_here]
                                  sym => fsteps_nogrp; · ftactic => exact hJ3 (r0n', sb') m'' hp
                                · intro J4 hJ4
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hJ4 (r0n, sb) m' hnoop
                                    · ftactic =>
                                        have hf0_in :=
                                          hscan_post (by assumption) (by simpa using hc)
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

private structure TryLitExitInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h_0 : FullHdr) (vs : ArrVals) (hp : BitVec 64) (sc : BitVec 32)
    (R : Mem 64 → Prop) (bump_bv step best_k : BitVec 32)
    (h_e : FullHdr) (vs_e : ArrVals) (m' : Mem 64) : Prop where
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
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 h_s h_f : FullHdr} {vs vs_p : ArrVals} {R : Mem 64 → Prop} {m_p m_f : Mem 64}
    {hp elimBound best_red : BitVec 64}
    {sc bump_bv step cur_qn best_k max_new best_lit new_qn : BitVec 32} {sb_f : List (BitVec 32)}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_f : h_f = h_s.set_ant_sz h_f.ant_sz)
    (hInv_p : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_s vs_p m_p)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat) (hsc_le : sc.toNat ≤ 256)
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
    (hJs1 : ∀ b s cq bk br h_x vs_x m',
      sc.toNat - s.toNat < sc.toNat - step.toNat →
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
  have hlen_f : ArrLensOk h_f factorTryLitArrs vs_f :=
    tryLit_arrLensOk_congr_hdr h_cfg_f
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
  have hlmp_f := hlm_sf.symm.trans hlmp_s
  have hscp_f := hsb_sf.symm.trans hscp_s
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
  rw [hlm_sf, hsb_sf]
  dsimp only [sbvaAfterFilterSub, cLet, cLd, cSt]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i clr_lm hclr_lm hclr_len hm_clr
        let vs_clr := vs_f.set .lit_mark clr_lm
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
        rename_i pk_sb1 hpk_sb1 hl1 _ _ pk_sb2 hpk_sb2 hl2 _ _ pk_sb3
          hpk_sb3 hl3 _ m_5 pk_sb4 hpk_sb4 hl4 hm_5
        have hnqn_ge2 : 2 ≤ new_qn.toNat := by have := hc; simp at this; omega
        have hstep1_eq : (step + 1#32).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := sc.isLt; omega)]
        let par_off := bump_bv + max_new
        have hsc_fs_nat := congrArg BitVec.toNat hsc_sf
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
        have hmat_next : FactorBvaMatrixInv F_cur h_f vs_next (step.toNat + 1)
            (par_off + new_qn).toNat := by
          rw [hnext_bump]; exact tryLit_bvaMatrix_congr hsc_sf hcv_sf hal_sf rfl rfl hmat_raw
        have hcnt_next : TryLitCountedInv h_f vs_next (step.toNat + 1) :=
          tryLitCountedInv_congr_scan (vs' := vs_next) hcv_sf hmv_sf
            (fun _ _ => by simp [vs_next, vs_f, arrset_simp])
            (by simp [vs_next, vs_f, arrset_simp, lm1])
            (tryLitCountedInv_step hb_s hlm_p_len hbest_lt
              (fun r _ => hsb_next_pres r (by omega) (by omega)
                (by rw [hsc_s]; omega) (by rw [hsc_s]; omega) (by rw [hsc_s]; omega)) hp0 hcnt_p)
        have hcur_next : new_qn =
            vs_next.scratch_buf[2 * sc.toNat + ((step + 1#32).toNat - 1)]?.getD 0#32 := by
          rw [hstep1_eq, Nat.add_sub_cancel]
          change new_qn = pk_sb4[2 * sc.toNat + step.toNat]?.getD 0#32
          rw [← hsc_s, hp2]; simp [Option.getD]
        apply wp_join_state (α := BitVec 32 × BitVec 64) (fun (bk', br') => (bk', br', ()))
          (fun (bk', _) m'' =>
            (bk' = 0#32 ∨ (1 ≤ bk'.toNat ∧ bk'.toNat < (step + 1#32).toNat)) ∧ m'' = m_5)
        · rintro Js_3 ⟨bk', br'⟩ _ ⟨hbk', rfl⟩
          rw [Blocks.get_here]; sym => fsteps_nogrp; · ftactic =>
            exact hJs1 (par_off + new_qn) (step + 1#32) new_qn bk' br' h_f vs_next m_5
              (by simp only [hstep1_eq]; omega) hcur_next (by rw [hstep1_eq]; exact hcnt_next)
              ⟨h_is_ant_f, hb_f,
                tryLit_arrLensOk_set
                  (by simp only [arrset_simp]; exact hsc_fs_nat ▸ hpk4_len) hlen_f,
                tryLit_witnessInv_congr_ws hw_f hlv_f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl, hnod_f, tryLit_mrkZero_of_eq_arr rfl rfl hmrk_f, hdm_f, hlv_f, har_f,
                hgu_p, hlmp_f, hscp_f, hscc_f, by rw [hstep1_eq]; omega, by rw [hstep1_eq]; omega,
                by rw [hnext_bump]; omega, by rw [hnext_bump, hsc_fs_nat]; omega, hbk',
                by rw [hstep1_eq]; exact tryLitClearInv_of_counted hb_f hcnt_next,
                by rw [hstep1_eq]; exact hmat_next,
                by rw [hstep1_eq]; exact tryLit_bvaLayout_congr hsc_sf rfl hlay_raw, hm_next⟩
        · intro Js_3 hJs_3
          clear hm_f hm_5 hm_next hmat_p hmat_raw hmat_next hlay_p hlay_raw hnm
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
    ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs)) factorTryLitArrs) vs_sg :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | exact absurd ha (by decide) | simp only [arrset_simp]

private theorem scan_vals_proj {vs_e vs_sg : ArrVals} {ar_s ws_s ws1_s ws2_s : List (BitVec 32)}
    (heq : (((vs_e.set .arena ar_s).set .wsort ws_s).set .work_stk1 ws1_s).set
      .work_stk2 ws2_s = vs_sg) :
    let vs_a := vs_e.set .arena ar_s
    vs_sg.arena = ar_s ∧ vs_sg.arena = vs_a.arena ∧ vs_sg.scratch_buf = vs_e.scratch_buf ∧
      vs_sg.lit_mark = vs_e.lit_mark ∧ vs_sg.glue_used = vs_e.glue_used ∧
      vs_sg.mark = vs_e.mark ∧ vs_sg.watch_vec = vs_a.watch_vec ∧
      vs_sg.watch_stk = vs_a.watch_stk ∧ vs_sg.trail = vs_a.trail ∧
      vs_sg.values = vs_a.values ∧ vs_sg.level = vs_a.level ∧
      vs_sg.trail_pos = vs_a.trail_pos ∧ vs_sg.reason = vs_a.reason := by
  subst heq; simp only [arrset_simp, and_self]

private theorem sbvaStepBody_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 h_e : FullHdr} {vs vs_e : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    {hp initLits elimBound best_red : BitVec 64}
    {sc f0 bump_bv step cur_qn best_k row_off : BitVec 32}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 256)
    (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat) (hstep_lt : step.toNat < sc.toNat)
    (hcur_qn : cur_qn = vs_e.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hrow_d : row_off = vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hcnt_e : TryLitCountedInv h_e vs_e step.toNat)
    (hInv : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
    (hJs : ∀ b s cq bk br h_x vs_x m_x,
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x → Js (b, s, cq, bk, br, ()) m_x)
    (hJs1 : ∀ b s cq bk br h_x vs_x m_x,
      sc.toNat - s.toNat < sc.toNat - step.toNat →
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
    ⟨F_cur, h_e, vs_e,
      (ArrSet h_e (List.filter (fun t => !decide (t ∈ factorScanArrs)) factorTryLitArrs) vs_e ⋆ R),
      hb_e, arrLensOk_mono factorScanArrs_sub_tryLit hlen_e,
      hw_e.arena, hw_e.watches, hlv_e, hdm_e, tryLitCountedInv_to_scan_pre hcnt_e,
      by have h1 := hrow_m.2.2.2.1; rw [h_ro_nat, h_qn_nat] at h1; omega,
      fun i hi => by
        have ⟨res, _, _, hr, _, _⟩ := hrow_m.2.2.2.2.2 i (by rw [h_qn_nat]; exact hi)
        rw [h_ro_nat] at hr; unfold FactorRowEntryOk at hr; unfold FactorScanEntryOk
        by_cases hf : vs_e.scratch_buf[row_off.toNat + i]?.getD 0#32 &&& 2147483648#32 ≠ 0#32
        · simp only [eq_true hf, ite_true] at hr ⊢; exact hr.1
        · simp only [eq_false hf, ite_false] at hr ⊢; exact ⟨hr.1, hr.2.1⟩,
      h_m_sc, ?_⟩)
  intro ncntd ar_s ws_s ws1_s ws2_s ant_s m_s h_s vs_s hlen_s har_pt_s hncnt_le hws1_s hm_s
  have h_is_ant_s : h_s = h.set_ant_sz h_s.ant_sz := by
    change h_e.set_ant_sz ant_s = _; rw [h_ant]; rfl
  have hb_s : FactorHdrBounds h_s := { hb_e with }
  have hlen_s_tl : ArrLensOk h_s factorTryLitArrs vs_s :=
    tryLit_arrLensOk_congr_hdr (FullHdr.CfgEq.refl h_e) (tryLit_arrLensOk_set
      (by simp only [arrset_simp]; exact hlen_s .work_stk2 (by decide))
      (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlen_s .work_stk1 (by decide))
        (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlen_s .wsort (by decide))
          (tryLit_arrLensOk_set
            (by simp only [arrset_simp]; exact hlen_s .arena (by decide)) hlen_e))))
  have ⟨har_refs_es, hw_ar, hnod_ar, hmat_ar⟩ := tryLit_scan_ar_preserve hb_e
    (hlen_e .arena (by decide)) (hlen_s .arena (by decide)) hw_e hnod_e hmat har_pt_s
  have hm_s_p : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_s ⋆ R) m_s := by
    rw [tryLitArrs_split_scan h_s vs_s, scan_rest_congr]; simpa only [sep_assoc] using hm_s
  rw [tryLitArrs_split_pick h_s vs_s] at hm_s_p
  refine wp_call_of_spec _ _ (hPick (hp, ncntd, f0, ()) m_s _ _
    ⟨h_s, vs_s, (ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs))
      factorTryLitArrs) vs_s ⋆ R), hb_s.max_vars_lt, hb_s.cur_vars_le,
      arrLensOk_mono factorPickCandArrs_sub_tryLit hlen_s_tl,
      by have : h_e.cur_vars = h_0.cur_vars := by rw [h_ant, h_is_ant0]; rfl
         change f0.toNat < 2 * h_e.cur_vars.toNat; rwa [this],
      hncnt_le, fun i hi => by
        have hws1_eq : vs_s.work_stk1 = ws1_s := by dsimp only [vs_s]; simp only [arrset_simp]
        rw [hws1_eq]; exact (hws1_s i hi).2,
      by simpa only [sep_assoc] using hm_s_p, ?_⟩)
  intro best_lit ws_p m_p vs_p hws_p hbest hm_p
  dsimp only [vs_p] at hm_p ⊢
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
  have hw_p : FactorWitnessInv F0 F_cur h_s vs_pg :=
    tryLit_witnessInv_congr_ws
      (tryLit_witnessInv_congr_ws hw_ar hlv_e rfl rfl rfl rfl rfl hs_ar hs_wv hs_wk hs_tr hs_vl
        hs_lv hs_tp hs_rs) hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcnt_p : TryLitCountedInv h_s vs_pg step.toNat :=
    tryLitCountedInv_congr_scan rfl rfl (fun _ _ => rfl) rfl
      (tryLitCountedInv_congr_scan rfl rfl
        (fun r _ => by change vs_sg.scratch_buf[r]? = _; rw [hs_sb]) hs_lm hcnt_e)
  have hmat_p : FactorBvaMatrixInv F_cur h_s vs_pg step.toNat bump_bv.toNat :=
    tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl
      (tryLit_bvaMatrix_congr rfl rfl rfl hs_ar hs_sb hmat_ar)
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
  rw [← hlmp_s, ← hscp_s, ← hscc_s]
  unfold sbvaPickPostExpr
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
        have hcap64_eq : BitVec.zeroExtend 64 cap32 = h_s.scratch_cap :=
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, hcap32_nat,
            Nat.mod_eq_of_lt (Nat.lt_trans hcap_lt32 (by decide : 2 ^ 32 < 2 ^ 64))])
        have harith := tryLit_step_cap_arith (cap := cap32) (bump := bump_bv)
          (cur_qn := cur_qn) (by rw [hcap32_nat]; exact hbhi) (by rw [hcap32_nat]; exact hcap_lt32)
        dsimp only at harith
        let rem := BitVec.truncate 32 (h_s.scratch_cap - BitVec.zeroExtend 64 bump_bv) >>> 1#32
        rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 cap32 - BitVec.zeroExtend 64 bump_bv) >>>
          1#32 = rem by rw [hcap64_eq]] at harith
        apply wp_join_state1 (fun x : BitVec 32 => x)
          (fun max_new m'' =>
            max_new.toNat = min ((h_s.scratch_cap.toNat - bump_bv.toNat) / 2) cur_qn.toNat ∧
              m'' = m_p)
        · rintro Js2 max_new _ ⟨hmax_nat, rfl⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => exact h_ex_p
            · ftactic =>
                have hmax_ge2 : 2 ≤ max_new.toNat :=
                  Nat.not_lt.mp (by simpa [show (2#32 : BitVec 32).toNat = 2 from rfl] using hc)
                let par_off := bump_bv + max_new
                have hbump2_le : bump_bv.toNat + 2 * max_new.toNat ≤ h_s.scratch_cap.toNat :=
                  by omega
                have hpar_eq : par_off.toNat = bump_bv.toNat + max_new.toNat := by
                  dsimp only [par_off]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hmv_lt := hb_s.max_vars_lt; unfold dimacsBound at hmv_lt
                have hlm_len : vs_pg.lit_mark.length = 2 * h_s.max_vars.toNat :=
                  hlen_p .lit_mark (by decide)
                have h_bl_lm : best_lit.toNat < vs_pg.lit_mark.length := by
                  have := hb_s.cur_vars_le; omega
                rw [tryLit_split_clear_eq] at hm_p_tl
                sym =>
                  fsteps_nogrp; · ftactic =>
                    rename_i m_m lm1 hlm1 hlm1_len hm_m
                    let vs_m := vs_pg.set .lit_mark lm1
                    have hlen_m : ArrLensOk h_s factorTryLitArrs vs_m :=
                      tryLit_arrLensOk_set
                        (by simp only [arrset_simp]; exact hlm1_len.trans hlm_len) hlen_p
                    have hm_p_f : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_m ⋆ R) m_m := by
                      rw [tryLit_split_clear_eq, clear_rest_congr_lm]
                      dsimp only [vs_m, ArrVals.set]; simpa only [sep_assoc] using hm_m
                    rw [tryLitArrs_split_filter h_s vs_m] at hm_p_f
                    have hpre_flt :=
                      tryLitCountedInv_to_filter_pre_mark hb_s hlm_len hbest_lt hcnt_p
                    have hsc_s : factorStepsCap h_s.scratch_cap.toNat = sc.toNat := hsc_e
                    refine wp_call_of_spec _ _
                      (hFilter (hp, row_off, bump_bv, par_off, cur_qn, best_lit, ()) _ _ _
                        ⟨F_cur, h_s, vs_m, step.toNat, bump_bv.toNat,
                          (ArrSet h_s (List.filter (fun t => !decide (t ∈ factorFilterRowArrs))
                            factorTryLitArrs) vs_m ⋆ R),
                          hb_s, arrLensOk_mono factorFilterRowArrs_sub_tryLit hlen_m,
                          hw_p.arena, hw_p.watches, hnod_p, hlv_e, hdm_e,
                          (by rw [hsc_s]; exact hsc_pos), hstep1, (by rw [hsc_s]; exact hstep_lt),
                          h_ro_p.symm, h_qn_p.symm, rfl, (by rw [hpar_eq]; omega),
                          (by rw [hpar_eq, Nat.add_sub_cancel_left]; omega), hbest_lt, hmat_p,
                          by simpa [vs_m, arrset_simp, hlm1] using hpre_flt.1,
                          by simpa [vs_m, arrset_simp, hlm1] using hpre_flt.2,
                          by simpa only [sep_assoc] using hm_p_f, ?_⟩)
                    intro new_qn sb_f ant_f m_f h_f vs_f max_new_n hsb_f_len hnqn_le hsb_pres
                      hnm hm_f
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
                          ArrSet h_s (List.filter (fun t => !decide (t ∈ factorFilterRowArrs))
                            factorTryLitArrs) vs_m := by
                        rw [ArrSet.congr_hdr (FullHdr.CfgEq.refl h_s)]
                        exact ArrSet.congr_vals fun a ha => by
                          cases a <;> first | exact absurd ha (by decide) | rfl
                      rw [hr]; simpa only [vs_f, sep_assoc] using hm_f
                    change wp Γ Q X (sbvaAfterFilterExpr sc h_s.lit_mark h_s.scratch_buf
                      elimBound (Js, ()) (Js_1, ()) bump_bv step best_k best_red best_lit
                      par_off new_qn) m_f
                    exact sbvaAfterFilter_wp (cur_qn := cur_qn) rfl hInv_p hsc_def hsc_le hstep_lt
                      hcnt_p hbest_lt hbump2_le hpar_eq (by rw [hsc_s])
                      (by rw [← hcur_p]; exact Nat.le_trans hnqn_le
                            (by rw [hmax_nat]; exact Nat.min_le_right _ _))
                      hsb_f_len hnqn_le
                      (fun idx h1 h2 h3 =>
                        hsb_pres idx h1 h2 (by simpa only [par_off, hpar_eq] using h3))
                      (fun nm hnm' => by
                        have h_it := hnm nm hnm'; dsimp only; rw [h_qn_p, h_ro_p]
                        simpa only [vs_m, arrset_simp, par_off, hpar_eq] using h_it)
                      hm_f_tl hJs hJs1
        · intro Js2 _; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic => have := hc; exact ⟨by omega, rfl⟩
            · ftactic => refine ⟨?_, rfl⟩; change rem.toNat = _; have := hc
                         rw [harith.1, hcap32_nat]; omega

private theorem sbvaStepLoop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 : FullHdr} {vs vs_0 : ArrVals} {R : Mem 64 → Prop} {m_0 : Mem 64}
    {hp initLits elimBound : BitVec 64} {sc f0 bump0 r0n0 : BitVec 32}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz)
    (hb_0 : FactorHdrBounds h_0) (hlen_0 : ArrLensOk h_0 factorTryLitArrs vs_0)
    (hw_0 : FactorWitnessInv F0 F_cur h_0 vs_0)
    (hnod_0 : ArenaVarsNodup h_0.arena_len.toNat vs_0.arena)
    (hmrk_0 : MrkZero h_0 vs_0) (hdm_0 : h_0.dense_mode ≠ 0#64) (hlv_0 : h_0.cur_level = 0#64)
    (h_ar_eq : vs_0.arena = vs.arena) (h_gu_eq : vs_0.glue_used = vs.glue_used)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 256)
    (h4sc_le : 4 * sc.toNat ≤ h_0.scratch_cap.toNat)
    (hbump0_lo : 4 * sc.toNat ≤ bump0.toNat) (hbump0_hi : bump0.toNat ≤ h_0.scratch_cap.toNat)
    (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat)
    (hcnt_0 : TryLitCountedInv h_0 vs_0 1)
    (hmat_0 : FactorBvaMatrixInv F_cur h_0 vs_0 1 bump0.toNat)
    (hlay_0 : FactorBvaLayout h_0 vs_0 1)
    (hcur_0 : r0n0 = vs_0.scratch_buf[2 * sc.toNat]?.getD 0#32)
    (hm_0 : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_0 ⋆ R) m_0)
    (hQ : ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
        bva' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorTryLitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h'.cur_level = 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat → h.arena_len.toNat ≤ h'.arena_len.toNat →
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
  apply wp_join_state proj (fun (b, s, _, bk, _, h_e, vs_e) m' =>
    TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_e vs_e m')
  · rintro J ⟨bump_bv, step, _, best_k, _, h_e, vs_e⟩ m'
      ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
        hlmp, hscp, hscc, _, hstep_sc, _, _, hbk, hcl, hmat, hlay, hm'⟩
    rw [Blocks.get_here, ← hlmp, ← hscp]
    refine tryLitClearCommit_wp hCommit h_ant hb_e hlen_e hw_e hnod_e hmrk_e hdm_e hlv_e
      (fun r hr => by
        have hal_eq : h_e.arena_len = h.arena_len := by rw [h_ant]; rfl
        rw [← hal_eq]; exact har_e r hr)
      hgu_e (by rw [hscc, ← hsc_def]) hstep_sc (by rw [hscc]; exact h4sc_le)
      hcl hbk hmat hlay hm' ?_
    intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'
      rsz' vs' m'' _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu' hok hm''
    exact hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'
      rsz' vs' m'' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu'
      (fun hok' => ⟨(hok hok').1, best_k.toNat, (hok hok').2⟩) hm''
  · intro Js hJs
    apply wp_while_state proj (fun (_, step, _, _, _, _, _) => sc.toNat - step.toNat)
      (fun (bump_bv, step, cur_qn, best_k, _, h_e, vs_e) m' =>
        cur_qn = vs_e.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32 ∧
        TryLitCountedInv h_e vs_e step.toNat ∧
        TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
    · intro Js1 hJs1; sym => fsteps_nogrp; · ftactic =>
        exact hJs1 (bump0, 1#32, r0n0, 0#32, 0#64, h_0, vs_0) m_0
          ⟨by simpa using hcur_0, hcnt_0,
            ⟨h_is_ant0, hb_0, hlen_0, hw_0, hnod_0, hmrk_0, hdm_0, hlv_0,
              fun r hr => by
                have hal0 : h_0.arena_len = h.arena_len := by rw [h_is_ant0]; rfl
                rw [hal0, h_ar_eq]; exact hr,
              h_gu_eq, rfl, rfl, rfl, by decide, hsc_pos, hbump0_lo, hbump0_hi,
              Or.inl rfl, tryLitClearInv_of_counted hb_0 hcnt_0, hmat_0, hlay_0, hm_0⟩⟩
    · rintro Js1 ⟨bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e⟩ m'
        ⟨hcur_qn, hcnt_e, hInv⟩ hrec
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
        · ftactic =>
            clear hm'_cl; exact hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv
        · ftactic =>
            clear hm'_cl; exact hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv
        · ftactic =>
            clear hm'_cl; exact hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv

public theorem vibesat_sbva_try_literal_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec) :
    ∀ a m Q X, factorTryLiteralSpec a m Q X →
      Func.wp Γ vibesat_sbva_try_literal_body a m Q X := by
  rintro ⟨hp, f0, init_cv, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hnod, hmrk, hlm_zero, hdm, hf0, hm, hQ⟩
  have hfail_ant : ∀ (asz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h_a := h.set_ant_sz asz'
      ArrLensOk h_a factorTryLitArrs vs' → FactorWitnessInv F0 F_cur h_a vs' →
      vs'.arena = vs.arena → vs'.glue_used = vs.glue_used →
      MrkZero h_a vs' → LmZero h_a vs' →
      (Eq (h_a.At hp) ⋆ ArrSet h_a factorTryLitArrs vs' ⋆ R) m' → Q (false, ()) m' :=
    fun asz' vs' m' hlen' hw' har' hgu' hmrk' hlm' hm' => by
      have h_as := tryLit_hdr_after_ant h asz'
      exact hQ false h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end
        h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
        h.inconsistent h.oom h.bva_cnt asz' h.res_sz vs' m'
        (h_as ▸ ({ hb with } : FactorHdrBounds (h.set_ant_sz asz'))) (h_as ▸ hlen')
        ⟨F_cur, h_as ▸ hw'⟩ (h_as ▸ (har'.symm ▸ hnod : ArenaVarsNodup _ vs'.arena))
        (h_as ▸ hmrk') (h_as ▸ hlm') (by rw [← h_as]; exact hdm) (Nat.le_refl _) (Nat.le_refl _)
        (fun _ hr => by rw [← h_as]; change _ ∈ arenaClauseRefs vs'.arena h.arena_len.toNat
                        rwa [har'])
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
            have hsc_lt32 := Nat.lt_of_le_of_lt (factorStepsCap_le_256 h.scratch_cap.toNat)
              (by decide : 256 < 2 ^ 32)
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
            have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat :=
              hlen .lit_mark (by decide)
            rw [tryLit_split_row0_eq h vs] at hm
            sym =>
              fsteps_nogrp
              · ftactic => exact hfail
              · ftactic =>
                  have ⟨hshl_e, hshl_o⟩ := tryLit_bv32_shl1_props (x := f0)
                    (n := 2 * h.cur_vars.toNat) hf0 (by omega)
                  have hlc : ∀ P Q S : Mem 64 → Prop, (P ⋆ (Q ⋆ S)) = (Q ⋆ (P ⋆ S)) :=
                    fun P Q S => by rw [← sep_assoc, sep_comm P Q, sep_assoc]
                  have hm_r0 : (array (t := i8) h.values vs.values ⋆
                      array (t := i32) h.arena vs.arena ⋆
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
                  · rintro Js initLits _ ⟨hinit_le, rfl⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hfail
                      · ftactic =>
                          rcases tryLit_row0Max_props hb (by omega) with
                            ⟨hsc_le, hhdr32, _, h4sc_le, _, _, hrm_le⟩
                          have hhdr_sc : (sc <<< 2#32).toNat = 4 * sc.toNat := by
                            rw [hsc_def, ← hsc_bv]; exact hhdr32
                          have hrm_sc : 4 * sc.toNat + (BitVec.truncate 32
                              ((h.scratch_cap - BitVec.zeroExtend 64 (sc <<< 2#32)) /
                                3#64)).toNat ≤ h.scratch_cap.toNat := by
                            rw [hsc_def]; simpa only [hsc_bv] using hrm_le
                          have ⟨_, hws_f0⟩ := tryLit_watch_bounds_of_inv hw.watches hf0
                            (List.getElem?_eq_getElem (by omega))
                            (List.getElem?_eq_getElem (by omega))
                          refine sbvaRow0Loop_wp hhdr_sc (by rw [hsb_len]; exact hrm_sc) hb hlen hw
                            hnod (by dsimp only; simp only [BitVec.toNat_setWidth]
                                     have := hb.wlen_le; omega) hws_f0 hm_r0 ?_
                          intro wi r0n fticks sb m_r0 hr0n_le hsb_r0_len hinv_r0 hm_r0_out
                          let vs_r0 := vs.set .scratch_buf sb
                          have hm_r0_tl :
                              (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs_r0 ⋆ R) m_r0 := by
                            rw [tryLit_split_row0_eq h vs_r0, show ArrSet h tryLitRow0Rest vs_r0 =
                              ArrSet h tryLitRow0Rest vs from ArrSet.congr_vals fun a ha => by
                                cases a <;> first | exact absurd ha (by decide) | rfl]
                            dsimp only [vs_r0, ArrVals.set]
                            let p_ew := Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec
                            simp only [sep_assoc] at hm_r0_out ⊢
                            rw [← sep_assoc (Eq (h.At hp))
                                  (array (t := i32) h.watch_vec vs.watch_vec),
                              hlc (array (t := i32) h.scratch_buf sb) p_ew,
                              hlc (array (t := i32) h.watch_stk vs.watch_stk) p_ew,
                              hlc (array (t := i32) h.arena vs.arena) p_ew] at hm_r0_out
                            dsimp only [p_ew] at hm_r0_out; simp only [sep_assoc] at hm_r0_out
                            rwa [hlc (array (t := i8) h.values vs.values) (Eq (h.At hp))]
                              at hm_r0_out
                          clear hm_r0 hm_r0_out
                          have hrm_le' : 4 * sc.toNat + r0n.toNat ≤ h.scratch_cap.toNat :=
                            Nat.le_trans (Nat.add_le_add_left
                              (by simpa [BitVec.truncate, BitVec.zeroExtend] using hr0n_le) _)
                              hrm_sc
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
                          have hsc_le' : sc.toNat ≤ 256 := hsc_def ▸ hsc_le
                          have hidx2 : (2#32 * sc).toNat = 2 * sc.toNat := by
                            simpa [BitVec.ofNat_toNat] using
                              tryLit_bv32_idx_mul_props hsc_le' (k := 2) (s := 0)
                                (by decide) (by omega)
                          have hidx3 : (3#32 * sc).toNat = 3 * sc.toNat := by
                            simpa [BitVec.ofNat_toNat] using
                              tryLit_bv32_idx_mul_props hsc_le' (k := 3) (s := 0)
                                (by decide) (by omega)
                          apply wp_join_state1 (fun x : BitVec 64 => x) (fun _ m'' => m'' = m_r0)
                          · rintro Js' asz' _ rfl
                            rw [Blocks.get_here]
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
                                    hlm_r0 (by rw [tryLit_arrSet_congr_set_ant]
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
                                  rw [← h_lm0_eq, ← h_sc0_eq, ← h_cp0_eq]
                                  clear hm_r0_tl hm_ant
                                  sym =>
                                    fsteps_nogrp; · ftactic =>
                                      rename_i _ pk_sb1 hpk1 hl1 _ _ pk_sb2 hpk2 _ _ _ pk_sb3
                                        hpk3 _ _ _ pk_sb4 hpk4 _ _ m_0 pk_lm hpk_lm hlm5 hm_0_raw
                                      let vs_0 :=
                                        (vs_r0.set .scratch_buf pk_sb4).set .lit_mark pk_lm
                                      have hm_0 : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs
                                          vs_0 ⋆ R) m_0 := by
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
                                          (fun _ _ => hpres0 _ (by omega) (by omega) (by omega)
                                            (by omega))
                                      have hbump0_eq : ((sc <<< 2#32) + r0n).toNat =
                                          4 * sc.toNat + r0n.toNat := by
                                        rw [BitVec.toNat_add, hhdr_sc, Nat.mod_eq_of_lt (by omega)]
                                      let vs_lm := (vs_r0.set .scratch_buf pk_sb4).set .lit_mark
                                        (vs_r0.lit_mark.set f0.toNat 1#8)
                                      refine sbvaStepLoop_wp hScan hPick hFilter hCommit rfl
                                        hb_0 hlen_0'
                                        (tryLit_witnessInv_congr_ws hw_0 hlv rfl rfl rfl rfl rfl rfl
                                          rfl rfl rfl rfl rfl rfl rfl)
                                        hnod (tryLit_mrkZero_of_eq_arr rfl rfl hmrk_r0) hdm hlv rfl
                                        rfl hsc_def hsc_pos hsc_le'
                                        (by change 4 * sc.toNat ≤ h.scratch_cap.toNat; omega)
                                        (by change 4 * sc.toNat ≤ ((sc <<< 2#32) + r0n).toNat
                                            rw [hbump0_eq]; omega)
                                        (by change ((sc <<< 2#32) + r0n).toNat ≤ _
                                            rw [hbump0_eq]; exact hrm_le') hf0
                                        (tryLitCountedInv_congr_scan (vs := vs_lm) (vs' := vs_0) rfl
                                          rfl (fun _ _ => rfl) hpk_lm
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
                                        ql' inc' oom' bva' asz'' rsz' vs_fin m_fin h1 h2 h3 h4 h5 h6
                                        h7 h8 _ h9 h10 h11 h12 hgu' h13 hm_fin
                                      exact hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl'
                                        qf' ql' inc' oom' bva' asz'' rsz' vs_fin m_fin h2 h3 h4 h5
                                        h6 h7 h8 h9 h10 h11 h12 hgu'
                                        (fun hok => ⟨by have := (h13 hok).1; dsimp [h1] at *; omega,
                                          (h13 hok).2⟩) hm_fin
                          · intro Js' _; dsimp only; sym => fsteps_nogrp <;> · ftactic => exact rfl
                  · intro Js _; dsimp only
                    have hle := tryLit_initLits_le init_cv h.cur_vars (by omega)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          simp only [ite_eq_left (show init_cv ≤ h.cur_vars from by assumption)]
                            at hle
                          dsimp only [HShiftLeft.hShiftLeft] at hle ⊢
                          exact ⟨by simp only [BitVec.toNat_ofNat] at hle ⊢; exact hle, rfl⟩
                      · ftactic =>
                          simp only [ite_eq_right (show ¬init_cv ≤ h.cur_vars from by assumption)]
                            at hle
                          dsimp only [HShiftLeft.hShiftLeft] at hle ⊢
                          exact ⟨by simp only [BitVec.toNat_ofNat] at hle ⊢; exact hle, rfl⟩

/-! ## 1b. `vibesat_sbva_factor` WP Proof -/

private c0_subexpr! sbvaMainLoopSub from vibesat_sbva_factor_body at
  [to_jnz 3, jnzF, to_call "kissat_factor_connect_clauses", callSkip, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group]
private c0_subexpr! sbvaEndExitSub from sbvaMainLoopSub at [body 0, body 0]
private c0_subexpr! sbvaPopStepSub from sbvaMainLoopSub at
  [body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group]
private c0_subexpr! sbvaTryScanSub from sbvaPopStepSub at [body 0]

private noncomputable def sbvaEndExitExpr := @sbvaEndExitSub
private noncomputable def sbvaPopStepExpr := @sbvaPopStepSub
private noncomputable def sbvaTryScanExpr := @sbvaTryScanSub

private def withBubbleDown (Γ : Env) : Env := fun f as rs xs m Q X =>
  if h : f = "kissat_bubble_down" ∧ as = [i64, i32] ∧ rs = [] then
    Heap.bubbleDownSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
  else Γ f as rs xs m Q X

private theorem has_bd_self (Γ : Env) :
    (withBubbleDown Γ).Has "kissat_bubble_down" Heap.bubbleDownSpec :=
  fun _ _ _ _ hs => by simp [withBubbleDown]; exact hs

private theorem has_bd_ne {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : f ≠ "kissat_bubble_down") (h : Γ.Has f S) : (withBubbleDown Γ).Has f S :=
  fun xs m Q X hs => by simp [withBubbleDown, hne]; exact h xs m Q X hs

mutual
private inductive DropUnbumpRel : ∀ {rs : List Ty}, Expr Val Cont rs → Expr Val Cont rs → Prop
  | ret {rs} (a : Tup (Arg Val) rs) : DropUnbumpRel (.ret a) (.ret a)
  | hlt {rs} : DropUnbumpRel (.hlt (rs := rs)) .hlt
  | let_ {bs rs} (op : Op Val bs) {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hk : ∀ v, DropUnbumpRel (k₁ v) (k₂ v)) : DropUnbumpRel (.let_ op k₁) (.let_ op k₂)
  | load {t rs} (a : Arg Val i64) {k₁ k₂ : Val t → Expr Val Cont rs}
      (hk : ∀ v, DropUnbumpRel (k₁ v) (k₂ v)) : DropUnbumpRel (.load t a k₁) (.load t a k₂)
  | store {t rs} (v : Arg Val t) (a : Arg Val i64) {k₁ k₂ : Expr Val Cont rs}
      (hk : DropUnbumpRel k₁ k₂) : DropUnbumpRel (.store v a k₁) (.store v a k₂)
  | jnz {rs} (c : Arg Val .bool) {t₁ t₂ e₁ e₂ : Expr Val Cont rs}
      (ht : DropUnbumpRel t₁ t₂) (he : DropUnbumpRel e₁ e₂) :
      DropUnbumpRel (.jnz c t₁ e₁) (.jnz c t₂ e₂)
  | jump {ts rs} (j : Cont ts) (as : Tup (Arg Val) ts) :
      DropUnbumpRel (.jump (rs := rs) j as) (.jump j as)
  | group {rs bss} {bs₁ bs₂ : Tup Cont bss → Blocks Val Cont rs bss}
      {e₁ e₂ : Tup Cont bss → Expr Val Cont rs}
      (hbs : ∀ js, DropUnbumpBlocksRel (bs₁ js) (bs₂ js))
      (he : ∀ js, DropUnbumpRel (e₁ js) (e₂ js)) :
      DropUnbumpRel (.group bs₁ e₁) (.group bs₂ e₂)
  | call {as bs rs} (f : Sym) (args : Tup (Arg Val) as) {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hne : f ≠ "kissat_bubble_down") (hk : ∀ v, DropUnbumpRel (k₁ v) (k₂ v)) :
      DropUnbumpRel (.call f args k₁) (.call f args k₂)
  | drop_unbump {rs} (hp : BitVec 64) {k₁ k₂ : Expr Val Cont rs} (hk : DropUnbumpRel k₁ k₂) :
      DropUnbumpRel (facUnbumpFreshExpr hp (BitVec.allOnes 64) k₁) k₂

private inductive DropUnbumpBlocksRel :
    ∀ {rs : List Ty} {bss : List (List Ty)}, Blocks Val Cont rs bss → Blocks Val Cont rs bss → Prop
  | nil {rs} : DropUnbumpBlocksRel (rs := rs) .nil .nil
  | cons {rs ts bss} {b₁ b₂ : Tup Val ts → Expr Val Cont rs} {bs₁ bs₂ : Blocks Val Cont rs bss}
      (hb : ∀ xs, DropUnbumpRel (b₁ xs) (b₂ xs)) (hbs : DropUnbumpBlocksRel bs₁ bs₂) :
      DropUnbumpBlocksRel (.cons b₁ bs₁) (.cons b₂ bs₂)
end

mutual
private theorem closed_dropUnbump {Γ : Env} {X : XPost} :
    ∀ {rs bss} {bs₁ bs₂ : Blocks Val Cont rs bss} {Q : Post rs} {Js : Tup Cont bss},
      DropUnbumpBlocksRel bs₁ bs₂ → Closed Γ Q X bs₂ Js → Closed (withBubbleDown Γ) Q X bs₁ Js
  | _, [], .nil, .nil, _, (), .nil, _ => trivial
  | _, _ :: _, .cons _ _, .cons _ _, _, (_, _), .cons hb hbs, hcl =>
    ⟨fun xs m hm => hcl.1 xs m (wp_dropUnbump (hb xs) hm), closed_dropUnbump hbs hcl.2⟩

private theorem wp_dropUnbump {Γ : Env} {X : XPost} :
    ∀ {rs} {e₁ e₂ : Expr Val Cont rs}, DropUnbumpRel e₁ e₂ →
      ∀ {Q : Post rs} {m : Mem 64}, wp (withBubbleDown Γ) Q X e₁ m → wp Γ Q X e₂ m
  | _, _, _, .ret _, _, _, h | _, _, _, .hlt, _, _, h | _, _, _, .jump _ _, _, _, h => h
  | _, _, _, .let_ _ hk, _, _, h => Op.wp_mono (fun r hr => wp_dropUnbump (hk r) hr) h
  | _, _, _, .load _ hk, _, _, ⟨v, hv, h⟩ => ⟨v, hv, wp_dropUnbump (hk v) h⟩
  | _, _, _, .store _ _ hk, _, _, ⟨hs, h⟩ => ⟨hs, wp_dropUnbump hk h⟩
  | _, _, _, .jnz _ ht he, _, _, ⟨h1, h2⟩ =>
    ⟨fun hc => wp_dropUnbump ht (h1 hc), fun hc => wp_dropUnbump he (h2 hc)⟩
  | _, _, _, .group hbs he, _, _, h =>
    fun Js hcl => wp_dropUnbump (he Js) (h Js (closed_dropUnbump (hbs Js) hcl))
  | _, _, _, .call f _ hne hk, _, _, ⟨P, E, hcall, hP, hE⟩ =>
    ⟨P, E, by simpa [withBubbleDown, hne] using hcall,
      fun r m' hp => wp_dropUnbump (hk r) (hP r m' hp), hE⟩
  | _, _, _, .drop_unbump _ hk, Q, _, h => by
    dsimp only [facUnbumpFreshExpr, facUnbumpFreshLoopExpr, cLet, cLd, wp, Op.wp, lift2, vals,
      Arg.val] at h
    rcases h with ⟨_, _, _, _, hgrp⟩
    refine wp_dropUnbump hk <| hgrp (fun _ m' => wp (withBubbleDown Γ) Q X _ m', ())
      ⟨fun (p1, ()) _ hb => ?_, trivial⟩
    dsimp only [wp, Op.wp, lift2, vals, Arg.val] at hb
    exact hb.2 (by simp [liftCmp, CmpOp.evalBits, BitVec.ult]; have := p1.isLt; omega)
end

private theorem sbva_end_exit_rel (hp tmPtr trPtr : BitVec 64) (hsz : BitVec 32) :
    DropUnbumpRel (facEndExitExpr hp (BitVec.allOnes 64) tmPtr trPtr hsz)
      (sbvaEndExitExpr hp tmPtr trPtr hsz) := by
  unfold sbvaEndExitExpr
  dsimp only [facEndExitExpr, sbvaEndExitSub, facStampAndFlushExpr, cLet, cLd, cSt]
  repeat (first
    | exact DropUnbumpRel.ret _ | exact DropUnbumpRel.hlt | exact DropUnbumpRel.jump _ _
    | refine DropUnbumpRel.drop_unbump _ ?_
    | refine DropUnbumpRel.let_ _ (fun _ => ?_) | refine DropUnbumpRel.load _ (fun _ => ?_)
    | refine DropUnbumpRel.store _ _ ?_ | refine DropUnbumpRel.jnz _ ?_ ?_
    | refine DropUnbumpRel.group (fun _ => ?_) (fun _ => ?_)
    | refine DropUnbumpRel.call _ _ (by decide) (fun _ => ?_)
    | exact DropUnbumpBlocksRel.nil | refine DropUnbumpBlocksRel.cons (fun _ => ?_) ?_)

private abbrev ZeroMem (hp : BitVec 64) (h : FullHdr) (ws tm tr : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.wsort ws ⋆ array (t := i32) h.tarjan_mark tm ⋆
    array (t := i32) h.tarjan_reach tr ⋆ R
fc_unfold ZeroMem

private abbrev MainMem (hp : BitVec 64) (h : FullHdr) (v8 : List (BitVec 8))
    (fl rp tm tr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values v8 ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm ⋆
    array (t := i32) h.tarjan_reach tr ⋆ R
fc_unfold MainMem

private def sbvaPushLitExpr (flPtr rpPtr tmPtr trPtr vb : BitVec 64)
    (lit hsz mask : BitVec 32) {rs : List Ty} (J : Cont [i32]) : Expr Val Cont rs :=
  cLet (OpCode.mul i64) (Arg.var vb, Arg.imm 4, ()) fun p1 =>
  cLet (OpCode.add i64) (Arg.var flPtr, Arg.var p1.fst, ()) fun p2 =>
  cLd i32 (Arg.var p2.fst) fun ld1 =>
  cLet (OpCode.and i32) (Arg.var ld1, Arg.imm mask, ()) fun p3 =>
  cLet (OpCode.cmp CmpOp.ne i32) (Arg.var p3.fst, Arg.imm 0, ()) fun p4 =>
  Expr.jnz (Arg.var p4.fst)
    (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun r =>
        Expr.jump J (Arg.var r.fst, ())) Blocks.nil) fun J2 =>
      cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun p5 =>
      cLet (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 =>
      cLet (OpCode.add i64) (Arg.var rpPtr, Arg.var p6.fst, ()) fun p7 =>
      cLd i32 (Arg.var p7.fst) fun ld2 =>
      cLet (OpCode.cmp CmpOp.ugt i32) (Arg.var ld2, Arg.imm 1, ()) fun p8 =>
      Expr.jnz (Arg.var p8.fst)
        (cLet (OpCode.zext 32 64) (Arg.var hsz, ()) fun p9 =>
         cLet (OpCode.mul i64) (Arg.var p9.fst, Arg.imm 4, ()) fun p10 =>
         cLet (OpCode.add i64) (Arg.var tmPtr, Arg.var p10.fst, ()) fun p11 =>
         cSt i32 (Arg.var lit) (Arg.var p11.fst)
         (cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun p12 =>
          cLet (OpCode.mul i64) (Arg.var p12.fst, Arg.imm 4, ()) fun p13 =>
          cLet (OpCode.add i64) (Arg.var trPtr, Arg.var p13.fst, ()) fun p14 =>
          cSt i32 (Arg.var hsz) (Arg.var p14.fst)
          (Expr.call (as := [i64, i64, i64, i32]) (bs := []) "kissat_factor_heap_up"
            (Arg.var tmPtr, Arg.var trPtr, Arg.var rpPtr, Arg.var hsz, ()) fun _ =>
           cLet (OpCode.add i32) (Arg.var hsz, Arg.imm 1, ()) fun p15 =>
           Expr.jump J2.fst (Arg.var p15.fst, ()))))
        (Expr.jump J2.fst (Arg.var hsz, ())))
    (Expr.jump J (Arg.var hsz, ()))

private theorem sbva_build_push_lit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    {hp flPtr rpPtr tmPtr trPtr : BitVec 64} {h_mem : FullHdr}
    (hfl_p : flPtr = h_mem.flags) (hrp_p : rpPtr = h_mem.repr)
    (htm_p : tmPtr = h_mem.tarjan_mark) (htr_p : trPtr = h_mem.tarjan_reach)
    {v8 : List (BitVec 8)} {fl rp tm tr : List (BitVec 32)} {Rb : Mem 64 → Prop} {m : Mem 64}
    {vb : BitVec 64} {lit hsz mask : BitVec 32} {J : Cont [i32]} {mv cv : Nat}
    (hmv_lt : h_mem.max_vars.toNat < 2 * dimacsBound)
    (hcv_eq : cv = h_mem.cur_vars.toNat) (hmv_eq : mv = h_mem.max_vars.toNat)
    (hcv_le : cv ≤ mv) (hvb_lt : vb.toNat < cv)
    (hfl_l : fl.length = mv) (hrp_l : rp.length = 2 * mv)
    (htm_l : tm.length = 2 * mv) (htr_l : tr.length = 2 * mv)
    (hlt : lit.toNat < 2 * cv) (hhsz_lt : hsz.toNat < 2 * cv)
    (htm_lt : ∀ i < hsz.toNat, (tm[i]?.getD 0#32).toNat < 2 * cv)
    (hm : MainMem hp h_mem v8 fl rp tm tr Rb m)
    (hJ : ∀ hsz' m',
      (hsz'.toNat ≤ hsz.toNat + 1 ∧ ∃ tm' tr',
        tm'.length = 2 * mv ∧ tr'.length = 2 * mv ∧
        (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * cv) ∧
        MainMem hp h_mem v8 fl rp tm' tr' Rb m') → J (hsz', ()) m') :
    wp Γ Q X (sbvaPushLitExpr flPtr rpPtr tmPtr trPtr vb lit hsz mask J) m := by
  unfold sbvaPushLitExpr; rw [hfl_p, hrp_p, htm_p, htr_p]
  dsimp only [cLet, cLd, cSt]; subst hcv_eq hmv_eq
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state1 (fun x : BitVec 32 => x)
          (fun hsz' mx => hsz'.toNat ≤ hsz.toNat + 1 ∧ ∃ tm' tr',
            tm'.length = 2 * h_mem.max_vars.toNat ∧ tr'.length = 2 * h_mem.max_vars.toNat ∧
            (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h_mem.cur_vars.toNat) ∧
            MainMem hp h_mem v8 fl rp tm' tr' Rb mx)
        · rintro J2 hsz' m' hpkg; rw [Blocks.get_here, wp_jump]; exact hJ hsz' m' hpkg
        · intro J2 _; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i pk_tm hpk_tm _ _ _ pk_tr hpk_tr _ hm_tr
                obtain ⟨htm', htr', htm_le⟩ :=
                  fac_heap_push_lists hcv_le rfl htm_l htr_l hlt hhsz_lt htm_lt hpk_tm hpk_tr
                refine fac_heapUp_arr hUp (h := h_mem) hmv_lt hcv_le hrp_l htm' htr'
                  (Nat.le_refl _) hhsz_lt htm_le
                  (by simpa only [MainMem, sep_assoc] using hm_tr) ?_
                intro tm' tr' m' htm'' htr'' htm'_le hm'
                have hhsz_n : (hsz + (1 : BitVec 32)).toNat = hsz.toNat + 1 := by
                  have hmv_un := hmv_lt; unfold dimacsBound at hmv_un
                  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                sym => fsteps_nogrp; · ftactic =>
                  exact ⟨by rw [hhsz_n]; exact Nat.le_refl _, tm', tr', htm'', htr'',
                    fun i hi => htm'_le i (by rw [hhsz_n] at hi; omega),
                    by simpa only [MainMem, sep_assoc] using hm'⟩
            · ftactic => exact ⟨Nat.le_succ _, tm, tr, htm_l, htr_l, htm_lt, hm⟩
    · ftactic => exact ⟨Nat.le_succ _, tm, tr, htm_l, htr_l, htm_lt, hm⟩

private structure FacStepSt (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) (hp : BitVec 64)
    (R : Mem 64 → Prop) (F_m : List (List Nat)) (h_m : FullHdr) (vs_m : ArrVals)
    (m : Mem 64) : Prop where
  hb : FactorHdrBounds h_m
  hlen : ArrLensOk h_m factorAllArrs vs_m
  hw : FactorWitnessInv F0 F_m h_m vs_m
  hnod : ArenaVarsNodup h_m.arena_len.toNat vs_m.arena
  hmrk : MrkZero h_m vs_m
  hlm : LmZero h_m vs_m
  hdm : h_m.dense_mode ≠ 0#64
  h_cv_le : h.cur_vars.toNat ≤ h_m.cur_vars.toNat
  h_al_le : h.arena_len.toNat ≤ h_m.arena_len.toNat
  h_refs : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
    r ∈ arenaClauseRefs vs_m.arena h_m.arena_len.toNat
  h_te_le : h.trail_end.toNat ≤ h_m.trail_end.toNat
  h_gu23 : vs_m.glue_used[23]? = vs.glue_used[23]?
  hlw0 : h_m.cur_level = 0#64
  h_is_all : h_m = factorAllHdr h h_m.cur_vars h_m.arena_len h_m.arena_garbage h_m.wlen
    h_m.wusable h_m.trail_end h_m.unassigned h_m.unflushed h_m.num_irred h_m.num_binary
    h_m.heap_len h_m.q_first h_m.q_last h_m.inconsistent h_m.oom h_m.bva_cnt h_m.q_cur_stamp
    h_m.q_search_idx h_m.q_search_stamp h_m.ant_sz h_m.res_sz
  hm : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) m

private theorem sbva_try_scan_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {F_m : List (List Nat)} {h h_m : FullHdr} {vs vs_m : ArrVals}
    {R : Mem 64 → Prop} {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {J_loop : Cont [i32]} {m : Mem 64}
    (htm_p : tmPtr = h_m.tarjan_mark) (htr_p : trPtr = h_m.tarjan_reach)
    (hrp_p : rpPtr = h_m.repr) (hfl_p : flPtr = h_m.flags) (hval_p : valPtr = h_m.values)
    (hst : FacStepSt F0 h vs hp R F_m h_m vs_m m)
    (hlit_lt : lit.toNat < 2 * h_m.cur_vars.toNat) (hhsz_le : hsz'.toNat ≤ 2 * h_m.cur_vars.toNat)
    (htm_lt : ∀ i < hsz'.toNat, (vs_m.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat)
    (hJ : ∀ (st' : Nat × BitVec 32) (m' : Mem 64),
      factorMainMeasure h.max_vars.toNat st'.1 st'.2.toNat <
        factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) →
      MainLoopInv F0 h vs hp R st' m' → J_loop (st'.2, PUnit.unit) m') :
    wp Γ Q X
      (sbvaTryScanExpr hp initCv tmPtr trPtr flPtr rpPtr valPtr (J_loop, ()) lit hsz') m := by
  rcases hst with ⟨hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m, hdm_m, h_cv_le, h_al_le, h_refs,
    h_te_le, h_gu23, hlw0_m, h_is_all, hm⟩
  unfold sbvaTryScanExpr; dsimp only [sbvaTryScanSub, cLet, cLd, cSt]
  have hmv_lt := hb_m.max_vars_lt; unfold dimacsBound at hmv_lt; have hcv_mv := hb_m.cur_vars_le
  have hu_div : (lit >>> 1#32).toNat = lit.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hfl_l : vs_m.flags.length = h_m.max_vars.toNat := hlen_m .flags (by decide)
  have hval_l : vs_m.values.length = 2 * h_m.max_vars.toNat := hlen_m .values (by decide)
  have hrp_l : vs_m.repr.length = 2 * h_m.max_vars.toNat := hlen_m .repr (by decide)
  have hu_fl : (BitVec.setWidth 64 (lit >>> 1#32)).toNat < vs_m.flags.length := by
    rw [BitVec.toNat_setWidth, hu_div, Nat.mod_eq_of_lt (by omega)]; omega
  have hlit_val : (BitVec.setWidth 64 lit).toNat < vs_m.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
  have hlit_rp : (BitVec.setWidth 64 lit).toNat < vs_m.repr.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
  have hlt_step : factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat hsz'.toNat <
      factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) :=
    factorMainMeasure_lt_of_hsz (Nat.lt_succ_self _)
  have hml_m : MainLoopInv F0 h vs hp R (h_m.cur_vars.toNat, hsz') m :=
    ⟨F_m, h_m, vs_m, rfl, hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m, hdm_m, h_cv_le,
      h_al_le, h_refs, h_te_le, h_gu23, hlw0_m, h_is_all, hhsz_le, htm_lt, hm⟩
  rw [hfl_p, hrp_p, hval_p]
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state1 (fun mask : BitVec 32 => mask) (fun _ mx => mx = m)
        · rintro Js_2 mask mx hmx_eq; rw [hmx_eq, Blocks.get_here]; dsimp only
          have hmf := arrSet_carve_sep facFilterArrs_sub factorAllArrs_nodup facFilterArrs_nodup hm
          generalize hRf : ArrSet h_m (factorAllArrs.filter fun x =>
            decide ¬x ∈ facFilterArrs) vs_m ⋆ R = Rf
          have hmf' : (Eq (h_m.At hp) ⋆ array (t := Ty.bits 8) h_m.values vs_m.values ⋆
              array (t := i32) h_m.flags vs_m.flags ⋆ array (t := i32) h_m.repr vs_m.repr ⋆ Rf) m :=
            by rw [← hRf]; simpa only [facFilterArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
              sep_emp, sep_assoc] using hmf
          clear hmf
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            all_goals
              (ftactic =>
                rename_i mf pk_fl hpk_fl hpk_len hmf_out
                let vs_f := vs_m.set .flags pk_fl
                have hlen_f : ArrLensOk h_m factorAllArrs vs_f :=
                  fac_arrLensOk_congr (FullHdr.CfgEq.refl h_m) hlen_m fun a _ => by
                    cases a <;> first | rfl | exact hpk_len
                have hm_f : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_f ⋆ R) mf := by
                  have h1 : (Eq (h_m.At hp) ⋆ ArrSet h_m facFilterArrs vs_f ⋆ Rf) mf := by
                    simpa only [facFilterArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
                      sep_assoc, vs_f, FullHdr.At] using hmf_out
                  rw [← hRf] at h1
                  simpa only [sep_assoc] using arrSet_uncarve_sep facFilterArrs_sub
                    factorAllArrs_nodup facFilterArrs_nodup (FullHdr.CfgEq.refl h_m)
                    (fun a ha hna => facSetFlags_out a ha hna) (by simpa only [sep_assoc] using h1)
                have hw_f : FactorWitnessInv F0 F_m h_m vs_f :=
                  fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl
                first
                | exact hJ (h_m.cur_vars.toNat, hsz') mf hlt_step
                    ⟨F_m, h_m, vs_f, rfl, hb_m, hlen_f, hw_f, hnod_m, hmrk_m, hlm_m, hdm_m,
                      h_cv_le, h_al_le, h_refs, h_te_le, h_gu23, hlw0_m, h_is_all, hhsz_le, htm_lt,
                      hm_f⟩
                | (clear hmf' hmf_out hRf Rf
                   apply wp_join_state1 (fun x : BitVec 32 => x)
                     (fun hsz3 mx => ∃ cv3 : Nat,
                       factorMainMeasure h.max_vars.toNat cv3 hsz3.toNat <
                         factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) ∧
                       MainLoopInv F0 h vs hp R (cv3, hsz3) mx)
                   · rintro Js_3 hsz3 m3 ⟨cv3, hlt3, hml3⟩
                     rw [Blocks.get_here, wp_jump]; exact hJ (cv3, hsz3) m3 hlt3 hml3
                   · intro Js_3 hJs_3; dsimp only
                     have hm_try := arrSet_carve_sep factorTryLitArrs_sub_all factorAllArrs_nodup
                       factorTryLitArrs_nodup hm_f
                     refine wp_call_of_spec _ _ (hTry (hp, lit, initCv, ()) mf _ _
                       ⟨F0, F_m, h_m, vs_f, _, hb_m,
                         arrLensOk_mono factorTryLitArrs_sub_all hlen_f, hw_f, hnod_m, hmrk_m,
                         hlm_m, hdm_m, hlit_lt, by simpa only [sep_assoc] using hm_try, ?_⟩)
                     intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
                       bva' asz' rsz' vs_sub m_t h_t hb_t hlen_sub hw_ex hnod_t hmrk_t hlm_t
                       hdm_t ht_cv_le ht_al_le ht_refs ht_te_le ht_gu23 hok_bva hm_t
                     obtain ⟨F_t, hw_t⟩ := hw_ex
                     let vs_t := facSetTryLit vs_sub vs_f
                     have hcfg_mt := factorTryLitHdr_cfgEq h_m cv' al' ag' wl' wu' te' unass' unfl'
                       ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
                     have hlen_t := facSetTryLit_arrLensOk hcfg_mt hlen_sub hlen_f
                     have hm_t_rw : (Eq (h_t.At hp) ⋆ ArrSet h_t factorTryLitArrs vs_t ⋆
                         (ArrSet h_m (factorAllArrs.filter fun x =>
                           decide ¬x ∈ factorTryLitArrs) vs_f ⋆ R)) m_t := by
                       rw [ArrSet.congr_vals (h := h_t) (as := factorTryLitArrs)
                         (vs := vs_sub) (vs' := vs_t) (fun a ha => by
                           cases a <;> first | rfl | exact absurd ha (by decide))]
                       simpa only [sep_assoc, FullHdr.At] using hm_t
                     have hm_t_all' : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs_t ⋆ R) m_t := by
                       simpa only [sep_assoc] using arrSet_uncarve_sep factorTryLitArrs_sub_all
                         factorAllArrs_nodup factorTryLitArrs_nodup hcfg_mt
                         (fun a ha hna => facSetTryLit_out a ha hna) hm_t_rw
                     have h_t_all := fac_tryLitHdr_of_allHdr h h_m h_is_all cv' al' ag' wl' wu' te'
                       unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
                     have hw_t' : FactorWitnessInv F0 F_t h_t vs_t :=
                       fac_witnessInv_arrs hw_t rfl rfl rfl rfl rfl rfl rfl rfl
                     have htm_lt_t : ∀ i < hsz'.toNat,
                         (vs_t.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat := by
                       intro i hi; have := htm_lt i hi
                       change (vs_m.tarjan_mark[i]?.getD 0#32).toNat < _; omega
                     have h_refs_t := fac_arenaClauseRefs_mono_trans h_refs ht_refs
                     have hmv_m : h_m.max_vars = h.max_vars := by rw [h_is_all]; rfl
                     have hmv_t : h_t.max_vars = h_m.max_vars := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have htm_mt : h_m.tarjan_mark = h_t.tarjan_mark := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have htr_mt : h_m.tarjan_reach = h_t.tarjan_reach := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have hrp_mt : h_m.repr = h_t.repr := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have hgu23_t : vs_t.glue_used[23]? = vs.glue_used[23]? := ht_gu23.trans h_gu23
                     cases ok with
                     | false =>
                       apply wp_jnz_false rfl; rw [wp_jump]
                       have hlt_ok : factorMainMeasure h.max_vars.toNat h_t.cur_vars.toNat
                           hsz'.toNat < factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat
                             (hsz'.toNat + 1) := by
                         by_cases hlt : h_m.cur_vars.toNat < h_t.cur_vars.toNat
                         · have := hb_t.cur_vars_le
                           have := congrArg BitVec.toNat (hmv_t.trans hmv_m)
                           exact factorMainMeasure_lt_of_cv hlt (by omega) (by omega)
                         · rw [show h_t.cur_vars.toNat = h_m.cur_vars.toNat by omega]
                           exact factorMainMeasure_lt_of_hsz (Nat.lt_succ_self _)
                       exact hJs_3 hsz' m_t ⟨h_t.cur_vars.toNat, hlt_ok,
                         F_t, h_t, vs_t, rfl, hb_t, hlen_t, hw_t', hnod_t, hmrk_t, hlm_t,
                         hdm_t, by omega, by omega, h_refs_t, by omega, hgu23_t,
                         hw_t'.cur_level_zero, h_t_all, by dsimp only; omega, htm_lt_t, hm_t_all'⟩
                     | true =>
                       obtain ⟨hcv_strict, bk, hbva⟩ := hok_bva rfl
                       apply wp_jnz_true rfl
                       exact fac_touch_scan_wp hCap hUpd
                         (htm_p.trans htm_mt) (htr_p.trans htr_mt) hrp_mt.symm
                         hb_t hlen_t hw_t' hlm_t (by omega) htm_lt_t hbva hm_t_all'
                         (fun hsz'' vs'' m'' hhsz''_le hlen'' hlm'' hout'' hwv'' htm'' hm'' =>
                           have hlt_t : factorMainMeasure h.max_vars.toNat h_t.cur_vars.toNat
                               hsz''.toNat < factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat
                                 (hsz'.toNat + 1) := by
                             have := hb_t.cur_vars_le
                             have := congrArg BitVec.toNat (hmv_t.trans hmv_m)
                             exact factorMainMeasure_lt_of_cv hcv_strict (by omega) (by omega)
                           have h_out : ∀ a, a ∉ facUpdLoopArrs → a ≠ .lit_mark →
                               a ∈ factorAllArrs → vs''.get a = vs_t.get a :=
                             fun a hna hnl ha => hout'' a ha hna hnl
                           have hw'' : FactorWitnessInv F0 F_t h_t vs'' :=
                             fac_witnessInv_arrs hw_t'
                             (h_out .arena (by decide) (by decide) (by decide))
                             (h_out .values (by decide) (by decide) (by decide))
                             (h_out .trail (by decide) (by decide) (by decide))
                             (h_out .level (by decide) (by decide) (by decide))
                             (h_out .trail_pos (by decide) (by decide) (by decide))
                             (h_out .reason (by decide) (by decide) (by decide)) hwv''
                             (h_out .watch_stk (by decide) (by decide) (by decide))
                           hJs_3 hsz'' m'' ⟨h_t.cur_vars.toNat, hlt_t,
                             F_t, h_t, vs'', rfl, hb_t, hlen'', hw'',
                             by rw [show vs''.arena = vs''.get .arena from rfl,
                                  h_out .arena (by decide) (by decide) (by decide)]; exact hnod_t,
                             fun v hv => by
                               rw [show vs''.mark = vs''.get .mark from rfl,
                                 h_out .mark (by decide) (by decide) (by decide)]
                               exact hmrk_t v hv,
                             hlm'', hdm_t, by omega, by omega,
                             by rw [show vs''.arena = vs''.get .arena from rfl,
                                  h_out .arena (by decide) (by decide) (by decide)]; exact h_refs_t,
                             by omega,
                             by change (vs''.get .glue_used)[23]? = _
                                rw [h_out .glue_used (by decide) (by decide) (by decide)]
                                exact hgu23_t,
                             hw''.cur_level_zero, h_t_all, hhsz''_le, htm'', hm''⟩)))
        · intro Js_2 _; dsimp only; sym => fsteps_nogrp <;> · ftactic => rfl

private theorem sbva_pop_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {F_m : List (List Nat)} {h h_m : FullHdr} {vs vs_m : ArrVals}
    {R : Mem 64 → Prop} {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {J_loop : Cont [i32]} {m : Mem 64}
    (htm_p : tmPtr = h_m.tarjan_mark) (htr_p : trPtr = h_m.tarjan_reach)
    (hrp_p : rpPtr = h_m.repr) (hfl_p : flPtr = h_m.flags) (hval_p : valPtr = h_m.values)
    (hst : FacStepSt F0 h vs hp R F_m h_m vs_m m)
    (hlit_lt : lit.toNat < 2 * h_m.cur_vars.toNat) (hhsz_lt : hsz'.toNat < 2 * h_m.cur_vars.toNat)
    (htm_lt : ∀ i < hsz'.toNat + 1, (vs_m.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat)
    (hJ : ∀ (st' : Nat × BitVec 32) (m' : Mem 64),
      factorMainMeasure h.max_vars.toNat st'.1 st'.2.toNat <
        factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) →
      MainLoopInv F0 h vs hp R st' m' → J_loop (st'.2, PUnit.unit) m') :
    wp Γ Q X
      (sbvaPopStepExpr hp initCv tmPtr trPtr flPtr rpPtr valPtr (J_loop, ()) lit hsz') m := by
  unfold sbvaPopStepExpr; dsimp only [sbvaPopStepSub, cLet, cLd, cSt]
  have hmv_lt := hst.hb.max_vars_lt; unfold dimacsBound at hmv_lt; have hcv_mv := hst.hb.cur_vars_le
  have hfl_l : vs_m.flags.length = h_m.max_vars.toNat := hst.hlen .flags (by decide)
  have htm_l : vs_m.tarjan_mark.length = 2 * h_m.max_vars.toNat :=
    hst.hlen .tarjan_mark (by decide)
  have htr_l : vs_m.tarjan_reach.length = 2 * h_m.max_vars.toNat :=
    hst.hlen .tarjan_reach (by decide)
  have hrp_l : vs_m.repr.length = 2 * h_m.max_vars.toNat := hst.hlen .repr (by decide)
  apply wp_join_state (α := PUnit) (fun x => x)
    (fun _ mx => ∃ vs_1 : ArrVals, FacStepSt F0 h vs hp R F_m h_m vs_1 mx ∧
      (∀ i < hsz'.toNat, (vs_1.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat))
  · rintro Js_1 ⟨⟩ mx ⟨vs_1, hst1, htm1⟩; rw [Blocks.get_here]
    change wp Γ Q X
      (sbvaTryScanExpr hp initCv tmPtr trPtr flPtr rpPtr valPtr (J_loop, ()) lit hsz') mx
    exact sbva_try_scan_wp hCap hTry hUpd htm_p htr_p hrp_p hfl_p hval_p hst1 hlit_lt
      (by omega) htm1 hJ
  · intro Js_1 _; dsimp only; rw [htm_p, htr_p, hrp_p]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hhsz_pos : 0 < hsz'.toNat := ‹0 < hsz'.toNat›
          have hm_c := arrSet_carve_sep facMainArrs_sub factorAllArrs_nodup facMainArrs_nodup hst.hm
          generalize hRm : ArrSet h_m (factorAllArrs.filter fun x =>
            decide ¬x ∈ facMainArrs) vs_m ⋆ R = Rm
          have hm_c' : (Eq (h_m.At hp) ⋆ array (t := i8) h_m.values vs_m.values ⋆
              array (t := i32) h_m.flags vs_m.flags ⋆ array (t := i32) h_m.repr vs_m.repr ⋆
              array (t := i32) h_m.tarjan_mark vs_m.tarjan_mark ⋆
              array (t := i32) h_m.tarjan_reach vs_m.tarjan_reach ⋆ Rm) m := by
            rw [← hRm]; simpa only [facMainArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
              sep_emp, sep_assoc] using hm_c
          clear hm_c
          have h0_tm : (0 : BitVec 64).toNat < vs_m.tarjan_mark.length := by change 0 < _; omega
          have hsz_tm : (BitVec.setWidth 64 hsz').toNat < vs_m.tarjan_mark.length := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
          sym =>
            fsteps_nogrp; · tactic =>
              rename_i pk_tm hpk_tm _ _
              have hpk_tm0 : pk_tm[0]?.getD 0#32 = vs_m.tarjan_mark[hsz'.toNat] := by
                rw [hpk_tm]; exact list_getElem_set_self' vs_m.tarjan_mark
                  (by omega : 0 < vs_m.tarjan_mark.length) vs_m.tarjan_mark[hsz'.toNat] 0#32
              have hlast_lt : (vs_m.tarjan_mark[hsz'.toNat]).toNat < 2 * h_m.cur_vars.toNat := by
                simpa [List.getElem?_eq_getElem (by omega : hsz'.toNat < vs_m.tarjan_mark.length)]
                  using htm_lt hsz'.toNat (by omega)
              have hpk_len : pk_tm.length = 2 * h_m.max_vars.toNat := by rw [hpk_tm]; simp [htm_l]
              have hpk0_tr : (BitVec.setWidth 64 pk_tm[0]).toNat < vs_m.tarjan_reach.length := by
                rw [BitVec.toNat_setWidth, show pk_tm[0] = pk_tm[0]?.getD 0#32 by
                  simp [List.getElem?_eq_getElem (by omega : 0 < pk_tm.length)], hpk_tm0,
                  Nat.mod_eq_of_lt (by omega)]; omega
              sym =>
                fsteps_nogrp; · ftactic =>
                  rename_i pk_tr _ hpk_tr hm2
                  refine fac_heapDown_arr hDown (by unfold dimacsBound; exact hmv_lt) hcv_mv hrp_l
                    hpk_len (by rw [hpk_tr]; simp [htr_l]) (by omega) hhsz_pos
                    (fun i hi => by
                      rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with rfl | _
                      · rw [hpk_tm0]; exact hlast_lt
                      · rw [hpk_tm, list_getElem_set_ne' _ (by omega)]; exact htm_lt i (by omega))
                    (by simpa only [sep_assoc] using hm2) ?_
                  intro tm' tr' m'' htm' htr' htm'' hm''
                  sym => fsteps_nogrp; · ftactic =>
                    let vs_1 := facSetMain vs_m vs_m.flags tm' tr'
                    have h1 : (Eq (h_m.At hp) ⋆ ArrSet h_m facMainArrs vs_1 ⋆ Rm) m'' := by
                      simpa only [facMainArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                        sep_emp, sep_assoc, vs_1, FullHdr.At, facSetMain] using hm''
                    rw [← hRm] at h1
                    exact ⟨vs_1, ⟨hst.hb, facSetMain_arrLensOk hst.hlen hfl_l htm' htr',
                      fac_witnessInv_arrs hst.hw rfl rfl rfl rfl rfl rfl rfl rfl,
                      hst.hnod, hst.hmrk, hst.hlm, hst.hdm, hst.h_cv_le, hst.h_al_le, hst.h_refs,
                      hst.h_te_le, hst.h_gu23, hst.hlw0, hst.h_is_all,
                      by simpa only [sep_assoc] using arrSet_uncarve_sep facMainArrs_sub
                          factorAllArrs_nodup facMainArrs_nodup (FullHdr.CfgEq.refl h_m)
                          (fun a ha hna => facSetMain_out a ha hna)
                          (by simpa only [sep_assoc] using h1)⟩, htm''⟩
      · ftactic => exact ⟨vs_m, hst, fun i hi => htm_lt i (by omega)⟩

private theorem sbva_main_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64} {initHsz : BitVec 32} {m : Mem 64}
    (htm_p : tmPtr = h.tarjan_mark) (htr_p : trPtr = h.tarjan_reach)
    (hrp_p : rpPtr = h.repr) (hfl_p : flPtr = h.flags) (hval_p : valPtr = h.values)
    (hmin : MainLoopInv F0 h vs hp R (h.cur_vars.toNat, initHsz) m)
    (hQ : ∀ (res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' qcs'
        qsi' qss' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' qcs' qsi' qss' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorAllArrs vs' →
      (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
      h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
      h.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h.trail_end.toNat ≤ h'.trail_end.toNat → vs'.glue_used[23]? = vs.glue_used[23]? →
      res = 1#64 → (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' →
      Q (res, PUnit.unit) m') :
    wp Γ Q X (sbvaMainLoopSub hp initCv tmPtr trPtr flPtr rpPtr valPtr initHsz) m := by
  dsimp only [sbvaMainLoopSub, cLet, cLd, cSt]
  apply wp_while_state (α := Nat × BitVec 32) (fun (_, s) => (s, PUnit.unit))
    (fun (cv, s) => factorMainMeasure h.max_vars.toNat cv s.toNat) (MainLoopInv F0 h vs hp R)
  · intro Js hJs; exact hJs (h.cur_vars.toNat, initHsz) m hmin
  · rintro Js ⟨cv, hsz⟩ mx ⟨F_m, h_m, vs_m, hcv_m, hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m,
        hdm_m, h_cv_le, h_al_le, h_refs, h_te_le, h_gu23_m, hlw0_m, h_is_all, hhsz_le, htm_lt,
        hm_x⟩ hrec
    dsimp only at hcv_m hhsz_le htm_lt; rw [Blocks.get_here]; dsimp only
    have hcfg_tm : h_m.tarjan_mark = h.tarjan_mark := by rw [h_is_all]; rfl
    have hcfg_tr : h_m.tarjan_reach = h.tarjan_reach := by rw [h_is_all]; rfl
    have hcfg_rp : h_m.repr = h.repr := by rw [h_is_all]; rfl
    have hcfg_fl : h_m.flags = h.flags := by rw [h_is_all]; rfl
    have hcfg_vl : h_m.values = h.values := by rw [h_is_all]; rfl
    apply wp_join_state (α := PUnit) (fun x => x)
      (fun _ m_x => (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) m_x)
    · rintro J2 ⟨⟩ m_x hmx; rw [Blocks.get_here]
      change wp Γ Q X (sbvaEndExitExpr hp tmPtr trPtr hsz) m_x
      exact wp_dropUnbump (sbva_end_exit_rel hp tmPtr trPtr hsz) <|
        fac_end_exit_wp (has_bd_ne (by decide) hExtGet) (has_bd_ne (by decide) hExtSet)
          (has_bd_ne (by decide) hFlush) (has_bd_self Γ)
          (htm_p.trans hcfg_tm.symm) (htr_p.trans hcfg_tr.symm)
          hb_m hlen_m hw_m hnod_m hmrk_m hlm_m hdm_m h_cv_le h_al_le h_refs h_te_le h_gu23_m
          hlw0_m h_is_all hmx hQ
    · intro J2 _; dsimp only
      have hmv_lt := hb_m.max_vars_lt; unfold dimacsBound at hmv_lt; have hcv_mv := hb_m.cur_vars_le
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hhsz_pos : 0 < hsz.toNat := ‹0 < hsz.toNat›
            have htm_l : vs_m.tarjan_mark.length = 2 * h_m.max_vars.toNat :=
              hlen_m .tarjan_mark (by decide)
            have htr_l : vs_m.tarjan_reach.length = 2 * h_m.max_vars.toNat :=
              hlen_m .tarjan_reach (by decide)
            have h0_tm : (0 : BitVec 64).toNat < vs_m.tarjan_mark.length := by change 0 < _; omega
            have hm_ez := arrSet_carve_sep facEndZeroArrs_sub factorAllArrs_nodup
              facEndZeroArrs_nodup hm_x
            generalize hRe : ArrSet h_m (factorAllArrs.filter fun x =>
              decide ¬x ∈ facEndZeroArrs) vs_m ⋆ R = Re
            have hm_ez' : (Eq (h_m.At hp) ⋆ array (t := i32) h_m.tarjan_mark vs_m.tarjan_mark ⋆
                array (t := i32) h_m.tarjan_reach vs_m.tarjan_reach ⋆ Re) mx := by
              rw [← hRe]; simpa only [facEndZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                sep_emp, sep_assoc] using hm_ez
            clear hm_ez
            have htm0_lt : (vs_m.tarjan_mark[0]).toNat < 2 * h_m.cur_vars.toNat := by
              simpa [List.getElem?_eq_getElem (by omega : 0 < vs_m.tarjan_mark.length)] using
                htm_lt 0 hhsz_pos
            have htm0_tr : (BitVec.setWidth 64 vs_m.tarjan_mark[0]).toNat <
                vs_m.tarjan_reach.length := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
            rw [htm_p, htr_p, ← hcfg_tm, ← hcfg_tr]
            sym =>
              fsteps_nogrp; · ftactic =>
                rename_i m1 pk_tr hpk_tr _ hm1
                have hpk_tr_len : pk_tr.length = 2 * h_m.max_vars.toNat := by
                  rw [hpk_tr]; simp [htr_l]
                let vs_1 := facSetTmTr vs_m vs_m.tarjan_mark pk_tr
                have hm_1 : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_1 ⋆ R) m1 := by
                  have h1 : (Eq (h_m.At hp) ⋆ ArrSet h_m facEndZeroArrs vs_1 ⋆ Re) m1 := by
                    simpa only [facEndZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                      sep_emp, sep_assoc, vs_1, FullHdr.At, facSetTmTr] using hm1
                  rw [← hRe] at h1
                  simpa only [sep_assoc] using arrSet_uncarve_sep facEndZeroArrs_sub
                    factorAllArrs_nodup facEndZeroArrs_nodup (FullHdr.CfgEq.refl h_m)
                    (fun a ha hna => facSetTmTr_out a ha hna) (by simpa only [sep_assoc] using h1)
                have hsz1_nat : (hsz - 1).toNat = hsz.toNat - 1 := by
                  rw [BitVec.toNat_sub, show (1 : BitVec 32).toNat = 1 from rfl]; omega
                rw [hcfg_tm, ← htm_p, hcfg_tr, ← htr_p]
                change wp Γ Q X (sbvaPopStepExpr hp initCv tmPtr trPtr flPtr rpPtr valPtr
                  (Js, ()) vs_m.tarjan_mark[0] (hsz - 1)) m1
                exact sbva_pop_step_wp hCap hDown hTry hUpd
                  (htm_p.trans hcfg_tm.symm) (htr_p.trans hcfg_tr.symm)
                  (hrp_p.trans hcfg_rp.symm) (hfl_p.trans hcfg_fl.symm)
                  (hval_p.trans hcfg_vl.symm)
                  ⟨hb_m, facSetTmTr_arrLensOk hlen_m htm_l hpk_tr_len,
                    fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl,
                    hnod_m, hmrk_m, hlm_m, hdm_m, h_cv_le, h_al_le, h_refs, h_te_le, h_gu23_m,
                    hlw0_m, h_is_all, hm_1⟩
                  htm0_lt (by rw [hsz1_nat]; omega)
                  (fun i hi => htm_lt i (by rw [hsz1_nat] at hi; omega))
                  (fun st' m'' hmeas hmin' => hrec st' m'' (by
                    rwa [hcv_m, hsz1_nat, Nat.sub_add_cancel hhsz_pos] at hmeas) hmin')
        · ftactic => exact hm_x
        · ftactic => exact hm_x
        · ftactic => exact hm_x
        · ftactic => exact hm_x

public theorem vibesat_sbva_factor_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hConn : Γ.Has "kissat_factor_connect_clauses" factorConnectClausesSpec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    (hExtGet : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" extSet64Spec) :
    ∀ a m Q X, factorSpec a m Q X → Func.wp Γ vibesat_sbva_factor_body a m Q X := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hlw, hnod, hmrk, hlm, hdm, hm, hQ⟩
  have hret1 : Q (1#64, ()) m := by
    have hself := factorAllHdr_self h
    exact hQ 1#64 h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end
      h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
      h.inconsistent h.oom h.bva_cnt h.q_cur_stamp h.q_search_idx h.q_search_stamp
      h.ant_sz h.res_sz vs m hb hlen ⟨F_cur, hself ▸ hlw⟩ hnod hmrk hlm
      (hself ▸ hdm) (Nat.le_refl _) (Nat.le_refl _) (fun _ hr => hr) (Nat.le_refl _)
      rfl rfl (by simpa only [hself] using hm)
  dsimp only [Func.wp, vibesat_sbva_factor_body]
  sym =>
    fsteps_nogrp; fcall hCap; fsteps_nogrp
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic =>
        have hm_conn := arrSet_carve_sep factorConnectArrs_sub_all factorAllArrs_nodup
          factorConnectArrs_nodup hm
        refine wp_call_of_spec _ _ (hConn (hp, ()) m _ _
          ⟨F_cur, h, vs, _, hb, arrLensOk_mono factorConnectArrs_sub_all hlen,
            hlw.cur_level_zero, hdm, hlw.arena, hlw.watches,
            level0WitnessInv_watchValsSound hlw, hm_conn, ?_⟩)
        intro wlen1 wu1 oom1 fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1 m1
          h1 vs1_raw hb1 hlen1 hfw1 hm1
        let vs1 := facSetConnect vs fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1
        have hh1_eq : h1 = (factorFlushHdr h wlen1 wu1).set_oom oom1 := rfl
        obtain ⟨hcfg1, hlen1_all, hw1, hnod1, hmrk1, hlm1, hdm1, hm1_all⟩ :=
          fac_conn_post hlen hlw hnod hmrk hlm hdm hh1_eq (by dsimp [vs1_raw]; cases vs; rfl)
            hlen1 hfw1 hm1
        clear hm1 hm hm_conn
        generalize hR1 : ArrSet h1 factorAllArrs vs1 ⋆ R = R1
        have hm1_sep : (Eq (h1.At hp) ⋆ R1) m1 := by
          rw [← hR1]; simpa only [sep_assoc] using hm1_all
        clear hm1_all
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← hR1] at hm1_sep
              refine wp_call_of_spec _ _ ((factorFlushLargeArr_of_spec factorAllArrs hFlush)
                (hp, ()) m1 _ _ ⟨h1, F_cur, vs1, R, watchPushArrs_sub_all, factorAllArrs_nodup,
                  factorHdrBounds_toWatch hb1, hlen1_all,
                  factorWatchesInv_toBinFlush hw1.watches,
                  by simpa only [sep_assoc] using hm1_sep, ?_⟩)
              intro wvec2 wstk2 ws2 wlen2 wu2 m2 h2 vs2 hb2 hlen2 hinv2 hm2
              sym => fsteps_nogrp; ftactic =>
                exact fac_oom_flush_q hh1_eq rfl hlw.cur_level_zero hb1 hw1
                  hnod1 hmrk1 hlm1 hdm1 hb2 hlen2 (hinv2 h2.arena_len.toNat vs2.arena).1 rfl hm2
                  rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) rfl hQ
          · ftactic =>
              rename_i m1a hm1a
              let h1a := h1.set_ant_sz budget
              have hcfg1a : h1.CfgEq h1a := by
                rw [show h1a = h1.set_ant_sz budget from rfl, hh1_eq,
                  factorFlushHdr_oom_to_tryLitHdr, factorTryLitHdr_set_ant_sz]
                exact FullHdr.CfgEq.trans (FullHdr.CfgEq.symm hcfg1)
                  (factorTryLitHdr_cfgEq h h.cur_vars h.arena_len h.arena_garbage wlen1 wu1
                    h.trail_end h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len
                    h.q_first h.q_last h.inconsistent oom1 h.bva_cnt budget h.res_sz)
              rw [← hR1, ArrSet.congr_hdr hcfg1a] at hm1a
              have hm_z := arrSet_carve_sep facZeroArrs_sub factorAllArrs_nodup facZeroArrs_nodup
                (by simpa only [h1a, sep_assoc] using hm1a)
              clear hm1_sep hm1a hR1 R1
              generalize hRz : ArrSet h1a (factorAllArrs.filter fun x =>
                decide ¬x ∈ facZeroArrs) vs1 ⋆ R = Rz
              have hm_z' : ZeroMem hp h1a vs1.wsort vs1.tarjan_mark vs1.tarjan_reach Rz m1a := by
                rw [← hRz]; simpa only [ZeroMem, facZeroArrs, ArrSet, ArrSet.sepL, arrset_simp,
                  List.map, sep_emp, sep_assoc] using hm_z
              clear hm_z
              have hmx_eq : h1.max_vars = h.max_vars := by rw [hh1_eq]; rfl
              have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hmx_eq ▸ hb1.max_vars_lt
              unfold dimacsBound at hmv_lt
              have hmx2 := fac_bv64_shl1_toNat (x := h.max_vars) (by omega)
              apply wp_while_state1 (id : BitVec 64 → BitVec 64)
                (fun zi => 2 * h.max_vars.toNat - zi.toNat)
                (fun zi mx => zi.toNat ≤ 2 * h.max_vars.toNat ∧
                  ∃ ws tm tr, ws.length = 2 * h.max_vars.toNat ∧
                    tm.length = 2 * h.max_vars.toNat ∧ tr.length = 2 * h.max_vars.toNat ∧
                    ZeroMem hp h1a ws tm tr Rz mx)
              · intro Jz hJz
                exact hJz 0#64 m1a ⟨Nat.zero_le _, vs1.wsort, vs1.tarjan_mark, vs1.tarjan_reach,
                  by rw [← hmx_eq]; exact hlen1_all .wsort (by decide),
                  by rw [← hmx_eq]; exact hlen1_all .tarjan_mark (by decide),
                  by rw [← hmx_eq]; exact hlen1_all .tarjan_reach (by decide), hm_z'⟩
              · rintro Jz zi mz ⟨hzi_le, ws_z, tm_z, tr_z, hwsz, htmz, htrz, hmz⟩ hrecz
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have : zi.toNat < 2 * h.max_vars.toNat := hc
                      change 2 * h.max_vars.toNat - (zi + 1#64).toNat <
                        2 * h.max_vars.toNat - zi.toNat
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]; omega
                  · ftactic =>
                      have : zi.toNat < 2 * h.max_vars.toNat := hc
                      rename_i pk_ws _ hpk_ws _ _ pk_tm _ hpk_tm _ _ pk_tr _ hpk_tr hm_tr
                      change (zi + 1#64).toNat ≤ 2 * h.max_vars.toNat ∧ _
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                      exact ⟨by omega, pk_ws, pk_tm, pk_tr,
                        by rw [hpk_ws]; simp [hwsz], by rw [hpk_tm]; simp [htmz],
                        by rw [hpk_tr]; simp [htrz],
                        by simpa only [ZeroMem, sep_assoc] using hm_tr⟩
                  · ftactic =>
                      clear hrecz
                      let vs_z := facSetZero vs1 ws_z tm_z tr_z
                      obtain ⟨_, hcfg_z, hh1a_mv, hh1a_cv, hh1a_lvl, hlen_z, hw_z, hmrk_z,
                          hlm_z, hm_b⟩ :=
                        fac_zero_exit_prep hh1_eq hcfg1 hlw.cur_level_zero hlen1_all hw1 hmrk1
                          hlm1 hwsz htmz htrz (by
                            rw [← hRz] at hmz; simpa only [ZeroMem, sep_assoc] using hmz)
                      clear hm_z' hmz hRz Rz
                      generalize hRb : ArrSet h1a (factorAllArrs.filter fun x =>
                        decide ¬x ∈ facMainArrs) vs_z ⋆ R = Rb
                      have hm_b' : MainMem hp h1a vs_z.values vs_z.flags vs_z.repr
                          vs_z.tarjan_mark vs_z.tarjan_reach Rb mz := by
                        rw [← hRb]; simpa only [MainMem, facMainArrs, ArrSet, ArrSet.sepL,
                          arrset_simp, List.map, sep_emp, sep_assoc] using hm_b
                      clear hm_b
                      have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hmx_eq ▸ hb1.cur_vars_le
                      have hv8_l : vs_z.values.length = 2 * h.max_vars.toNat :=
                        hh1a_mv ▸ hlen_z .values (by decide)
                      have hfl_l : vs_z.flags.length = h.max_vars.toNat :=
                        hh1a_mv ▸ hlen_z .flags (by decide)
                      have hrp_l : vs_z.repr.length = 2 * h.max_vars.toNat :=
                        hh1a_mv ▸ hlen_z .repr (by decide)
                      let BuildPost := fun (bnd : Nat) (hsz' : BitVec 32) (mx : Mem 64) =>
                        hsz'.toNat ≤ bnd ∧ ∃ tm tr,
                          tm.length = 2 * h.max_vars.toNat ∧ tr.length = 2 * h.max_vars.toNat ∧
                          (∀ i < hsz'.toNat, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                          MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm tr Rb mx
                      apply wp_while_state (α := BitVec 32 × BitVec 64)
                        (fun (hsz, v) => (hsz, v, ())) (fun (_, v) => h.cur_vars.toNat - v.toNat)
                        (fun (hsz, v) mx => v.toNat ≤ h.cur_vars.toNat ∧
                          BuildPost (2 * v.toNat) hsz mx)
                      · intro Jb hJb
                        exact hJb (0#32, 0#64) mz ⟨Nat.zero_le _, Nat.zero_le _, vs_z.tarjan_mark,
                          vs_z.tarjan_reach, hh1a_mv ▸ hlen_z .tarjan_mark (by decide),
                          hh1a_mv ▸ hlen_z .tarjan_reach (by decide),
                          fun _ hi => absurd hi (Nat.not_lt_zero _), hm_b'⟩
                      · rintro Jb ⟨hsz, vb⟩ mb
                          ⟨hvb_le, hhsz_le, tm_b, tr_b, htmb, htrb, htm_lt, hmb⟩ hrecb
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hvb_lt : vb.toNat < h.cur_vars.toNat := hc
                              have hvb1 : (vb + 1#64).toNat = vb.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              have push_step : ∀ {rs} {Q' : Post rs}
                                  {tm_c tr_c : List (BitVec 32)} {mc : Mem 64}
                                  (mask lit curHsz : BitVec 32) (J : Cont [i32]),
                                  tm_c.length = 2 * h.max_vars.toNat →
                                  tr_c.length = 2 * h.max_vars.toNat →
                                  lit.toNat < 2 * h.cur_vars.toNat →
                                  curHsz.toNat < 2 * h.cur_vars.toNat →
                                  (∀ i < curHsz.toNat,
                                    (tm_c[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
                                  MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm_c tr_c Rb mc →
                                  (∀ hsz' m', BuildPost (curHsz.toNat + 1) hsz' m' →
                                    J (hsz', ()) m') →
                                  wp Γ Q' X (sbvaPushLitExpr h.flags h.repr h.tarjan_mark
                                    h.tarjan_reach vb lit curHsz mask J) mc :=
                                fun mask lit curHsz J htm_c htr_c hlit hc_lt htm_c_lt hmc hJ =>
                                  sbva_build_push_lit_wp hUp (flPtr := h.flags) (rpPtr := h.repr)
                                    (tmPtr := h.tarjan_mark) (trPtr := h.tarjan_reach)
                                    (h_mem := h1a)
                                    (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                    (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                    (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                    (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                    (hh1a_mv ▸ hmv_lt) (congrArg BitVec.toNat hh1a_cv.symm)
                                    (congrArg BitVec.toNat hh1a_mv.symm) hcv_le hvb_lt
                                    hfl_l hrp_l htm_c htr_c hlit hc_lt htm_c_lt hmc hJ
                              apply wp_join_state1 (fun x : BitVec 32 => x)
                                (BuildPost (2 * vb.toNat + 2))
                              · rintro Js0 hsz' mb' ⟨hhsz', tm', tr', htm', htr', htm'_lt, hmb'⟩
                                rw [Blocks.get_here]; dsimp only
                                sym => fsteps_nogrp; · tactic =>
                                  exact hrecb (hsz', vb + 1#64) mb'
                                    (by change h.cur_vars.toNat - (vb + 1#64).toNat <
                                          h.cur_vars.toNat - vb.toNat; rw [hvb1]; omega)
                                    ⟨by rw [hvb1]; omega, by rw [hvb1]; omega,
                                      tm', tr', htm', htr', htm'_lt, hmb'⟩
                              · intro Js0 _; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hpl_nat := fac_bv32_of_u64_shl1 (v := vb) (by omega)
                                      have hnl_nat := fac_bv32_shl1_or1 (v := vb) (by omega)
                                      apply wp_join_state1 (fun x : BitVec 32 => x)
                                        (BuildPost (2 * vb.toNat + 1))
                                      · rintro Js1 hsz1 mb1
                                          ⟨hhsz1_le, tm1, tr1, htm1, htr1, htm1_lt, hmb1⟩
                                        rw [Blocks.get_here]; dsimp only
                                        apply wp_join_state1 (fun x : BitVec 32 => x)
                                          (BuildPost (2 * vb.toNat + 2))
                                        · rintro Js2 hsz2 mb2 _; rw [Blocks.get_here]; dsimp only
                                          sym => fsteps_nogrp
                                        · intro Js2 hJs2; dsimp only
                                          exact push_step 64#32 _ hsz1 Js2 htm1 htr1
                                            (by change (BitVec.setWidth 32 (vb <<< 1#64) |||
                                                  1#32).toNat < _; rw [hnl_nat]; omega)
                                            (by omega) htm1_lt hmb1 (fun hsz2 m2 ⟨_, r2⟩ =>
                                              hJs2 hsz2 m2 ⟨by omega, r2⟩)
                                      · intro Js1 hJs1; dsimp only
                                        exact push_step 32#32 _ hsz Js1 htmb htrb
                                          (by change (BitVec.setWidth 32 (vb <<< 1#64)).toNat < _
                                              rw [hpl_nat]; omega)
                                          (by omega) htm_lt hmb (fun hsz1 m1 ⟨_, r1⟩ =>
                                            hJs1 hsz1 m1 ⟨by omega, r1⟩)
                                  · ftactic => exact ⟨by omega, tm_b, tr_b, htmb, htrb, htm_lt, hmb⟩
                                  · ftactic => exact ⟨by omega, tm_b, tr_b, htmb, htrb, htm_lt, hmb⟩
                          · tactic =>
                              clear hrecb
                              let vs_m := facSetMain vs_z vs_z.flags tm_b tr_b
                              have hm_b_all :
                                  (Eq (h1a.At hp) ⋆ ArrSet h1a factorAllArrs vs_m ⋆ R) mb := by
                                have h1 :
                                    (Eq (h1a.At hp) ⋆ ArrSet h1a facMainArrs vs_m ⋆ Rb) mb := by
                                  simpa only [facMainArrs, MainMem, ArrSet, ArrSet.sepL,
                                    arrset_simp, List.map, sep_emp, sep_assoc, vs_m, FullHdr.At,
                                    facSetMain] using hmb
                                rw [← hRb] at h1
                                simpa only [sep_assoc] using arrSet_uncarve_sep facMainArrs_sub
                                  factorAllArrs_nodup facMainArrs_nodup (FullHdr.CfgEq.refl h1a)
                                  (fun a ha hna => facSetMain_out a ha hna)
                                  (by simpa only [sep_assoc] using h1)
                              have h_is_all : h1a = factorAllHdr h h1a.cur_vars h1a.arena_len
                                  h1a.arena_garbage h1a.wlen h1a.wusable h1a.trail_end
                                  h1a.unassigned h1a.unflushed h1a.num_irred h1a.num_binary
                                  h1a.heap_len h1a.q_first h1a.q_last h1a.inconsistent h1a.oom
                                  h1a.bva_cnt h1a.q_cur_stamp h1a.q_search_idx h1a.q_search_stamp
                                  h1a.ant_sz h1a.res_sz := by
                                dsimp only [h1a]; rw [hh1_eq]
                                exact fac_h1a_allHdr h wlen1 wu1 oom1 budget
                              exact sbva_main_loop_wp hCap hExtGet hExtSet hFlush hDown hTry hUpd
                                rfl rfl rfl rfl rfl
                                ⟨F_cur, h1a, vs_m, hh1a_cv ▸ rfl,
                                  factorHdrBounds_set_ant_sz hb1 budget,
                                  facSetMain_arrLensOk hlen_z (by rw [hh1a_mv]; exact hfl_l)
                                    (by rw [hh1a_mv]; exact htmb) (by rw [hh1a_mv]; exact htrb),
                                  fac_witnessInv_arrs hw_z rfl rfl rfl rfl rfl rfl rfl rfl,
                                  hnod1, hmrk_z, hlm_z, hdm1,
                                  by rw [hh1a_cv]; exact Nat.le_refl _,
                                  by rw [h_is_all]; exact Nat.le_refl _, fun _ hr => hr,
                                  by rw [h_is_all]; exact Nat.le_refl _, rfl, hh1a_lvl, h_is_all,
                                  by dsimp only; rw [hh1a_cv]; omega, htm_lt, hm_b_all⟩
                                hQ

end

/-! ## 2. `vibesat_sbva_preprocess` WP Proof -/

set_option framecalc.fcall.v2 true
open scoped LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

fc_unfold ProbeMem

private abbrev FlagMem (hp : BitVec 64) (h1 : FullHdr) (ext1 : List (BitVec 64))
    (vs1 : ArrVals) (R : Mem 64 → Prop) (fl : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags fl ⋆
    (array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 (probeArrs.filter (· ∉ [.values, .flags])) vs1 ⋆ swpSchedRegion h1 ⋆ R)
fc_unfold FlagMem

private theorem probeDenseInv_set_flags {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {fl' : List (BitVec 32)} (hdn : ProbeDenseInv F0 h vs) :
    ProbeDenseInv F0 h (vs.set .flags fl') :=
  let ⟨F_cur, hdW⟩ := hdn; ⟨F_cur, { hdW with witness := { hdW.witness with } }⟩

@[reducible] private def frameHdr {h h' : FullHdr} (_ : DenseHdrFrame h h') := h'
@[reducible] private def relExt {e e' : List (BitVec 64)} (_ : M6ExtW2aRel e e') := e'
@[reducible] private def lensVals {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (_ : ArrLensOk h as vs) := vs
@[reducible] private def lenList {α : Type} {xs : List α} {n : Nat} (_ : xs.length = n) := xs

private theorem norm_post_hm {hp : BitVec 64} {h h1 : FullHdr} {ext1 : List (BitVec 64)}
    {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hc : h.CfgEq h1) (hv : vs0 = vs1)
    (hm : (Eq (h1.At hp) ⋆ (array64 (hp - 2304#64) ext1 ⋆
      (ArrSet h1 probeArrs vs0 ⋆ (swpSchedRegion h ⋆ R)))) m) :
    (ProbeMem hp h1 ext1 vs1 ⋆ R) m := by
  subst hv; rw [← swpSchedRegion_cfgEq hc] at hm; unfold ProbeMem; framecalc using hm

private theorem bind_wp_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : ∀ m', m' = m → wp Γ Q X e m') : wp Γ Q X e m :=
  h m rfl

public theorem vibesat_sbva_preprocess_wp (Γ : Env)
    (hEnter : Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec)
    (hFactor : Γ.Has "vibesat_sbva_factor" factorSpec)
    (hResume : Γ.Has "kissat_resume_sparse_nosort" resumeSparseNosortSpec) :
    ∀ a m Q X, sbvaPreprocessSpec a m Q X →
      Func.wp Γ vibesat_sbva_preprocess_body a m Q X := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hsp, hm, hQ⟩
  have hret1 : Q (1#64, ()) m :=
    hQ 1#64 h ext vs m hm6 (FullHdr.CfgEq.refl h) hb hlen (Nat.le_refl _)
      (Or.inl rfl) (fun h20 => by simp at h20) (fun _ => hsp) hm
  have hret20 : h.inconsistent ≠ 0#64 → Q (20#64, ()) m := fun hinc =>
    hQ 20#64 h ext vs m hm6 (FullHdr.CfgEq.refl h) hb hlen (Nat.le_refl _)
      (Or.inr rfl) (fun _ => probeSparseInv_inconsistent_unsat hsp hinc)
      (fun h1 => by simp at h1) hm
  unfold Func.wp vibesat_sbva_preprocess_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret20 hc
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · fjoin0! (fun m_fin =>
        ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals),
          M6Geom hp ext' ∧ h.CfgEq h' ∧ ProbeHdrBounds h' ∧ ArrLensOk h' probeArrs vs' ∧
          h'.fuel.toNat ≤ h.fuel.toNat ∧ ProbeSparseInv F0 h' vs' ∧
          (ProbeMem hp h' ext' vs' ⋆ R) m_fin)
      · fsteps_nogrp; · ftactic =>
          exact hQ 1#64 _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_›
            (Or.inl rfl) (fun h20 => by simp at h20) (fun _ => ‹_›) ‹_›
      · ftactic =>
          have ⟨F_cur, hspW⟩ := hsp
          have _ := hb.dense; have _ := hb.caps
          have _ : ∃ F_cur, CoreWitnessInv F0 F_cur h vs := ⟨F_cur, hspW.witness⟩
          have _ := hspW.watch_ok; have _ := hspW.arena_nodup; have _ := hspW.last_learned
          have _ : h.dense_mode ≠ 0#64 → h.oom = 0#64 := fun hdnz => absurd hspW.dense_zero hdnz
        fcall! hEnter using hm
        ftactic =>
          have hfr1 := ‹DenseHdrFrame h _›
          let h1 := frameHdr hfr1; let ext1 := relExt ‹M6ExtW2aRel ext _›
          let vs1_e := lensVals ‹ArrLensOk h1 enterDenseArrs _›
          let vs1 := mergeArrVals enterDenseArrs vs1_e vs
          replace hm := norm_post_hm hfr1.cfg (vs1 := vs1) rfl hm
          have hb1 := probeHdrBounds_of_denseFrame hfr1 ‹_› hb
          have hlen1 := arrLensOk_merge_sub hfr1.cfg ‹_› hlen
        fsteps_nogrp
        · ftactic =>
            have hdn1 : ProbeDenseInv F0 h1 vs1 :=
              probeDenseInv_of_enterDense hfr1 hsp ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
                ‹_› ‹_› ‹_› (‹_ = true → _› ‹_›) ‹_› ‹_›
            have hvals1_len : vs1.values.length = 2 * h1.max_vars.toNat := hlen1 .values (by decide)
            have hfl1_len : vs1.flags.length = h1.max_vars.toNat := hlen1 .flags (by decide)
            have hcv1_le := hb1.dense.cur_vars_le; have hmx1_lt := hb1.dense.max_vars_lt
            unfold dimacsBound at hmx1_lt; fbox_ctx hctx := [hdn1, hb1, hlen1]
          floop_inv
            (inv := fun (v, ()) m2 => v.toNat ≤ h1.cur_vars.toNat ∧
              ∃ fl2, fl2.length = vs1.flags.length ∧ FlagMem hp h1 ext1 vs1 R fl2 m2)
            (μ := fun (v, ()) => h1.cur_vars.toNat - v.toNat)
          · fsteps_nogrp; · ftactic =>
              refine ⟨Nat.zero_le _, vs1.flags, rfl, ?_⟩
              unfold ProbeMem at hm; fcarve [.values, .flags] at hm
              simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
              framecalc using hm
          · fsteps_nogrp
            · fjoin0! (fun m3 =>
                ∃ fl3, fl3.length = vs1.flags.length ∧ FlagMem hp h1 ext1 vs1 R fl3 m3)
              · fsteps_nogrp
                · ftactic => c0_grind
                · ftactic => exact ⟨by c0_grind, _, ‹_›, by framecalc⟩
              · fsteps_nogrp
                · ftactic => refine ⟨_, ?_, by framecalc⟩; c0_grind
                · ftactic => exact ⟨_, ‹_›, by framecalc⟩
                · ftactic => exact ⟨_, ‹_›, by framecalc⟩
            · funbox_ctx hctx => [hdn1, hb1, hlen1]
              ftactic =>
                refine bind_wp_mem fun m2 hm2_eq => ?_; subst hm2_eq
                have hfl2_len := ‹List.length _ = vs1.flags.length›
                let fl2 := lenList hfl2_len
                have hm2_p : (ProbeMem hp h1 ext1 (vs1.set .flags fl2) ⋆ R) m2 := by
                  unfold ProbeMem; fcarve [.values, .flags]
                  rw [show ArrSet h1 (probeArrs.filter (· ∉ [.values, .flags]))
                      (vs1.set .flags fl2) =
                    ArrSet h1 (probeArrs.filter (· ∉ [.values, .flags])) vs1 by arr_congr]
                  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; framecalc
                refine wp_call_of_spec _ _
                  (hFactor (hp, budget, ()) m2 _ X
                    (Kissat.Proofs.Full.probe_factor_le (hp, budget, ()) m2 _ X
                      ⟨F0, h1, ext1, _, R, ‹M6Geom hp ext1›, hb1,
                       arrLensOk_set hlen1 .flags fl2 (hfl2_len.trans (hlen1 .flags (by decide))),
                       probeDenseInv_set_flags hdn1,
                       by simpa [probeEmpFrame, sep_emp] using hm2_p, ?_⟩))
                intro _rf h2 vs3 m3 hcfg2 hb2 hlen3 hdn3 _hcv2 hfl2 _hrf _hm20 hm3_raw
                have hm3 : (ProbeMem hp h2 ext1 vs3 ⋆ R) m3 := by
                  simpa [probeEmpFrame, sep_emp] using hm3_raw
                clear hm2_p hm3_raw
                have ⟨F_cur3, hdW3⟩ := hdn3
                have _ := hb2.dense; have _ := hb2.caps
                have _ : Level0WitnessInv F0 F_cur3 h2 vs3 :=
                  hdW3.witness.toLevel0 hdW3.cur_level_zero
                have _ := hdW3.arena_nodup; have _ := hdW3.last_learned; have _ := hdW3.dense_nz
                sym =>
                  fcall! hResume using hm3
                  ftactic =>
                    have hfr4 := ‹DenseHdrFrame h2 _›
                    let h4 := frameHdr hfr4; let ext4 := relExt ‹M6ExtW2aRel ext1 _›
                    let vs4_r := lensVals ‹ArrLensOk h4 resumeSparseArrs _›
                    let vs4 := mergeArrVals resumeSparseArrs vs4_r vs3
                    replace hm := norm_post_hm hfr4.cfg (vs1 := vs4) rfl hm
                    have hb4 := probeHdrBounds_of_denseFrame hfr4 ‹_› hb2
                    have hlen4 := arrLensOk_merge_sub hfr4.cfg ‹_› hlen3
                    have hcfg_all := (hfr1.cfg.trans hcfg2).trans hfr4.cfg
                    have hfl_all := Nat.le_trans ‹h4.fuel.toNat ≤ h2.fuel.toNat›
                      (Nat.le_trans hfl2 ‹h1.fuel.toNat ≤ h.fuel.toNat›)
                  fsteps_nogrp
                  · ftactic =>
                      exact hQ 20#64 h4 ext4 vs4 _ ‹_› hcfg_all hb4 hlen4 hfl_all (Or.inr rfl)
                        (fun _ => ‹_ = 20#64 → F0.Unsat› (by dsimp [h4] at *; c0_grind))
                        (fun h1 => by simp at h1) hm
                  · ftactic =>
                      exact ⟨h4, ext4, vs4, ‹_›, hcfg_all, hb4, hlen4, hfl_all,
                        probeSparseInv_of_resume hfr4 hdn3 ⟨_, ‹Level0WitnessInv F0 _ h4 vs4_r›⟩
                          (‹_ ≠ 20#64 → _› (by dsimp [h4] at *; c0_grind)) ‹_› ‹_› ‹_› ‹_›, hm⟩
        · ftactic =>
            have hsp1 := probeSparseInv_of_enterDense_fail hfr1 hsp
              ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
              (‹_ = false → _› ‹_›) ‹_› ‹_› ‹_› (‹_ = false → _› ‹_›) ‹_› ‹_›
            exact hQ 20#64 h1 ext1 vs1 _ ‹_› hfr1.cfg hb1 hlen1 ‹h1.fuel.toNat ≤ h.fuel.toNat›
              (Or.inr rfl) (fun _ => probeSparseInv_inconsistent_unsat hsp1 hc)
              (fun h1 => by simp at h1) hm
        · ftactic =>
            have hsp1 := probeSparseInv_of_enterDense_fail hfr1 hsp
              ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
              (‹_ = false → _› ‹_›) ‹_› ‹_› ‹_› (‹_ = false → _› ‹_›) ‹_› ‹_›
            exact ⟨h1, ext1, vs1, ‹_›, hfr1.cfg, hb1, hlen1,
              ‹h1.fuel.toNat ≤ h.fuel.toNat›, hsp1, hm⟩

/-! ## 3. Canonical `TableImpl` Assembly for `Vibesat.Sbva` -/

/-- Upstream Kissat dependencies required by `Vibesat.Sbva.Src.fns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_factor_steps_cap", [i64], [i32], factorStepsCapSpec, true⟩
  , ⟨"kissat_factor_connect_clauses", [i64], [], factorConnectClausesSpec, true⟩
  , ⟨"kissat_factor_flush_large", [i64], [], factorFlushLargeSpec, true⟩
  , ⟨"kissat_factor_heap_up", [i64, i64, i64, i32], [], factorHeapUpSpec, true⟩
  , ⟨"kissat_factor_heap_down", [i64, i64, i64, i32, i32], [], factorHeapDownSpec, true⟩
  , ⟨"kissat_factor_scan_candidates", [i64, i32, i32, i64], [i32], factorScanCandidatesSpec, true⟩
  , ⟨"kissat_factor_pick_candidate", [i64, i32, i32], [i32], factorPickCandidateSpec, true⟩
  , ⟨"kissat_factor_filter_row", [i64, i32, i32, i32, i32, i32], [i32], factorFilterRowSpec, true⟩
  , ⟨"kissat_factor_commit", [i64, i32], [.bool], factorCommitSpec, true⟩
  , ⟨"kissat_factor_update_literal", [i64, i64, i64, i64, i64, i64], [i32],
      factorUpdateLiteralSpec, true⟩
  , ⟨"kissat_ext_get64", [i64, i64], [i64], extGet64Spec, true⟩
  , ⟨"kissat_ext_set64", [i64, i64, i64], [], extSet64Spec, true⟩
  , ⟨"kissat_enter_dense_mode_extended", [i64, .bool], [.bool], enterDenseModeExtendedSpec, true⟩
  , ⟨"kissat_resume_sparse_nosort", [i64], [i64], resumeSparseNosortSpec, true⟩ ]

public theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.fns.map Fn.sig := by decide

private theorem sat_at {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl) (i : Nat)
    {nm : String} {as bs : List Ty} {S : Spec as bs}
    (hmem : tbl[i]? = some ⟨nm, as, bs, S, true⟩) (hxf : S.XFree) : Γ.Has nm S :=
  Env.Sat.has hSat (List.mem_of_getElem? hmem) hxf

public theorem cert (Γ : Env) (hDeps : Γ.Sat deps) (hSelf : Γ.Sat Spec.specs) :
    TableImpl Γ Src.fns Spec.specs := by
  have hCap := sat_at hDeps 0 rfl (by unfold factorStepsCapSpec; xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_hop1_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_hop2_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_build_wp Γ
      (sat_at hSelf 0 rfl sbvaVig3Hop1Spec_xfree) (sat_at hSelf 1 rfl sbvaVig3Hop2Spec_xfree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_eval_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_scan_candidates_wp Γ
      (sat_at hDeps 5 rfl factorScanCandidatesSpec_xfree)
      (sat_at hSelf 2 rfl sbvaVig3BuildSpec_xfree) (sat_at hSelf 3 rfl sbvaVig3EvalSpec_xfree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_try_literal_wp Γ hCap
      (sat_at hSelf 4 rfl factorScanCandidatesSpec_xfree)
      (sat_at hDeps 6 rfl (by unfold factorPickCandidateSpec; xfree))
      (sat_at hDeps 7 rfl (by unfold factorFilterRowSpec; xfree))
      (sat_at hDeps 8 rfl (by unfold factorCommitSpec; xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_factor_wp Γ hCap
      (sat_at hDeps 1 rfl (by unfold factorConnectClausesSpec; xfree))
      (sat_at hDeps 2 rfl (by unfold factorFlushLargeSpec; xfree))
      (sat_at hDeps 3 rfl (by unfold factorHeapUpSpec; xfree))
      (sat_at hDeps 4 rfl (by unfold factorHeapDownSpec; xfree))
      (sat_at hSelf 5 rfl factorTryLiteralSpec_xfree)
      (sat_at hDeps 9 rfl (by unfold factorUpdateLiteralSpec; xfree))
      (sat_at hDeps 10 rfl (by unfold extGet64Spec; xfree))
      (sat_at hDeps 11 rfl (by unfold extSet64Spec; xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_preprocess_wp Γ
      (sat_at hDeps 12 rfl enterDenseModeExtendedSpec_xfree)
      (sat_at hSelf 6 rfl factorSpec_xfree) (sat_at hDeps 13 rfl resumeSparseNosortSpec_xfree)⟩,
    trivial⟩

end LeanQbe.T.Examples.Vibesat.Sbva.Proofs
