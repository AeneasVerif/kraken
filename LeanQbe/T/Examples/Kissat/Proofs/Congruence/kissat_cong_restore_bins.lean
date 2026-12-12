/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_restore_bins
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness of `kissat_cong_restore_bins`
(`Proofs.Congruence.kissat_cong_restore_bins`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private def rbArrs : List ArrayFieldTag := congRestoreBinsArrs ++ [.wsort]

private theorem rbArrs_nodup : rbArrs.Nodup := by decide
private theorem assignUnitArrs_sub_rb : assignUnitArrs ⊆ rbArrs := by decide
private theorem watchPushArrs_sub_rb : watchPushArrs ⊆ rbArrs := by decide

private theorem rb_carve_assignUnit (h : FullHdr) (vs : ArrVals) :
    ArrSet h rbArrs vs =
      (ArrSet h assignUnitArrs vs ⋆ ArrSet h (rbArrs.filter (· ∉ assignUnitArrs)) vs) :=
  ArrSet.carve assignUnitArrs assignUnitArrs_sub_rb rbArrs_nodup (by decide)

private theorem rb_carve_watchPush (h : FullHdr) (vs : ArrVals) :
    ArrSet h rbArrs vs =
      (ArrSet h watchPushArrs vs ⋆ ArrSet h (rbArrs.filter (· ∉ watchPushArrs)) vs) :=
  ArrSet.carve watchPushArrs watchPushArrs_sub_rb rbArrs_nodup (by decide)

private theorem rb_carve_values (h : FullHdr) (vs : ArrVals) :
    ArrSet h rbArrs vs =
      (array (t := i8) h.values vs.values ⋆ ArrSet h (rbArrs.filter (· ≠ .values)) vs) := by
  have hsub : [.values] ⊆ rbArrs := by decide
  rw [ArrSet.carve [.values] hsub rbArrs_nodup (by decide)]
  simp only [ArrSet, ArrSet.sepL, List.map, arrset_simp, Std.ExtHashMap.sep_emp]
  rfl

private theorem rb_denseHdrBounds_set_nb (h : FullHdr) (nb' : BitVec 64)
    (hb : DenseHdrBounds h) : DenseHdrBounds (h.set_num_binary nb') :=
  { max_vars_lt := hb.max_vars_lt
    arena_cap_lt := hb.arena_cap_lt
    wcap_lt := hb.wcap_lt
    cur_vars_le := hb.cur_vars_le
    arena_len_le := hb.arena_len_le
    wlen_le := hb.wlen_le
    trail_end_le := hb.trail_end_le
    propagated_le := hb.propagated_le }

private theorem rb_denseHdrBounds_set_inc (h : FullHdr) (inc' : BitVec 64)
    (hb : DenseHdrBounds h) : DenseHdrBounds (h.set_inconsistent inc') :=
  { max_vars_lt := hb.max_vars_lt
    arena_cap_lt := hb.arena_cap_lt
    wcap_lt := hb.wcap_lt
    cur_vars_le := hb.cur_vars_le
    arena_len_le := hb.arena_len_le
    wlen_le := hb.wlen_le
    trail_end_le := hb.trail_end_le
    propagated_le := hb.propagated_le }

private theorem rb_denseHdrBounds_set_oom (h : FullHdr) (oom' : BitVec 64)
    (hb : DenseHdrBounds h) : DenseHdrBounds (h.set_oom oom') :=
  { max_vars_lt := hb.max_vars_lt
    arena_cap_lt := hb.arena_cap_lt
    wcap_lt := hb.wcap_lt
    cur_vars_le := hb.cur_vars_le
    arena_len_le := hb.arena_len_le
    wlen_le := hb.wlen_le
    trail_end_le := hb.trail_end_le
    propagated_le := hb.propagated_le }

private theorem rb_clauseTrailOk_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (ht : ClauseTrailOk F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hcl : h'.cur_level = h.cur_level)
    (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail) :
    ClauseTrailOk F0 F_cur h' vs' :=
  { ext_sound := by rw [hcv]; exact ht.ext_sound
    inconsistent_sound := hinc
    cur_level_le := by rw [hcl, hte]; exact ht.cur_level_le
    trail_lits_lt := by rw [hcv, hte, htr]; exact ht.trail_lits_lt
    trail_vars_nodup := by rw [hte, htr]; exact ht.trail_vars_nodup
    vals_domain := by rw [hcv, hva]; exact ht.vals_domain
    vals_neg_iff := by rw [hcv, hva]; exact ht.vals_neg_iff
    trail_vals_true := by rw [hte, htr, hva]; exact ht.trail_vals_true
    vals_pos_on_trail := by rw [hcv, hte, hva, hlv, htr]; exact ht.vals_pos_on_trail
    vals_lvl_le := by rw [hcv, hcl, hva, hlv]; exact ht.vals_lvl_le
    dec_earliest := by rw [hte, htr, hlv, hrs]; exact ht.dec_earliest
    levels_inhabited := by rw [hcl, hte, htr, hlv]; exact ht.levels_inhabited
    vals_level0_sound := by rw [hcv, hva, hlv]; exact ht.vals_level0_sound
    trail_pos_inv := by rw [hte, htr, htp]; exact ht.trail_pos_inv
    vals_level0_rsn_none := by rw [hcv, hva, hlv, hrs]; exact ht.vals_level0_rsn_none
    frame_trail_lt := by rw [hcl, hte, hft]; exact ht.frame_trail_lt
    frame_trail_mono := by rw [hcl, hft]; exact ht.frame_trail_mono
    frame_trail_before_lt := by rw [hcl, htr, hlv, hft]; exact ht.frame_trail_before_lt }

private theorem rb_unsat_of_both_false {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (ht : ClauseTrailOk F0 F_cur h vs) (hcl0 : h.cur_level = 0#64)
    {a b : Nat} (ha : a < 2 * h.cur_vars.toNat) (hb : b < 2 * h.cur_vars.toNat)
    (hva : vs.values[a]?.getD 0#8 = 0xFF#8) (hvb : vs.values[b]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b])) :
    (cnfOfClauses F_cur).Unsat := by
  have hcl0_n : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have ha1 : vs.values[a ^^^ 1]?.getD 0#8 = 1#8 := (ht.vals_neg_iff a ha).mp hva
  have hb1 : vs.values[b ^^^ 1]?.getD 0#8 = 1#8 := (ht.vals_neg_iff b hb).mp hvb
  have ha_lt1 : a ^^^ 1 < 2 * h.cur_vars.toNat := Spec.Dense.xor1_lt_two_mul ha
  have hb_lt1 : b ^^^ 1 < 2 * h.cur_vars.toNat := Spec.Dense.xor1_lt_two_mul hb
  have hea : (cnfOfClauses F_cur).EntailsClause (cnfClause [a ^^^ 1]) :=
    ht.vals_level0_sound _ ha_lt1 ha1 (Nat.le_zero.mp (hcl0_n ▸ ht.vals_lvl_le _ ha_lt1 ha1))
  have heb : (cnfOfClauses F_cur).EntailsClause (cnfClause [b ^^^ 1]) :=
    ht.vals_level0_sound _ hb_lt1 hb1 (Nat.le_zero.mp (hcl0_n ▸ ht.vals_lvl_le _ hb_lt1 hb1))
  intro α
  by_cases hα : (cnfOfClauses F_cur).Sat α
  · have hfa : evalLitVal α a = false := by
      have := cg_entails_eval_true hea hα
      rw [show (a ^^^ 1) = litNeg a from rfl, evalLitVal_litNeg] at this
      simpa using this
    have hfb : evalLitVal α b = false := by
      have := cg_entails_eval_true heb hα
      rw [show (b ^^^ 1) = litNeg b from rfl, evalLitVal_litNeg] at this
      simpa using this
    have hs := CNF.entails_clause_def.mp hent α hα
    rw [← clauseEvalVal_iff, clauseEvalVal] at hs
    simp [hfa, hfb] at hs
  · simpa [CNF.Sat] using hα

private theorem rb_unit_of_other_false {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (ht : ClauseTrailOk F0 F_cur h vs) (hcl0 : h.cur_level = 0#64)
    {a b : Nat} (ha : a < 2 * h.cur_vars.toNat)
    (hva : vs.values[a]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [b]) := by
  have hcl0_n : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have ha1 : vs.values[a ^^^ 1]?.getD 0#8 = 1#8 := (ht.vals_neg_iff a ha).mp hva
  have ha_lt1 : a ^^^ 1 < 2 * h.cur_vars.toNat := Spec.Dense.xor1_lt_two_mul ha
  have hea : (cnfOfClauses F_cur).EntailsClause (cnfClause [a ^^^ 1]) :=
    ht.vals_level0_sound _ ha_lt1 ha1 (Nat.le_zero.mp (hcl0_n ▸ ht.vals_lvl_le _ ha_lt1 ha1))
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hfa : evalLitVal α a = false := by
    have := cg_entails_eval_true hea hα
    rw [show (a ^^^ 1) = litNeg a from rfl, evalLitVal_litNeg] at this
    simpa using this
  have hs := CNF.entails_clause_def.mp hent α hα
  rw [← clauseEvalVal_iff, clauseEvalVal] at hs
  simp only [List.any_cons, List.any_nil, Bool.or_false, hfa, Bool.false_or] at hs
  exact ⟨b, by simp, hs⟩

private structure RbState (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h1 : FullHdr) (vs0 vs1 : ArrVals) (ar : List (BitVec 32)) : Prop where
  cfg : h0.CfgEq h1
  bounds : DenseHdrBounds h1
  arr_lens : ArrLensOk h1 rbArrs vs1
  cur_vars : h1.cur_vars = h0.cur_vars
  fuel : h1.fuel = h0.fuel
  arena_len : h1.arena_len = h0.arena_len
  first_reducible : h1.first_reducible = h0.first_reducible
  tmp_len : h1.tmp_len = h0.tmp_len
  min_clr_len : h1.min_clr_len = h0.min_clr_len
  extend_len : h1.extend_len = h0.extend_len
  delayed_len : h1.delayed_len = h0.delayed_len
  d_eq : h1.d = h0.d
  cur_level : h1.cur_level = 0#64
  dense_mode : h1.dense_mode = h0.dense_mode
  trail_ok : ClauseTrailOk F0 F_cur h1 vs1
  watches : ModeWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat h1.dense_mode
    ar vs1.watch_vec vs1.watch_stk
  inc_unsat : h1.inconsistent ≠ 0#64 → F0.Unsat

private theorem RbState.set_num_binary {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {ar : List (BitVec 32)}
    (hs : RbState F0 F_cur h0 h1 vs0 vs1 ar) (nb' : BitVec 64) :
    RbState F0 F_cur h0 (h1.set_num_binary nb') vs0 vs1 ar :=
  { cfg := hs.cfg
    bounds := rb_denseHdrBounds_set_nb h1 nb' hs.bounds
    arr_lens := fun a ha => by
      rw [expectedArrLen_congr_hdr (h' := h1.set_num_binary nb') rfl]; exact hs.arr_lens a ha
    cur_vars := hs.cur_vars
    fuel := hs.fuel
    arena_len := hs.arena_len
    first_reducible := hs.first_reducible
    tmp_len := hs.tmp_len
    min_clr_len := hs.min_clr_len
    extend_len := hs.extend_len
    delayed_len := hs.delayed_len
    d_eq := hs.d_eq
    cur_level := hs.cur_level
    dense_mode := hs.dense_mode
    trail_ok := rb_clauseTrailOk_congr hs.trail_ok rfl rfl rfl hs.trail_ok.inconsistent_sound
      rfl rfl rfl rfl rfl rfl
    watches := hs.watches
    inc_unsat := hs.inc_unsat }

private theorem RbState.set_inconsistent_1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {ar : List (BitVec 32)}
    (hs : RbState F0 F_cur h0 h1 vs0 vs1 ar)
    (hu : F0.Unsat) (hcf : (cnfOfClauses F_cur).Unsat) :
    RbState F0 F_cur h0 (h1.set_inconsistent 1#64) vs0 vs1 ar :=
  { cfg := hs.cfg
    bounds := rb_denseHdrBounds_set_inc h1 1#64 hs.bounds
    arr_lens := fun a ha => by
      rw [expectedArrLen_congr_hdr (h' := h1.set_inconsistent 1#64) rfl]
      exact hs.arr_lens a ha
    cur_vars := hs.cur_vars
    fuel := hs.fuel
    arena_len := hs.arena_len
    first_reducible := hs.first_reducible
    tmp_len := hs.tmp_len
    min_clr_len := hs.min_clr_len
    extend_len := hs.extend_len
    delayed_len := hs.delayed_len
    d_eq := hs.d_eq
    cur_level := hs.cur_level
    dense_mode := hs.dense_mode
    trail_ok := rb_clauseTrailOk_congr hs.trail_ok rfl rfl rfl (fun _ => hcf)
      rfl rfl rfl rfl rfl rfl
    watches := hs.watches
    inc_unsat := fun _ => hu }

private theorem RbState.set_oom_1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {ar : List (BitVec 32)}
    (hs : RbState F0 F_cur h0 h1 vs0 vs1 ar) :
    RbState F0 F_cur h0 (h1.set_oom 1#64) vs0 vs1 ar :=
  { cfg := hs.cfg
    bounds := rb_denseHdrBounds_set_oom h1 1#64 hs.bounds
    arr_lens := fun a ha => by
      rw [expectedArrLen_congr_hdr (h' := h1.set_oom 1#64) rfl]
      exact hs.arr_lens a ha
    cur_vars := hs.cur_vars
    fuel := hs.fuel
    arena_len := hs.arena_len
    first_reducible := hs.first_reducible
    tmp_len := hs.tmp_len
    min_clr_len := hs.min_clr_len
    extend_len := hs.extend_len
    delayed_len := hs.delayed_len
    d_eq := hs.d_eq
    cur_level := hs.cur_level
    dense_mode := hs.dense_mode
    trail_ok := rb_clauseTrailOk_congr hs.trail_ok rfl rfl rfl hs.trail_ok.inconsistent_sound
      rfl rfl rfl rfl rfl rfl
    watches := hs.watches
    inc_unsat := hs.inc_unsat }

private theorem RbState.of_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 vs2 : ArrVals} {ar : List (BitVec 32)}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hs : RbState F0 F_cur h0 h1 vs0 vs1 ar)
    (hpost : AssignUnitPost F0 F_cur h1
      (assignUnitHdr h1 te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vs1 vs2 lit ok) :
    RbState F0 F_cur h0
      (assignUnitHdr h1 te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vs0 vs2 ar :=
  let h2 := assignUnitHdr h1 te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hna_wv : ArrayFieldTag.watch_vec ∉ assignUnitArrs := by decide
  have hna_ws : ArrayFieldTag.watch_stk ∉ assignUnitArrs := by decide
  { cfg := hs.cfg
    bounds :=
      { max_vars_lt := hs.bounds.max_vars_lt
        arena_cap_lt := hs.bounds.arena_cap_lt
        wcap_lt := hs.bounds.wcap_lt
        cur_vars_le := hs.bounds.cur_vars_le
        arena_len_le := hs.bounds.arena_len_le
        wlen_le := hs.bounds.wlen_le
        trail_end_le := hpost.ok_post.trail_end_le
        propagated_le := hpost.ok_post.propagated_le }
    arr_lens := cg_arrLensOk_merge (h := h1) (h' := h2) rfl hs.arr_lens hpost.ok_post.arr_lens
      hpost.unowned_eq
    cur_vars := hs.cur_vars
    fuel := hs.fuel
    arena_len := hs.arena_len
    first_reducible := hs.first_reducible
    tmp_len := hs.tmp_len
    min_clr_len := hs.min_clr_len
    extend_len := hs.extend_len
    delayed_len := hs.delayed_len
    d_eq := hs.d_eq
    cur_level := hpost.cur_level_zero
    dense_mode := hs.dense_mode
    trail_ok := hpost.ok_post.trail_ok
    watches := by
      change ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
        h2.dense_mode ar (vs2 .watch_vec) (vs2 .watch_stk)
      rw [show h2.cur_vars = h1.cur_vars from rfl, show h2.arena_len = h1.arena_len from rfl,
        show h2.wlen = h1.wlen from rfl, show h2.dense_mode = h1.dense_mode from rfl,
        hpost.unowned_eq .watch_vec hna_wv, hpost.unowned_eq .watch_stk hna_ws]
      exact hs.watches
    inc_unsat := fun hinc => hpost.ok_post.trail_ok.ext_sound.2
      (hpost.ok_post.trail_ok.inconsistent_sound hinc) }

private theorem RbState.of_pushWatch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {ar : List (BitVec 32)}
    {lit w0 : BitVec 32} {ok : Bool}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hs : RbState F0 F_cur h0 h1 vs0 vs1 ar)
    (hwb2 : WatchHdrBounds (pushWatchHdr h1 wlen' wu'))
    (hlen2 : ArrLensOk (pushWatchHdr h1 wlen' wu') watchPushArrs
      (((vs1.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay2 : WatchStackLayout (pushWatchHdr h1 wlen' wu').cur_vars.toNat
      (pushWatchHdr h1 wlen' wu').wlen.toNat wvec' wstk')
    (hoth : ∀ l < 2 * h1.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs1.watch_vec l ∧
      ∀ k < watchSize vs1.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs1.watch_stk[watchOff vs1.watch_vec l + k]?)
    (hok : ok = true →
      lit.toNat < 2 * h1.cur_vars.toNat ∧
      watchSize wvec' lit.toNat = watchSize vs1.watch_vec lit.toNat + 1 ∧
      (∀ k < watchSize vs1.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? =
          vs1.watch_stk[watchOff vs1.watch_vec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize vs1.watch_vec lit.toNat]? = some w0)
    (hno : ok = false → lit.toNat < 2 * h1.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize vs1.watch_vec lit.toNat ∧
      ∀ k < watchSize vs1.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = vs1.watch_stk[watchOff vs1.watch_vec lit.toNat + k]?)
    (hbin : ok = true → (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h1.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    RbState F0 F_cur h0 (pushWatchHdr h1 wlen' wu') vs0
      (((vs1.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ar := by
  let h2 := pushWatchHdr h1 wlen' wu'
  let vs2 := ((vs1.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hun : ∀ a, a ∉ watchPushArrs → vs2 a = vs1 a := fun a ha => by
    have h1n : a ≠ .watch_vec := fun e => ha (e ▸ (by decide))
    have h2n : a ≠ .watch_stk := fun e => ha (e ▸ (by decide))
    have h3n : a ≠ .wsort := fun e => ha (e ▸ (by decide))
    dsimp only [vs2]
    rw [ArrVals.get_set_ne _ h3n wsort', ArrVals.get_set_ne _ h2n wstk',
      ArrVals.get_set_ne _ h1n wvec']
  have hwv2 : vs2.watch_vec = wvec' := rfl
  have hws2 : vs2.watch_stk = wstk' := rfl
  have hwt2 : ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      h2.dense_mode ar vs2.watch_vec vs2.watch_stk := by
    refine cg_modeWatchesInv_of_pushWatch (h := h1) (h' := h2) (vs := vs1) (vs' := vs2)
      (w1 := 0#32) (cnt := 1#32) rfl rfl rfl
      hs.watches (by rw [hwv2, hws2]; exact hlay2)
      (fun l hl hne => by rw [hwv2, hws2]; exact hoth l hl hne)
      (fun ho => by
        obtain ⟨hl, hs', hc, hw⟩ := hok ho
        rw [← hwv2] at hs'
        rw [← hwv2, ← hws2] at hc hw
        exact ⟨hl, Or.inl rfl, hs', hc, hw, fun h2 => absurd h2 (by decide)⟩)
      (fun ho hl => by rw [hwv2, hws2]; exact hno ho hl)
      (fun ho _ => hbin ho) (fun _ h2 => absurd h2 (by decide))
  exact
    { cfg := hs.cfg
      bounds :=
        { max_vars_lt := hwb2.max_vars_lt
          arena_cap_lt := hs.bounds.arena_cap_lt
          wcap_lt := hwb2.wcap_lt
          cur_vars_le := hwb2.cur_vars_le
          arena_len_le := hs.bounds.arena_len_le
          wlen_le := hwb2.wlen_le
          trail_end_le := hs.bounds.trail_end_le
          propagated_le := hs.bounds.propagated_le }
      arr_lens := cg_arrLensOk_merge (h := h1) (h' := h2) rfl hs.arr_lens hlen2 hun
      cur_vars := hs.cur_vars
      fuel := hs.fuel
      arena_len := hs.arena_len
      first_reducible := hs.first_reducible
      tmp_len := hs.tmp_len
      min_clr_len := hs.min_clr_len
      extend_len := hs.extend_len
      delayed_len := hs.delayed_len
      d_eq := hs.d_eq
      cur_level := hs.cur_level
      dense_mode := hs.dense_mode
      trail_ok := rb_clauseTrailOk_congr hs.trail_ok rfl rfl rfl hs.trail_ok.inconsistent_sound
        (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
        (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
      watches := hwt2
      inc_unsat := hs.inc_unsat }

@[reducible] private noncomputable def rb_dec_nb_body {rs : List Ty} (hp : BitVec 64)
    (Js : Cont []) : Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var hp, .imm 504, ()) } fun pa =>
    .load i64 (.var pa.1) fun nb_v =>
      .let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool (by decide),
              args := (.var nb_v, .imm 0, ()) } fun pos =>
        .jnz (.var pos.1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (.var hp, .imm 504, ()) } fun pa2 =>
            .load i64 (.var pa2.1) fun nb_v2 =>
              .let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (.var nb_v2, .imm 1, ()) } fun nb_d =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (.var hp, .imm 504, ()) } fun pa3 =>
                  .store (.var nb_d.1) (.var pa3.1) (.jump Js ()))
          (.jump Js ())

@[reducible] private noncomputable def rb_dec_nb_expr {rs : List Ty} (hp : BitVec 64)
    (next : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[]]) (fun _Js => .cons (fun _ => next) .nil) fun Js =>
    rb_dec_nb_body hp Js.1

private theorem rb_dec_nb_body_wp {rs : List Ty} {Γ : Env} {h : FullHdr} {vs : ArrVals}
    {hp : BitVec 64} {R' : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {Js : Cont []}
    (hm : (Eq (h.At hp) ⋆ ArrSet h rbArrs vs ⋆ R') m)
    (hJs : ∀ (nb' : BitVec 64) (m' : Mem 64),
      (Eq ((h.set_num_binary nb').At hp) ⋆ ArrSet (h.set_num_binary nb') rbArrs vs ⋆ R') m' →
      Js () m') :
    wp Γ Q X (rb_dec_nb_body hp Js) m := by
  sym =>
    fsteps
    · ftactic =>
        rename_i hm'
        rw [ArrSet.congr_hdr (h := h) (h' := h.set_num_binary (h.num_binary - 1#64)) rfl] at hm'
        exact hJs (h.num_binary - 1#64) _ (sep_cast hm' (by ac_rfl))
    · ftactic =>
        have hself : h.set_num_binary h.num_binary = h := by cases h; rfl
        exact hJs h.num_binary m (by simpa only [hself] using hm)

private theorem rb_dec_nb_wp {rs : List Ty} {Γ : Env} {h : FullHdr} {vs : ArrVals}
    {hp : BitVec 64} {R' : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {next : Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ ArrSet h rbArrs vs ⋆ R') m)
    (hnext : ∀ (nb' : BitVec 64) (m' : Mem 64),
      (Eq ((h.set_num_binary nb').At hp) ⋆ ArrSet (h.set_num_binary nb') rbArrs vs ⋆ R') m' →
      wp Γ Q X next m') :
    wp Γ Q X (rb_dec_nb_expr hp next) m := by
  refine wp_join_group (ts := []) (fun _ m' => ∃ nb' : BitVec 64,
    (Eq ((h.set_num_binary nb').At hp) ⋆ ArrSet (h.set_num_binary nb') rbArrs vs ⋆ R') m') ?_ ?_
  · rintro _ ⟨⟩ m' ⟨nb', hm'⟩; exact hnext nb' m' hm'
  · rintro Js hJs
    exact rb_dec_nb_body_wp hm fun nb' m' hm' => hJs () m' ⟨nb', hm'⟩

private def RbCont (Inv : Tup Val [i64] → Mem 64 → Prop) (Jw : Cont [i64])
    (bi : BitVec 64) : Prop :=
  ∀ m2, Inv (bi + 2#64, ()) m2 → Jw (bi + 2#64, ()) m2

private theorem rb_bv8_eq_ff_of_sext_slt {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8)
    (hslt : (BitVec.signExtend 32 v).slt 0#32 = true) : v = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · exact absurd hslt (by decide)
  · exact absurd hslt (by decide)
  · rfl

private theorem rb_bin_watch_props {h : FullHdr} {y : BitVec 32}
    (hb : DenseHdrBounds h) (hy : y.toNat < 2 * h.cur_vars.toNat) :
    let w := (y &&& 2147483647#32) ||| 2147483648#32
    (w &&& 0x80000000#32) ≠ 0#32 ∧ w ≠ 0xFFFFFFFF#32 ∧
    (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
    (w &&& 0x7FFFFFFF#32).toNat = y.toNat := by
  have hy_lt : y.toNat < 2 ^ 30 := by
    have := hb.cur_vars_le; have := hb.max_vars_lt; unfold dimacsBound at *; omega
  have hy_mask : y &&& 2147483647#32 = y := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (2147483647#32).toNat = 2 ^ 31 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hw_lo : ((y &&& 2147483647#32) ||| 2147483648#32) &&& 0x7FFFFFFF#32 = y := by
    rw [hy_mask, BitVec.and_or_distrib_right,
      show (0x7FFFFFFF#32 : BitVec 32) = 2147483647#32 from by decide,
      show (2147483648#32 &&& 2147483647#32 : BitVec 32) = 0#32 from by decide,
      BitVec.or_zero, hy_mask]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (2147483647#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from by decide,
      BitVec.and_zero, BitVec.zero_or,
      show (2147483648#32 &&& 0x80000000#32 : BitVec 32) = 0x80000000#32 from by decide]
    decide
  · intro heq
    have h1 := congrArg (· &&& 0x7FFFFFFF#32) heq
    rw [hw_lo, show (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 2147483647#32
      from by decide] at h1
    have := congrArg BitVec.toNat h1
    rw [show (2147483647#32).toNat = 2 ^ 31 - 1 from by decide] at this; omega
  · rw [hw_lo]; exact hy
  · rw [hw_lo]

@[reducible] private noncomputable def rb_assign_unit_step_expr (hp : BitVec 64) (lit : BitVec 32)
    (J_done : Cont []) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _Js => .cons (fun _ =>
    .group (sig := [[]]) (fun _Js => .cons (fun _ => .jump J_done ()) .nil) fun Js_u =>
      .call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit" (.var hp, .var lit, ())
        fun ok =>
        .jnz (.var ok.1) (.jump Js_u.1 ())
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (.var hp, .imm 1024, ()) } fun p =>
            .store (.imm (t := i64) 1) (.var p.1) (.jump Js_u.1 ()))) .nil) fun Js_d =>
    rb_dec_nb_body hp Js_d.1

private theorem rb_assign_unit_step_wp {Γ : Env}
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {ar : List (BitVec 32)} {hp : BitVec 64} {lit : BitVec 32} {R' : Mem 64 → Prop}
    {m1 : Mem 64} {Q : Post []} {X : XPost} {J_done : Cont []}
    (hs1 : RbState F0 F_cur h0 h1 vs0 vs1 ar) (hlit : lit.toNat < 2 * h1.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 rbArrs vs1 ⋆ R') m1)
    (hDone : ∀ (h2 : FullHdr) (vs2 : ArrVals) (m2 : Mem 64),
      RbState F0 F_cur h0 h2 vs0 vs2 ar →
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2 → J_done () m2) :
    wp Γ Q X (rb_assign_unit_step_expr hp lit J_done) m1 := by
  refine wp_join_group (ts := []) (fun _ m2 => ∃ (h1d : FullHdr),
    RbState F0 F_cur h0 h1d vs0 vs1 ar ∧
    (Eq (h1d.At hp) ⋆ ArrSet h1d rbArrs vs1 ⋆ R') m2) ?_ ?_
  · rintro _ ⟨⟩ m2 ⟨h1d, hs1d, hm2⟩
    refine wp_join_group (ts := []) (fun _ m3 => ∃ (h2 : FullHdr) (vs2 : ArrVals),
      RbState F0 F_cur h0 h2 vs0 vs2 ar ∧
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m3) ?_ ?_
    · rintro _ ⟨⟩ m3 ⟨h2, vs2, hs2, hm3⟩; exact hDone h2 vs2 m3 hs2 hm3
    · rintro Js_u hJs_u
      rw [rb_carve_assignUnit] at hm2
      have hok_au : AssignUnitOk F0 F_cur h1d vs1 :=
        { max_vars_lt := hs1d.bounds.max_vars_lt
          cur_vars_le := hs1d.bounds.cur_vars_le
          trail_end_le := hs1d.bounds.trail_end_le
          propagated_le := hs1d.bounds.propagated_le
          cur_level_lt := h1d.cur_level.isLt
          arr_lens := fun a ha => hs1d.arr_lens a (assignUnitArrs_sub_rb ha)
          trail_ok := hs1d.trail_ok }
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddUnit
      refine ⟨F0, F_cur, h1d, vs1, ArrSet h1d (rbArrs.filter (· ∉ assignUnitArrs)) vs1 ⋆ R',
        hok_au, fun _ => hent, sep_cast hm2 (by ac_rfl), ?_⟩
      dsimp only
      intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs2 m3
        hpost hm3
      let h2 := assignUnitHdr h1d te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
      have hun_eq : ArrSet h1d (rbArrs.filter (· ∉ assignUnitArrs)) vs1 =
          ArrSet h2 (rbArrs.filter (· ∉ assignUnitArrs)) vs2 := by
        calc ArrSet h1d (rbArrs.filter (· ∉ assignUnitArrs)) vs1
            = ArrSet h2 (rbArrs.filter (· ∉ assignUnitArrs)) vs1 :=
                ArrSet.congr_hdr (h := h1d) (h' := h2) rfl
          _ = ArrSet h2 (rbArrs.filter (· ∉ assignUnitArrs)) vs2 :=
                ArrSet.congr_vals fun a ha => by
                  have hna := (List.mem_filter.mp ha).2
                  simp only [decide_eq_true_eq] at hna
                  exact (hpost.unowned_eq a hna).symm
      rw [hun_eq] at hm3
      have hm3' : (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m3 := by
        rw [rb_carve_assignUnit]; dsimp only [h2] at hm3 ⊢; exact sep_cast hm3 (by ac_rfl)
      have hs2 := hs1d.of_assignUnit hpost
      cases ok with
      | false =>
        have hlit_d : lit.toNat < 2 * h1d.cur_vars.toNat := by
          rw [hs1d.cur_vars, ← hs1.cur_vars]; exact hlit
        have ⟨hu, hinc⟩ := hpost.on_false_lt hlit_d rfl
        have hcf := hpost.ok_post.trail_ok.inconsistent_sound hinc
        sym =>
          fsteps
          ftactic =>
            rename_i hm4
            rw [ArrSet.congr_hdr (h := h2) (h' := h2.set_inconsistent 1#64) rfl] at hm4
            have hm4' : (Eq ((h2.set_inconsistent 1#64).At hp) ⋆
                ArrSet (h2.set_inconsistent 1#64) rbArrs vs2 ⋆ R') _ := sep_cast hm4 (by ac_rfl)
            exact ⟨h2.set_inconsistent 1#64, vs2, hs2.set_inconsistent_1 hu hcf, hm4'⟩
      | true =>
        sym =>
          fsteps
          ftactic => exact ⟨h2, vs2, hs2, hm3'⟩
  · rintro Js_d hJs_d
    exact rb_dec_nb_body_wp (h := h1) (vs := vs1) (R' := R') hm1 fun nb' m2 hm2 =>
      hJs_d () m2 ⟨h1.set_num_binary nb', hs1.set_num_binary nb', hm2⟩

@[reducible] private noncomputable def rb_push_bins_expr (J_done : Cont []) (Js : Cont [i64])
    (hp bi2 : BitVec 64) (a b : BitVec 32) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _Js => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
             args := (.var hp, .imm 760, ()) } fun p =>
      .store (.imm (t := i64) 1) (.var p.1) (.jump Js (.var bi2, ()))) .nil) fun Js_oom =>
    .let_ { sig := [i32, i32], code := OpCode.and i32,
            args := (.var b, .imm 2147483647, ()) } fun mb =>
      .let_ { sig := [i32, i32], code := OpCode.or i32,
              args := (.var mb.1, .imm 2147483648, ()) } fun wb =>
        .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
          (.var hp, .var a, .var wb.1, .imm 0, .imm 1, ()) fun ok1 =>
          .jnz (.var ok1.1)
            (.let_ { sig := [i32, i32], code := OpCode.and i32,
                     args := (.var a, .imm 2147483647, ()) } fun ma =>
              .let_ { sig := [i32, i32], code := OpCode.or i32,
                      args := (.var ma.1, .imm 2147483648, ()) } fun wa =>
                .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
                  (.var hp, .var b, .var wa.1, .imm 0, .imm 1, ()) fun ok2 =>
                  .jnz (.var ok2.1) (.jump J_done ()) (.jump Js_oom.1 ()))
            (.jump Js_oom.1 ())

private theorem rb_push_bins_wp {Γ : Env}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {ar : List (BitVec 32)} {hp bi2 : BitVec 64} {a b : BitVec 32} {R' : Mem 64 → Prop}
    {m1 : Mem 64} {Q : Post []} {X : XPost} {J_done : Cont []} {Js : Cont [i64]}
    (hs1 : RbState F0 F_cur h0 h1 vs0 vs1 ar)
    (ha_lt : a.toNat < 2 * h1.cur_vars.toNat) (hb_lt : b.toNat < 2 * h1.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 rbArrs vs1 ⋆ R') m1)
    (hDone : ∀ (h2 : FullHdr) (vs2 : ArrVals) (m2 : Mem 64),
      RbState F0 F_cur h0 h2 vs0 vs2 ar →
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2 → J_done () m2)
    (hOom : ∀ (h2 : FullHdr) (vs2 : ArrVals) (m2 : Mem 64),
      RbState F0 F_cur h0 h2 vs0 vs2 ar →
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2 → Js (bi2, ()) m2) :
    wp Γ Q X (rb_push_bins_expr J_done Js hp bi2 a b) m1 := by
  refine wp_join_group (ts := []) (fun _ m2 => ∃ (h2 : FullHdr) (vs2 : ArrVals),
    RbState F0 F_cur h0 h2 vs0 vs2 ar ∧
    (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2) ?_ ?_
  · rintro _ ⟨⟩ m2 ⟨h2, vs2, hs2, hm2⟩
    sym =>
      fsteps
      ftactic =>
        rename_i hm3
        rw [ArrSet.congr_hdr (h := h2) (h' := h2.set_oom 1#64) rfl] at hm3
        exact hOom (h2.set_oom 1#64) vs2 _ hs2.set_oom_1 (sep_cast hm3 (by ac_rfl))
  · rintro Js_oom hJs_oom
    have hwb := rb_bin_watch_props hs1.bounds hb_lt
    have hwa := rb_bin_watch_props hs1.bounds ha_lt
    have hlay1 : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat vs1.watch_vec vs1.watch_stk := by
      have hwt := hs1.watches; unfold ModeWatchesInv at hwt; split at hwt <;> exact hwt.layout
    have hm1p := hm1
    rw [rb_carve_watchPush] at hm1p
    rw [wp_let_and_eq, wp_let_or_eq]
    refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hPush
    refine ⟨h1, vs1, ArrSet h1 (rbArrs.filter (· ∉ watchPushArrs)) vs1 ⋆ R',
      cg_watchHdrBounds_of_denseHdr hs1.bounds,
      fun t ht => hs1.arr_lens t (watchPushArrs_sub_rb ht),
      hlay1, fun _ => hwb.2.1, fun h2 => absurd h2 (by decide),
      sep_cast hm1p (by ac_rfl), ?_⟩
    dsimp only
    intro ok1 wvec1 wstk1 wsort1 wlen1 wu1 m2 hwb2 hlen2 hlay2 hoth1 hok1 hno1 hm2
    let h2 := pushWatchHdr h1 wlen1 wu1
    let vs2 := ((vs1.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1
    have hun1 : ArrSet h1 (rbArrs.filter (· ∉ watchPushArrs)) vs1 =
        ArrSet h2 (rbArrs.filter (· ∉ watchPushArrs)) vs2 := by
      calc ArrSet h1 (rbArrs.filter (· ∉ watchPushArrs)) vs1
          = ArrSet h2 (rbArrs.filter (· ∉ watchPushArrs)) vs1 :=
              ArrSet.congr_hdr (h := h1) (h' := h2) rfl
        _ = ArrSet h2 (rbArrs.filter (· ∉ watchPushArrs)) vs2 :=
              ArrSet.congr_vals fun t ht => by
                have hna := (List.mem_filter.mp ht).2
                simp only [decide_eq_true_eq] at hna
                have h1n : t ≠ .watch_vec := fun e => hna (e ▸ (by decide))
                have h2n : t ≠ .watch_stk := fun e => hna (e ▸ (by decide))
                have h3n : t ≠ .wsort := fun e => hna (e ▸ (by decide))
                dsimp only [vs2]
                rw [ArrVals.get_set_ne _ h3n wsort1, ArrVals.get_set_ne _ h2n wstk1,
                  ArrVals.get_set_ne _ h1n wvec1]
    rw [hun1] at hm2
    have hs2 := hs1.of_pushWatch hwb2 hlen2 hlay2 hoth1
      (fun ho => by
        obtain ⟨hl, _, hs', hc, hw, _⟩ := hok1 ho
        exact ⟨hl, hs', hc, hw⟩)
      (fun hf => (hno1 hf).1)
      (fun _ => ⟨hwb.1, hwb.2.1, hwb.2.2.1, by rw [hwb.2.2.2]; exact hent⟩)
    cases ok1 with
    | false =>
      have hm2' : (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2 := by
        rw [rb_carve_watchPush]; dsimp only [h2, vs2] at hm2 ⊢; exact sep_cast hm2 (by ac_rfl)
      exact wp_jnz_false rfl (hJs_oom () m2 ⟨h2, vs2, hs2, hm2'⟩)
    | true =>
      refine wp_jnz_true rfl ?_
      rw [wp_let_and_eq, wp_let_or_eq]
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hPush
      refine ⟨h2, vs2, ArrSet h2 (rbArrs.filter (· ∉ watchPushArrs)) vs2 ⋆ R',
        hwb2, hlen2, hlay2, fun _ => hwa.2.1, fun h2 => absurd h2 (by decide),
        by dsimp only [h2, vs2] at hm2; exact sep_cast hm2 (by ac_rfl), ?_⟩
      dsimp only
      intro ok2 wvec2 wstk2 wsort2 wlen2 wu2 m3 hwb3 hlen3 hlay3 hoth2 hok2 hno2 hm3
      let h3 := pushWatchHdr h2 wlen2 wu2
      let vs3 := ((vs2.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2
      have hun2 : ArrSet h2 (rbArrs.filter (· ∉ watchPushArrs)) vs2 =
          ArrSet h3 (rbArrs.filter (· ∉ watchPushArrs)) vs3 := by
        calc ArrSet h2 (rbArrs.filter (· ∉ watchPushArrs)) vs2
            = ArrSet h3 (rbArrs.filter (· ∉ watchPushArrs)) vs2 :=
                ArrSet.congr_hdr (h := h2) (h' := h3) rfl
          _ = ArrSet h3 (rbArrs.filter (· ∉ watchPushArrs)) vs3 :=
                ArrSet.congr_vals fun t ht => by
                  have hna := (List.mem_filter.mp ht).2
                  simp only [decide_eq_true_eq] at hna
                  have h1n : t ≠ .watch_vec := fun e => hna (e ▸ (by decide))
                  have h2n : t ≠ .watch_stk := fun e => hna (e ▸ (by decide))
                  have h3n : t ≠ .wsort := fun e => hna (e ▸ (by decide))
                  dsimp only [vs3]
                  rw [ArrVals.get_set_ne _ h3n wsort2, ArrVals.get_set_ne _ h2n wstk2,
                    ArrVals.get_set_ne _ h1n wvec2]
      rw [hun2] at hm3
      have hm3' : (Eq (h3.At hp) ⋆ ArrSet h3 rbArrs vs3 ⋆ R') m3 := by
        rw [rb_carve_watchPush]; dsimp only [h3, vs3] at hm3 ⊢; exact sep_cast hm3 (by ac_rfl)
      have hent_ba : (cnfOfClauses F_cur).EntailsClause (cnfClause [b.toNat, a.toNat]) :=
        cg_entails_perm_clause (fun _ hl => by simp at hl ⊢; rcases hl with rfl | rfl <;> simp)
          hent
      have hs3 := hs2.of_pushWatch hwb3 hlen3 hlay3 hoth2
        (fun ho => by
          obtain ⟨hl, _, hs', hc, hw, _⟩ := hok2 ho
          exact ⟨hl, hs', hc, hw⟩)
        (fun hf => (hno2 hf).1)
        (fun _ => ⟨hwa.1, hwa.2.1, hwa.2.2.1, by rw [hwa.2.2.2]; exact hent_ba⟩)
      cases ok2 with
      | false =>
        exact wp_jnz_false rfl (hJs_oom () m3 ⟨h3, vs3, hs3, hm3'⟩)
      | true =>
        exact wp_jnz_true rfl (hDone h3 vs3 m3 hs3 hm3')

@[reducible] private noncomputable def rb_else_expr (Js_3 : Cont []) (Js : Cont [i64])
    (hp bi2 : BitVec 64) (a b : BitVec 32) (va vb : BitVec 8) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _Js => .cons (fun _ => .jump Js_3 ()) .nil) fun Js_5 =>
    .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (.imm 0, ()) } fun p =>
      .let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var va, ()) } fun p_3 =>
        .let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var p.1, ()) } fun p =>
          .let_ { sig := [i32, i32], code := OpCode.cmp .slt i32 .bool (by decide),
                  args := (.var p_3.1, .var p.1, ()) } fun p =>
            .jnz (.var p.1) (rb_assign_unit_step_expr hp b Js_5.1)
              (.group (sig := [[]]) (fun _Js => .cons (fun _ => .jump Js_5.1 ()) .nil)
                fun Js_6 =>
                .let_ { sig := [i32], code := OpCode.trunc 32 8,
                        args := (.imm 0, ()) } fun p =>
                  .let_ { sig := [i8], code := OpCode.sext 8 32,
                          args := (.var vb, ()) } fun p_4 =>
                    .let_ { sig := [i8], code := OpCode.sext 8 32,
                            args := (.var p.1, ()) } fun p =>
                      .let_ { sig := [i32, i32],
                              code := OpCode.cmp .slt i32 .bool (by decide),
                              args := (.var p_4.1, .var p.1, ()) } fun p =>
                        .jnz (.var p.1) (rb_assign_unit_step_expr hp a Js_6.1)
                          (rb_push_bins_expr Js_6.1 Js hp bi2 a b))

private theorem rb_else_wp {Γ : Env}
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {ar : List (BitVec 32)} {hp bi2 : BitVec 64} {a b : BitVec 32} {R' : Mem 64 → Prop}
    {m1 : Mem 64} {Q : Post []} {X : XPost} {Js_3 : Cont []} {Js : Cont [i64]}
    (hs1 : RbState F0 F_cur h0 h1 vs0 vs1 ar)
    (ha_lt : a.toNat < 2 * h1.cur_vars.toNat) (hb_lt : b.toNat < 2 * h1.cur_vars.toNat)
    (ha_bd : a.toNat < vs1.values.length) (hb_bd : b.toNat < vs1.values.length)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 rbArrs vs1 ⋆ R') m1)
    (hDone : ∀ (h2 : FullHdr) (vs2 : ArrVals) (m2 : Mem 64),
      RbState F0 F_cur h0 h2 vs0 vs2 ar →
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2 → Js_3 () m2)
    (hOom : ∀ (h2 : FullHdr) (vs2 : ArrVals) (m2 : Mem 64),
      RbState F0 F_cur h0 h2 vs0 vs2 ar →
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2 → Js (bi2, ()) m2) :
    wp Γ Q X (rb_else_expr Js_3 Js hp bi2 a b (vs1.values[a.toNat]) (vs1.values[b.toNat]))
      m1 := by
  refine wp_join_group (ts := []) (fun _ m2 => ∃ (h2 : FullHdr) (vs2 : ArrVals),
    RbState F0 F_cur h0 h2 vs0 vs2 ar ∧
    (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2) ?_ ?_
  · rintro _ ⟨⟩ m2 ⟨h2, vs2, hs2, hm2⟩; exact hDone h2 vs2 m2 hs2 hm2
  · rintro Js_5 hJs_5
    sym =>
      fsteps_nogrp
      · ftactic => {
      have hva_ff : vs1.values[a.toNat]?.getD 0#8 = 0xFF#8 := by
        have hdom := hs1.trail_ok.vals_domain _ ha_lt
        rw [List.getElem?_eq_getElem ha_bd, Option.getD_some] at hdom ⊢
        exact rb_bv8_eq_ff_of_sext_slt hdom (by assumption)
      have hent_b := rb_unit_of_other_false hs1.trail_ok hs1.cur_level ha_lt hva_ff hent
      exact rb_assign_unit_step_wp hAddUnit hs1 hb_lt hent_b hm1
        (fun h2 vs2 m2 hs2 hm2 => hJs_5 () m2 ⟨h2, vs2, hs2, hm2⟩)
        }
      · ftactic => {
      refine wp_join_group (ts := []) (fun _ m2 => ∃ (h2 : FullHdr) (vs2 : ArrVals),
        RbState F0 F_cur h0 h2 vs0 vs2 ar ∧
        (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2) ?_ ?_
      · rintro _ ⟨⟩ m2 ⟨h2, vs2, hs2, hm2⟩; exact hJs_5 () m2 ⟨h2, vs2, hs2, hm2⟩
      · rintro Js_6 hJs_6
        sym =>
          fsteps_nogrp
          · ftactic => {
          have hvb_ff : vs1.values[b.toNat]?.getD 0#8 = 0xFF#8 := by
            have hdom := hs1.trail_ok.vals_domain _ hb_lt
            rw [List.getElem?_eq_getElem hb_bd, Option.getD_some] at hdom ⊢
            exact rb_bv8_eq_ff_of_sext_slt hdom (by assumption)
          have hent_ba : (cnfOfClauses F_cur).EntailsClause (cnfClause [b.toNat, a.toNat]) :=
            cg_entails_perm_clause
              (fun _ hl => by simp at hl ⊢; rcases hl with rfl | rfl <;> simp) hent
          have hent_a := rb_unit_of_other_false hs1.trail_ok hs1.cur_level hb_lt hvb_ff hent_ba
          exact rb_assign_unit_step_wp hAddUnit hs1 ha_lt hent_a hm1
            (fun h2 vs2 m2 hs2 hm2 => hJs_6 () m2 ⟨h2, vs2, hs2, hm2⟩)
            }
          · ftactic =>
              exact rb_push_bins_wp hPush hs1 ha_lt hb_lt hent hm1
                (fun h2 vs2 m2 hs2 hm2 => hJs_6 () m2 ⟨h2, vs2, hs2, hm2⟩) hOom
        }

@[reducible] private noncomputable def rb_step_expr (Jw Js : Cont [i64]) (hp bi2 : BitVec 64)
    (a b : BitVec 32) (va vb : BitVec 8) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _Js => .cons (fun _ => .jump Jw (.var bi2, ())) .nil) fun Js_1 =>
    .group (sig := [[]]) (fun _Js => .cons (fun _ =>
      rb_dec_nb_expr hp (.jump Js_1.1 ())) .nil) fun Js_2 =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (.imm 0, ()) } fun p =>
        .let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var va, ()) } fun p_1 =>
          .let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var p.1, ()) } fun p =>
            .let_ { sig := [i32, i32], code := OpCode.cmp .sgt i32 .bool (by decide),
                    args := (.var p_1.1, .var p.1, ()) } fun p =>
              .jnz (.var p.1) (.jump Js_2.1 ())
                (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                         args := (.imm 0, ()) } fun p =>
                  .let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var vb, ()) } fun p_2 =>
                    .let_ { sig := [i8], code := OpCode.sext 8 32,
                            args := (.var p.1, ()) } fun p =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp .sgt i32 .bool (by decide),
                              args := (.var p_2.1, .var p.1, ()) } fun p =>
                        .jnz (.var p.1) (.jump Js_2.1 ())
                          (.group (sig := [[]])
                            (fun _Js => .cons (fun _ => .jump Js_1.1 ()) .nil) fun Js_3 =>
                            .group (sig := [[]]) (fun _Js => .cons (fun _ =>
                              rb_else_expr Js_3.1 Js hp bi2 a b va vb) .nil) fun Js_4 =>
                              .let_ { sig := [i32], code := OpCode.trunc 32 8,
                                      args := (.imm 0, ()) } fun p =>
                                .let_ { sig := [i8], code := OpCode.sext 8 32,
                                        args := (.var va, ()) } fun p_3 =>
                                  .let_ { sig := [i8], code := OpCode.sext 8 32,
                                          args := (.var p.1, ()) } fun p =>
                                    .let_ { sig := [i32, i32],
                                            code := OpCode.cmp .slt i32 .bool (by decide),
                                            args := (.var p_3.1, .var p.1, ()) } fun p =>
                                      .jnz (.var p.1)
                                        (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                                 args := (.imm 0, ()) } fun p =>
                                          .let_ { sig := [i8], code := OpCode.sext 8 32,
                                                  args := (.var vb, ()) } fun p_4 =>
                                            .let_ { sig := [i8], code := OpCode.sext 8 32,
                                                    args := (.var p.1, ()) } fun p =>
                                              .let_ { sig := [i32, i32],
                                                      code := OpCode.cmp .slt i32 .bool (by decide),
                                                      args := (.var p_4.1, .var p.1, ()) } fun p =>
                                                .jnz (.var p.1)
                                                  (.group (sig := [[]]) (fun _Js => .cons (fun _ =>
                                                    .let_ { sig := [i64, i64],
                                                            code := OpCode.add i64,
                                                            args := (.var hp, .imm 1024, ()) }
                                                            fun p =>
                                                      .store (.imm (t := i64) 1) (.var p.1)
                                                        (.jump Js_3.1 ())) .nil) fun Js_inc =>
                                                    rb_dec_nb_body hp Js_inc.1)
                                                  (.jump Js_4.1 ()))
                                        (.jump Js_4.1 ())))

private theorem rb_step_wp {Γ : Env}
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    {ar : List (BitVec 32)} {hp bi2 : BitVec 64} {a b : BitVec 32} {R' : Mem 64 → Prop}
    {m1 : Mem 64} {Q : Post []} {X : XPost} {Jw Js : Cont [i64]}
    (hs1 : RbState F0 F_cur h0 h1 vs0 vs1 ar)
    (ha_lt : a.toNat < 2 * h1.cur_vars.toNat) (hb_lt : b.toNat < 2 * h1.cur_vars.toNat)
    (ha_bd : a.toNat < vs1.values.length) (hb_bd : b.toNat < vs1.values.length)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 rbArrs vs1 ⋆ R') m1)
    (hNext : ∀ (h2 : FullHdr) (vs2 : ArrVals) (m2 : Mem 64),
      RbState F0 F_cur h0 h2 vs0 vs2 ar →
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2 → Jw (bi2, ()) m2)
    (hOom : ∀ (h2 : FullHdr) (vs2 : ArrVals) (m2 : Mem 64),
      RbState F0 F_cur h0 h2 vs0 vs2 ar →
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2 → Js (bi2, ()) m2) :
    wp Γ Q X (rb_step_expr Jw Js hp bi2 a b (vs1.values[a.toNat]) (vs1.values[b.toNat])) m1 := by
  refine wp_join_group (ts := []) (fun _ m2 => ∃ (h2 : FullHdr) (vs2 : ArrVals),
    RbState F0 F_cur h0 h2 vs0 vs2 ar ∧
    (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2) ?_ ?_
  · rintro _ ⟨⟩ m2 ⟨h2, vs2, hs2, hm2⟩; exact hNext h2 vs2 m2 hs2 hm2
  · rintro Js_1 hJs_1
    refine wp_join_group (ts := []) (fun _ m2 => ∃ (h2 : FullHdr) (vs2 : ArrVals),
      RbState F0 F_cur h0 h2 vs0 vs2 ar ∧
      (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2) ?_ ?_
    · rintro _ ⟨⟩ m2 ⟨h2, vs2, hs2, hm2⟩
      exact rb_dec_nb_wp (h := h2) (vs := vs2) (R' := R') hm2 fun nb' m3 hm3 =>
        hJs_1 () m3 ⟨h2.set_num_binary nb', vs2, hs2.set_num_binary nb', hm3⟩
    · rintro Js_2 hJs_2
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨h1, vs1, hs1, hm1⟩
        · ftactic => exact ⟨h1, vs1, hs1, hm1⟩
        · ftactic => {
          refine wp_join_group (ts := []) (fun _ m2 => ∃ (h2 : FullHdr) (vs2 : ArrVals),
            RbState F0 F_cur h0 h2 vs0 vs2 ar ∧
            (Eq (h2.At hp) ⋆ ArrSet h2 rbArrs vs2 ⋆ R') m2) ?_ ?_
          · rintro _ ⟨⟩ m2 ⟨h2, vs2, hs2, hm2⟩; exact hJs_1 () m2 ⟨h2, vs2, hs2, hm2⟩
          · rintro Js_3 hJs_3
            refine wp_join_group (ts := [])
              (fun _ m2 => (Eq (h1.At hp) ⋆ ArrSet h1 rbArrs vs1 ⋆ R') m2) ?_ ?_
            · rintro _ ⟨⟩ m2 hm2
              exact rb_else_wp hAddUnit hPush hs1 ha_lt hb_lt ha_bd hb_bd hent hm2
                (fun h3 vs3 m3 hs3 hm3 => hJs_3 () m3 ⟨h3, vs3, hs3, hm3⟩) hOom
            · rintro Js_4 hJs_4
              sym =>
                fsteps_nogrp
                · ftactic => {
                have hva_ff : vs1.values[a.toNat]?.getD 0#8 = 0xFF#8 := by
                  have hdom := hs1.trail_ok.vals_domain _ ha_lt
                  rw [List.getElem?_eq_getElem ha_bd, Option.getD_some] at hdom ⊢
                  exact rb_bv8_eq_ff_of_sext_slt hdom (by assumption)
                have hvb_ff : vs1.values[b.toNat]?.getD 0#8 = 0xFF#8 := by
                  have hdom := hs1.trail_ok.vals_domain _ hb_lt
                  rw [List.getElem?_eq_getElem hb_bd, Option.getD_some] at hdom ⊢
                  exact rb_bv8_eq_ff_of_sext_slt hdom (by assumption)
                have hcf := rb_unsat_of_both_false hs1.trail_ok hs1.cur_level
                  ha_lt hb_lt hva_ff hvb_ff hent
                have hu := hs1.trail_ok.ext_sound.2 hcf
                refine wp_join_group (ts := []) (fun _ m2 => ∃ nb' : BitVec 64,
                  (Eq ((h1.set_num_binary nb').At hp) ⋆
                    ArrSet (h1.set_num_binary nb') rbArrs vs1 ⋆ R') m2) ?_ ?_
                · rintro _ ⟨⟩ m2 ⟨nb', hm2⟩
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i hm3
                      rw [ArrSet.congr_hdr (h := h1.set_num_binary nb')
                        (h' := (h1.set_num_binary nb').set_inconsistent 1#64) rfl] at hm3
                      have hm3' : (Eq (((h1.set_num_binary nb').set_inconsistent 1#64).At hp) ⋆
                          ArrSet ((h1.set_num_binary nb').set_inconsistent 1#64) rbArrs vs1 ⋆
                          R') _ := sep_cast hm3 (by ac_rfl)
                      exact ⟨(h1.set_num_binary nb').set_inconsistent 1#64, vs1,
                        (hs1.set_num_binary nb').set_inconsistent_1 hu hcf, hm3'⟩
                · rintro Js_inc hJs_inc
                  exact rb_dec_nb_body_wp (h := h1) (vs := vs1) (R' := R') hm1
                    fun nb' m2 hm2 => hJs_inc () m2 ⟨nb', hm2⟩
                  }
                · ftactic => exact hm1
                · ftactic => exact hm1
          }

public theorem kissat_cong_restore_bins_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, congRestoreBinsSpec a m Q X →
      Func.wp Γ kissat_cong_restore_bins_body a m Q X := by
  rintro ⟨hp, buf_p, nb_words, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h0, vs0, ar, buf, R, hb0, hlen0, ht0, hmw0, hcl0, hnb_le, hbuf_bd, hnb_even,
      hbuf_ok, hm0, hQ⟩
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (bi, ()) m1 =>
    bi.toNat ≤ nb_words.toNat ∧ bi.toNat % 2 = 0 ∧
    ∃ (h1 : FullHdr) (vs1 : ArrVals),
      RbState F0 F_cur h0 h1 vs0 vs1 ar ∧
      (Eq (h1.At hp) ⋆ ArrSet h1 rbArrs vs1 ⋆ array (t := i32) buf_p buf ⋆ R) m1
  dsimp only [Func.wp, kissat_cong_restore_bins_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64]) Inv ?_ ?_
      · rintro _ ⟨bi, ⟨⟩⟩ m1 ⟨_, _, h1, vs1, hs1, hm1⟩
        sym =>
          fsteps
          ftactic =>
            exact hQ h1 vs1 m1 hs1.cfg hs1.bounds hs1.arr_lens hs1.cur_vars hs1.fuel
              hs1.arena_len hs1.first_reducible hs1.tmp_len hs1.min_clr_len hs1.extend_len
              hs1.delayed_len hs1.d_eq hs1.cur_level hs1.dense_mode hs1.trail_ok hs1.watches
              hs1.inc_unsat hm1
      · rintro Js hJs
        refine wp_loop_inv (ts := [i64]) Inv (fun (bi, ()) _ => nb_words.toNat - bi.toNat)
          (fun Jw hJw => by
            sym =>
              fsteps
              ftactic =>
                exact ⟨by change (0#64).toNat ≤ _; simp, by change (0#64).toNat % 2 = 0; decide,
                  h0, vs0,
                  ⟨rfl, hb0, hlen0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl0, rfl,
                    ht0, hmw0, fun hinc => ht0.ext_sound.2 (ht0.inconsistent_sound hinc)⟩,
                  hm0⟩)
          (fun Jw (bi, ()) m1 ⟨hbi_le, hbi_ev, h1, vs1, hs1, hm1⟩ ihw => ?_)
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep; fstep
          · ftactic => {
          have hbi_lt : bi.toNat < nb_words.toNat := by assumption
          have hbi_2 : (bi + 2#64).toNat = bi.toNat + 2 := by
            have : nb_words.toNat < 2 ^ 61 := by omega
            bv_omega
          have hbi_1 : (bi + 1#64).toNat = bi.toNat + 1 := by
            have : nb_words.toNat < 2 ^ 61 := by omega
            bv_omega
          have hbi_buf : bi.toNat < buf.length := by omega
          have hbi1_buf : bi.toNat + 1 < buf.length := by omega
          have ha_get : buf[bi.toNat]? = some (buf[bi.toNat]'hbi_buf) :=
            List.getElem?_eq_getElem hbi_buf
          have hb_get : buf[bi.toNat + 1]? = some (buf[bi.toNat + 1]'hbi1_buf) :=
            List.getElem?_eq_getElem hbi1_buf
          have hpair := hbuf_ok (bi.toNat / 2) (by omega)
          rw [show 2 * (bi.toNat / 2) = bi.toNat from by omega,
            ha_get, hb_get, Option.getD_some, Option.getD_some] at hpair
          have ha_lt : buf[bi.toNat].toNat < 2 * h1.cur_vars.toNat := hs1.cur_vars ▸ hpair.1
          have hb_lt : buf[bi.toNat + 1].toNat < 2 * h1.cur_vars.toNat := hs1.cur_vars ▸ hpair.2.1
          have hent_ab : (cnfOfClauses F_cur).EntailsClause
              (cnfClause [buf[bi.toNat].toNat, buf[bi.toNat + 1].toNat]) := hpair.2.2
          have hval_len : vs1.values.length = 2 * h1.max_vars.toNat :=
            hs1.arr_lens .values (by decide)
          have hcv_le1 : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hs1.bounds.cur_vars_le
          have ha_bd : buf[bi.toNat].toNat < vs1.values.length := by omega
          have hb_bd : buf[bi.toNat + 1].toNat < vs1.values.length := by omega
          have ha_bd64 : (BitVec.setWidth 64 buf[bi.toNat]).toNat < vs1.values.length := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            exact ha_bd
          have hb_bd64 : (BitVec.setWidth 64 buf[bi.toNat + 1]).toNat < vs1.values.length := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            exact hb_bd
          have hv_eq : h1.values = h0.values := by simpa using congrArg FullHdrCfg.values hs1.cfg
          have hm1_v := hm1
          rw [rb_carve_values, hv_eq] at hm1_v
          have hcont : RbCont Inv Jw bi := fun m2 hinv2 =>
            ihw (bi + 2#64, ()) m2 (by dsimp only; rw [hbi_2]; omega) hinv2
          clear hm1 hQ hb0 hlen0 ht0 hmw0 hcl0 hbuf_bd hbuf_ok hm0 ihw
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [← hv_eq, ← rb_carve_values] at hm1_v
                exact rb_step_wp hAddUnit hPush hs1 ha_lt hb_lt ha_bd hb_bd hent_ab
                  (hp := hp) (bi2 := bi + 2#64) (a := buf[bi.toNat]) (b := buf[bi.toNat + 1])
                  (R' := array (t := i32) buf_p buf ⋆ R) (sep_cast hm1_v (by ac_rfl))
                  (fun h2 vs2 m2 hs2 hm2 =>
                    hcont m2 ⟨by rw [hbi_2]; omega, by rw [hbi_2]; omega,
                      h2, vs2, hs2, sep_cast hm2 (by ac_rfl)⟩)
                  (fun h2 vs2 m2 hs2 hm2 =>
                    hJs (bi + 2#64, ()) m2 ⟨by rw [hbi_2]; omega, by rw [hbi_2]; omega,
                      h2, vs2, hs2, sep_cast hm2 (by ac_rfl)⟩)
            }
          · fsteps

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
