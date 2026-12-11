/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_merge` (`Proofs.Congruence.kissat_congruence_merge`)

Certifies `Src.Congruence.kissat_congruence_merge` against canonical
`Spec.Congruence.congMergeSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Clause

private theorem cg_litNeg_invol (x : Nat) : litNeg (litNeg x) = x := by
  simp [litNeg, Nat.xor_assoc]

private theorem cg_litEquiv_neg {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b) :
    LitEquiv f (litNeg a) (litNeg b) := by
  refine ⟨?_, ?_⟩
  · rw [cg_litNeg_invol]; exact h.2
  · rw [cg_litNeg_invol]; exact h.1

private theorem cg_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = litNeg x.toNat := by
  simp [litNeg]

private theorem cg_nat_xor1_eq (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hmod : (n + 1) % 2 = 1 := by omega
      simp [h0, hmod, Nat.testBit_zero]
    · have hmod : (n - 1) % 2 = 0 := by omega
      simp [h1, hmod, Nat.testBit_zero]
  | succ k =>
    have h1k : Nat.testBit 1 (k + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [h1k, Bool.xor_false]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hdiv : (n + 1) / 2 = n / 2 := by omega
      simp [h0, Nat.testBit_succ, hdiv]
    · have hdiv : (n - 1) / 2 = n / 2 := by omega
      simp [h1, Nat.testBit_succ, hdiv]

private theorem cg_xor1_le_of_lt_ne {a b : Nat} (hlt : a < b) (hne : a ≠ b ^^^ 1) :
    (a ^^^ 1) ≤ (b ^^^ 1) := by
  rw [cg_nat_xor1_eq b] at hne
  rw [cg_nat_xor1_eq a, cg_nat_xor1_eq b]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp [ha, hb] at hne ⊢ <;> omega

private theorem cg_bv32_ne_xor1_symm {a b : BitVec 32} (h : a ≠ b ^^^ 1#32) :
    b.toNat ≠ a.toNat ^^^ 1 := by
  intro heq
  apply h
  apply BitVec.eq_of_toNat_eq
  rw [cg_xor1_toNat, litNeg, cg_nat_xor1_eq]
  rw [cg_nat_xor1_eq] at heq
  by_cases ha : a.toNat % 2 = 0 <;> by_cases hb : b.toNat % 2 = 0 <;>
    simp [ha, hb] at heq ⊢ <;> omega

private theorem cg_repr_union_inv {F_cur : List (List Nat)} {nlits : Nat}
    {repr : List (BitVec 32)} {r_lo r_hi : BitVec 32}
    (hinv : CongReprInv F_cur nlits repr) (hev : nlits % 2 = 0)
    (hlt : r_lo.toNat < r_hi.toNat) (hrhi : r_hi.toNat < nlits)
    (hne : r_lo.toNat ≠ r_hi.toNat ^^^ 1)
    (heqv : LitEquiv (cnfOfClauses F_cur) r_hi.toNat r_lo.toNat) :
    CongReprInv F_cur nlits
      ((repr.set r_hi.toNat r_lo).set (r_hi.toNat ^^^ 1) (r_lo ^^^ 1#32)) := by
  rcases hinv with ⟨⟨hlen, hle⟩, hsound⟩
  let repr1 := repr.set r_hi.toNat r_lo
  let repr2 := repr1.set (r_hi.toNat ^^^ 1) (r_lo ^^^ 1#32)
  have hrhi1_ne : r_hi.toNat ^^^ 1 ≠ r_hi.toNat := by
    rw [cg_nat_xor1_eq]; split <;> omega
  have hrhi1_lt : r_hi.toNat ^^^ 1 < nlits := by
    rw [cg_nat_xor1_eq]; split <;> omega
  have hget2 : ∀ x < nlits, (repr2[x]?.getD 0#32).toNat =
      if x = r_hi.toNat ^^^ 1 then (r_lo ^^^ 1#32).toNat
      else if x = r_hi.toNat then r_lo.toNat
      else (repr[x]?.getD 0#32).toNat := by
    intro x hx
    by_cases h1 : x = r_hi.toNat ^^^ 1
    · subst h1
      simp only [↓reduceIte]
      dsimp only [repr2, repr1]
      rw [List.getElem?_set_self (by rw [List.length_set]; exact Nat.lt_of_lt_of_le hrhi1_lt hlen)]
      rfl
    · simp only [h1, ↓reduceIte]
      dsimp only [repr2]
      rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h2 : x = r_hi.toNat
      · subst h2
        simp only [↓reduceIte]
        dsimp only [repr1]
        rw [List.getElem?_set_self (Nat.lt_of_lt_of_le hrhi hlen)]
        rfl
      · simp only [h2, ↓reduceIte]
        dsimp only [repr1]
        rw [List.getElem?_set_ne (Ne.symm h2)]
  refine ⟨⟨by simp [List.length_set, hlen], ?_⟩, ?_⟩
  · intro x hx
    rw [hget2 x hx]
    by_cases h1 : x = r_hi.toNat ^^^ 1
    · simp only [h1, ↓reduceIte]
      rw [cg_xor1_toNat, show litNeg r_lo.toNat = r_lo.toNat ^^^ 1 from rfl]
      exact cg_xor1_le_of_lt_ne hlt hne
    · by_cases h2 : x = r_hi.toNat
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]; exact hle x hx
  · intro x hx
    rw [hget2 x hx]
    by_cases h1 : x = r_hi.toNat ^^^ 1
    · subst h1
      simp only [↓reduceIte]
      rw [cg_xor1_toNat]
      exact cg_litEquiv_neg heqv
    · by_cases h2 : x = r_hi.toNat
      · subst h2
        simp only [h1, ↓reduceIte]; exact heqv
      · simp only [h1, h2, ↓reduceIte]; exact hsound x hx

private structure MergeStateOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h : FullHdr) (ar ft0 : List (BitVec 32)) (gu0 : Option (BitVec 32)) (vs : ArrVals) :
    Prop where
  cfg : h0.CfgEq h
  bounds : DenseHdrBounds h
  arr_lens : ArrLensOk h congMergeArrs vs
  trail_ok : ClauseTrailOk F0 F_cur h vs
  watches_ok : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    h.dense_mode ar vs.watch_vec vs.watch_stk
  cur_level : h.cur_level = 0#64
  dense_mode : h.dense_mode = h0.dense_mode
  dense_ne : h.dense_mode ≠ 0#64
  cur_vars : h.cur_vars = h0.cur_vars
  fuel : h.fuel = h0.fuel
  arena_len : h.arena_len = h0.arena_len
  first_reducible : h.first_reducible = h0.first_reducible
  tmp_len : h.tmp_len = h0.tmp_len
  min_clr_len : h.min_clr_len = h0.min_clr_len
  extend_len : h.extend_len = h0.extend_len
  delayed_len : h.delayed_len = h0.delayed_len
  d_eq : h.d = h0.d
  frame_trail : vs.frame_trail = ft0
  repr_inv : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr
  glue_used23_eq : vs.glue_used[23]? = gu0

private theorem mergeState_to_addBinOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {ar ft0 : List (BitVec 32)} {gu0 : Option (BitVec 32)} {vs : ArrVals}
    (hm : MergeStateOk F0 F_cur h0 h ar ft0 gu0 vs) :
    AddBinOk F0 F_cur h (vs.set .arena ar) := by
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      ar vs.watch_vec vs.watch_stk := by
    simpa [ModeWatchesInv, hm.dense_ne] using hm.watches_ok
  have hlen_bin : ArrLensOk h addBinArrs (vs.set .arena ar) := by
    intro a ha
    have hmem : a ∈ congMergeArrs := addBinArrs_sub_merge ha
    have hne : a ≠ .arena := by
      intro hEq; subst hEq; exact absurd hmem (by decide)
    simpa only [ArrVals.get_set_ne vs hne ar] using hm.arr_lens a hmem
  exact ⟨hm.bounds.max_vars_lt, hm.bounds.wcap_lt, hm.bounds.cur_vars_le, hm.bounds.wlen_le,
    hm.bounds.trail_end_le, hm.bounds.propagated_le, hm.cur_level, hlen_bin,
    { hm.trail_ok with }, hdw.layout⟩

private theorem mergeState_of_addBin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {ar ft0 : List (BitVec 32)} {gu0 : Option (BitVec 32)} {vs : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64} {vs' : ArrVals}
    (hm : MergeStateOk F0 F_cur h0 h ar ft0 gu0 vs)
    (hpost : AddBinPost F0 F_cur h
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl')
      (vs.set .arena ar) vs' r) :
    MergeStateOk F0 F_cur h0
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl')
      ar ft0 gu0 vs' := by
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  have hcfg : h.CfgEq h' := rfl
  have hna : ArrayFieldTag.arena ∉ addBinArrs := by decide
  have hnr : ArrayFieldTag.repr ∉ addBinArrs := by decide
  have hna_m : ArrayFieldTag.arena ∉ congMergeArrs := by decide
  have har' : vs'.arena = ar :=
    (hpost.unowned_eq .arena hna).trans (ArrVals.get_set_self vs .arena ar)
  have hrepr' : vs'.repr = vs.repr :=
    (hpost.unowned_eq .repr hnr).trans
      (ArrVals.get_set_ne (a := .arena) (b := .repr) vs (by decide) ar)
  have hft' : vs'.frame_trail = vs.frame_trail :=
    (hpost.unowned_eq .frame_trail (by decide)).trans
      (ArrVals.get_set_ne (a := .arena) (b := .frame_trail) vs (by decide) ar)
  have hmw_in : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode (vs.set .arena ar).arena (vs.set .arena ar).watch_vec
      (vs.set .arena ar).watch_stk := hm.watches_ok
  have hwl' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk := by
    rcases hpost.ok with ⟨_, _, _, _, _, _, _, _, _, hwl⟩
    exact hwl
  have hmw' := cg_modeWatchesInv_of_watchBinExtend (h := h) (h' := h')
    (vs := vs.set .arena ar) (vs' := vs') rfl rfl rfl har'
    hmw_in hwl' hpost.watch_ext
  rw [har'] at hmw'
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := hpost.ok.max_vars_lt
      arena_cap_lt := hm.bounds.arena_cap_lt
      wcap_lt := hpost.ok.wcap_lt
      cur_vars_le := hpost.ok.cur_vars_le
      arena_len_le := hm.bounds.arena_len_le
      wlen_le := hpost.ok.wlen_le
      trail_end_le := hpost.ok.trail_end_le
      propagated_le := hpost.ok.propagated_le }
  have hlen_in : ArrLensOk h congMergeArrs (vs.set .arena ar) := fun a ha => by
    have hne : a ≠ .arena := fun hEq => absurd (hEq ▸ ha) hna_m
    simpa only [ArrVals.get_set_ne vs hne ar] using hm.arr_lens a ha
  have hlen' : ArrLensOk h' congMergeArrs vs' :=
    cg_arrLensOk_merge hcfg hlen_in hpost.ok.arr_lens hpost.unowned_eq
  have hcv' : h'.cur_vars = h.cur_vars := rfl
  have hri' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hcv', hrepr']; exact hm.repr_inv
  have hgu' : vs'.glue_used[23]? = gu0 := by
    have h1 := hpost.glue_used_23_eq
    rw [show (vs.set .arena ar).glue_used = vs.glue_used from
      ArrVals.get_set_ne (a := .arena) (b := .glue_used) vs (by decide) ar] at h1
    exact h1.trans hm.glue_used23_eq
  exact ⟨hm.cfg.trans hcfg, hdb', hlen', hpost.ok.trail_ok, hmw', hpost.ok.cur_level_zero,
    hm.dense_mode, hm.dense_ne, hm.cur_vars, hm.fuel, hm.arena_len, hm.first_reducible,
    hm.tmp_len, hm.min_clr_len, hm.extend_len, hm.delayed_len, hm.d_eq,
    hft'.trans hm.frame_trail, hri', hgu'⟩

private theorem mergeState_set_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {ar ft0 : List (BitVec 32)} {gu0 : Option (BitVec 32)} {vs : ArrVals}
    (hm : MergeStateOk F0 F_cur h0 h ar ft0 gu0 vs)
    (huns : (cnfOfClauses F_cur).Unsat) :
    MergeStateOk F0 F_cur h0 (h.set_inconsistent 1#64) ar ft0 gu0 vs :=
  ⟨hm.cfg, cg_denseHdrBounds_of_same hm.bounds rfl rfl rfl rfl rfl rfl, hm.arr_lens,
    clauseTrailOk_set_inconsistent hm.trail_ok huns, hm.watches_ok, hm.cur_level, hm.dense_mode,
    hm.dense_ne, hm.cur_vars, hm.fuel, hm.arena_len, hm.first_reducible, hm.tmp_len,
    hm.min_clr_len, hm.extend_len, hm.delayed_len, hm.d_eq, hm.frame_trail, hm.repr_inv,
    hm.glue_used23_eq⟩

private theorem mergeState_set_oom_ant {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {ar ft0 : List (BitVec 32)} {gu0 : Option (BitVec 32)} {vs : ArrVals}
    (hm : MergeStateOk F0 F_cur h0 h ar ft0 gu0 vs) :
    MergeStateOk F0 F_cur h0 ((h.set_oom 1#64).set_ant_sz 1#64) ar ft0 gu0 vs :=
  ⟨hm.cfg, cg_denseHdrBounds_of_same hm.bounds rfl rfl rfl rfl rfl rfl, hm.arr_lens,
    { hm.trail_ok with }, hm.watches_ok, hm.cur_level, hm.dense_mode, hm.dense_ne, hm.cur_vars,
    hm.fuel, hm.arena_len, hm.first_reducible, hm.tmp_len, hm.min_clr_len, hm.extend_len,
    hm.delayed_len, hm.d_eq, hm.frame_trail, hm.repr_inv, hm.glue_used23_eq⟩

private theorem mergeState_set_cong_cnt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {ar ft0 : List (BitVec 32)} {gu0 : Option (BitVec 32)} {vs : ArrVals}
    (hm : MergeStateOk F0 F_cur h0 h ar ft0 gu0 vs) (v : BitVec 64) :
    MergeStateOk F0 F_cur h0 (h.set_cong_cnt v) ar ft0 gu0 vs :=
  ⟨hm.cfg, cg_denseHdrBounds_of_same hm.bounds rfl rfl rfl rfl rfl rfl, hm.arr_lens,
    { hm.trail_ok with }, hm.watches_ok, hm.cur_level, hm.dense_mode, hm.dense_ne, hm.cur_vars,
    hm.fuel, hm.arena_len, hm.first_reducible, hm.tmp_len, hm.min_clr_len, hm.extend_len,
    hm.delayed_len, hm.d_eq, hm.frame_trail, hm.repr_inv, hm.glue_used23_eq⟩

private theorem mergeState_set_repr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {ar ft0 : List (BitVec 32)} {gu0 : Option (BitVec 32)} {vs : ArrVals}
    {repr' : List (BitVec 32)}
    (hm : MergeStateOk F0 F_cur h0 h ar ft0 gu0 vs)
    (hlen' : repr'.length = 2 * h.max_vars.toNat)
    (hinv' : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    MergeStateOk F0 F_cur h0 h ar ft0 gu0 (vs.set .repr repr') := by
  have harr : ArrLensOk h congMergeArrs (vs.set .repr repr') := by
    intro a ha
    by_cases he : a = .repr
    · subst he; exact hlen'
    · simpa only [ArrVals.get_set_ne vs he repr'] using hm.arr_lens a ha
  have hft' : (vs.set .repr repr').frame_trail = ft0 :=
    (ArrVals.get_set_ne (a := .repr) (b := .frame_trail) vs (by decide) repr').trans
      hm.frame_trail
  have hgu' : (vs.set .repr repr').glue_used[23]? = gu0 := by
    rw [show (vs.set .repr repr').glue_used = vs.glue_used from
      ArrVals.get_set_ne (a := .repr) (b := .glue_used) vs (by decide) repr']
    exact hm.glue_used23_eq
  exact ⟨hm.cfg, hm.bounds, harr, { hm.trail_ok with }, hm.watches_ok, hm.cur_level,
    hm.dense_mode, hm.dense_ne, hm.cur_vars, hm.fuel, hm.arena_len, hm.first_reducible,
    hm.tmp_len, hm.min_clr_len, hm.extend_len, hm.delayed_len, hm.d_eq, hft', hinv', hgu'⟩

private theorem mg_carve_repr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congMergeArrs vs =
      (array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congMergeArrs.filter (· ∉ [.repr])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congMergeArrs) (vs := vs) [.repr]
    (by decide) congMergeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem mg_carve_addBin (h : FullHdr) (vs : ArrVals) :
    ArrSet h congMergeArrs vs =
      (ArrSet h addBinArrs vs ⋆ array (t := i32) h.repr vs.repr) := by
  have h1 := ArrSet.carve (h := h) (as := congMergeArrs) (vs := vs) addBinArrs
    addBinArrs_sub_merge congMergeArrs_nodup (by decide)
  have hf : congMergeArrs.filter (· ∉ addBinArrs) = [.repr] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

/-- Canonical FrameCalc WP soundness proof for `kissat_congruence_merge`. -/
public theorem kissat_congruence_merge_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    ∀ a m Q X, congMergeSpec a m Q X →
      Func.wp Γ kissat_congruence_merge_body a m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h, vs, ar, R, hdb, hlen, htr, hmw, hcl, hdm, hrepr,
      ha_lt, hb_lt, heqv_ab, hm0, hQ⟩
  have hst0 : MergeStateOk F0 F_cur h h ar vs.frame_trail vs.glue_used[23]? vs :=
    ⟨rfl, hdb, hlen, htr, hmw, hcl, rfl, hdm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hrepr, rfl⟩
  have hfinish : ∀ ch h' vs' m',
      MergeStateOk F0 F_cur h h' ar vs.frame_trail vs.glue_used[23]? vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' congMergeArrs vs' ⋆ R) m' → Q (ch, ()) m' := by
    intro ch h' vs' m' hm' hm_mem
    exact hQ ch h' vs' m' hm'.cfg hm'.bounds hm'.arr_lens hm'.trail_ok hm'.watches_ok
      hm'.cur_level hm'.dense_mode hm'.cur_vars hm'.fuel hm'.arena_len hm'.first_reducible
      hm'.tmp_len hm'.min_clr_len hm'.extend_len hm'.delayed_len hm'.d_eq hm'.frame_trail
      hm'.repr_inv hm'.glue_used23_eq hm_mem
  unfold Func.wp kissat_congruence_merge_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
      have hr0_carve : (array (t := i32) h.repr vs.repr ⋆
          (Eq (h.At hp) ⋆ ArrSet h (congMergeArrs.filter (· ∉ [.repr])) vs ⋆ R)) m0 := by
        rw [mg_carve_repr] at hm0; framecalc
      refine ⟨F_cur, 2 * h.cur_vars.toNat, vs.repr, _, hrepr, ha_lt, hr0_carve, ?_⟩
      rintro ra repr1 m1 hlen1 hinv1 _ hra_lt heqv_ra hm1
      let vs1 := vs.set .repr repr1
      have hm1_pack : (Eq (h.At hp) ⋆ ArrSet h congMergeArrs vs1 ⋆ R) m1 := by
        have hrest : ArrSet h (congMergeArrs.filter (· ∉ [.repr])) vs1 =
            ArrSet h (congMergeArrs.filter (· ∉ [.repr])) vs :=
          ArrSet.congr_vals fun c hc => by
            have hne : c ≠ .repr := fun hEq => by rw [hEq] at hc; simp at hc
            exact ArrVals.get_set_ne vs hne repr1
        rw [mg_carve_repr, hrest]
        dsimp only [vs1, ArrVals.set]
        framecalc
      have hst1 := mergeState_set_repr hst0 (hlen1.trans (hlen .repr (by decide))) hinv1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
          have hr1_carve : (array (t := i32) h.repr vs1.repr ⋆
              (Eq (h.At hp) ⋆ ArrSet h (congMergeArrs.filter (· ∉ [.repr])) vs1 ⋆ R)) m1 := by
            rw [mg_carve_repr] at hm1_pack; framecalc
          refine ⟨F_cur, 2 * h.cur_vars.toNat, vs1.repr, _, hinv1, hb_lt, hr1_carve, ?_⟩
          rintro rb repr2 m2 hlen2 hinv2 _ hrb_lt heqv_rb hm2
          let vs2 := vs1.set .repr repr2
          have hst2 := mergeState_set_repr hst1
            (hlen2.trans (hst1.arr_lens .repr (by decide))) hinv2
          have hm2_pack : (Eq (h.At hp) ⋆ ArrSet h congMergeArrs vs2 ⋆ R) m2 := by
            have hrest : ArrSet h (congMergeArrs.filter (· ∉ [.repr])) vs2 =
                ArrSet h (congMergeArrs.filter (· ∉ [.repr])) vs1 :=
              ArrSet.congr_vals fun c hc => by
                have hne : c ≠ .repr := fun hEq => by rw [hEq] at hc; simp at hc
                exact ArrVals.get_set_ne vs1 hne repr2
            rw [mg_carve_repr, hrest]
            dsimp only [vs2, ArrVals.set]
            framecalc
          clear hm0 hr0_carve hm1 hm1_pack hr1_carve hm2
          have heqv_rarb : LitEquiv (cnfOfClauses F_cur) ra.toNat rb.toNat :=
            heqv_ra.symm.trans (heqv_ab.trans heqv_rb)
          sym =>
            fsteps_nogrp
            · ftactic => exact hfinish false h vs2 m2 hst2 hm2_pack
            · ftactic =>
                rename_i m2' hm2'
                have hc_xor : ra = rb ^^^ 1#32 := by assumption
                have huns : (cnfOfClauses F_cur).Unsat := by
                  refine cg_unsat_of_litEquiv_neg (f := cnfOfClauses F_cur) (a := rb.toNat) ?_
                  rw [← cg_xor1_toNat, ← hc_xor]
                  exact heqv_rarb.symm
                exact hfinish true (h.set_inconsistent 1#64) vs2 m2'
                  (mergeState_set_inconsistent hst2 huns) (by
                    rw [← ArrSet.congr_hdr (h := h) (h' := h.set_inconsistent 1#64) rfl]
                    simpa only [FullHdr.At, sep_assoc] using hm2')
            · ftactic =>
                have hra_ne_rb : ra ≠ rb := by assumption
                have hra_ne_xor : ra ≠ rb ^^^ 1#32 := by assumption
                let SwapPost : Val i32 × Val i32 × PUnit → Mem 64 → Prop :=
                  fun (r_lo, r_hi, _) m_s =>
                    m_s = m2 ∧
                    r_lo.toNat < r_hi.toNat ∧
                    r_hi.toNat < 2 * h.cur_vars.toNat ∧
                    r_lo.toNat ≠ r_hi.toNat ^^^ 1 ∧
                    LitEquiv (cnfOfClauses F_cur) r_hi.toNat r_lo.toNat
                refine wp_join_group SwapPost ?_ ?_
                · rintro J_s ⟨r_lo, r_hi, ⟨⟩⟩ m_s ⟨hm_s, hlt_lohi, hrhi_lt, hne_lx, heqv_hilo⟩
                  subst hm_s
                  rw [Blocks.get_here]
                  have hmx_bd := hdb.max_vars_lt
                  unfold dimacsBound at hmx_bd
                  have hcv_le := hdb.cur_vars_le
                  have hrepr2_len : repr2.length = 2 * h.max_vars.toNat :=
                    hlen2.trans (hst1.arr_lens .repr (by decide))
                  have hrhi_len : r_hi.toNat < repr2.length := by omega
                  have hrhi1_len : (r_hi ^^^ 1#32).toNat < repr2.length := by
                    rw [cg_xor1_toNat, litNeg, cg_nat_xor1_eq]; split <;> omega
                  rw [mg_carve_repr, show vs2.repr = repr2 from rfl] at hm2_pack
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _ repr_mid hmid_eq _ _ _ repr3 hrepr3_eq hrepr3_len _ m3 hm3
                      clear hm2_pack
                      have hinv3 := cg_repr_union_inv hinv2 (by omega) hlt_lohi hrhi_lt
                        hne_lx heqv_hilo
                      have hrepr3_def : repr3 = (repr2.set r_hi.toNat r_lo).set
                          (r_hi.toNat ^^^ 1) (r_lo ^^^ 1#32) := by
                        rw [hrepr3_eq, hmid_eq, cg_xor1_toNat]; rfl
                      let vs3 := vs2.set .repr repr3
                      let hc := h.set_cong_cnt (h.cong_cnt + 1#64)
                      have hst3 := mergeState_set_cong_cnt
                        (mergeState_set_repr hst2 (by omega) (hrepr3_def ▸ hinv3))
                        (h.cong_cnt + 1#64)
                      have hm3_pack : (Eq (hc.At hp) ⋆ ArrSet hc congMergeArrs vs3 ⋆ R) m3 := by
                        have hrest : ArrSet hc (congMergeArrs.filter (· ∉ [.repr])) vs3 =
                            ArrSet h (congMergeArrs.filter (· ∉ [.repr])) vs2 := by
                          rw [ArrSet.congr_hdr (h := hc) (h' := h) rfl]
                          exact ArrSet.congr_vals fun c hc' => by
                            have h1 : c ≠ .repr := fun hEq => by rw [hEq] at hc'; simp at hc'
                            exact ArrVals.get_set_ne vs2 h1 repr3
                        rw [mg_carve_repr, hrest, show vs3.repr = repr3 from rfl,
                          show hc.repr = h.repr from rfl]
                        framecalc
                      clear hm3
                      have hr_lo1_lt : (r_lo ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
                        rw [cg_xor1_toNat, litNeg, cg_nat_xor1_eq]; split <;> omega
                      have hr_hi1_lt : (r_hi ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
                        rw [cg_xor1_toNat, litNeg, cg_nat_xor1_eq]; split <;> omega
                      have hr_lo_lt : r_lo.toNat < 2 * h.cur_vars.toNat := by omega
                      have hm3_bin : (Eq (hc.At hp) ⋆ ArrSet hc addBinArrs (vs3.set .arena ar) ⋆
                          (array (t := i32) hc.repr repr3 ⋆ R)) m3 := by
                        have har_ab : ArrSet hc addBinArrs (vs3.set .arena ar) =
                            ArrSet hc addBinArrs vs3 :=
                          ArrSet.set_of_not_mem (a := .arena) (by decide) ar
                        rw [har_ab]
                        rw [mg_carve_addBin, show vs3.repr = repr3 from rfl] at hm3_pack
                        framecalc
                      clear hm3_pack
                      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddBin
                      refine ⟨F0, F_cur, hc, vs3.set .arena ar,
                        (array (t := i32) hc.repr repr3 ⋆ R),
                        mergeState_to_addBinOk hst3,
                        ⟨F_cur, hc.arena_len.toNat, ar, hst3.watches_ok⟩, ?_, hm3_bin, ?_⟩
                      · intro _ _
                        simpa [litNeg] using Clause.entails_swap2 heqv_hilo.2
                      · intro st1 te1 unass1 unfl1 wlen1 wu1 nb1 oom1 inc1 qsi1 qss1 qf1 ql1 hl1
                          vs4 m4 h4 hpost1 hm4
                        clear hm3_bin
                        have hst4 := mergeState_of_addBin hst3 hpost1
                        have hm4_pack : (Eq (h4.At hp) ⋆ ArrSet h4 congMergeArrs vs4 ⋆ R) m4 := by
                          have hnr : vs4.repr = repr3 :=
                            (hpost1.unowned_eq .repr (by decide)).trans
                              (ArrVals.get_set_ne (a := .arena) (b := .repr) vs3 (by decide) ar)
                          rw [mg_carve_addBin, hnr]
                          framecalc
                        clear hm4
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i m4' hm4'
                              have huns1 : (cnfOfClauses F_cur).Unsat :=
                                hpost1.ok.trail_ok.inconsistent_sound
                                  (hpost1.on_20 (by assumption)).2
                              exact hfinish true (h4.set_inconsistent 1#64) vs4 m4'
                                (mergeState_set_inconsistent hst4 huns1)
                                (by
                                  rw [← ArrSet.congr_hdr (h := h4)
                                    (h' := h4.set_inconsistent 1#64) rfl]
                                  simpa only [FullHdr.At, sep_assoc] using hm4')
                          · ftactic =>
                              let Join2 : Mem 64 → Prop := fun m' =>
                                ∃ h' vs',
                                  MergeStateOk F0 F_cur h h' ar vs.frame_trail vs.glue_used[23]?
                                    vs' ∧
                                  (Eq (h'.At hp) ⋆ ArrSet h' congMergeArrs vs' ⋆ R) m'
                              refine wp_join0 Join2 ?_ ?_
                              · rintro J_2 m_j ⟨hj, vsj, hstj, hmj⟩
                                rw [Blocks.get_here]
                                exact hfinish true hj vsj m_j hstj hmj
                              · intro J_2 hJ2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rename_i _ _ m4' hm4'
                                      exact ⟨(h4.set_oom 1#64).set_ant_sz 1#64, vs4,
                                        mergeState_set_oom_ant hst4,
                                        by
                                          rw [← ArrSet.congr_hdr (h := h4)
                                            (h' := (h4.set_oom 1#64).set_ant_sz 1#64) rfl]
                                          simpa only [FullHdr.At, sep_assoc] using hm4'⟩
                                  · ftactic =>
                                      have hm4_bin : (Eq (h4.At hp) ⋆
                                          ArrSet h4 addBinArrs (vs4.set .arena ar) ⋆
                                          (array (t := i32) h4.repr vs4.repr ⋆ R)) m4 := by
                                        have har_ab : ArrSet h4 addBinArrs (vs4.set .arena ar) =
                                            ArrSet h4 addBinArrs vs4 :=
                                          ArrSet.set_of_not_mem (a := .arena) (by decide) ar
                                        rw [har_ab]
                                        rw [mg_carve_addBin] at hm4_pack
                                        framecalc
                                      clear hm4_pack
                                      refine wp_call_of_spec _ _ ?_
                                      dsimp only [vals, Arg.val]; apply hAddBin
                                      refine ⟨F0, F_cur, h4, vs4.set .arena ar,
                                        (array (t := i32) h4.repr vs4.repr ⋆ R),
                                        mergeState_to_addBinOk hst4,
                                        ⟨F_cur, h4.arena_len.toNat, ar, hst4.watches_ok⟩,
                                        ?_, hm4_bin, ?_⟩
                                      · intro _ _
                                        simpa [litNeg] using Clause.entails_swap2 heqv_hilo.1
                                      · intro st2 te2 unass2 unfl2 wlen2 wu2 nb2 oom2 inc2
                                          qsi2 qss2 qf2 ql2 hl2 vs5 m5 h5 hpost2 hm5
                                        clear hm4_bin
                                        have hst5 := mergeState_of_addBin hst4 hpost2
                                        have hm5_pack : (Eq (h5.At hp) ⋆
                                            ArrSet h5 congMergeArrs vs5 ⋆ R) m5 := by
                                          have hnr : vs5.repr = vs4.repr :=
                                            (hpost2.unowned_eq .repr (by decide)).trans
                                              (ArrVals.get_set_ne (a := .arena) (b := .repr) vs4
                                                (by decide) ar)
                                          rw [mg_carve_addBin, hnr]
                                          framecalc
                                        clear hm5
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              rename_i m5' hm5'
                                              have huns2 : (cnfOfClauses F_cur).Unsat :=
                                                hpost2.ok.trail_ok.inconsistent_sound
                                                  (hpost2.on_20 (by assumption)).2
                                              exact hfinish true (h5.set_inconsistent 1#64) vs5 m5'
                                                (mergeState_set_inconsistent hst5 huns2)
                                                (by
                                                  rw [← ArrSet.congr_hdr (h := h5)
                                                    (h' := h5.set_inconsistent 1#64) rfl]
                                                  simpa only [FullHdr.At, sep_assoc] using hm5')
                                          · ftactic =>
                                              refine wp_join0 Join2 ?_ ?_
                                              · rintro J_3 m_k hm_k
                                                rw [Blocks.get_here]
                                                sym => fsteps_nogrp
                                              · intro J_3 hJ3
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      rename_i _ _ m5' hm5'
                                                      exact ⟨(h5.set_oom 1#64).set_ant_sz 1#64,
                                                        vs5, mergeState_set_oom_ant hst5,
                                                        by
                                                          rw [← ArrSet.congr_hdr (h := h5) (h' :=
                                                            (h5.set_oom 1#64).set_ant_sz 1#64) rfl]
                                                          simpa only [FullHdr.At, sep_assoc]
                                                            using hm5'⟩
                                                  · ftactic => exact ⟨h5, vs5, hst5, hm5_pack⟩
                · intro J_s hJs
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hc : rb < ra := by assumption
                        have hlt_ba : rb.toNat < ra.toNat := by simpa [BitVec.lt_def] using hc
                        refine ⟨rfl, hlt_ba, hra_lt, ?_, heqv_rarb⟩
                        exact cg_bv32_ne_xor1_symm hra_ne_xor
                    · ftactic =>
                        have hnot : ¬rb.toNat < ra.toNat := by assumption
                        have hlt_ab : ra.toNat < rb.toNat := by
                          have hne : ra.toNat ≠ rb.toNat := fun he =>
                            hra_ne_rb (BitVec.eq_of_toNat_eq he)
                          omega
                        refine ⟨rfl, hlt_ab, hrb_lt, ?_, heqv_rarb.symm⟩
                        intro heq
                        apply hra_ne_xor
                        apply BitVec.eq_of_toNat_eq
                        rw [cg_xor1_toNat, litNeg]; exact heq

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
