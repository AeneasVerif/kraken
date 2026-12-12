/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_round
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_analyze
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.FramedDeps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Invariants & Factored Tail Helper for `kissat_backbone_round`
(`Proofs.Backbone.RoundHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex hiding
  bv64_add_toNat bv64_add1_toNat bv64_mul4_div4 bv64_sub1_toNat bv64_lshr1_toNat
  bv32_lshr1_toNat bv32_zext64_toNat bv64_shl1_toNat bv64_shl1_add1_toNat
  bv32_add1_toNat bv32_sub1_toNat bv32_shl1_toNat

/-! ## 1. Pure Array, Header & Trail Invariant Helpers -/

private theorem bb_round_idx4 (x : BitVec 64) (hx : 4 * x.toNat < 2 ^ 64) :
    (x.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4) = x.toNat := by
  change x.toNat * 4 % 2 ^ 64 / 4 = x.toNat
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hx]
  exact Nat.mul_div_right _ (by decide : 0 < 4)

public theorem arrSet_bbRound (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbRoundArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2) := by
  simp only [bbRoundArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

/-- Header modification envelope maintained inside the `kissat_backbone_round` loop. -/
@[expose] public def BbRoundLoopHdrRel (h0 h_cur : FullHdr) : Prop :=
  ∃ te' cl' asz' c0' c1' rsz' st',
    h_cur = ((((((h0.set_trail_end te').set_cur_level cl').set_ant_sz asz').set_confl_lit0
      c0').set_confl_lit1 c1').set_res_sz rsz').set_search_ticks st'

public theorem BbRoundLoopHdrRel.refl (h0 : FullHdr) : BbRoundLoopHdrRel h0 h0 := by
  refine ⟨h0.trail_end, h0.cur_level, h0.ant_sz, h0.confl_lit0, h0.confl_lit1, h0.res_sz,
    h0.search_ticks, ?_⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.to_cfgEq {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) : h0.CfgEq h_cur := by
  rcases hr with ⟨te', cl', asz', c0', c1', rsz', st', rfl⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.cur_vars {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) : h_cur.cur_vars = h0.cur_vars := by
  rcases hr with ⟨te', cl', asz', c0', c1', rsz', st', rfl⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.wlen {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) : h_cur.wlen = h0.wlen := by
  rcases hr with ⟨te', cl', asz', c0', c1', rsz', st', rfl⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.set_trail_end_cur_level {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) (te' cl' : BitVec 64) :
    BbRoundLoopHdrRel h0 ((h_cur.set_trail_end te').set_cur_level cl') := by
  rcases hr with ⟨t, l, a, c0, c1, r, st, rfl⟩
  refine ⟨te', cl', a, c0, c1, r, st, ?_⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.set_trail_end {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) (te' : BitVec 64) :
    BbRoundLoopHdrRel h0 (h_cur.set_trail_end te') := by
  rcases hr with ⟨t, l, a, c0, c1, r, st, rfl⟩
  refine ⟨te', l, a, c0, c1, r, st, ?_⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.set_res_sz {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) (rsz' : BitVec 64) :
    BbRoundLoopHdrRel h0 (h_cur.set_res_sz rsz') := by
  rcases hr with ⟨t, l, a, c0, c1, r, st, rfl⟩
  refine ⟨t, l, a, c0, c1, rsz', st, ?_⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.of_prop {h0 h_cur h' : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur)
    (hp : ∃ te' c0' c1' asz' st',
      h' = ((((h_cur.set_trail_end te').set_confl_lit0 c0').set_confl_lit1 c1').set_ant_sz
        asz').set_search_ticks st') :
    BbRoundLoopHdrRel h0 h' := by
  rcases hr with ⟨t, l, a, c0, c1, r, _, rfl⟩
  rcases hp with ⟨te', c0', c1', asz', st', rfl⟩
  refine ⟨te', l, asz', c0', c1', r, st', ?_⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.to_roundHdrRel {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur)
    (hte : h_cur.trail_end = h0.trail_end) (hcl : h_cur.cur_level = h0.cur_level) :
    BbRoundHdrRel h0 h_cur := by
  rcases hr with ⟨t, l, a, c0, c1, r, st, rfl⟩
  dsimp only [FullHdr.set_search_ticks, FullHdr.set_res_sz, FullHdr.set_confl_lit1,
    FullHdr.set_confl_lit0, FullHdr.set_ant_sz, FullHdr.set_cur_level, FullHdr.set_trail_end]
    at hte hcl ⊢
  subst hte; subst hcl
  refine ⟨a, c0, c1, r, st, ?_⟩
  cases h0; rfl

public theorem BbRoundLoopHdrRel.hdrOk {h0 h_cur : FullHdr} {vs : ArrVals}
    (hok0 : BbRoundHdrOk h0 vs) (hr : BbRoundLoopHdrRel h0 h_cur)
    (hte : h_cur.trail_end.toNat ≤ h_cur.cur_vars.toNat) : BbRoundHdrOk h_cur vs :=
  bbRoundHdrOk_congr hr.to_cfgEq hr.cur_vars hr.wlen hte hok0

public theorem BbRoundLoopHdrRel.to_hdrFrame {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) : BbHdrFrame h0 h_cur := by
  rcases hr with ⟨te', cl', asz', c0', c1', rsz', st', rfl⟩
  cases h0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem BbTrailInv.tighten_max {F_cur : List (List Nat)}
    {cur_vars saved0 max_lvl new_max : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {te clvl : Nat}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl)
    (hcl : clvl ≤ new_max)
    (hlvl : ∀ i < te, (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ new_max) :
    BbTrailInv F_cur cur_vars saved0 new_max vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl :=
  { hbt with cur_le_max := hcl, lvl_le_max := hlvl }

public theorem bb_round_ws1_keep {ws1 : List (BitVec 32)} {k ci lim bnd : Nat} {x : BitVec 32}
    (hlen : k < ws1.length) (hkle : k ≤ ci) (hx : x.toNat < bnd)
    (hprev : ∀ i < k, (ws1[i]?.getD 0#32).toNat < bnd)
    (hrem : ∀ i, ci ≤ i → i < lim → (ws1[i]?.getD 0#32).toNat < bnd) :
    (∀ i < k + 1, ((ws1.set k x)[i]?.getD 0#32).toNat < bnd) ∧
    (∀ i, ci + 1 ≤ i → i < lim → ((ws1.set k x)[i]?.getD 0#32).toNat < bnd) :=
  ⟨fun i hi => by
     rcases (by omega : i < k ∨ i = k) with hlt | rfl
     · rw [List.getElem?_set_ne (by omega)]; exact hprev i hlt
     · rw [List.getElem?_set_self hlen, Option.getD_some]; exact hx,
   fun i hi1 hi2 => by
     rw [List.getElem?_set_ne (by omega)]; exact hrem i (by omega) hi2⟩

private theorem bb_round_ws1_skip {ws1 : List (BitVec 32)} {ci lim bnd : Nat}
    (hrem : ∀ i, ci ≤ i → i < lim → (ws1[i]?.getD 0#32).toNat < bnd) :
    ∀ i, ci + 1 ≤ i → i < lim → (ws1[i]?.getD 0#32).toNat < bnd :=
  fun i hi1 hi2 => hrem i (by omega) hi2

private theorem bb_round_ws2_push {F_cur : List (List Nat)} {ws2 : List (BitVec 32)}
    {u bnd : Nat} {x : BitVec 32} (hlen : u < ws2.length)
    (hx : x.toNat < bnd ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat]))
    (hprev : ∀ i < u, (ws2[i]?.getD 0#32).toNat < bnd ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(ws2[i]?.getD 0#32).toNat])) :
    ∀ i < u + 1, ((ws2.set u x)[i]?.getD 0#32).toNat < bnd ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [((ws2.set u x)[i]?.getD 0#32).toNat]) :=
  fun i hi => by
    rcases (by omega : i < u ∨ i = u) with hlt | rfl
    · rw [List.getElem?_set_ne (by omega)]; exact hprev i hlt
    · rw [List.getElem?_set_self hlen, Option.getD_some]; exact hx

private theorem bb_round_ucnt_mask (ucnt mask : BitVec 64)
    (huc : ucnt.toNat < 2 ^ 63) (hm : mask = 0#64 ∨ mask = 0x8000000000000000#64) :
    (ucnt ||| mask) &&& 0x7FFFFFFFFFFFFFFF#64 = ucnt := by
  have h1 : (ucnt &&& 0x7FFFFFFFFFFFFFFF#64) = ucnt := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt huc]
  rcases hm with rfl | rfl
  · rw [BitVec.or_zero]; exact h1
  · rw [BitVec.and_or_distrib_right,
      show (0x8000000000000000#64 &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 from rfl, BitVec.or_zero]
    exact h1

private theorem bb_round_rsns_saved_ff {probe : BitVec 32}
    {trl_d trl_p rsns_d rsns_p : List (BitVec 32)} {sav : Nat}
    (hsav_lt : sav < trl_d.length) (hv_lt : probe.toNat / 2 < rsns_d.length)
    (htrl_d : trl_d[sav]? = some probe) (hrsn_d : rsns_d[probe.toNat / 2]? = some 0xFFFFFFFF#32)
    (htp_p : ∀ i < sav + 1, trl_p[i]? = trl_d[i]?)
    (hlp_p : ∀ i < sav + 1,
      let v := (trl_d[i]?.getD 0#32).toNat / 2
      rsns_p[v]? = rsns_d[v]?) :
    rsns_p[(trl_p[sav]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
  have _ := hsav_lt; have _ := hv_lt
  rw [htp_p sav (Nat.lt_succ_self sav), htrl_d, Option.getD_some]
  have hr := hlp_p sav (Nat.lt_succ_self sav)
  rw [htrl_d, Option.getD_some] at hr
  rw [hr, hrsn_d]; rfl

public theorem bb_round_arr_set_ws1 {h : FullHdr} {vs : ArrVals} (ws1' : List (BitVec 32))
    (hws1 : ws1'.length = 2 * h.max_vars.toNat) (hok : BbRoundHdrOk h vs) :
    BbRoundHdrOk h { vs with work_stk1 := ws1' } := by
  have h1 : BbRoundHdrOk h (vs.set .work_stk1 ws1') :=
    { hok with arrs_ok := arrLensOk_set hok.arrs_ok (a := .work_stk1) ws1' hws1 }
  exact h1

private theorem bb_round_arr_set_fl {h : FullHdr} {vs : ArrVals} (fl' : List (BitVec 32))
    (hfl : fl'.length = h.max_vars.toNat) (hok : BbRoundHdrOk h vs) :
    BbRoundHdrOk h { vs with flags := fl' } := by
  have h1 : BbRoundHdrOk h (vs.set .flags fl') :=
    { hok with arrs_ok := arrLensOk_set hok.arrs_ok (a := .flags) fl' hfl }
  exact h1

private theorem bb_round_arr_set_ws2 {h : FullHdr} {vs : ArrVals} (ws2' : List (BitVec 32))
    (hws2 : ws2'.length = 2 * h.max_vars.toNat) (hok : BbRoundHdrOk h vs) :
    BbRoundHdrOk h { vs with work_stk2 := ws2' } := by
  have h1 : BbRoundHdrOk h (vs.set .work_stk2 ws2') :=
    { hok with arrs_ok := arrLensOk_set hok.arrs_ok (a := .work_stk2) ws2' hws2 }
  exact h1

/-- Shared loop state invariant for `kissat_backbone_round`. -/
@[expose] public def BbRoundLoopInv (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (hp : BitVec 64) (cand_n : Nat) (R : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m : Mem 64) : Prop :=
  let (ucnt, keep, ci, h_cur, vs_cur) := st
  BbRoundLoopHdrRel h0 h_cur ∧
  BbRoundHdrOk h_cur vs_cur ∧
  h_cur.cur_level.toNat ≤ h0.max_vars.toNat ∧
  BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_cur.cur_level.toNat
    vs0.values vs0.level vs0.reason vs0.trail
    h_cur.trail_end.toNat h_cur.cur_level.toNat vs_cur.values vs_cur.level vs_cur.reason
    vs_cur.trail ∧
  (∀ v < h0.max_vars.toNat, vs_cur.mark[v]?.getD 0#8 = 0#8) ∧
  vs_cur.watch_vec = vs0.watch_vec ∧
  vs_cur.watch_stk = vs0.watch_stk ∧
  keep.toNat ≤ ci.toNat ∧
  ci.toNat ≤ cand_n ∧
  ucnt.toNat ≤ 2 * h0.cur_vars.toNat ∧
  (∀ i < keep.toNat, (vs_cur.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
  (∀ i, ci.toNat ≤ i → i < cand_n →
    (vs_cur.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
  (∀ i < ucnt.toNat,
    (vs_cur.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs_cur.work_stk2[i]?.getD 0#32).toNat])) ∧
  (Eq (h_cur.At hp) ⋆ ArrSet h_cur bbRoundArrs vs_cur ⋆ R) m

public theorem bb_round_loop_init {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 bbRoundArrs vs0 ⋆ R) m0) :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R (0#64, 0#64, 0#64, h0, vs0) m0 := by
  rcases hpre0 with ⟨hok0, hcl0, htrl0, _, hmrk0, _, hclits0⟩
  have hbt0 : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h0.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h0.trail_end.toNat h0.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail := by
    rw [hcl0]; exact BbRoundTrailOk.to_bbTrailInv (rsns := vs0.reason) htrl0
  refine ⟨BbRoundLoopHdrRel.refl h0, hok0, ?_, hbt0, hmrk0, rfl, rfl,
    Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, (fun _ hi => by simp at hi),
    (fun i _ hi => hclits0 i hi), (fun _ hi => by simp at hi), hm0⟩
  rw [hcl0]; exact Nat.zero_le _

public theorem bb_round_lit_bnds {h : FullHdr} {vs : ArrVals} {lit : BitVec 32}
    (hok : BbRoundHdrOk h vs) (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    (lit.setWidth 64).toNat = lit.toNat ∧
    ((lit ^^^ 1#32).setWidth 64).toNat = lit.toNat ^^^ 1 ∧
    ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 ∧
    lit.toNat < vs.values.length ∧
    lit.toNat ^^^ 1 < vs.values.length ∧
    lit.toNat / 2 < vs.level.length ∧
    lit.toNat / 2 < vs.reason.length ∧
    lit.toNat / 2 < vs.flags.length := by
  have hcv := hok.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hok.arrs_ok .values (by decide)
  have hll : vs.level.length = h.max_vars.toNat := hok.arrs_ok .level (by decide)
  have hrs : vs.reason.length = h.max_vars.toNat := hok.arrs_ok .reason (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hok.arrs_ok .flags (by decide)
  have _ := litNeg_lt_two_mul hlit
  refine ⟨bv32_setWidth64_toNat lit, ?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · rw [bv32_setWidth64_toNat, bv32_xor1_toNat]
  · rw [bv32_setWidth64_toNat, bv32_lshr1_toNat]

private theorem bb_round_te_lt_of_unassigned {F_cur : List (List Nat)}
    {cur_vars saved0 max_lvl : Nat} {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    {te clvl : Nat} {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)} {lit : BitVec 32}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl)
    (hlit : lit.toNat < 2 * cur_vars) (hval0 : vals[lit.toNat]?.getD 0#8 = 0#8) :
    te < cur_vars := by
  have hmiss := BbTrailInv.var_unassigned hbt hval0
  have _ : 0 < cur_vars := by omega
  let f : Nat → Nat := fun i =>
    let v := (trl[i]?.getD 0#32).toNat / 2
    if v < lit.toNat / 2 then v else v - 1
  have hle := pigeonhole_le (cur_vars - 1) te f
    (fun i hi => by
      have hli := hbt.trl_lits_lt i hi
      have hne := hmiss i hi
      dsimp only [f]; split <;> omega)
    (fun i j hi hj heq => by
      have hni := hmiss i hi
      have hnj := hmiss j hj
      dsimp only [f] at heq
      have hv : (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 := by
        split at heq <;> split at heq <;> omega
      exact hbt.trl_vars_nodup i j hi hj hv)
  omega

public theorem bb_round_loop_pv_pos {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64} {fl' : List (BitVec 32)}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) (hfl_len : fl'.length = h_cur.max_vars.toNat)
    {m'' : Mem 64} (hm'' : (Eq (h_cur.At hp) ⋆
      ArrSet h_cur bbRoundArrs { vs with flags := fl' } ⋆ R) m'') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R
      (ucnt, keep, ci + 1#64, h_cur, { vs with flags := fl' }) m'' := by
  rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv, hws, hkp_le, hci_le, huc_le,
    hkp_lt, hrem_lt, huc_ok, _⟩
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le; have hcn_le := hpre0.cand_le
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  refine ⟨hrel, bb_round_arr_set_fl fl' hfl_len hok, hcl_le, hbt, hmrk, hwv, hws,
    by rw [hci1]; omega, by rw [hci1]; omega, huc_le, hkp_lt,
    by simpa only [hci1] using bb_round_ws1_skip hrem_lt, huc_ok, hm''⟩

public theorem bb_round_loop_pv_neg_keep {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64} {probe : BitVec 32}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) (hpr : probe.toNat < 2 * h0.cur_vars.toNat)
    {m'' : Mem 64} (hm'' : (Eq (h_cur.At hp) ⋆
      ArrSet h_cur bbRoundArrs { vs with work_stk1 := vs.work_stk1.set keep.toNat probe } ⋆
      R) m'') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R
      (ucnt, keep + 1#64, ci + 1#64, h_cur,
        { vs with work_stk1 := vs.work_stk1.set keep.toNat probe }) m'' := by
  rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv, hws, hkp_le, hci_le, huc_le,
    hkp_lt, hrem_lt, huc_ok, _⟩
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le; have hcn_le := hpre0.cand_le
  have hws1_len : vs.work_stk1.length = 2 * h_cur.max_vars.toNat :=
    hok.arrs_ok .work_stk1 (by decide)
  have hmv_eq : h_cur.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel.to_cfgEq
  have hkp1 : (keep + 1#64).toNat = keep.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hkp_ws1 : keep.toNat < vs.work_stk1.length := by rw [hws1_len, hmv_eq]; omega
  obtain ⟨hk1, hk2⟩ := bb_round_ws1_keep hkp_ws1 hkp_le hpr hkp_lt hrem_lt
  refine ⟨hrel, bb_round_arr_set_ws1 _ (by simp [hws1_len]) hok, hcl_le, hbt, hmrk, hwv, hws,
    by rw [hkp1, hci1]; omega, by rw [hci1]; omega, huc_le,
    by simpa only [hkp1] using hk1, by simpa only [hci1] using hk2, huc_ok, hm''⟩

public theorem bb_round_loop_pv_neg_skip {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci + 1#64, h_cur, vs) m' := by
  rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv, hws, hkp_le, hci_le, huc_le,
    hkp_lt, hrem_lt, huc_ok, hm'⟩
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le; have hcn_le := hpre0.cand_le
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  exact ⟨hrel, hok, hcl_le, hbt, hmrk, hwv, hws, by rw [hci1]; omega,
    by rw [hci1]; omega, huc_le, hkp_lt, by simpa only [hci1] using bb_round_ws1_skip hrem_lt,
    huc_ok, hm'⟩

public theorem bb_round_loop_max_lvl_break {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64} {probe : BitVec 32}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) (hpr : probe.toNat < 2 * h0.cur_vars.toNat) :
    let vs' := { vs with work_stk1 := vs.work_stk1.set keep.toNat probe }
    keep.toNat < vs.work_stk1.length ∧
    BbRoundHdrOk h_cur vs' ∧
    (keep + 1#64).toNat ≤ (ci + 1#64).toNat ∧
    (ci + 1#64).toNat ≤ cand_n ∧
    (∀ i < (keep + 1#64).toNat, (vs'.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    (∀ i, (ci + 1#64).toNat ≤ i → i < cand_n →
      (vs'.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) := by
  rcases hinv with ⟨hrel, hok, _, _, _, _, _, hkp_le, hci_le, _, hkp_lt, hrem_lt, _, _⟩
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le; have hcn_le := hpre0.cand_le
  have hws1_len : vs.work_stk1.length = 2 * h_cur.max_vars.toNat :=
    hok.arrs_ok .work_stk1 (by decide)
  have hmv_eq : h_cur.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel.to_cfgEq
  have hkp1 : (keep + 1#64).toNat = keep.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hkp_ws1 : keep.toNat < vs.work_stk1.length := by rw [hws1_len, hmv_eq]; omega
  obtain ⟨hk1, hk2⟩ := bb_round_ws1_keep hkp_ws1 hkp_le hpr hkp_lt hrem_lt
  exact ⟨hkp_ws1, bb_round_arr_set_ws1 _ (by simp [hws1_len]) hok,
    by rw [hkp1, hci1]; omega, by rw [hci1]; omega,
    by simpa only [hkp1] using hk1, by simpa only [hci1] using hk2⟩

public theorem bb_round_probe_assign_ok {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {cand_n : Nat} (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hrel : BbRoundLoopHdrRel h0 h_cur) (hok : BbRoundHdrOk h_cur vs)
    (hcl_le : h_cur.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_cur.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_cur.trail_end.toNat h_cur.cur_level.toNat vs.values vs.level vs.reason vs.trail)
    (hwv_eq : vs.watch_vec = vs0.watch_vec) (hws_eq : vs.watch_stk = vs0.watch_stk)
    {probe : BitVec 32} (hpr_lt : probe.toNat < 2 * h0.cur_vars.toNat)
    (hpr_val : vs.values[probe.toNat]?.getD 0#8 = 0#8)
    (hnlvl_le : (h_cur.cur_level + 1#64).toNat ≤ h0.max_vars.toNat) :
    let nlvl := h_cur.cur_level + 1#64
    let saved := h_cur.trail_end
    let h_pre := (h_cur.set_cur_level nlvl).set_trail_end (saved + 1#64)
    let vals_p := (vs.values.set probe.toNat 1#8).set (probe.toNat ^^^ 1) 0xFF#8
    let lvl_p := vs.level.set (probe.toNat / 2) (nlvl.truncate 32)
    let rsns_p := vs.reason.set (probe.toNat / 2) 0xFFFFFFFF#32
    let trl_p := vs.trail.set saved.toNat probe
    let vs_p := { vs with values := vals_p, level := lvl_p, reason := rsns_p, trail := trl_p }
    saved.toNat < h0.cur_vars.toNat ∧
    (saved + 1#64).toNat = saved.toNat + 1 ∧
    nlvl.toNat = h_cur.cur_level.toNat + 1 ∧
    saved.toNat < vs.trail.length ∧
    BbRoundLoopHdrRel h0 h_pre ∧
    BbRoundHdrOk h_pre vs_p ∧
    BbPropPre F_cur h_pre vs_p saved.toNat h0.trail_end.toNat nlvl.toNat
      vs0.values vs0.level vs0.reason vs0.trail ∧
    BackboneProbeSeg F_cur h0.cur_vars.toNat (saved.toNat + 1) lvl_p rsns_p trl_p
      saved.toNat nlvl.toNat ∧
    rsns_p[(trl_p[saved.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
    (∀ i < saved.toNat, trl_p[i]? = vs.trail[i]? ∧
      lvl_p[(vs.trail[i]?.getD 0#32).toNat / 2]? =
        vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?) := by
  intro nlvl saved h_pre vals_p lvl_p rsns_p trl_p vs_p
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le
  have hcv_eq := hrel.cur_vars
  have hmv_eq : h_cur.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel.to_cfgEq
  have hte_lt : h_cur.trail_end.toNat < h0.cur_vars.toNat :=
    bb_round_te_lt_of_unassigned hbt hpr_lt hpr_val
  have hmiss := BbTrailInv.var_unassigned hbt hpr_val
  have hte1 : (saved + 1#64).toNat = saved.toNat + 1 := by
    dsimp only [saved]; exact Lib.BvIndex.bv64_add1_toNat (by omega)
  have hnl1 : nlvl.toNat = h_cur.cur_level.toNat + 1 := by
    dsimp only [nlvl]; exact Lib.BvIndex.bv64_add1_toNat (by omega)
  have hnl32 : (nlvl.truncate 32).toNat = nlvl.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hvals_len : vs.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok.arrs_ok .values (by decide)
  have hlvl_len : vs.level.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok.arrs_ok .level (by decide)
  have hrsns_len : vs.reason.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok.arrs_ok .reason (by decide)
  have htrl_len : vs.trail.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok.arrs_ok .trail (by decide)
  have hsav_lt_trl : saved.toNat < vs.trail.length := by dsimp only [saved]; omega
  have hbt' : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nlvl.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      (saved.toNat + 1) nlvl.toNat vals_p lvl_p rsns_p trl_p :=
    BbTrailInv.push hbt (by omega) hpr_lt hpr_val (by omega) (by omega)
      hsav_lt_trl (by rw [hnl32]; exact Nat.le_refl _) (Nat.le_refl _) (fun h => by omega)
  have hcfg_pre : h_cur.CfgEq h_pre := by dsimp only [h_pre]; cases h_cur; rfl
  have hpre_cv : h_pre.cur_vars = h0.cur_vars := hcv_eq
  have hpre_mv : h_pre.max_vars = h0.max_vars :=
    congrArg FullHdrCfg.max_vars (hrel.to_cfgEq.trans hcfg_pre)
  have hok_pre : BbRoundHdrOk h_pre vs_p := by
    have h1 := bbRoundHdrOk_congr hcfg_pre rfl rfl (by
      change (saved + 1#64).toNat ≤ h_cur.cur_vars.toNat
      rw [hte1, hcv_eq]; dsimp only [saved]; omega) hok
    have hok1 := arrLensOk_set h1.arrs_ok (a := .values) vals_p
      (by change vals_p.length = 2 * h_pre.max_vars.toNat; simp [vals_p, hvals_len, hpre_mv])
    have hok2 := arrLensOk_set hok1 (a := .level) lvl_p
      (by change lvl_p.length = h_pre.max_vars.toNat; simp [lvl_p, hlvl_len, hpre_mv])
    have hok3 := arrLensOk_set hok2 (a := .reason) rsns_p
      (by change rsns_p.length = h_pre.max_vars.toNat; simp [rsns_p, hrsns_len, hpre_mv])
    have hok4 := arrLensOk_set hok3 (a := .trail) trl_p
      (by change trl_p.length = h_pre.max_vars.toNat; simp [trl_p, htrl_len, hpre_mv])
    have hvs_p_set :
        (((vs.set .values vals_p).set .level lvl_p).set .reason rsns_p).set .trail trl_p =
          vs_p := by cases vs; rfl
    rw [← hvs_p_set]
    exact { h1 with arrs_ok := hok4 }
  have hwat_pre : BbWatchesOk F_cur h_pre.cur_vars.toNat h_pre.wlen.toNat
      vs_p.watch_vec vs_p.watch_stk := by
    have hw_p : h_pre.wlen = h0.wlen := hrel.wlen
    rw [hpre_cv, hw_p]; exact hwv_eq ▸ hws_eq ▸ hpre0.watches_ok
  have hseg : BackboneProbeSeg F_cur h0.cur_vars.toNat (saved.toNat + 1) lvl_p rsns_p trl_p
      saved.toNat nlvl.toNat := by
    refine ⟨by omega, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
    · have hi' : i < h_cur.trail_end.toNat := hi
      have hne := hmiss i hi'
      have htr_i : trl_p[i]? = vs.trail[i]? :=
        List.getElem?_set_ne (by dsimp only [saved]; omega)
      rw [htr_i]
      dsimp only [lvl_p]
      rw [List.getElem?_set_ne hne.symm]
      have hl := hbt.lvl_le_max i hi'
      omega
    · obtain rfl : i = saved.toNat := by omega
      dsimp only [trl_p, lvl_p]
      rw [List.getElem?_set_self hsav_lt_trl, Option.getD_some,
        List.getElem?_set_self (by omega), Option.getD_some, hnl32]
      exact ⟨rfl, fun hlt => by omega⟩
  have h_pre_cv : h_pre.cur_vars.toNat = h0.cur_vars.toNat := by rw [hpre_cv]
  have h_pre_te : h_pre.trail_end.toNat = saved.toNat + 1 := hte1
  have h_pre_cl : h_pre.cur_level.toNat = nlvl.toNat := rfl
  have hprop_pre : BbPropPre F_cur h_pre vs_p saved.toNat h0.trail_end.toNat nlvl.toNat
      vs0.values vs0.level vs0.reason vs0.trail :=
    ⟨bbRoundHdrOk_to_prop hok_pre,
     by simpa only [h_pre_cv, h_pre_te, h_pre_cl] using hbt',
     hwat_pre, hbt.saved0_le, by rw [h_pre_te]; omega,
     Or.inr ⟨by rw [h_pre_cl, hnl1]; omega,
       by rw [h_pre_cl, hpre_mv]; exact hnlvl_le⟩⟩
  have hrsn_sav : rsns_p[(trl_p[saved.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      0xFFFFFFFF#32 := by
    dsimp only [trl_p, rsns_p]
    rw [List.getElem?_set_self hsav_lt_trl, Option.getD_some,
      List.getElem?_set_self (by omega), Option.getD_some]
  refine ⟨hte_lt, hte1, hnl1, hsav_lt_trl,
    (hrel.set_trail_end_cur_level (saved + 1#64) nlvl).of_prop
      ⟨saved + 1#64, h_cur.confl_lit0, h_cur.confl_lit1, h_cur.ant_sz, h_cur.search_ticks,
        by cases h_cur; rfl⟩,
    hok_pre, hprop_pre, hseg, hrsn_sav, fun i hi => by
      have hi' : i < h_cur.trail_end.toNat := hi
      exact ⟨List.getElem?_set_ne (by dsimp only [saved]; omega),
        List.getElem?_set_ne (hmiss i hi').symm⟩⟩

private theorem bb_round_hdrOk_of_prop {F_cur : List (List Nat)}
    {h_pre h_p h_x : FullHdr} {vs_p vs_p' : ArrVals}
    {ps saved0 ml : Nat} {va0 : List (BitVec 8)} {lv0 rs0 tr0 : List (BitVec 32)} {ok : Bool}
    (hok_pre : BbRoundHdrOk h_pre vs_p)
    (hpost : BbPropPost F_cur h_pre h_p vs_p vs_p' ps saved0 ml va0 lv0 rs0 tr0 ok)
    (hcfg : h_p.CfgEq h_x) (hcv_eq : h_x.cur_vars = h_p.cur_vars)
    (hw_eq : h_x.wlen = h_p.wlen) (hte : h_x.trail_end.toNat ≤ h_x.cur_vars.toNat) :
    BbRoundHdrOk h_x vs_p' := by
  have hp_cfg : h_pre.CfgEq h_p := by
    rcases hpost.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre; rfl
  have hp_cv : h_p.cur_vars = h_pre.cur_vars := by
    rcases hpost.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre; rfl
  have hp_wl : h_p.wlen = h_pre.wlen := by
    rcases hpost.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre; rfl
  have h1 := bbRoundHdrOk_congr (hp_cfg.trans hcfg) (hcv_eq.trans hp_cv) (hw_eq.trans hp_wl)
    hte hok_pre
  rcases hpost.arrs_eq with ⟨va', lv', rs', tr', hvs_eq⟩
  have hvs' : vs_p' =
      (((vs_p.set .values va').set .level lv').set .reason rs').set .trail tr' := by
    rw [hvs_eq]; cases vs_p; rfl
  have hp_mv : h_p.max_vars = h_x.max_vars := congrArg FullHdrCfg.max_vars hcfg.symm
  have hok1 := arrLensOk_set h1.arrs_ok (a := .values) va' (by
    have h := hpost.hdr_ok.arrs_ok .values (by decide)
    change vs_p'.values.length = 2 * h_p.max_vars.toNat at h
    change va'.length = 2 * h_x.max_vars.toNat
    rw [hvs_eq] at h; rw [← hp_mv]; exact h)
  have hok2 := arrLensOk_set hok1 (a := .level) lv' (by
    have h := hpost.hdr_ok.arrs_ok .level (by decide)
    change vs_p'.level.length = h_p.max_vars.toNat at h
    change lv'.length = h_x.max_vars.toNat
    rw [hvs_eq] at h; rw [← hp_mv]; exact h)
  have hok3 := arrLensOk_set hok2 (a := .reason) rs' (by
    have h := hpost.hdr_ok.arrs_ok .reason (by decide)
    change vs_p'.reason.length = h_p.max_vars.toNat at h
    change rs'.length = h_x.max_vars.toNat
    rw [hvs_eq] at h; rw [← hp_mv]; exact h)
  have hok4 := arrLensOk_set hok3 (a := .trail) tr' (by
    have h := hpost.hdr_ok.arrs_ok .trail (by decide)
    change vs_p'.trail.length = h_p.max_vars.toNat at h
    change tr'.length = h_x.max_vars.toNat
    rw [hvs_eq] at h; rw [← hp_mv]; exact h)
  rw [hvs']
  exact { h1 with arrs_ok := hok4 }

public theorem bb_round_prop_true_inv {F_cur : List (List Nat)} {h0 h_cur h_pre h_p : FullHdr}
    {vs0 vs vs_p vs_p' : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop}
    {m' : Mem 64} {ucnt keep ci : BitVec 64}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) (hrel_pre : BbRoundLoopHdrRel h0 h_pre)
    (hok_pre : BbRoundHdrOk h_pre vs_p)
    (hnl_eq : h_pre.cur_level.toNat = h_cur.cur_level.toNat + 1)
    (hnl_le : h_pre.cur_level.toNat ≤ h0.max_vars.toNat)
    (_hvs_p_fl : vs_p.flags = vs.flags) (hvs_p_mrk : vs_p.mark = vs.mark)
    (hvs_p_wv : vs_p.watch_vec = vs.watch_vec) (hvs_p_ws : vs_p.watch_stk = vs.watch_stk)
    (hvs_p_ws1 : vs_p.work_stk1 = vs.work_stk1) (hvs_p_ws2 : vs_p.work_stk2 = vs.work_stk2)
    (hpost : BbPropPost F_cur h_pre h_p vs_p vs_p' h_cur.trail_end.toNat
      h0.trail_end.toNat h_pre.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail true)
    {m'' : Mem 64} (hm'' : (Eq (h_p.At hp) ⋆ ArrSet h_p bbRoundArrs vs_p' ⋆ R) m'') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci + 1#64, h_p, vs_p') m'' := by
  rcases hinv with ⟨_, _, _, _, hmrk, hwv, hws, hkp_le, hci_le, huc_le,
    hkp_lt, hrem_lt, huc_ok, _⟩
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le; have hcn_le := hpre0.cand_le
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hrel_p : BbRoundLoopHdrRel h0 h_p := hrel_pre.of_prop hpost.hdr_eq
  have h_p_cl : h_p.cur_level = h_pre.cur_level := by
    rcases hpost.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre; rfl
  have hp_cv : h_p.cur_vars = h_pre.cur_vars := by
    rcases hpost.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre; rfl
  rcases hpost.arrs_eq with ⟨va', lv', rs', tr', hvs_eq⟩
  have hok_p := bb_round_hdrOk_of_prop hok_pre hpost (by cases h_p; rfl) rfl rfl
    (by rw [hp_cv]; exact BbTrailInv.te_le_cur_vars hpost.trail_inv)
  have hbt_p : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_p.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_p.trail_end.toNat h_p.cur_level.toNat vs_p'.values vs_p'.level vs_p'.reason
      vs_p'.trail := by
    rw [h_p_cl, ← hrel_pre.cur_vars]; exact hpost.trail_inv
  refine ⟨hrel_p, hok_p, by rw [h_p_cl]; exact hnl_le, hbt_p, ?_, ?_, ?_,
    by rw [hci1]; omega, by rw [hci1]; omega, huc_le, ?_, ?_, ?_, hm''⟩
  · simpa only [hvs_eq, hvs_p_mrk] using hmrk
  · simpa only [hvs_eq, hvs_p_wv] using hwv
  · simpa only [hvs_eq, hvs_p_ws] using hws
  · simpa only [hvs_eq, hvs_p_ws1] using hkp_lt
  · simpa only [hci1, hvs_eq, hvs_p_ws1] using bb_round_ws1_skip hrem_lt
  · simpa only [hvs_eq, hvs_p_ws2] using huc_ok

public theorem bb_round_pre_analyze {F_cur : List (List Nat)} {h0 h_cur h_pre h_p : FullHdr}
    {vs0 vs vs_p vs_p' : ArrVals}
    (hrel_pre : BbRoundLoopHdrRel h0 h_pre)
    (hok_pre : BbRoundHdrOk h_pre vs_p) (hvs_p_mrk : vs_p.mark = vs.mark)
    (hmrk : ∀ v < h0.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8)
    (hseg_pre : BackboneProbeSeg F_cur h0.cur_vars.toNat h_pre.trail_end.toNat vs_p.level
      vs_p.reason vs_p.trail h_cur.trail_end.toNat h_pre.cur_level.toNat)
    (hsav_rsn : vs_p.reason[(vs_p.trail[h_cur.trail_end.toNat]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsav0_le : h0.trail_end.toNat ≤ h_cur.trail_end.toNat)
    (hsav_le_pre : h_cur.trail_end.toNat ≤ h_pre.trail_end.toNat)
    (hnl_pos : 0 < h_pre.cur_level.toNat)
    (hpost : BbPropPost F_cur h_pre h_p vs_p vs_p' h_cur.trail_end.toNat
      h0.trail_end.toNat h_pre.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail false) :
    let h_a := h_p.set_res_sz h0.trail_end
    let c0 := h_p.confl_lit0.truncate 32
    let c1 := h_p.confl_lit1.truncate 32
    BbRoundLoopHdrRel h0 h_a ∧
    BbAnalyzePre F_cur h_a vs_p' c0 c1 h_cur.trail_end.toNat := by
  intro h_a c0 c1
  have hrel_p := hrel_pre.of_prop hpost.hdr_eq
  have hrel_a := hrel_p.set_res_sz h0.trail_end
  have hp_cv : h_pre.cur_vars = h0.cur_vars := hrel_pre.cur_vars
  have ha_cv : h_a.cur_vars = h_pre.cur_vars := by
    rcases hpost.hdr_eq with ⟨t, c0', c1', a, _, rfl⟩; cases h_pre; rfl
  have ha_cl : h_a.cur_level = h_pre.cur_level := by
    rcases hpost.hdr_eq with ⟨t, c0', c1', a, _, rfl⟩; cases h_pre; rfl
  have ha_te : h_a.trail_end = h_p.trail_end := rfl
  have hmx := hok_pre.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hok_pre.cur_vars_le
  rcases hpost.arrs_eq with ⟨va', lv', rs', tr', hvs_eq⟩
  have hok_a := bb_round_hdrOk_of_prop (h_x := h_a) hok_pre hpost
    (by dsimp only [h_a]; cases h_p; rfl) rfl rfl (by
      have hp_cv' : h_p.cur_vars = h_pre.cur_vars := by
        rcases hpost.hdr_eq with ⟨t, c0', c1', a, _, rfl⟩; cases h_pre; rfl
      change h_p.trail_end.toNat ≤ h_p.cur_vars.toNat
      rw [hp_cv']; exact BbTrailInv.te_le_cur_vars hpost.trail_inv)
  have hmrk_p' : ∀ v < h_a.max_vars.toNat, vs_p'.mark[v]?.getD 0#8 = 0#8 := by
    have hamv : h_a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_a.to_cfgEq
    rw [hamv, hvs_eq, hvs_p_mrk]; exact hmrk
  have hbt_a : BbTrailInv F_cur h_a.cur_vars.toNat h0.trail_end.toNat h_pre.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_a.trail_end.toNat h_a.cur_level.toNat vs_p'.values vs_p'.level vs_p'.reason
      vs_p'.trail := by
    rw [ha_cv, ha_te, ha_cl]; exact hpost.trail_inv
  have htrl_ok := BbTrailInv.to_analyzeTrailOk hbt_a hmrk_p' rfl
  have hseg_p := hpost.probe_seg_pres h_cur.trail_end.toNat hsav0_le (Nat.le_refl _) hnl_pos
    (by rw [hp_cv]; exact hseg_pre)
  have _ := hsav_le_pre
  have hrsn_p : vs_p'.reason[(vs_p'.trail[h_cur.trail_end.toNat]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    have hlt_sav : h_cur.trail_end.toNat < h_pre.trail_end.toNat := by
      have := hseg_pre.1; exact by omega
    have ht := hpost.trl_prefix h_cur.trail_end.toNat hlt_sav
    have hl := hpost.lvl_rsn_prefix h_cur.trail_end.toNat hlt_sav
    rw [ht, hl.2]; exact hsav_rsn
  obtain ⟨hc0_lt, hc1_lt, _, hc1_ff, hent_c, idx0, hi0_ge, hi0_lt, hi0_eq⟩ :=
    hpost.on_confl rfl
  have hc0_32 : c0.toNat = h_p.confl_lit0.toNat := by
    dsimp only [c0]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hc1_32 : c1.toNat = h_p.confl_lit1.toNat := by
    dsimp only [c1]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hc1_not_val : vs_p'.values[h_p.confl_lit1.toNat ^^^ 1]?.getD 0#8 = 1#8 :=
    (hpost.trail_inv.vals_neg_iff h_p.confl_lit1.toNat hc1_lt).mp hc1_ff
  have hidx1_ex :
      ((vs_p'.level[c1.toNat / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [c1.toNat ^^^ 1])) ∨
      ∃ idx1 < h_a.trail_end.toNat,
        (vs_p'.trail[idx1]?.getD 0#32).toNat = c1.toNat ^^^ 1 := by
    have hnot_lt : h_p.confl_lit1.toNat ^^^ 1 < 2 * h_pre.cur_vars.toNat :=
      litNeg_lt_two_mul hc1_lt
    by_cases hv0 : vs0.values[h_p.confl_lit1.toNat ^^^ 1]?.getD 0#8 = 0#8
    · obtain ⟨idx1, _, hi1_lt, hi1_eq⟩ :=
        hpost.trail_inv.vals_true_new _ hnot_lt hv0 hc1_not_val
      exact Or.inr ⟨idx1, by rw [ha_te]; exact hi1_lt, by rw [hc1_32]; exact hi1_eq⟩
    · have hv1 : vs0.values[h_p.confl_lit1.toNat ^^^ 1]?.getD 0#8 = 1#8 := by
        rcases hpost.trail_inv.vals0_dom _ hnot_lt with h0d | h1d | hffd
        · exact absurd h0d hv0
        · exact h1d
        · have hpre_eq := hpost.trail_inv.vals_prefix _ hnot_lt hv0
          rw [hffd, hc1_not_val] at hpre_eq; cases hpre_eq
      have hlv0 := hpost.trail_inv.lvl_vals0_prefix _ hnot_lt hv1
      have hlv_z := hpost.trail_inv.vals0_lvl_zero _ hnot_lt hv1
      have hent1 := hpost.trail_inv.vals0_l0_entails _ hnot_lt hv1
      rw [nat_xor1_div2] at hlv0 hlv_z
      refine Or.inl ⟨?_, ?_⟩
      · rw [hc1_32, hlv0.1]; exact hlv_z
      · rw [hc1_32]; exact hent1
  refine ⟨hrel_a,
    ⟨bbRoundHdrOk_to_analyze hok_a, htrl_ok,
     by change h0.trail_end.toNat ≤ h_cur.trail_end.toNat; exact hsav0_le,
     by rw [ha_cl]; exact hnl_pos,
     by rw [ha_cv, ha_te, ha_cl]; exact hseg_p,
     hrsn_p,
     by rw [hc0_32, ha_cv]; exact hc0_lt,
     by rw [hc1_32, ha_cv]; exact hc1_lt,
     by rw [hc0_32, hc1_32]; exact hent_c,
     ⟨idx0, hi0_ge, by rw [ha_te]; exact hi0_lt, by rw [hc0_32]; exact hi0_eq⟩,
     hidx1_ex⟩⟩

public theorem bb_round_after_analyze_unwind {F_cur : List (List Nat)}
    {h0 h_cur h_pre h_p h_a : FullHdr} {vs0 vs vs_p vs_p' : ArrVals}
    {mrk_a : List (BitVec 8)} {vals_u : List (BitVec 8)} {uip : BitVec 32} {cand_n : Nat}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n) (hrel_a : BbRoundLoopHdrRel h0 h_a)
    (hrel_before : BbRoundLoopHdrRel h0 h_cur)
    (hok_before : BbRoundHdrOk h_cur vs) (hcl_le : h_cur.cur_level.toNat ≤ h0.max_vars.toNat)
    (hok_pre : BbRoundHdrOk h_pre vs_p)
    (hbt_before : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_cur.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_cur.trail_end.toNat h_cur.cur_level.toNat vs.values vs.level vs.reason vs.trail)
    (h_pre_eq : ∀ i < h_cur.trail_end.toNat, vs_p.trail[i]? = vs.trail[i]? ∧
      vs_p.level[(vs.trail[i]?.getD 0#32).toNat / 2]? =
        vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?)
    (hsav_lt_pre : h_cur.trail_end.toNat ≤ h_pre.trail_end.toNat)
    (hcl_pre : h_pre.cur_level.toNat = h_cur.cur_level.toNat + 1)
    (hp_cv_eq : h_pre.cur_vars = h0.cur_vars)
    (hvs_p_fl : vs_p.flags = vs.flags) (hvs_p_wv : vs_p.watch_vec = vs.watch_vec)
    (hvs_p_ws : vs_p.watch_stk = vs.watch_stk) (hvs_p_ws1 : vs_p.work_stk1 = vs.work_stk1)
    (hvs_p_ws2 : vs_p.work_stk2 = vs.work_stk2)
    (hpost_p : BbPropPost F_cur h_pre h_p vs_p vs_p' h_cur.trail_end.toNat
      h0.trail_end.toNat h_pre.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail false)
    (hpost_a : BbAnalyzePost F_cur h_a uip mrk_a)
    (ha_eq : h_a = h_p.set_res_sz h0.trail_end)
    (hu : BbUnwindValsEq h_cur.trail_end.toNat h_a.trail_end.toNat vs_p'.trail vs_p'.values
      vals_u) :
    let h_u := (h_a.set_trail_end h_cur.trail_end).set_cur_level h_cur.cur_level
    let vs_u := { vs_p' with mark := mrk_a, values := vals_u }
    BbRoundLoopHdrRel h0 h_u ∧ BbRoundHdrOk h_u vs_u ∧
    h_u.cur_level.toNat ≤ h0.max_vars.toNat ∧
    BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_u.trail_end.toNat h_u.cur_level.toNat vs_u.values vs_u.level vs_u.reason vs_u.trail ∧
    (∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8) ∧
    vs_u.watch_vec = vs.watch_vec ∧ vs_u.watch_stk = vs.watch_stk ∧
    vs_u.flags = vs.flags ∧ vs_u.work_stk1 = vs.work_stk1 ∧ vs_u.work_stk2 = vs.work_stk2 := by
  intro h_u vs_u
  have _ := hpre0.hdr_ok
  have hrel_u := hrel_a.set_trail_end_cur_level h_cur.trail_end h_cur.cur_level
  have hcfg_pu : h_p.CfgEq h_u := by dsimp only [h_u]; rw [ha_eq]; cases h_p; rfl
  have hm_a : h_a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_a.to_cfgEq
  have hu_mv : h_u.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_u.to_cfgEq
  have hu_cv : h_u.cur_vars = h0.cur_vars := hrel_u.cur_vars
  have hu_te : h_u.trail_end.toNat ≤ h_u.cur_vars.toNat := by
    change h_cur.trail_end.toNat ≤ h_u.cur_vars.toNat
    rw [hu_cv, ← hrel_before.cur_vars]; exact hok_before.trail_end_le
  have hp_cv : h_p.cur_vars = h_pre.cur_vars := by
    rcases hpost_p.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre; rfl
  have hp_wl : h_p.wlen = h_pre.wlen := by
    rcases hpost_p.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre; rfl
  have h_u_base := bb_round_hdrOk_of_prop hok_pre hpost_p hcfg_pu
    (by rw [hu_cv, hp_cv, hp_cv_eq])
    (by
      have ha_wl : h_a.wlen = h_p.wlen := by rw [ha_eq]; cases h_p; rfl
      rw [hrel_u.wlen, ← hrel_a.wlen, ha_wl]) hu_te
  rcases hpost_p.arrs_eq with ⟨va', lv', rs', tr', hvs_eq⟩
  have hvals_p := hpost_p.hdr_ok.arrs_ok .values (by decide)
  have hp_mv : h_p.max_vars = h0.max_vars := by
    have : h_p.max_vars = h_a.max_vars := by rw [ha_eq]; cases h_p; rfl
    exact this.trans hm_a
  have hok_u : BbRoundHdrOk h_u vs_u := by
    have h1 := arrLensOk_set h_u_base.arrs_ok (a := .mark) mrk_a
      (by change mrk_a.length = h_u.max_vars.toNat; rw [hpost_a.mrk_len, hm_a, hu_mv])
    have h2 := arrLensOk_set h1 (a := .values) vals_u (by
      change vals_u.length = 2 * h_u.max_vars.toNat
      rw [hu.1]; change vs_p'.values.length = 2 * h_p.max_vars.toNat at hvals_p
      rw [hvals_p, hp_mv, hu_mv])
    have hvs_u' : (vs_p'.set .mark mrk_a).set .values vals_u = vs_u := by cases vs_p'; rfl
    rw [← hvs_u']
    exact { h_u_base with arrs_ok := h2 }
  have ha_te : h_a.trail_end.toNat = h_p.trail_end.toNat := by rw [ha_eq]; rfl
  have hbt_unw : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_pre.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_u.trail_end.toNat h_u.cur_level.toNat vs_u.values vs_u.level vs_u.reason vs_u.trail := by
    have hu' : BbUnwindValsEq h_cur.trail_end.toNat h_p.trail_end.toNat vs_p'.trail vs_p'.values
        vals_u := by rwa [← ha_te]
    have hbt_p : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_pre.cur_level.toNat
        vs0.values vs0.level vs0.reason vs0.trail
        h_p.trail_end.toNat h_pre.cur_level.toNat vs_p'.values vs_p'.level vs_p'.reason
        vs_p'.trail := by rw [← hp_cv_eq]; exact hpost_p.trail_inv
    exact BbTrailInv.unwind_valsEq hbt_p hbt_before.saved0_le
      (Nat.le_trans hsav_lt_pre hpost_p.te_mono)
      (by change h_cur.cur_level.toNat ≤ h_pre.cur_level.toNat; rw [hcl_pre]; omega) hu'
  have hbt_u := BbTrailInv.tighten_max hbt_unw (Nat.le_refl _) (fun i hi => by
    change i < h_cur.trail_end.toNat at hi
    have hlt_pre : i < h_pre.trail_end.toNat := Nat.lt_of_lt_of_le hi hsav_lt_pre
    have hti : vs_u.trail[i]? = vs.trail[i]? := by
      change vs_p'.trail[i]? = vs.trail[i]?
      rw [hpost_p.trl_prefix i hlt_pre, (h_pre_eq i hi).1]
    have hli : vs_u.level[(vs_u.trail[i]?.getD 0#32).toNat / 2]? =
        vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]? := by
      rw [hti]; change vs_p'.level[(vs.trail[i]?.getD 0#32).toNat / 2]? = _
      have hl_p := (hpost_p.lvl_rsn_prefix i hlt_pre).1
      rw [(h_pre_eq i hi).1] at hl_p
      exact hl_p.trans (h_pre_eq i hi).2
    rw [hli]; exact hbt_before.lvl_le_max i hi)
  have hmrk_u : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8 := fun v hv =>
    hpost_a.mrk_zero v (by rw [hm_a]; exact hv)
  refine ⟨hrel_u, hok_u, hcl_le, hbt_u, hmrk_u, ?_, ?_, ?_, ?_, ?_⟩
  · change vs_p'.watch_vec = vs.watch_vec; rw [hvs_eq, hvs_p_wv]
  · change vs_p'.watch_stk = vs.watch_stk; rw [hvs_eq, hvs_p_ws]
  · change vs_p'.flags = vs.flags; rw [hvs_eq, hvs_p_fl]
  · change vs_p'.work_stk1 = vs.work_stk1; rw [hvs_eq, hvs_p_ws1]
  · change vs_p'.work_stk2 = vs.work_stk2; rw [hvs_eq, hvs_p_ws2]

public theorem bb_round_uip_ff_inv {F_cur : List (List Nat)} {h0 h_u : FullHdr}
    {vs0 vs_u : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64} {probe : BitVec 32}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n) (hrel_u : BbRoundLoopHdrRel h0 h_u)
    (hok_u : BbRoundHdrOk h_u vs_u) (hcl_le : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt_u : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_u.trail_end.toNat h_u.cur_level.toNat vs_u.values vs_u.level vs_u.reason vs_u.trail)
    (hmrk_u : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8)
    (hwv : vs_u.watch_vec = vs0.watch_vec) (hws : vs_u.watch_stk = vs0.watch_stk)
    (hkp_le : keep.toNat ≤ ci.toNat) (hci_lt : ci.toNat < cand_n)
    (huc_le : ucnt.toNat ≤ 2 * h0.cur_vars.toNat)
    (hkp_lt : ∀ i < keep.toNat, (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hrem_lt : ∀ i, ci.toNat ≤ i → i < cand_n →
      (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (huc_ok : ∀ i < ucnt.toNat,
      (vs_u.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_u.work_stk2[i]?.getD 0#32).toNat]))
    (hpr : probe.toNat < 2 * h0.cur_vars.toNat)
    (hm'' : (Eq (h_u.At hp) ⋆
      ArrSet h_u bbRoundArrs { vs_u with work_stk1 := vs_u.work_stk1.set keep.toNat probe } ⋆
      R) m') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R
      (ucnt, keep + 1#64, ci + 1#64, h_u,
        { vs_u with work_stk1 := vs_u.work_stk1.set keep.toNat probe }) m' := by
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le; have hcn_le := hpre0.cand_le
  have hws1_len : vs_u.work_stk1.length = 2 * h_u.max_vars.toNat :=
    hok_u.arrs_ok .work_stk1 (by decide)
  have hmv_eq : h_u.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_u.to_cfgEq
  have hkp1 : (keep + 1#64).toNat = keep.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hkp_ws1 : keep.toNat < vs_u.work_stk1.length := by rw [hws1_len, hmv_eq]; omega
  obtain ⟨hk1, hk2⟩ := bb_round_ws1_keep hkp_ws1 hkp_le hpr hkp_lt hrem_lt
  exact ⟨hrel_u, bb_round_arr_set_ws1 _ (by simp [hws1_len]) hok_u, hcl_le, hbt_u, hmrk_u,
    hwv, hws, by rw [hkp1, hci1]; omega, by rw [hci1]; omega, huc_le,
    by simpa only [hkp1] using hk1, by simpa only [hci1] using hk2, huc_ok, hm''⟩

private theorem bb_round_uip_push_unit {F_cur : List (List Nat)} {h0 h_u : FullHdr}
    {vs_u : ArrVals} {ucnt : BitVec 64} {not_uip : BitVec 32} {cand_n : Nat}
    (hpre0 : BbRoundPre F_cur h0 vs_u cand_n) (hrel_u : BbRoundLoopHdrRel h0 h_u)
    (hok_u : BbRoundHdrOk h_u vs_u)
    (huc_lt : ucnt.toNat < 2 * h0.cur_vars.toNat)
    (hnui_lt : not_uip.toNat < 2 * h0.cur_vars.toNat)
    (hnui_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_uip.toNat]))
    (huc_ok : ∀ i < ucnt.toNat,
      (vs_u.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_u.work_stk2[i]?.getD 0#32).toNat])) :
    let ws2' := vs_u.work_stk2.set ucnt.toNat not_uip
    ucnt.toNat < vs_u.work_stk2.length ∧
    (ucnt + 1#64).toNat = ucnt.toNat + 1 ∧
    BbRoundHdrOk h_u { vs_u with work_stk2 := ws2' } ∧
    ∀ i < (ucnt + 1#64).toNat,
      (ws2'[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(ws2'[i]?.getD 0#32).toNat]) := by
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le
  have hws2_len : vs_u.work_stk2.length = 2 * h_u.max_vars.toNat :=
    hok_u.arrs_ok .work_stk2 (by decide)
  have hmv_eq : h_u.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_u.to_cfgEq
  have huc_ws2 : ucnt.toNat < vs_u.work_stk2.length := by rw [hws2_len, hmv_eq]; omega
  have huc1 : (ucnt + 1#64).toNat = ucnt.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  exact ⟨huc_ws2, huc1, bb_round_arr_set_ws2 _ (by simp [hws2_len]) hok_u,
    by simpa only [huc1] using bb_round_ws2_push huc_ws2 ⟨hnui_lt, hnui_ent⟩ huc_ok⟩

public theorem bb_round_uip_assign_ok {F_cur : List (List Nat)} {h0 h_u : FullHdr}
    {vs0 vs_u : ArrVals} {cand_n : Nat} (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hrel_u : BbRoundLoopHdrRel h0 h_u) (hok_u : BbRoundHdrOk h_u vs_u)
    (hcl_le : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt_u : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_u.trail_end.toNat h_u.cur_level.toNat vs_u.values vs_u.level vs_u.reason vs_u.trail)
    (hwv_eq : vs_u.watch_vec = vs0.watch_vec) (hws_eq : vs_u.watch_stk = vs0.watch_stk)
    {not_uip : BitVec 32} (hnui_lt : not_uip.toNat < 2 * h0.cur_vars.toNat)
    (hnui_val : vs_u.values[not_uip.toNat]?.getD 0#8 = 0#8)
    (hnui_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_uip.toNat])) :
    let te := h_u.trail_end
    let h_pre2 := h_u.set_trail_end (te + 1#64)
    let vals_p2 := (vs_u.values.set not_uip.toNat 1#8).set (not_uip.toNat ^^^ 1) 0xFF#8
    let lvl_p2 := vs_u.level.set (not_uip.toNat / 2) (h_u.cur_level.truncate 32)
    let rsns_p2 := vs_u.reason.set (not_uip.toNat / 2) 0xFFFFFFFF#32
    let trl_p2 := vs_u.trail.set te.toNat not_uip
    let vs_p2 :=
      { vs_u with values := vals_p2, level := lvl_p2, reason := rsns_p2, trail := trl_p2 }
    te.toNat < h0.cur_vars.toNat ∧ te.toNat < h_u.max_vars.toNat ∧
    (te + 1#64).toNat = te.toNat + 1 ∧ te.toNat < vs_u.trail.length ∧
    BbRoundLoopHdrRel h0 h_pre2 ∧ BbRoundHdrOk h_pre2 vs_p2 ∧
    BbPropPre F_cur h_pre2 vs_p2 te.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail := by
  intro te h_pre2 vals_p2 lvl_p2 rsns_p2 trl_p2 vs_p2
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le
  have hcv_eq := hrel_u.cur_vars
  have hmv_eq : h_u.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_u.to_cfgEq
  have hte_lt : h_u.trail_end.toNat < h0.cur_vars.toNat :=
    bb_round_te_lt_of_unassigned hbt_u hnui_lt hnui_val
  have hte1 : (te + 1#64).toNat = te.toNat + 1 := by
    dsimp only [te]; exact Lib.BvIndex.bv64_add1_toNat (by omega)
  have hcl32 : (h_u.cur_level.truncate 32).toNat = h_u.cur_level.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hvals_len : vs_u.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok_u.arrs_ok .values (by decide)
  have hlvl_len : vs_u.level.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok_u.arrs_ok .level (by decide)
  have hrsns_len : vs_u.reason.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok_u.arrs_ok .reason (by decide)
  have htrl_len : vs_u.trail.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok_u.arrs_ok .trail (by decide)
  have hte_lt_trl : te.toNat < vs_u.trail.length := by dsimp only [te]; omega
  have hbt2 : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      (te.toNat + 1) h_u.cur_level.toNat vals_p2 lvl_p2 rsns_p2 trl_p2 :=
    BbTrailInv.push hbt_u (Nat.le_refl _) hnui_lt hnui_val (by omega) (by omega)
      hte_lt_trl (by rw [hcl32]; exact Nat.le_refl _) (Nat.le_refl _) (fun _ => hnui_ent)
  have hcfg_p2 : h_u.CfgEq h_pre2 := by dsimp only [h_pre2]; cases h_u; rfl
  have hp2_mv : h_pre2.max_vars = h0.max_vars :=
    congrArg FullHdrCfg.max_vars (hrel_u.to_cfgEq.trans hcfg_p2)
  have hok_p2 : BbRoundHdrOk h_pre2 vs_p2 := by
    have h1 := bbRoundHdrOk_congr hcfg_p2 rfl rfl (by
      change (te + 1#64).toNat ≤ h_u.cur_vars.toNat
      rw [hte1, hcv_eq]; dsimp only [te]; omega) hok_u
    have hok1 := arrLensOk_set h1.arrs_ok (a := .values) vals_p2
      (by change vals_p2.length = 2 * h_pre2.max_vars.toNat; simp [vals_p2, hvals_len, hp2_mv])
    have hok2 := arrLensOk_set hok1 (a := .level) lvl_p2
      (by change lvl_p2.length = h_pre2.max_vars.toNat; simp [lvl_p2, hlvl_len, hp2_mv])
    have hok3 := arrLensOk_set hok2 (a := .reason) rsns_p2
      (by change rsns_p2.length = h_pre2.max_vars.toNat; simp [rsns_p2, hrsns_len, hp2_mv])
    have hok4 := arrLensOk_set hok3 (a := .trail) trl_p2
      (by change trl_p2.length = h_pre2.max_vars.toNat; simp [trl_p2, htrl_len, hp2_mv])
    have hvs_p2_set :
        (((vs_u.set .values vals_p2).set .level lvl_p2).set .reason rsns_p2).set .trail trl_p2 =
          vs_p2 := by cases vs_u; rfl
    rw [← hvs_p2_set]
    exact { h1 with arrs_ok := hok4 }
  have hwat_p2 : BbWatchesOk F_cur h_pre2.cur_vars.toNat h_pre2.wlen.toNat
      vs_p2.watch_vec vs_p2.watch_stk := by
    have hcv2 : h_pre2.cur_vars = h0.cur_vars := hcv_eq
    have hw2 : h_pre2.wlen = h0.wlen := hrel_u.wlen
    rw [hcv2, hw2]; exact hwv_eq ▸ hws_eq ▸ hpre0.watches_ok
  have hp2_cv : h_pre2.cur_vars = h0.cur_vars := hcv_eq
  have hp2_te : h_pre2.trail_end.toNat = te.toNat + 1 := hte1
  have hp2_cl : h_pre2.cur_level.toNat = h_u.cur_level.toNat := rfl
  have hprop_pre2 : BbPropPre F_cur h_pre2 vs_p2 te.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail := by
    refine ⟨bbRoundHdrOk_to_prop hok_p2,
      by rw [hp2_cv, hp2_te, hp2_cl]; exact hbt2,
      hwat_p2, hbt_u.saved0_le, by rw [hp2_te]; omega, ?_⟩
    by_cases h0_cl : h_u.cur_level.toNat = 0
    · left
      refine ⟨by rw [hp2_cl]; exact h0_cl, fun i hi1 hi2 => ?_⟩
      rw [hp2_te] at hi2
      obtain rfl : i = te.toNat := by omega
      change (lvl_p2[(trl_p2[te.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
      dsimp only [trl_p2, lvl_p2]
      rw [List.getElem?_set_self hte_lt_trl, Option.getD_some,
        List.getElem?_set_self (by omega), Option.getD_some, hcl32, h0_cl]
    · right
      exact ⟨by rw [hp2_cl]; omega, by rw [hp2_cl, hp2_mv]; exact hcl_le⟩
  refine ⟨hte_lt, by dsimp only [te]; rw [hmv_eq]; omega, hte1, hte_lt_trl,
    hrel_u.set_trail_end (te + 1#64), hok_p2, hprop_pre2⟩

public theorem bb_round_uip_prop_true_inv {F_cur : List (List Nat)} {h0 h_u h_pre2 h_p2 : FullHdr}
    {vs0 vs_u vs_p2 vs_p2' : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop}
    {m' : Mem 64} {ucnt' keep ci : BitVec 64}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n) (hrel_pre2 : BbRoundLoopHdrRel h0 h_pre2)
    (hok_pre2 : BbRoundHdrOk h_pre2 vs_p2) (hcl_le : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hcl_p2 : h_pre2.cur_level = h_u.cur_level)
    (hmrk : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8)
    (hwv : vs_u.watch_vec = vs0.watch_vec) (hws : vs_u.watch_stk = vs0.watch_stk)
    (hkp_le : keep.toNat ≤ ci.toNat) (hci_lt : ci.toNat < cand_n)
    (huc_le : ucnt'.toNat ≤ 2 * h0.cur_vars.toNat)
    (hkp_lt : ∀ i < keep.toNat, (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hrem_lt : ∀ i, ci.toNat ≤ i → i < cand_n →
      (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (huc_ok : ∀ i < ucnt'.toNat,
      (vs_u.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_u.work_stk2[i]?.getD 0#32).toNat]))
    (_hvs_fl : vs_p2.flags = vs_u.flags) (hvs_mrk : vs_p2.mark = vs_u.mark)
    (hvs_wv : vs_p2.watch_vec = vs_u.watch_vec) (hvs_ws : vs_p2.watch_stk = vs_u.watch_stk)
    (hvs_ws1 : vs_p2.work_stk1 = vs_u.work_stk1) (hvs_ws2 : vs_p2.work_stk2 = vs_u.work_stk2)
    (hpost2 : BbPropPost F_cur h_pre2 h_p2 vs_p2 vs_p2' h_u.trail_end.toNat
      h0.trail_end.toNat h_u.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail true)
    (hm'' : (Eq (h_p2.At hp) ⋆ ArrSet h_p2 bbRoundArrs vs_p2' ⋆ R) m') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt', keep, ci + 1#64, h_p2, vs_p2') m' := by
  have hmx := hpre0.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre0.hdr_ok.cur_vars_le; have hcn_le := hpre0.cand_le
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hrel_p2 := hrel_pre2.of_prop hpost2.hdr_eq
  have hp2_cl : h_p2.cur_level = h_u.cur_level := by
    rw [← hcl_p2]; rcases hpost2.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre2; rfl
  have hp2_cv : h_p2.cur_vars = h_pre2.cur_vars := by
    rcases hpost2.hdr_eq with ⟨t, c0, c1, a, _, rfl⟩; cases h_pre2; rfl
  rcases hpost2.arrs_eq with ⟨va', lv', rs', tr', hvs_eq⟩
  have hok_p2 := bb_round_hdrOk_of_prop hok_pre2 hpost2 (by cases h_p2; rfl) rfl rfl (by
    rw [hp2_cv]; exact BbTrailInv.te_le_cur_vars (hcl_p2 ▸ hpost2.trail_inv))
  have hbt_p2 : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_p2.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_p2.trail_end.toNat h_p2.cur_level.toNat vs_p2'.values vs_p2'.level vs_p2'.reason
      vs_p2'.trail := by
    have hbt2 := hpost2.trail_inv
    rw [hrel_pre2.cur_vars, hcl_p2, ← hp2_cl] at hbt2
    exact hbt2
  refine ⟨hrel_p2, hok_p2, by rw [hp2_cl]; exact hcl_le, hbt_p2, ?_, ?_, ?_,
    by rw [hci1]; omega, by rw [hci1]; omega, huc_le, ?_, ?_, ?_, hm''⟩
  · simpa only [hvs_eq, hvs_mrk] using hmrk
  · simpa only [hvs_eq, hvs_wv] using hwv
  · simpa only [hvs_eq, hvs_ws] using hws
  · simpa only [hvs_eq, hvs_ws1] using hkp_lt
  · simpa only [hci1, hvs_eq, hvs_ws1] using bb_round_ws1_skip hrem_lt
  · simpa only [hvs_eq, hvs_ws2] using huc_ok

/-! ## 2. Factored Filter & Tail Sub-Expressions (`bbRoundFilterExpr`, `bbRoundTailExpr`) -/

@[expose] public noncomputable def bbRoundFilterExpr {V : Ty → Type} {L : List Ty → Type}
    (vals fl cands keep : V i64) (Jout : L [i64]) : Expr V L [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js_1 => Blocks.cons (fun pf =>
      Expr.let_ (op2 (.cmp .ult i64 .bool (by decide)) (Arg.var pf.1) (Arg.var keep))
        fun p_16 =>
      Expr.jnz (Arg.var p_16.1)
        (Expr.let_ (op2 (.mul i64) (Arg.var pf.1) (Arg.imm 4)) fun p_17 =>
         Expr.let_ (op2 (.add i64) (Arg.var cands) (Arg.var p_17.1)) fun p_18 =>
         Expr.load i32 (Arg.var p_18.1) fun ld =>
         Expr.let_ (op2 (.add i64) (Arg.var pf.1) (Arg.imm 1)) fun p_19 =>
         Expr.group (sig := [[i64]])
           (fun _ => Blocks.cons (fun p =>
             Expr.jump Js_1.1 (Arg.var p_19.1, Arg.var p.1, ())) Blocks.nil)
           fun Js =>
         Expr.let_ (op1 (.zext 32 64) (Arg.var ld)) fun p_20 =>
         Expr.let_ (op2 (.add i64) (Arg.var vals) (Arg.var p_20.1)) fun p_21 =>
         Expr.load i8 (Arg.var p_21.1) fun ld_9 =>
         Expr.let_ (op1 (.trunc 32 8) (Arg.imm 0)) fun p_22 =>
         Expr.let_ (op1 (.sext 8 32) (Arg.var ld_9)) fun p_23 =>
         Expr.let_ (op1 (.sext 8 32) (Arg.var p_22.1)) fun p_24 =>
         Expr.let_ (op2 (.cmp .sgt i32 .bool (by decide)) (Arg.var p_23.1) (Arg.var p_24.1))
           fun p_25 =>
         Expr.jnz (Arg.var p_25.1)
           (Expr.let_ (op2 (.lshr i32) (Arg.var ld) (Arg.imm 1)) fun p_26 =>
            Expr.let_ (op1 (.zext 32 64) (Arg.var p_26.1)) fun p_27 =>
            Expr.let_ (op2 (.mul i64) (Arg.var p_27.1) (Arg.imm 4)) fun p_28 =>
            Expr.let_ (op2 (.add i64) (Arg.var fl) (Arg.var p_28.1)) fun p_29 =>
            Expr.let_ (op1 (.zext 32 64) (Arg.var p_26.1)) fun p_30 =>
            Expr.let_ (op2 (.mul i64) (Arg.var p_30.1) (Arg.imm 4)) fun p_31 =>
            Expr.let_ (op2 (.add i64) (Arg.var fl) (Arg.var p_31.1)) fun p_32 =>
            Expr.load i32 (Arg.var p_32.1) fun ld_10 =>
            Expr.group (sig := [[i32]])
              (fun _ => Blocks.cons (fun p_33 =>
                Expr.let_ (op1 (.not i32) (Arg.var p_33.1)) fun p_34 =>
                Expr.let_ (op2 (.and i32) (Arg.var ld_10) (Arg.var p_34.1)) fun p_35 =>
                Expr.store (Arg.var p_35.1) (Arg.var p_29.1)
                  (Expr.jump Js.1 (Arg.var pf.2.1, ()))) Blocks.nil)
              fun Js_2 =>
            Expr.let_ (op2 (.and i32) (Arg.var ld) (Arg.imm 1)) fun p1 =>
            Expr.let_ (op2 (.cmp .ne i32 .bool (by decide)) (Arg.var p1.1) (Arg.imm 0)) fun p2 =>
            Expr.jnz (Arg.var p2.1) (Expr.jump Js_2.1 (Arg.imm 256, ()))
              (Expr.jump Js_2.1 (Arg.imm 128, ())))
           (Expr.let_ (op2 (.mul i64) (Arg.var pf.2.1) (Arg.imm 4)) fun p_26 =>
            Expr.let_ (op2 (.add i64) (Arg.var cands) (Arg.var p_26.1)) fun p_27 =>
            Expr.store (Arg.var ld) (Arg.var p_27.1)
              (Expr.let_ (op2 (.add i64) (Arg.var pf.2.1) (Arg.imm 1)) fun p3 =>
               Expr.jump Js.1 (Arg.var p3.1, ()))))
        (Expr.jump Jout (Arg.var pf.2.1, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

private def BbRoundFilterInv (h_f : FullHdr) (vs_f : ArrVals) (cur_vars : Nat) (kt : BitVec 64)
    (hp : BitVec 64) (R : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)) (mk : Mem 64) : Prop :=
  let (fk, fo, fl', ws1') := st
  fk.toNat ≤ kt.toNat ∧ fo.toNat ≤ fk.toNat ∧
  fl'.length = h_f.max_vars.toNat ∧ ws1'.length = 2 * h_f.max_vars.toNat ∧
  (∀ i < fo.toNat, (ws1'[i]?.getD 0#32).toNat < 2 * cur_vars) ∧
  (∀ i, fk.toNat ≤ i → i < kt.toNat → (ws1'[i]?.getD 0#32).toNat < 2 * cur_vars) ∧
  (Eq (h_f.At hp) ⋆ ArrSet h_f bbRoundArrs { vs_f with flags := fl', work_stk1 := ws1' } ⋆ R) mk

private theorem bb_round_filter_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h_f : FullHdr} {vs_f : ArrVals} {cur_vars : Nat} {kt hp : BitVec 64} {R : Mem 64 → Prop}
    {mf : Mem 64} (hmx : h_f.max_vars.toNat < 2 * dimacsBound)
    (hcv : h_f.cur_vars.toNat ≤ h_f.max_vars.toNat) (hcv_eq : h_f.cur_vars.toNat = cur_vars)
    (hvals_len : vs_f.values.length = 2 * h_f.max_vars.toNat)
    (hfl_len : vs_f.flags.length = h_f.max_vars.toNat)
    (hws1_len : vs_f.work_stk1.length = 2 * h_f.max_vars.toNat)
    (hkt_le : kt.toNat ≤ 2 * cur_vars)
    (hkt_lt : ∀ i < kt.toNat, (vs_f.work_stk1[i]?.getD 0#32).toNat < 2 * cur_vars)
    (hmf : (Eq (h_f.At hp) ⋆ ArrSet h_f bbRoundArrs vs_f ⋆ R) mf)
    (Jout : Cont [i64])
    (hJout : ∀ (kp' : BitVec 64) (fl' ws1' : List (BitVec 32)) (mk' : Mem 64),
      fl'.length = h_f.max_vars.toNat → ws1'.length = 2 * h_f.max_vars.toNat →
      kp'.toNat ≤ 2 * cur_vars →
      (∀ i < kp'.toNat, (ws1'[i]?.getD 0#32).toNat < 2 * cur_vars) →
      (Eq (h_f.At hp) ⋆ ArrSet h_f bbRoundArrs { vs_f with flags := fl', work_stk1 := ws1' } ⋆
        R) mk' → Jout (kp', ()) mk') :
    wp Γ Q X (bbRoundFilterExpr h_f.values h_f.flags h_f.work_stk1 kt Jout) mf := by
  unfold dimacsBound at hmx
  unfold bbRoundFilterExpr
  refine wp_while_state (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32) =>
      (st.1, st.2.1, ())) (fun st => kt.toNat - st.1.toNat)
    (BbRoundFilterInv h_f vs_f cur_vars kt hp R) ?_ ?_
  · intro Jf hJf
    exact hJf (0#64, 0#64, vs_f.flags, vs_f.work_stk1) mf
      ⟨Nat.zero_le _, Nat.le_refl _, hfl_len, hws1_len, fun _ h => by simp at h,
       fun i _ hi => hkt_lt i hi, hmf⟩
  · rintro Jf ⟨fk, fo, fl', ws1'⟩ mk ⟨hfk_le, hfo_le, hfl', hws1', hfo_lt, hfk_rem, hmk⟩ ihf
    rw [Blocks.get_here]
    simp only [op1_eq_mk, op2_eq_mk]
    sym =>
      fstep; fstep
      · ftactic =>
          have hfk_lt : fk.toNat < kt.toNat := by pruned_omega
          have hfk1 : (fk + 1#64).toNat = fk.toNat + 1 :=
            Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          have hfo1 : (fo + 1#64).toNat = fo.toNat + 1 :=
            Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          have hfk_idx : fk.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = fk.toNat :=
            bb_round_idx4 fk (by omega)
          have hfk_ws1 : fk.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < ws1'.length := by
            rw [hfk_idx]; omega
          let rem := ws1'[fk.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hfk_ws1
          have hrem_eq : rem = ws1'[fk.toNat]?.getD 0#32 := by
            dsimp only [rem]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            congr 1
          have hrem_b : rem.toNat < 2 * cur_vars := by
            rw [hrem_eq]; exact hfk_rem fk.toNat (Nat.le_refl _) hfk_lt
          have hrem_val : (BitVec.setWidth 64 rem).toNat < vs_f.values.length := by
            rw [bv32_setWidth64_toNat]; omega
          have hfo_idx : fo.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = fo.toNat :=
            bb_round_idx4 fo (by omega)
          have hfo_ws1 : fo.toNat < ws1'.length := by omega
          rw [arrSet_bbRound] at hmk
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (fun st : BitVec 64 => st) (fun fo' mn =>
                  ∃ fl'' ws1'' : List (BitVec 32),
                    (Eq (h_f.At hp) ⋆
                      ArrSet h_f bbRoundArrs { vs_f with flags := fl'', work_stk1 := ws1'' } ⋆
                      R) mn ∧
                    fl''.length = h_f.max_vars.toNat ∧ ws1''.length = 2 * h_f.max_vars.toNat ∧
                    fo'.toNat ≤ fk.toNat + 1 ∧
                    (∀ i < fo'.toNat, (ws1''[i]?.getD 0#32).toNat < 2 * cur_vars) ∧
                    (∀ i, fk.toNat + 1 ≤ i → i < kt.toNat →
                      (ws1''[i]?.getD 0#32).toNat < 2 * cur_vars)) ?_ ?_
              · rintro _ fo' mn ⟨fl'', ws1'', hmn, hfl'', hws1'', hfo', hfo_lt', hrem'⟩
                rw [Blocks.get_here]
                exact ihf (fk + 1#64, fo', fl'', ws1'') mn (by dsimp only; omega)
                  ⟨by rw [hfk1]; omega, by rw [hfk1]; exact hfo', hfl'', hws1'', hfo_lt',
                   by rwa [hfk1], hmn⟩
              · intro Jn hJn
                have hrlv_idx :
                    (BitVec.setWidth 64 (rem >>> 1#32)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                      rem.toNat / 2 := by
                  rw [bb_round_idx4 _
                      (by rw [bv32_setWidth64_toNat, bv32_lshr1_toNat]; pruned_omega),
                    bv32_setWidth64_toNat, bv32_lshr1_toNat]
                have hrlv_fl :
                    (BitVec.setWidth 64 (rem >>> 1#32)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
                      fl'.length := by
                  rw [hrlv_idx, hfl']; omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state_pure
                        (fun b : BitVec 32 => (b, ()))
                        (fun b => b = 128#32 ∨ b = 256#32) ?_ ?_
                      · intro _ mask hm_eq
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hidx_lt : (rem >>> 1#32).toNat < fl'.length := by
                              rw [bv32_lshr1_toNat, hfl']; omega
                            let fl_new := fl'.set (rem >>> 1#32).toNat
                              ((fl'[(rem >>> 1#32).toNat]'hidx_lt) &&& ~~~mask)
                            refine ⟨fl_new, ws1', ?_, by simp [fl_new, hfl'], hws1',
                              Nat.le_succ_of_le hfo_le, hfo_lt, bb_round_ws1_skip hfk_rem⟩
                            have hfk_eq4 : (fk * 4#64).toNat / 4 =
                                fk.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 := by
                              rw [Lib.BvIndex.bv64_mul4_div4 (by pruned_omega), hfk_idx]
                            rw [arrSet_bbRound]; subst_vars
                            dsimp only [fl_new, rem]
                            simp only [hfk_eq4] at *
                            framecalc
                      · intro Jm hJm
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              first | exact hJm 256#32 (Or.inr rfl) | exact Or.inr rfl
                          · ftactic =>
                              first | exact hJm 128#32 (Or.inl rfl) | exact Or.inl rfl
                  · ftactic =>
                      obtain ⟨h1, h2⟩ := bb_round_ws1_keep hfo_ws1 hfo_le hrem_b hfo_lt hfk_rem
                      refine ⟨fl', ws1'.set fo.toNat rem, ?_, hfl', by simp [hws1'],
                        ?_, ?_, h2⟩
                      · have hws1_eq :
                            ws1'.set (fo.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4) rem =
                              ws1'.set fo.toNat rem := by
                          rw [hfo_idx]
                        rw [arrSet_bbRound, ← hws1_eq]; subst_vars; framecalc
                      · rw [show fo + 1 = fo + 1#64 from rfl, hfo1]; omega
                      · rw [show fo + 1 = fo + 1#64 from rfl, hfo1]; exact h1
      · ftactic =>
          have hfk_eq : fk.toNat = kt.toNat := by pruned_omega
          exact hJout fo fl' ws1' mk hfl' hws1' (by omega) hfo_lt hmk

@[expose] public noncomputable def bbRoundTailExpr {V : Ty → Type} {L : List Ty → Type}
    (hp cand_n saved0 vals fl cands : V i64)
    (ucnt keep ci : V i64) (incons : V Ty.bool) : Expr V L [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js => Blocks.cons (fun p_8 =>
      Expr.let_ (op2 (.cmp .ult i64 .bool (by decide)) (Arg.var p_8.2.1) (Arg.var cand_n))
        fun p_9 =>
      Expr.jnz (Arg.var p_9.1)
        (Expr.let_ (op2 (.mul i64) (Arg.var p_8.1) (Arg.imm 4)) fun p =>
         Expr.let_ (op2 (.add i64) (Arg.var cands) (Arg.var p.1)) fun p =>
         Expr.let_ (op2 (.mul i64) (Arg.var p_8.2.1) (Arg.imm 4)) fun p_10 =>
         Expr.let_ (op2 (.add i64) (Arg.var cands) (Arg.var p_10.1)) fun p_11 =>
         Expr.load i32 (Arg.var p_11.1) fun ld =>
         Expr.store (Arg.var ld) (Arg.var p.1)
           (Expr.let_ (op2 (.add i64) (Arg.var p_8.1) (Arg.imm 1)) fun p =>
            Expr.let_ (op2 (.add i64) (Arg.var p_8.2.1) (Arg.imm 1)) fun p_12 =>
            Expr.jump Js.1 (Arg.var p.1, Arg.var p_12.1, ())))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun p_11 =>
            Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_backbone_backtrack"
              (Arg.var hp, Arg.var saved0, Arg.imm 0, ()) fun _ =>
            Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p_12 =>
                Expr.let_ (op2 (.or i64) (Arg.var ucnt) (Arg.var p_12.1)) fun p =>
                Expr.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1144)) fun p_13 =>
                Expr.store (Arg.var p.1) (Arg.var p_13.1)
                  (Expr.ret (Arg.var p_11.1, ()))) Blocks.nil)
              fun Js => Expr.jnz (Arg.var incons)
                (Expr.jump Js.1 (Arg.imm 9223372036854775808, ()))
                (Expr.jump Js.1 (Arg.imm 0, ()))) Blocks.nil)
          fun Js => Expr.jnz (Arg.var incons) (Expr.jump Js.1 (Arg.var p_8.1, ()))
            (bbRoundFilterExpr vals fl cands p_8.1 Js.1))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.var keep, Arg.var ci, ())

public theorem bb_round_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BackboneExtraFrame} {RCtx : BbRoundCtx} {UBnd : FullHdr → BitVec 64 → Prop}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hUnwind : Γ.Has "kissat_backbone_backtrack" (bbUnwindRoundSpecWith F RCtx UBnd))
    (hUBnd : ∀ {h : FullHdr} {tl : BitVec 64}, tl.toNat ≤ h.max_vars.toNat → UBnd h tl)
    {F_cur : List (List Nat)} {h0 h_cur : FullHdr} {vs0 vs : ArrVals}
    {hp cand_n ucnt keep ci : BitVec 64} {incons : Bool} {R : Mem 64 → Prop} {mb : Mem 64}
    (hctx : RCtx F_cur h0 vs0)
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hrel : BbRoundLoopHdrRel h0 h_cur)
    (hok : BbRoundHdrOk h_cur vs)
    (hbt : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_cur.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_cur.trail_end.toNat h_cur.cur_level.toNat vs.values vs.level vs.reason vs.trail)
    (hmrk : ∀ v < h0.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8)
    (hwv_eq : vs.watch_vec = vs0.watch_vec) (hws_eq : vs.watch_stk = vs0.watch_stk)
    (hkp_le : keep.toNat ≤ ci.toNat) (hci_le : ci.toNat ≤ cand_n.toNat)
    (huc_le : ucnt.toNat ≤ 2 * h0.cur_vars.toNat)
    (hkp_lt : ∀ i < keep.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hrem_lt : ∀ i, ci.toNat ≤ i → i < cand_n.toNat →
      (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (huc_ok : ∀ i < ucnt.toNat,
      (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.work_stk2[i]?.getD 0#32).toNat]))
    (hmb : (Eq (h_cur.At hp) ⋆ ArrSet h_cur bbRoundArrs vs ⋆ F hp h_cur ⋆ R) mb)
    (hQ : ∀ (keep' : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      BbRoundPost F_cur h0 h' vs0 vs' keep'.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs' ⋆ F hp h' ⋆ R) m' →
      Q (keep', ()) m') :
    wp Γ Q X
      (bbRoundTailExpr hp cand_n h0.trail_end h_cur.values h_cur.flags h_cur.work_stk1
        ucnt keep ci incons) mb := by
  have hmx := hok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hok.cur_vars_le
  have hte0_cv := hpre0.hdr_ok.trail_end_le
  have hcv_eq : h_cur.cur_vars.toNat = h0.cur_vars.toNat := by rw [hrel.cur_vars]
  have hcfg := hrel.to_cfgEq
  have hmv_eq : h_cur.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hvals_p : h_cur.values = h0.values := congrArg FullHdrCfg.values hcfg
  have hfl_p : h_cur.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hws1_p : h_cur.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
  have hcn_le := hpre0.cand_le
  unfold bbRoundTailExpr
  refine wp_while_state (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) =>
      (st.1, st.2.1, ())) (fun st => cand_n.toNat - st.1.toNat)
    (fun (kt, ct, ws1) mt =>
      kt.toNat ≤ ct.toNat ∧ ct.toNat ≤ cand_n.toNat ∧
      ws1.length = 2 * h_cur.max_vars.toNat ∧
      (∀ i < kt.toNat, (ws1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
      (∀ i, ct.toNat ≤ i → i < cand_n.toNat →
        (ws1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
      (Eq (h_cur.At hp) ⋆ ArrSet h_cur bbRoundArrs { vs with work_stk1 := ws1 } ⋆
        F hp h_cur ⋆ R) mt) ?_ ?_
  · intro Jt hJt
    exact hJt (keep, ci, vs.work_stk1) mb
      ⟨hkp_le, hci_le, hok.arrs_ok .work_stk1 (by decide), hkp_lt, hrem_lt, hmb⟩
  · rintro Jt ⟨kt, ct, ws1⟩ mt ⟨hkt_le, hct_le, hws1, hkt_lt, hct_rem, hmt⟩ iht
    rw [Blocks.get_here]
    simp only [op2_eq_mk]
    sym =>
      fstep; fstep
      · ftactic =>
          have hct_lt : ct.toNat < cand_n.toNat := by pruned_omega
          have hct1 : (ct + 1#64).toNat = ct.toNat + 1 :=
            Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          have hkt1 : (kt + 1#64).toNat = kt.toNat + 1 :=
            Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          have hct_idx : ct.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ct.toNat :=
            bb_round_idx4 ct (by omega)
          have hkt_idx : kt.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = kt.toNat :=
            bb_round_idx4 kt (by omega)
          have hct_ws1 : ct.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < ws1.length := by
            rw [hct_idx]; omega
          let rem := ws1[ct.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hct_ws1
          have hrem_eq : rem = ws1[ct.toNat]?.getD 0#32 := by
            dsimp only [rem]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            congr 1
          have hrem_b : rem.toNat < 2 * h0.cur_vars.toNat := by
            rw [hrem_eq]; exact hct_rem ct.toNat (Nat.le_refl _) hct_lt
          have hkt_ws1 : kt.toNat < ws1.length := by omega
          rw [arrSet_bbRound] at hmt
          sym =>
            fsteps_nogrp
            ftactic =>
              obtain ⟨h1, h2⟩ := bb_round_ws1_keep hkt_ws1 hkt_le hrem_b hkt_lt hct_rem
              have hws1_eq :
                  ws1.set (kt.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4) rem = ws1.set kt.toNat rem := by
                rw [hkt_idx]
              refine iht (kt + 1#64, ct + 1#64, ws1.set kt.toNat rem) _ (by dsimp only; omega)
                ⟨by rw [hkt1, hct1]; omega, by rw [hct1]; omega, by simp [hws1],
                 by rwa [hkt1], by rwa [hct1], ?_⟩
              rw [arrSet_bbRound, ← hws1_eq]; subst_vars; framecalc
      · ftactic =>
          have hct_eq : ct.toNat = cand_n.toNat := by pruned_omega
          let vs_w : ArrVals := { vs with work_stk1 := ws1 }
          have hok_w : BbRoundHdrOk h_cur vs_w := bb_round_arr_set_ws1 ws1 hws1 hok
          have hkt_b : kt.toNat ≤ 2 * h0.cur_vars.toNat := by omega
          refine wp_join_state1 (fun st : BitVec 64 × List (BitVec 32) × List (BitVec 32) =>
              st.1) (fun (kp', fl', ws1') mk' =>
                fl'.length = h_cur.max_vars.toNat ∧ ws1'.length = 2 * h_cur.max_vars.toNat ∧
                kp'.toNat ≤ 2 * h0.cur_vars.toNat ∧
                (∀ i < kp'.toNat, (ws1'[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
                (Eq (h_cur.At hp) ⋆
                  ArrSet h_cur bbRoundArrs { vs_w with flags := fl', work_stk1 := ws1' } ⋆
                  F hp h_cur ⋆ R) mk') ?_ ?_
          · rintro _ ⟨kp', fl', ws1'⟩ mk' ⟨hfl', hws1', hkp', hkp_lt', hmk'⟩
            rw [Blocks.get_here]
            let vs_w' : ArrVals := { vs_w with flags := fl', work_stk1 := ws1' }
            have hok_w' : BbRoundHdrOk h_cur vs_w' :=
              bb_round_arr_set_ws1 ws1' (by rw [hws1'])
                (bb_round_arr_set_fl fl' (by rw [hfl']) hok_w)
            have hlits_unw : ∀ i, h0.trail_end.toNat ≤ i → i < h_cur.trail_end.toNat →
                (vs_w'.trail[i]?.getD 0#32).toNat < 2 * h_cur.cur_vars.toNat := fun i _ hi => by
              rw [hcv_eq]; exact hbt.trl_lits_lt i hi
            refine wp_call_of_spec _ _ (hUnwind _ _ _ X ?_)
            refine ⟨F_cur, h0, h_cur, vs0, vs_w', h_cur.cur_level.toNat, R,
              bbRoundHdrOk_to_unwind hok_w' hbt.saved0_le hlits_unw, hok_w'.arrs_ok,
              ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel,
                (by rw [hmv_eq]; exact hmrk), hwv_eq, hws_eq⟩,
              hbt, Nat.le_refl _, Nat.zero_le _, hUBnd (by simp), fun i hi => by
                have h0_lt : i < h0.trail_end.toNat := hi
                have htp := hbt.trl_prefix i h0_lt
                have hlp := hbt.lvl_prefix i h0_lt
                have hlz := hbt.lvl0_zero i h0_lt
                change (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                  (0#64 : BitVec 64).toNat
                rw [htp, hlp.1]; omega,
              (by dsimp only [Arg.val]; framecalc using hmk'), fun vals_f mf hu hm_f => ?_⟩
            let h_f := (h_cur.set_trail_end h0.trail_end).set_cur_level 0#64
            let vs_f : ArrVals := { vs_w' with values := vals_f }
            dsimp only [Arg.val] at hm_f
            have hm_f' : (Eq (h_f.At hp) ⋆ ArrSet h_f bbRoundArrs vs_f ⋆ F hp h_f ⋆ R) mf := hm_f
            clear hm_f
            have hrel_f : BbRoundLoopHdrRel h0 h_f :=
              hrel.set_trail_end_cur_level h0.trail_end 0#64
            have hbt_f := BbTrailInv.with_max_zero
              (BbTrailInv.unwind_valsEq hbt (Nat.le_refl _) hbt.saved0_le (Nat.zero_le _) hu)
            have hcfg_cf : h_cur.CfgEq h_f := by
              dsimp only [h_f]; cases h_cur; rfl
            have hok_f : BbRoundHdrOk h_f vs_f := by
              have hte_f : h_f.trail_end.toNat ≤ h_f.cur_vars.toNat := by
                change h0.trail_end.toNat ≤ h_f.cur_vars.toNat
                rw [hrel_f.cur_vars]; exact hte0_cv
              have h1 := bbRoundHdrOk_congr hcfg_cf rfl rfl hte_f hok_w'
              have hvals_len : vals_f.length = 2 * h_f.max_vars.toNat := by
                rw [hu.1]; exact hok_w'.arrs_ok .values (by decide)
              have h2 : BbRoundHdrOk h_f (vs_w'.set .values vals_f) :=
                { h1 with arrs_ok := arrLensOk_set h1.arrs_ok (a := .values) vals_f hvals_len }
              exact h2
            refine wp_join_state_pure (fun b : BitVec 64 => (b, ()))
              (fun mask => mask = 0#64 ∨ mask = 0x8000000000000000#64) ?_ ?_
            · intro _ mask hm_eq
              rw [Blocks.get_here]
              have hr_rel : BbRoundLoopHdrRel h0 (h_f.set_res_sz (ucnt ||| mask)) :=
                hrel_f.set_res_sz (ucnt ||| mask)
              have huc_msk : ((h_f.set_res_sz (ucnt ||| mask)).res_sz &&&
                  0x7FFFFFFFFFFFFFFF#64) = ucnt :=
                bb_round_ucnt_mask ucnt mask (by omega) hm_eq
              have hte_fin : (h_f.set_res_sz (ucnt ||| mask)).trail_end.toNat ≤
                  (h_f.set_res_sz (ucnt ||| mask)).cur_vars.toNat := by
                change h_f.trail_end.toNat ≤ h_f.cur_vars.toNat; exact hok_f.trail_end_le
              have hcfg_fin : h_f.CfgEq (h_f.set_res_sz (ucnt ||| mask)) := by cases h_f; rfl
              have hfr_fin : BbHdrFrame h_f (h_f.set_res_sz (ucnt ||| mask)) := by
                cases h_f; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hok_fin := bbRoundHdrOk_congr hcfg_fin rfl rfl hte_fin hok_f
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hQ kp' (h_f.set_res_sz (ucnt ||| mask)) vs_f _
                    ⟨hr_rel.to_roundHdrRel rfl
                        (by change 0#64 = h0.cur_level; exact hpre0.cur_level_zero.symm),
                     hok_fin, hbt_f, hmrk, hwv_eq, hws_eq, hkp', hkp_lt',
                     by simpa [huc_msk] using huc_le,
                     by simpa [huc_msk] using huc_ok⟩ ?_
                  rw [← ArrSet.congr_hdr hcfg_fin, ← hF hfr_fin]
                  subst_vars; framecalc
            · intro Jm hJm
              sym =>
                fsteps_nogrp
                · ftactic =>
                    first | exact hJm 0x8000000000000000#64 (Or.inr rfl) | exact Or.inr rfl
                · ftactic =>
                    first | exact hJm 0#64 (Or.inl rfl) | exact Or.inl rfl
          · intro Jk hJk
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hJk (kt, vs_w.flags, ws1) mt
                    ⟨hok_w.arrs_ok .flags (by decide), hok_w.arrs_ok .work_stk1 (by decide),
                     hkt_b, hkt_lt, (by simpa only [sep_assoc] using hmt)⟩
              · ftactic =>
                  have hvals_len_w : vs_w.values.length = 2 * h_cur.max_vars.toNat :=
                    hok_w.arrs_ok .values (by decide)
                  have hfl_len_w : vs_w.flags.length = h_cur.max_vars.toNat :=
                    hok_w.arrs_ok .flags (by decide)
                  have hws1_len_w : vs_w.work_stk1.length = 2 * h_cur.max_vars.toNat :=
                    hok_w.arrs_ok .work_stk1 (by decide)
                  exact bb_round_filter_wp (Γ := Γ) (Q := Q) (X := X) (R := F hp h_cur ⋆ R)
                    hok_w.max_vars_lt hok_w.cur_vars_le hcv_eq hvals_len_w hfl_len_w hws1_len_w
                    hkt_b hkt_lt (by simpa only [sep_assoc] using hmt) Jk
                    fun kp' fl' ws1' mk' h1 h2 h3 h4 h5 =>
                      hJk (kp', fl', ws1') mk' ⟨h1, h2, h3, h4, by simpa only [sep_assoc] using h5⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
