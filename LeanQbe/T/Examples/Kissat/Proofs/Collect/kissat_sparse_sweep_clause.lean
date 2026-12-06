/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sparse_sweep_clause`
(`Proofs.Collect.kissat_sparse_sweep_clause`)

Verifies `Src.Collect.kissat_sparse_sweep_clause_body` against
`Spec.Collect.sparseSweepClauseSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private abbrev ScPost (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (hp src dst : BitVec 64) (old_sz : BitVec 32)
    (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    CollectSweepHdrFrame h h' →
    DenseHdrBounds h' →
    ArrLensOk h' collectSweepClauseArrs vs' →
    (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a) →
    (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs'.arena[i]? = vs.arena[i]?) →
    SweepClauseCoreInv F0 F_cur dst.toNat h' vs' →
    h'.cur_level.toNat ≤ h.cur_level.toNat →
    (0 < h'.cur_level.toNat →
      h'.cur_level = h.cur_level ∧ vs'.values = vs.values ∧ vs'.level = vs.level ∧
      vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
      vs'.frame_trail = vs.frame_trail ∧ h'.trail_end = h.trail_end ∧
      h'.unflushed = h.unflushed ∧ r ≠ 1#64 ∧ r ≠ 0xFFFFFFFE#64 ∧ r ≠ 0xFFFFFFFD#64 ∧
      (r = 0xFFFFFFFF#64 →
        (vs'.reason = vs.reason ∧
          ((vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
            ∃ j < old_sz.toNat,
              let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
              lit.toNat / 2 < h.cur_vars.toNat ∧
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
              vs.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
        (let l0 := vs'.arena[dst.toNat + 3]?.getD 0#32
         let l1 := vs'.arena[dst.toNat + 4]?.getD 0#32
         let lits0 := ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
         l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
         List.Sublist [l0.toNat, l1.toNat] lits0 ∧
         l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
         (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
           (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
             vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
         vs'.reason =
           (if (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vs.reason
            else if l0.toNat / 2 < h.cur_vars.toNat ∧
                (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vs.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else if l1.toNat / 2 < h.cur_vars.toNat ∧
                (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vs.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else vs.reason)))) →
    (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
    (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
      (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) →
    (r = 0xFFFFFFFE#64 → h'.cur_level = 0#64 ∧ F0.Unsat) →
    (r = 0xFFFFFFFD#64 → h'.cur_level = 0#64 ∧ h'.oom = 1#64) →
    (r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom) →
    (r = 1#64 →
      h'.cur_level = 0#64 ∧
      (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) →
    (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
    (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 = 1#8 ∧
      (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
    (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
      h' = h ∧ (∀ a, a ≠ .arena → vs' a = vs a) ∧
      (∀ j < r.toNat,
        (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
        (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
      (∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
        l ∈ ((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) →
    (∀ l < 2 * h'.cur_vars.toNat,
      Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l) =
      Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l)) →
    (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' →
    Q (r, ()) m'

private theorem sc_entails_of_filter_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {dst : Nat} {h : FullHdr} {vs : ArrVals} (hcore : SweepClauseCoreInv F0 F_cur dst h vs)
    {orig kept : List Nat} (horig : (cnfOfClauses F_cur).EntailsClause (cnfClause orig))
    (hdrop : ∀ l ∈ orig, l ∈ kept ∨
      (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs.values[l]?.getD 0#8 = 0xFF#8)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause kept) :=
  entails_of_mem_or_false horig fun l hl =>
    match hdrop l hl with
    | Or.inl hmem => Or.inl hmem
    | Or.inr ⟨hlt, h0, hff⟩ => by
      have hx : litNeg l / 2 = l / 2 := Common.nat_xor1_div2 l
      have hlt_n : l ^^^ 1 < 2 * h.cur_vars.toNat := by
        change litNeg l < 2 * h.cur_vars.toNat; rw [litNeg_eq]; split <;> omega
      exact Or.inr (hcore.vals_level0_sound _ hlt_n
        ((hcore.trail_inv.vals_neg_iff l hlt).mp hff) (by rw [hx]; exact h0))

private theorem sc_step_drop_core {h : FullHdr} {vs : ArrVals} {src dst old_sz new_sz i : Nat}
    {arL : List (BitVec 32)}
    (hsro : src + 3 + old_sz ≤ h.arena_len.toNat) (har_len : vs.arena.length = h.arena_cap.toNat)
    (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hi_lt : i < old_sz)
    (hsub : List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src + 3)).take i).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8))
    (hlit_lt : (vs.arena[src + 3 + i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hl0 : (vs.level[(vs.arena[src + 3 + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0)
    (hff : vs.values[(vs.arena[src + 3 + i]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) ∧
    (∀ l ∈ ((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8)) := by
  have hs_lt : src + 3 + i < vs.arena.length := by omega
  have htake : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++
        [(vs.arena[src + 3 + i]'hs_lt).toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, List.map_append, List.map_singleton]
  refine ⟨by rw [htake]; simpa using hsub.append (List.nil_sublist _), fun l hl => ?_⟩
  rw [htake, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl_prev | rfl
  · exact hdrop l hl_prev
  · right
    rw [List.getElem?_eq_getElem hs_lt, Option.getD_some] at hlit_lt hl0 hff
    exact ⟨hlit_lt, hl0, hff⟩

private theorem sc_step_keep_core {h : FullHdr} {vs : ArrVals} {src dst old_sz new_sz i : Nat}
    {arL : List (BitVec 32)} {lit : BitVec 32}
    (hsro : src + 3 + old_sz ≤ h.arena_len.toNat) (har_len : vs.arena.length = h.arena_cap.toNat)
    (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hds : dst ≤ src) (hi_lt : i < old_sz)
    (hnz_i : new_sz ≤ i) (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst + 3 ∨ dst + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?)
    (hlits : ∀ j < new_sz, (arL[dst + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hsub : List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src + 3)).take i).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8))
    (hlit_eq : vs.arena[src + 3 + i]? = some lit) (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat) :
    let ar' := arL.set (dst + 3 + new_sz) lit
    ar'.length = h.arena_cap.toNat ∧
    (∀ k, k < dst + 3 ∨ dst + 3 + (new_sz + 1) ≤ k → ar'[k]? = vs.arena[k]?) ∧
    (∀ j < new_sz + 1, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    List.Sublist (((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) ∧
    (∀ l ∈ ((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat,
      l ∈ ((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8)) := by
  intro ar'
  have hstep := sc_step_keep hsro har_len har_le hds hi_lt hnz_i harL hout hlits hsub
    (fun l hl => (hdrop l hl).elim Or.inl fun h => Or.inr ⟨h.1, h.2.2⟩) hlit_eq hlit_lt
  refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, fun l hl => ?_⟩
  have hs_lt : src + 3 + i < vs.arena.length := by omega
  have hlit_get : vs.arena[src + 3 + i]'hs_lt = lit := by
    rw [List.getElem?_eq_getElem hs_lt] at hlit_eq; exact Option.some.inj hlit_eq
  have hdrop_pre : (ar'.drop (dst + 3)).take new_sz = (arL.drop (dst + 3)).take new_sz := by
    refine List.ext_getElem (by simp [ar']) fun j hj1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop, ar']
    have hj_lt : j < new_sz := by simp [ar'] at hj1; omega
    rw [List.getElem_set_ne (by omega)]
  have hpos_lt : dst + 3 + new_sz < ar'.length := by simp [ar']; omega
  have htake_ar' : ((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat =
      ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hpos_lt, hdrop_pre, List.map_append, List.map_singleton]
    have hel : ar'[dst + 3 + new_sz]'hpos_lt = lit := List.getElem_set_self hpos_lt
    rw [hel]
  have htake_src : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, hlit_get, List.map_append, List.map_singleton]
  rw [htake_src, List.mem_append, List.mem_singleton] at hl
  rw [htake_ar', List.mem_append, List.mem_singleton]
  rcases hl with hl_prev | rfl
  · rcases hdrop l hl_prev with hin | hfl
    · exact Or.inl (Or.inl hin)
    · exact Or.inr hfl
  · exact Or.inl (Or.inr rfl)

private structure ScBt0Ok (F0 : CNF Nat) (F_cur : List (List Nat)) (dst : Nat)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (hp : BitVec 64)
    (hPre : FullHdr) (vsPre : ArrVals) (h' : FullHdr) (vs' : ArrVals)
    (m' : Mem 64) : Prop where
  frame : CollectSweepHdrFrame h0 h'
  bounds : DenseHdrBounds h'
  lens : ArrLensOk h' collectSweepClauseArrs vs'
  unw : ∀ a, a ∉ collectSweepClauseArrs → vs' a = vs0 a
  arena_eq : vs'.arena = vsPre.arena
  wvec_eq : vs'.watch_vec = vsPre.watch_vec
  wstk_eq : vs'.watch_stk = vsPre.watch_stk
  wsort_eq : vs'.wsort = vsPre.wsort
  vals_ptr : h'.values = hPre.values
  core : SweepClauseCoreInv F0 F_cur dst h' vs'
  cl0 : h'.cur_level = 0#64
  oom_eq : h'.oom = hPre.oom
  te_keep : h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat
  lvl0_val : ∀ l < 2 * h0.cur_vars.toNat, (vsPre.level[l / 2]?.getD 0#32).toNat = 0 →
    vs'.values[l]?.getD 0#8 = vsPre.values[l]?.getD 0#8
  val_eq0 : h0.cur_level = 0#64 → vs'.values = vsPre.values
  mem : (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m'

private theorem sc_bt0_ok_req {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hcl_le : h.cur_level.toNat ≤ h.trail_end.toNat) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score 0#64 :=
  have hcv := hb.cur_vars_le
  have hmv := hb.max_vars_lt
  have hte := hb.trail_end_le
  { cur_vars_le := hcv
    max_vars_lt := by unfold dimacsBound at hmv; omega
    trail_end_le := hte
    target_lvl_lt := fun hlt => by
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [h0] at hlt; omega
    vals_len := by
      have h1 : vs.values.length = 2 * h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .values) (by decide); omega
    ptgt_len := by
      have h1 : vs.phases_target.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .phases_target) (by decide); omega
    pbst_len := by
      have h1 : vs.phases_best.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .phases_best) (by decide); omega
    fl_len := by
      have h1 : vs.flags.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .flags) (by decide); omega
    lvl_len := by
      have h1 : vs.level.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .level) (by decide); omega
    rsns_len := by
      have h1 : vs.reason.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .reason) (by decide); omega
    trl_len := by
      have h1 : vs.trail.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .trail) (by decide); omega
    tpos_len := by
      have h1 : vs.trail_pos.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .trail_pos) (by decide); omega
    qs_len := by
      have h1 : vs.q_stamp.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .q_stamp) (by decide); omega
    ftrl_len := by
      have h1 : vs.frame_trail.length = h.max_vars.toNat + 1 :=
        col_arrLensOk_get hlen (a := .frame_trail) (by decide); omega
    hp_len := by
      have h1 : vs.heap.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .heap) (by decide); omega
    ps_len := by
      have h1 : vs.pos.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .pos) (by decide); omega
    sc_len := by
      have h1 : vs.score.length = h.max_vars.toNat :=
        col_arrLensOk_get hlen (a := .score) (by decide); omega }

private theorem sc_bt0_self {F0 : CNF Nat} {F_cur : List (List Nat)} {dst : Nat}
    {h0 hPre : FullHdr} {vs0 vsPre : ArrVals} {R : Mem 64 → Prop} {hp : BitVec 64}
    (hfr : CollectSweepHdrFrame h0 hPre) (hb : DenseHdrBounds hPre)
    (hlen : ArrLensOk hPre collectSweepClauseArrs vsPre)
    (hunw : ∀ a, a ∉ collectSweepClauseArrs → vsPre a = vs0 a)
    (hcore : SweepClauseCoreInv F0 F_cur dst hPre vsPre)
    (hpre_cl : hPre.cur_level = 0#64)
    (hte_k : h0.cur_level = 0#64 → h0.trail_end.toNat ≤ hPre.trail_end.toNat)
    {m : Mem 64} (hm : (Eq (hPre.At hp) ⋆ ArrSet hPre collectSweepClauseArrs vsPre ⋆ R) m) :
    ScBt0Ok F0 F_cur dst h0 vs0 R hp hPre vsPre hPre vsPre m :=
  ⟨hfr, hb, hlen, hunw, rfl, rfl, rfl, rfl, rfl, hcore, hpre_cl, rfl, hte_k,
    fun _ _ _ => rfl, fun _ => rfl, hm⟩

private theorem sc_bt0_step {F0 : CNF Nat} {F_cur : List (List Nat)} {dst : Nat}
    {h0 hPre : FullHdr} {vs0 vsPre : ArrVals} {R : Mem 64 → Prop} {hp : BitVec 64}
    (hfr : CollectSweepHdrFrame h0 hPre) (hb : DenseHdrBounds hPre)
    (hlen : ArrLensOk hPre collectSweepClauseArrs vsPre)
    (hunw : ∀ a, a ∉ collectSweepClauseArrs → vsPre a = vs0 a)
    (hcore : SweepClauseCoreInv F0 F_cur dst hPre vsPre)
    (h0_cl : h0.cur_level = 0#64 → False)
    {ta' ba' hl' unass' qsi' qss' te' prop' : BitVec 64}
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    {m' : Mem 64}
    (hbt : BacktrackPost hPre vsPre.values vsPre.phases_target vsPre.phases_best
      vsPre.level vsPre.reason vsPre.trail vsPre.trail_pos vsPre.frame_trail vsPre.heap vsPre.pos
      0#64 hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps')
    (hm' : (Eq ((backtrackHdrSet hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64).At hp) ⋆
      ArrSet (backtrackHdrSet hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64)
        collectSweepClauseArrs
        (((((((((vsPre.set .values vals').set .phases_target ptgt').set .phases_best pbst').set
          .level lvl').set .reason rsns').set .trail trl').set .trail_pos tpos').set
          .heap hp').set .pos ps') ⋆ R) m') :
    ScBt0Ok F0 F_cur dst h0 vs0 R hp hPre vsPre
      (backtrackHdrSet hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64)
      (((((((((vsPre.set .values vals').set .phases_target ptgt').set .phases_best pbst').set
        .level lvl').set .reason rsns').set .trail trl').set .trail_pos tpos').set
        .heap hp').set .pos ps') m' := by
  let h' := backtrackHdrSet hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64
  let vs' := ((((((((vsPre.set .values vals').set .phases_target ptgt').set .phases_best pbst').set
    .level lvl').set .reason rsns').set .trail trl').set .trail_pos tpos').set
    .heap hp').set .pos ps'
  have hfr' := collectSweepHdrFrame_trans hfr
    (collectSweepHdrFrame_backtrack hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64)
  have hbt0 := hbt
  obtain ⟨hpt, hpb, hva, hlv, hrs, htrl, htp, hhp, hps, hte_le, hpr_le, _, _, _, _, _, hbt_all⟩ :=
    hbt
  obtain ⟨_, _, _, hvals_fn, _, _⟩ := hbt_all hcore.trail_inv
  have hb' : DenseHdrBounds h' :=
    { hb with
      max_vars_lt := by cases hPre; exact hb.max_vars_lt
      arena_cap_lt := by cases hPre; exact hb.arena_cap_lt
      wcap_lt := by cases hPre; exact hb.wcap_lt
      cur_vars_le := by cases hPre; exact hb.cur_vars_le
      arena_len_le := by cases hPre; exact hb.arena_len_le
      wlen_le := by cases hPre; exact hb.wlen_le
      trail_end_le := by
        change te'.toNat ≤ hPre.cur_vars.toNat
        have := hb.trail_end_le; omega
      propagated_le := by change prop'.toNat ≤ te'.toNat; exact hpr_le }
  have hlen' : ArrLensOk h' collectSweepClauseArrs vs' :=
    arrLensOk_sweep_of_backtrack hlen hva hpt hpb hlv hrs htrl htp hhp hps (by cases hPre; rfl)
  refine ⟨hfr', hb', hlen', fun a ha => ?_, rfl, rfl, rfl, rfl, by cases hPre; rfl,
    sweepClauseCoreInv_of_backtrack0 hcore hbt0, by cases hPre; rfl, by cases hPre; rfl,
    fun h => absurd h h0_cl, fun l hl hl0 => ?_, fun h => absurd h h0_cl, hm'⟩
  · have hm : a ∉ collectBacktrackArrs := fun hm => ha (collectBacktrackArrs_sub_sweepClause hm)
    have heq : vs' a = vsPre a := by
      cases a <;> first | rfl | exact absurd (by decide) hm
    exact heq.trans (hunw a ha)
  · rw [← hfr.cur_vars] at hl
    have hvf := hvals_fn l hl
    have hva' : vs'.values = vals' := rfl
    rw [hva']; simpa [hl0] using hvf

private theorem sc_watchSliceLtOk_ar_congr {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar ar' wstk : List (BitVec 32)} {lit p rem : Nat}
    (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    WatchSliceLtOk keep F_cur cv al ar' wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih
  | large hp hp1 hf hlt8 hlt' href _ ih =>
    exact .large hp hp1 hf hlt8 hlt' (by rw [hrefs]; exact href) ih

private theorem sc_q_sat_early {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hcore : SweepClauseCoreInv F0 F_cur dst.toNat h vs)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    (hrsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
      ∃ j < old_sz.toNat,
        let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
        lit.toNat / 2 < h.cur_vars.toNat ∧
        (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
        vs.values[lit.toNat]?.getD 0#8 = 1#8)
    {new_sz : Nat} (hnz : new_sz ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?)
    {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q (0xFFFFFFFF#64, ()) mL := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac_lt
  have hsz_lt : old_sz.toNat < 2 ^ 29 := by omega
  have har_len : vs.arena.length = h.arena_cap.toNat :=
    col_arrLensOk_get hlen (a := .arena) (by decide)
  have hrefs : arenaClauseRefs arL dst.toNat = arenaClauseRefs vs.arena dst.toNat :=
    arenaClauseRefs_congr fun r hr =>
      let hwf := hcore.arena.refs_wf r hr
      arenaNextOff_congr_block (hout r (Or.inl (by omega))) (hout (r + 2) (Or.inl (by omega)))
        fun k hk1 hk2 => hout k (Or.inl (by
          have : k < dst.toNat := Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1; omega))
  have hcore' := sweepClauseCoreInv_with_ar_watch (vs' := vs.set .arena arL) hcore (by omega)
    har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore.watch_layout
    (fun l hl => sc_watchSliceLtOk_ar_congr hrefs (hcore.watch_slices l hl))
  refine hQ 0xFFFFFFFF#64 h (vs.set .arena arL) mL (collectSweepHdrFrame_refl h) hb
    (arrLensOk_sweep_set_arena hlen harL)
    (fun a ha => by
      have hne : a ≠ .arena := fun e => ha (by rw [e]; decide)
      exact ArrVals.get_set_ne vs hne arL)
    (fun k hk => hout k (hk.elim Or.inl fun h1 => Or.inr (by omega)))
    hcore' (Nat.le_refl _) (fun _ => ?_) (fun _ => Nat.le_refl _)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h0 => absurd h0 (by decide))
    (fun h0 => absurd h0 (by decide)) (fun _ => rfl) (fun h0 => absurd h0 (by decide))
    (fun _ _ _ _ => rfl) (fun h0 => absurd h0 (by decide))
    (fun ⟨_, hle⟩ => by
      change (0xFFFFFFFF#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
      rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 from rfl] at hle; omega)
    (fun _ _ => rfl) hmL
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide,
    fun _ => Or.inl ⟨rfl, hrsn⟩⟩

private theorem sc_q_unsat {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hds : dst.toNat ≤ src.toNat)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    {h' : FullHdr} {vs' : ArrVals} {m' : Mem 64}
    (hfr : CollectSweepHdrFrame h h') (hb' : DenseHdrBounds h')
    (hlen' : ArrLensOk h' collectSweepClauseArrs vs')
    (hunw : ∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a)
    (hout : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs'.arena[i]? = vs.arena[i]?)
    (hcore' : SweepClauseCoreInv F0 F_cur dst.toNat h' vs')
    (hcl0 : h'.cur_level = 0#64) (hoom : h'.oom = h.oom)
    (hte : h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat)
    (hval_mono : h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?)
    (hunsat : F0.Unsat) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m') :
    Q (0xFFFFFFFE#64, ()) m' := by
  have hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat := by
    rw [hcl0, show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.zero_le _
  refine hQ 0xFFFFFFFE#64 h' vs' m' hfr hb' hlen' hunw hout hcore' hcl_le
    (fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (by decide)) hte
    (Or.inl rfl) (fun _ => ⟨hcl0, hunsat⟩) (fun h0 => absurd h0 (by decide))
    (fun _ => hoom) (fun h0 => absurd h0 (by decide)) hval_mono (fun h0 => absurd h0 (by decide))
    (fun ⟨_, hle⟩ => by
      change (0xFFFFFFFE#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
      have hal_le := hb.arena_len_le; have hac_lt := hb.arena_cap_lt
      have : dimacsBound = 2 ^ 28 := rfl
      rw [show (0xFFFFFFFE#64 : BitVec 64).toNat = 4294967294 from rfl] at hle; omega)
    (fun _ _ => by rw [hwv, hws]) hm'

private theorem sc_q_sat_unit {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    {h' : FullHdr} {vs' : ArrVals} {m' : Mem 64}
    (hfr : CollectSweepHdrFrame h h') (hb' : DenseHdrBounds h')
    (hlen' : ArrLensOk h' collectSweepClauseArrs vs')
    (hunw : ∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a)
    (hout : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs'.arena[i]? = vs.arena[i]?)
    (hcore' : SweepClauseCoreInv F0 F_cur dst.toNat h' vs')
    (hcl0 : h'.cur_level = 0#64) (hoom : h'.oom = h.oom)
    (hte : h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat)
    (hval_mono : h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m') :
    Q (0xFFFFFFFF#64, ()) m' := by
  have hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat := by
    rw [hcl0, show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.zero_le _
  refine hQ 0xFFFFFFFF#64 h' vs' m' hfr hb' hlen' hunw hout hcore' hcl_le
    (fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (by decide)) hte
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h0 => absurd h0 (by decide))
    (fun h0 => absurd h0 (by decide)) (fun _ => hoom) (fun h0 => absurd h0 (by decide))
    hval_mono (fun h0 => absurd h0 (by decide))
    (fun ⟨_, hle⟩ => by
      change (0xFFFFFFFF#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
      have hal_le := hb.arena_len_le; have hac_lt := hb.arena_cap_lt
      have : dimacsBound = 2 ^ 28 := rfl
      rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 from rfl] at hle; omega)
    (fun _ _ => by rw [hwv, hws]) hm'

private theorem sc_q_keep {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hcore : SweepClauseCoreInv F0 F_cur dst.toNat h vs)
    (horig : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)))
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    {new_sz : Nat} (hnz3 : 3 ≤ new_sz) (hnz_le : new_sz ≤ old_sz.toNat)
    {arL : List (BitVec 32)} (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?)
    (hlits : ∀ j < new_sz, (arL[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hsub : List.Sublist (((arL.drop (dst.toNat + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ ((arL.drop (dst.toNat + 3)).take new_sz).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8))
    {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q ((BitVec.ofNat 32 new_sz).setWidth 64, ()) mL := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := Nat.lt_of_le_of_lt hal_le hac_lt
  have har_len : vs.arena.length = h.arena_cap.toNat :=
    col_arrLensOk_get hlen (a := .arena) (by decide)
  have hnz32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_le old_sz.isLt
  have hsw : ((BitVec.ofNat 32 new_sz).setWidth 64).toNat = new_sz := by
    rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnz32]
  have hrefs : arenaClauseRefs arL dst.toNat = arenaClauseRefs vs.arena dst.toNat :=
    arenaClauseRefs_congr fun r hr =>
      let hwf := hcore.arena.refs_wf r hr
      arenaNextOff_congr_block (hout r (Or.inl (by omega))) (hout (r + 2) (Or.inl (by omega)))
        fun k hk1 hk2 => hout k (Or.inl (by
          have : k < dst.toNat := Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1; omega))
  have hcore' := sweepClauseCoreInv_with_ar_watch (vs' := vs.set .arena arL) hcore (by omega)
    har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore.watch_layout
    (fun l hl => sc_watchSliceLtOk_ar_congr hrefs (hcore.watch_slices l hl))
  have hent := sc_entails_of_filter_core hcore horig hdrop
  refine hQ ((BitVec.ofNat 32 new_sz).setWidth 64) h (vs.set .arena arL) mL
    (collectSweepHdrFrame_refl h) hb (arrLensOk_sweep_set_arena hlen harL)
    (fun a ha => by
      have hne : a ≠ .arena := fun e => ha (by rw [e]; decide)
      exact ArrVals.get_set_ne vs hne arL)
    (fun k hk => hout k (hk.elim Or.inl fun h1 => Or.inr (by omega)))
    hcore' (Nat.le_refl _) (fun _ => ?_) (fun _ => Nat.le_refl _)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hsw]; exact hnz3, by rw [hsw]; exact hnz_le⟩))))
    (fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                  change new_sz = 4294967294 at ht; omega)
    (fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                  change new_sz = 4294967293 at ht; omega)
    (fun _ => rfl)
    (fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                  change new_sz = 1 at ht; omega)
    (fun _ _ _ _ => rfl)
    (fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                  change new_sz = 1 at ht; omega)
    (fun _ => by
      rw [hsw]
      exact ⟨rfl, fun _ ha => ArrVals.get_set_ne vs ha arL, hlits, hsub, hdrop, hent⟩)
    (fun _ _ => rfl) hmL
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                 change new_sz = 1 at ht; omega,
    fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                 change new_sz = 4294967294 at ht; omega,
    fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                 change new_sz = 4294967293 at ht; omega,
    fun h0 => by have ht := congrArg BitVec.toNat h0; rw [hsw] at ht
                 change new_sz = 4294967295 at ht; omega⟩

private theorem sc_q_assign0 {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hdm : h.dense_mode = 0#64)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    {hBt : FullHdr} {vsBt : ArrVals}
    (hfr_bt : CollectSweepHdrFrame h hBt) (hb_bt : DenseHdrBounds hBt)
    (hlen_bt : ArrLensOk hBt collectSweepClauseArrs vsBt)
    (hunw_bt : ∀ a, a ∉ collectSweepClauseArrs → vsBt a = vs a)
    (hout_bt : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsBt.arena[i]? = vs.arena[i]?)
    (hcore_bt : SweepClauseCoreInv F0 F_cur dst.toNat hBt vsBt)
    (hcl0_bt : hBt.cur_level = 0#64) (hoom_bt : hBt.oom = h.oom)
    (hte_bt : h.cur_level = 0#64 → h.trail_end.toNat ≤ hBt.trail_end.toNat)
    (hval_eq0 : h.cur_level = 0#64 → vsBt.values = vs.values)
    {ulit : BitVec 32} (hulit_lt : ulit.toNat < 2 * hBt.cur_vars.toNat)
    (hval0 : vsBt.values[ulit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [ulit.toNat]))
    {unass' qsi' qss' qf' ql' hl' : BitVec 64}
    {fl' qp' qn' hp' ps' : List (BitVec 32)}
    (hfl : fl'.length = hBt.max_vars.toNat) (hqp : qp'.length = hBt.max_vars.toNat)
    (hqn : qn'.length = hBt.max_vars.toNat) (hhp : hp'.length = hBt.max_vars.toNat)
    (hps : ps'.length = hBt.max_vars.toNat)
    (hwv_bt : vsBt.watch_vec = vs.watch_vec) (hws_bt : vsBt.watch_stk = vs.watch_stk)
    {m' : Mem 64}
    (hm' :
      let v := ulit.toNat / 2
      let h' := assignHdrLvl0Set hBt unass' qsi' qss' qf' ql' hl'
      let vals' := (vsBt.values.set ulit.toNat 1#8).set (ulit.toNat ^^^ 1) 0xFF#8
      let ph' :=
        if hBt.probing = 0#64 then
          vsBt.phases.set v (if (ulit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
        else vsBt.phases
      let vs' := (((((((((((vsBt.set .values vals').set .phases ph').set .flags fl').set
        .level (vsBt.level.set v 0#32)).set .reason (vsBt.reason.set v 0xFFFFFFFF#32)).set
        .trail (vsBt.trail.set hBt.trail_end.toNat ulit)).set
        .trail_pos (vsBt.trail_pos.set v (BitVec.ofNat 32 hBt.trail_end.toNat))).set
        .q_prev qp').set .q_next qn').set .heap hp').set .pos ps')
      (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m') :
    Q (1#64, ()) m' := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have hdst_le : dst.toNat ≤ hBt.arena_cap.toNat := by
    have ha1 : hBt.arena_len.toNat = h.arena_len.toNat := congrArg BitVec.toNat hfr_bt.arena_len
    have ha2 := hb_bt.arena_len_le; omega
  have hdst_lt : dst.toNat < 2 ^ 64 := by
    have := hb_bt.arena_cap_lt; unfold dimacsBound at *; omega
  let v := ulit.toNat / 2
  let ph' :=
    if hBt.probing = 0#64 then
      vsBt.phases.set v (if (ulit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
    else vsBt.phases
  have hph_len : ph'.length = hBt.max_vars.toNat := by
    have hpl : vsBt.phases.length = hBt.max_vars.toNat :=
      col_arrLensOk_get hlen_bt (a := .phases) (by decide)
    dsimp only [ph']; split
    · rw [List.length_set, hpl]
    · exact hpl
  have hdm_bt : hBt.dense_mode = 0#64 := hfr_bt.dense_mode.trans hdm
  obtain ⟨hb', hlen', hcore'⟩ := sweepClauseCoreInv_assignLvl0 hb_bt hlen_bt hcore_bt
    hcl0_bt hdm_bt hdst_le hdst_lt hulit_lt hval0 hent hfl hqp hqn hhp hps hph_len
    unass' qsi' qss' qf' ql' hl'
  let h' := assignHdrLvl0Set hBt unass' qsi' qss' qf' ql' hl'
  let vs' := (((((((((((vsBt.set .values ((vsBt.values.set ulit.toNat 1#8).set
    (ulit.toNat ^^^ 1) 0xFF#8)).set .phases ph').set .flags fl').set
    .level (vsBt.level.set v 0#32)).set .reason (vsBt.reason.set v 0xFFFFFFFF#32)).set
    .trail (vsBt.trail.set hBt.trail_end.toNat ulit)).set
    .trail_pos (vsBt.trail_pos.set v (BitVec.ofNat 32 hBt.trail_end.toNat))).set
    .q_prev qp').set .q_next qn').set .heap hp').set .pos ps')
  have hfr' := collectSweepHdrFrame_trans hfr_bt
    (collectSweepHdrFrame_assignLvl0 hBt unass' qsi' qss' qf' ql' hl')
  have hcl' : h'.cur_level = 0#64 := by cases hBt; exact hcl0_bt
  have hoom' : h'.oom = h.oom := by
    have : h'.oom = hBt.oom := by cases hBt; rfl
    exact this.trans hoom_bt
  have hte_inc : hBt.trail_end.toNat < h'.trail_end.toNat := by
    have hte_lt : hBt.trail_end.toNat < hBt.cur_vars.toNat := by
      have htl : vsBt.trail.length = hBt.max_vars.toNat :=
        col_arrLensOk_get hlen_bt (a := .trail) (by decide)
      have h0 := sweepClauseCoreInv_to_level0 hcore_bt hcl0_bt hdm_bt hdst_lt (by
        have := hb_bt.trail_end_le; have := hb_bt.cur_vars_le; omega)
      exact level0WitnessInv_trail_end_lt_of_unassigned
        (h := hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)) h0
        (by cases hBt; exact hulit_lt) hval0
    have hmv := hb_bt.max_vars_lt; have hcv := hb_bt.cur_vars_le
    unfold dimacsBound at hmv
    change hBt.trail_end.toNat < (hBt.trail_end + 1#64).toNat
    bv_omega
  have hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat := by
    rw [hcl', show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.zero_le _
  have hvl : vsBt.values.length = 2 * hBt.max_vars.toNat :=
    col_arrLensOk_get hlen_bt (a := .values) (by decide)
  have hcv_le := hb_bt.cur_vars_le
  have hm_vm := sc_assign0_vals_mono hcore_bt.trail_inv (by omega : ulit.toNat < vsBt.values.length)
    hulit_lt hval0 hval_eq0
  refine hQ 1#64 h' vs' m' hfr' hb' hlen' (fun a ha => ?_) hout_bt hcore' hcl_le
    (fun hp0 => by rw [hcl'] at hp0; exact absurd hp0 (by decide))
    (fun h0 => Nat.le_of_lt (Nat.lt_of_le_of_lt (hte_bt h0) hte_inc))
    (Or.inr (Or.inr (Or.inl rfl))) (fun h0 => absurd h0 (by decide))
    (fun h0 => absurd h0 (by decide)) (fun _ => hoom')
    (fun _ => ⟨hcl', fun h0 => Nat.lt_of_le_of_lt (hte_bt h0) hte_inc⟩)
    hm_vm.1 (fun _ => by cases hBt; exact hm_vm.2)
    (fun ⟨_, hle⟩ => by change (1#64 : BitVec 64).toNat ≤ _ at hle; contradiction)
    (fun _ _ => by
      rw [show vs'.watch_vec = vsBt.watch_vec from rfl,
        show vs'.watch_stk = vsBt.watch_stk from rfl, hwv_bt, hws_bt]) hm'
  have hm : a ∉ collectAssignLvl0Arrs := fun hm => ha (collectAssignLvl0Arrs_sub_sweepClause hm)
  have heq : vs' a = vsBt a := by
    simp only [collectAssignLvl0Arrs, collectAssignArrs] at hm
    cases a <;> first | rfl | exact absurd (by decide) hm
  exact heq.trans (hunw_bt a ha)

private theorem sc_q_bin_oom {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hds : dst.toNat ≤ src.toNat)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    {hBt : FullHdr} {vsBt : ArrVals}
    (hfr_bt : CollectSweepHdrFrame h hBt) (hb_bt : DenseHdrBounds hBt)
    (hlen_bt : ArrLensOk hBt collectSweepClauseArrs vsBt)
    (hunw_bt : ∀ a, a ∉ collectSweepClauseArrs → vsBt a = vs a)
    (hout_bt : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsBt.arena[i]? = vs.arena[i]?)
    (hcore_bt : SweepClauseCoreInv F0 F_cur dst.toNat hBt vsBt)
    (hcl0_bt : hBt.cur_level = 0#64)
    (hte_bt : h.cur_level = 0#64 → h.trail_end.toNat ≤ hBt.trail_end.toNat)
    (hval_mono : h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 ≠ 0#8 → vsBt.values[l]? = vs.values[l]?)
    (hwlp : ∀ l < 2 * hBt.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsBt.watch_stk (watchOff vsBt.watch_vec l)
        (watchSize vsBt.watch_vec l) =
      Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l))
    {m' : Mem 64}
    (hm' : (Eq ((hBt.set_oom 1#64).At hp) ⋆
      ArrSet (hBt.set_oom 1#64) collectSweepClauseArrs vsBt ⋆ R) m') :
    Q (0xFFFFFFFD#64, ()) m' := by
  let h' := hBt.set_oom 1#64
  have hfr' := collectSweepHdrFrame_trans hfr_bt (collectSweepHdrFrame_set_oom hBt 1#64)
  have hb' := denseHdrBounds_set_oom hb_bt 1#64
  have hlen' : ArrLensOk h' collectSweepClauseArrs vsBt :=
    col_arrLensOk_congr_hdr (by cases hBt; rfl) hlen_bt
  have har_len_bt : vsBt.arena.length = hBt.arena_cap.toNat :=
    col_arrLensOk_get hlen_bt (a := .arena) (by decide)
  have hcore' : SweepClauseCoreInv F0 F_cur dst.toNat h' vsBt :=
    sweepClauseCoreInv_with_ar_watch hcore_bt
      (by
        have ha1 : hBt.arena_len.toNat = h.arena_len.toNat := congrArg BitVec.toNat hfr_bt.arena_len
        have ha2 := hb_bt.arena_len_le; omega)
      har_len_bt har_len_bt (fun _ _ => rfl)
      (by cases hBt; rfl) (by cases hBt; rfl) (by cases hBt; rfl) (by cases hBt; rfl)
      rfl rfl rfl rfl rfl rfl
      (by have hcv : h'.cur_vars = hBt.cur_vars := by cases hBt; rfl
          have hwl : h'.wlen = hBt.wlen := by cases hBt; rfl
          rw [hcv, hwl]; exact hcore_bt.watch_layout)
      (by have hcv : h'.cur_vars = hBt.cur_vars := by cases hBt; rfl
          rw [hcv]; exact hcore_bt.watch_slices)
  have hcl' : h'.cur_level = 0#64 := by cases hBt; exact hcl0_bt
  have hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat := by
    rw [hcl', show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.zero_le _
  refine hQ 0xFFFFFFFD#64 h' vsBt m' hfr' hb' hlen' hunw_bt hout_bt hcore' hcl_le
    (fun hp0 => by rw [hcl'] at hp0; exact absurd hp0 (by decide))
    (fun h0 => by have : h'.trail_end = hBt.trail_end := by cases hBt; rfl
                  rw [this]; exact hte_bt h0)
    (Or.inr (Or.inl rfl)) (fun h0 => absurd h0 (by decide))
    (fun _ => ⟨hcl', by cases hBt; rfl⟩) (fun hne => absurd rfl hne)
    (fun h0 => absurd h0 (by decide)) hval_mono (fun h0 => absurd h0 (by decide))
    (fun ⟨_, hle⟩ => by
      change (0xFFFFFFFD#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
      have hal_le := hb.arena_len_le; have hac_lt := hb.arena_cap_lt
      have : dimacsBound = 2 ^ 28 := rfl
      rw [show (0xFFFFFFFD#64 : BitVec 64).toNat = 4294967293 from rfl] at hle; omega)
    (fun l hl => by
      have hcv : h'.cur_vars = hBt.cur_vars := by cases hBt; rfl
      rw [hcv] at hl; exact hwlp l hl)
    hm'

private abbrev scBinRsn (ar0 : List (BitVec 32)) (src : BitVec 64) (cv : Nat)
    (rsns0 : List (BitVec 32)) (l0 l1 : BitVec 32) : List (BitVec 32) :=
  if (ar0[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then rsns0
  else if l0.toNat / 2 < cv ∧ (rsns0[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
    rsns0.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
  else if l1.toNat / 2 < cv ∧ (rsns0[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
    rsns0.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
  else rsns0

private theorem sc_fold_bin_rsn_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {dst : Nat} {h : FullHdr} {vs : ArrVals} {src : BitVec 64} {old_sz : BitVec 32}
    {l0 l1 : BitVec 32}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hcore : SweepClauseCoreInv F0 F_cur dst h vs)
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat) :
    let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
    rsnsBin.length = h.max_vars.toNat ∧
    SweepClauseCoreInv F0 F_cur dst h (vs.set .reason rsnsBin) := by
  intro rsnsBin
  have hmv := hb.max_vars_lt; have hac := hb.arena_cap_lt; have hal := hb.arena_len_le
  have hcv := hb.cur_vars_le
  have hrs : vs.reason.length = h.max_vars.toNat :=
    col_arrLensOk_get hlen (a := .reason) (by decide)
  have hlv : vs.level.length = h.max_vars.toNat := col_arrLensOk_get hlen (a := .level) (by decide)
  have hva : vs.values.length = 2 * h.max_vars.toNat :=
    col_arrLensOk_get hlen (a := .values) (by decide)
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hsrc_ne_ff : src.toNat ≠ (0xFFFFFFFF#32 : BitVec 32).toNat := by
    rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl]; omega
  have hself : vs.set .reason vs.reason = vs := by cases vs; rfl
  dsimp only [rsnsBin, scBinRsn]
  split
  · exact ⟨hrs, by rw [hself]; exact hcore⟩
  · split
    · next h0 =>
      have hv0 : l0.toNat / 2 < vs.reason.length := by omega
      have hb0 := sc_bv32_bin_watch_props (l := l1) (by unfold dimacsBound at hmv; omega)
      have hlvl_nz : ¬ (0 = (vs.level[l0.toNat / 2]?.getD 0#32).toNat ∧
          (vs.values[2 * (l0.toNat / 2)]?.getD 0#8 = 1#8 ∨
           vs.values[2 * (l0.toNat / 2) + 1]?.getD 0#8 = 1#8)) := by
        rintro ⟨hz, h1 | h1⟩
        · have hr := hcore.vals_level0_rsn_none (2 * (l0.toNat / 2)) (by omega) h1
            (by simpa [show (2 * (l0.toNat / 2)) / 2 = l0.toNat / 2 by omega] using hz.symm)
          rw [show (2 * (l0.toNat / 2)) / 2 = l0.toNat / 2 by omega] at hr
          rw [hr] at h0; exact hsrc_ne_ff h0.2.symm
        · have hr := hcore.vals_level0_rsn_none (2 * (l0.toNat / 2) + 1) (by omega) h1
            (by simpa [show (2 * (l0.toNat / 2) + 1) / 2 = l0.toNat / 2 by omega] using hz.symm)
          rw [show (2 * (l0.toNat / 2) + 1) / 2 = l0.toNat / 2 by omega] at hr
          rw [hr] at h0; exact hsrc_ne_ff h0.2.symm
      exact ⟨by rw [List.length_set, hrs],
        sweepClauseCoreInv_fold_bin_rsn hcore hv0 hb0.2.1 hlvl_nz⟩
    · split
      · next h1 =>
        have hv1 : l1.toNat / 2 < vs.reason.length := by omega
        have hb1 := sc_bv32_bin_watch_props (l := l0) (by unfold dimacsBound at hmv; omega)
        have hlvl_nz : ¬ (0 = (vs.level[l1.toNat / 2]?.getD 0#32).toNat ∧
            (vs.values[2 * (l1.toNat / 2)]?.getD 0#8 = 1#8 ∨
             vs.values[2 * (l1.toNat / 2) + 1]?.getD 0#8 = 1#8)) := by
          rintro ⟨hz, h2 | h2⟩
          · have hr := hcore.vals_level0_rsn_none (2 * (l1.toNat / 2)) (by omega) h2
              (by simpa [show (2 * (l1.toNat / 2)) / 2 = l1.toNat / 2 by omega] using hz.symm)
            rw [show (2 * (l1.toNat / 2)) / 2 = l1.toNat / 2 by omega] at hr
            rw [hr] at h1; exact hsrc_ne_ff h1.2.symm
          · have hr := hcore.vals_level0_rsn_none (2 * (l1.toNat / 2) + 1) (by omega) h2
              (by simpa [show (2 * (l1.toNat / 2) + 1) / 2 = l1.toNat / 2 by omega] using hz.symm)
            rw [show (2 * (l1.toNat / 2) + 1) / 2 = l1.toNat / 2 by omega] at hr
            rw [hr] at h1; exact hsrc_ne_ff h1.2.symm
        exact ⟨by rw [List.length_set, hrs],
          sweepClauseCoreInv_fold_bin_rsn hcore hv1 hb1.2.1 hlvl_nz⟩
      · exact ⟨hrs, by rw [hself]; exact hcore⟩

private theorem sc_q_bin_ok {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    (hnz2 : 2 ≤ old_sz.toNat) {arL rsnsBin : List (BitVec 32)}
    (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + 2 ≤ k → arL[k]? = vs.arena[k]?)
    (hcoreBin : SweepClauseCoreInv F0 F_cur dst.toNat h ((vs.set .arena arL).set .reason rsnsBin))
    (hl0_lt : (arL[dst.toNat + 3]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hl1_lt : (arL[dst.toNat + 4]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hsub01 : List.Sublist
      [(arL[dst.toNat + 3]?.getD 0#32).toNat, (arL[dst.toNat + 4]?.getD 0#32).toNat]
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
    (hmem0 : (arL[dst.toNat + 3]?.getD 0#32).toNat ∈
      ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)
    (hmem1 : (arL[dst.toNat + 4]?.getD 0#32).toNat ∈
      ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)
    (hdrop : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l = (arL[dst.toNat + 3]?.getD 0#32).toNat ∨ l = (arL[dst.toNat + 4]?.getD 0#32).toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8))
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(arL[dst.toNat + 3]?.getD 0#32).toNat, (arL[dst.toNat + 4]?.getD 0#32).toNat]))
    (hrsn_eq : rsnsBin = scBinRsn vs.arena src h.cur_vars.toNat vs.reason
      (arL[dst.toNat + 3]?.getD 0#32) (arL[dst.toNat + 4]?.getD 0#32))
    {wlen' wu' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hwb : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hlay' : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hsl' : ∀ l < 2 * h.cur_vars.toNat,
      WatchSliceLtOk dst.toNat F_cur h.cur_vars.toNat dst.toNat arL wstk' l
        (watchOff wvec' l) (watchSize wvec' l))
    (hlen' : ArrLensOk (pushWatchHdr h wlen' wu') collectSweepClauseArrs
      (((((vs.set .arena arL).set .reason rsnsBin).set .watch_vec wvec').set
        .watch_stk wstk').set .wsort wsort'))
    (hwlp : ∀ l < 2 * h.cur_vars.toNat,
      Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
      Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l))
    {mL : Mem 64}
    (hmL : (Eq (((pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64)).At hp) ⋆
      ArrSet ((pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64))
        collectSweepClauseArrs
        (((((vs.set .arena arL).set .reason rsnsBin).set .watch_vec wvec').set
          .watch_stk wstk').set .wsort wsort') ⋆ R) mL) :
    Q (0xFFFFFFFF#64, ()) mL := by
  let h' := (pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64)
  let vs' := ((((vs.set .arena arL).set .reason rsnsBin).set .watch_vec wvec').set
    .watch_stk wstk').set .wsort wsort'
  have hfr' := collectSweepHdrFrame_trans (collectSweepHdrFrame_pushWatch h wlen' wu')
    (collectSweepHdrFrame_set_num_binary _ (h.num_binary + 1#64))
  have hb' := denseHdrBounds_set_num_binary (denseHdrBounds_pushWatch hb hwb) (h.num_binary + 1#64)
  have hlen'' : ArrLensOk h' collectSweepClauseArrs vs' :=
    col_arrLensOk_congr_hdr (by cases h; rfl) hlen'
  have har_len : vs.arena.length = h.arena_cap.toNat :=
    col_arrLensOk_get hlen (a := .arena) (by decide)
  have hal_le := hb.arena_len_le
  have hcore' : SweepClauseCoreInv F0 F_cur dst.toNat h' vs' :=
    sweepClauseCoreInv_with_ar_watch hcoreBin (by omega) harL harL (fun _ _ => rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      rfl rfl rfl rfl rfl rfl
      (by have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
          have hwl : h'.wlen = wlen' := by cases h; rfl
          rw [hcv, hwl]; exact hlay')
      (by have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
          rw [hcv]; exact hsl')
  have hcl' : h'.cur_level = h.cur_level := by cases h; rfl
  have hte' : h'.trail_end = h.trail_end := by cases h; rfl
  have hunf' : h'.unflushed = h.unflushed := by cases h; rfl
  have hoom' : h'.oom = h.oom := by cases h; rfl
  refine hQ 0xFFFFFFFF#64 h' vs' mL hfr' hb' hlen'' (fun a ha => ?_)
    (fun k hk => hout k (hk.elim Or.inl fun h1 => Or.inr (by omega)))
    hcore' (by rw [hcl']; exact Nat.le_refl _) (fun _ => ?_)
    (fun _ => by rw [hte']; exact Nat.le_refl _)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h0 => absurd h0 (by decide))
    (fun h0 => absurd h0 (by decide)) (fun _ => hoom') (fun h0 => absurd h0 (by decide))
    (fun _ _ _ _ => rfl) (fun h0 => absurd h0 (by decide))
    (fun ⟨_, hle⟩ => by
      change (0xFFFFFFFF#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
      have hac_lt := hb.arena_cap_lt; have : dimacsBound = 2 ^ 28 := rfl
      rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 from rfl] at hle; omega)
    (fun l hl => by
      have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
      rw [hcv] at hl; exact hwlp l hl)
    hmL
  · have h1 : a ≠ .wsort := fun e => ha (e ▸ by decide)
    have h2 : a ≠ .watch_stk := fun e => ha (e ▸ by decide)
    have h3 : a ≠ .watch_vec := fun e => ha (e ▸ by decide)
    have h4 : a ≠ .reason := fun e => ha (e ▸ by decide)
    have h5 : a ≠ .arena := fun e => ha (e ▸ by decide)
    exact (ArrVals.get_set_ne _ h1 _).trans ((ArrVals.get_set_ne _ h2 _).trans
      ((ArrVals.get_set_ne _ h3 _).trans ((ArrVals.get_set_ne _ h4 _).trans
        (ArrVals.get_set_ne _ h5 _))))
  · refine ⟨hcl', rfl, rfl, rfl, rfl, rfl, hte', hunf',
      by decide, by decide, by decide, fun _ => ?_⟩
    right
    exact ⟨hl0_lt, hl1_lt, hsub01, hmem0, hmem1, hdrop, hent, hrsn_eq⟩

private theorem sc_bt0_body_wp (Γ : Env) (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hp : BitVec 64) (dst : Nat) (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost)
    (hfr : CollectSweepHdrFrame h0 hPre) (hb : DenseHdrBounds hPre)
    (hlen : ArrLensOk hPre collectSweepClauseArrs vsPre)
    (hunw : ∀ a, a ∉ collectSweepClauseArrs → vsPre a = vs0 a)
    (hcore : SweepClauseCoreInv F0 F_cur dst hPre vsPre)
    (hte_k : h0.cur_level = 0#64 → h0.trail_end.toNat ≤ hPre.trail_end.toNat)
    (hcl_eq : h0.cur_level = 0#64 → hPre.cur_level = 0#64)
    {mPre : Mem 64}
    (hmPre : (Eq (hPre.At hp) ⋆ ArrSet hPre collectSweepClauseArrs vsPre ⋆ R) mPre)
    (Js : Tup Val [] → Mem 64 → Prop)
    (hJs : ∀ mBt, (∃ hBt vsBt,
        ScBt0Ok F0 F_cur dst h0 vs0 R hp hPre vsPre hBt vsBt mBt) → Js PUnit.unit mBt) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 160, PUnit.unit) }
        fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
              args := (Arg.var ld, Arg.imm 0, PUnit.unit) }
            fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ =>
                Expr.jump Js (PUnit.unit : Tup (Arg Val) []))
              (Expr.jump Js (PUnit.unit : Tup (Arg Val) []))) mPre := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpos : 0 < hPre.cur_level.toNat := by
          have hc : BitVec.toNat 0#64 < hPre.cur_level.toNat := by assumption
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        have h0_cl : h0.cur_level = 0#64 → False := fun h0z => by
          rw [hcl_eq h0z] at hpos; revert hpos; decide
        sym =>
          fcall (backtrackSweepSpec_of_spec hBt)
          · ftactic =>
              rename_i m_bt hpost
              exact hJs m_bt ⟨_, _, sc_bt0_step hfr hb hlen hunw hcore h0_cl hpost (by framecalc)⟩
          · ftactic => exact sc_bt0_ok_req hb hlen hcore.cur_level_le
    · ftactic =>
        have hcl0 : hPre.cur_level = 0#64 := by
          have hc : ¬ BitVec.toNat 0#64 < hPre.cur_level.toNat := by assumption
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          exact BitVec.eq_of_toNat_eq (by omega)
        exact ⟨hPre, vsPre, sc_bt0_self hfr hb hlen hunw hcore hcl0 hte_k hmPre⟩

private abbrev scBt0OomGroup (hp : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group
    (fun _ =>
      Blocks.cons (ts := [])
        (fun (_ : Tup Val []) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 760, PUnit.unit) }
            fun p => Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
              (Expr.ret (Arg.imm 4294967293, PUnit.unit)))
        Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var hp, Arg.imm 160, PUnit.unit) }
      fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
            args := (Arg.var ld, Arg.imm 0, PUnit.unit) }
          fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
              (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ =>
              Expr.jump Js.fst (PUnit.unit : Tup (Arg Val) []))
            (Expr.jump Js.fst (PUnit.unit : Tup (Arg Val) []))

private theorem sc_bt0_oom_group_wp (Γ : Env) (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hp src dst : BitVec 64) (old_sz : BitVec 32)
    (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost)
    (hb0 : DenseHdrBounds h0) (hds : dst.toNat ≤ src.toNat)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hQ : ScPost h0 F0 F_cur vs0 R hp src dst old_sz Q)
    (hfr : CollectSweepHdrFrame h0 hPre) (hb : DenseHdrBounds hPre)
    (hlen : ArrLensOk hPre collectSweepClauseArrs vsPre)
    (hunw : ∀ a, a ∉ collectSweepClauseArrs → vsPre a = vs0 a)
    (hout : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsPre.arena[i]? = vs0.arena[i]?)
    (hcore : SweepClauseCoreInv F0 F_cur dst.toNat hPre vsPre)
    (hte_k : h0.cur_level = 0#64 → h0.trail_end.toNat ≤ hPre.trail_end.toNat)
    (hcl_eq : h0.cur_level = 0#64 → hPre.cur_level = 0#64)
    (hval_eq0 : h0.cur_level = 0#64 → vsPre.values = vs0.values)
    (hwlp : ∀ l < 2 * hPre.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsPre.watch_stk (watchOff vsPre.watch_vec l)
        (watchSize vsPre.watch_vec l) =
      Arena.arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
        (watchSize vs0.watch_vec l))
    {mPre : Mem 64}
    (hm : (Eq (hPre.At hp) ⋆ ArrSet hPre collectSweepClauseArrs vsPre ⋆ R) mPre) :
    wp Γ Q X (scBt0OomGroup hp) mPre := by
  dsimp only [scBt0OomGroup]
  refine wp_join0 (fun mBt => ∃ hBt vsBt,
      ScBt0Ok F0 F_cur dst.toNat h0 vs0 R hp hPre vsPre hBt vsBt mBt) ?_ ?_
  · rintro Js mBt ⟨hBt, vsBt, hok⟩
    rw [Blocks.get_here]
    have hmBt := hok.mem
    sym =>
      fsteps
      ftactic =>
        rename_i m_oom hm_oom
        clear hmBt
        have hc : hBt.CfgEq (hBt.set_oom 1#64) := by cases hBt; rfl
        have hm_oom' : (Eq ((hBt.set_oom 1#64).At hp) ⋆
            ArrSet (hBt.set_oom 1#64) collectSweepClauseArrs vsBt ⋆ R) m_oom := by
          rw [← ArrSet.congr_hdr hc (as := collectSweepClauseArrs) (vs := vsBt)]
          framecalc using hm_oom
        exact sc_q_bin_oom hb0 hds hsro hQ hok.frame hok.bounds hok.lens hok.unw
          (fun i hi => by rw [hok.arena_eq]; exact hout i hi) hok.core hok.cl0
          hok.te_keep (fun h0 l _ _ => by rw [hok.val_eq0 h0, hval_eq0 h0]) (fun l hl => by
            rw [hok.frame.cur_vars, ← hfr.cur_vars] at hl
            rw [hok.wvec_eq, hok.wstk_eq]
            exact hwlp l hl) hm_oom'
  · intro Js hJs
    exact sc_bt0_body_wp Γ hBt hp dst.toNat h0 hPre F0 F_cur vs0 vsPre R Q X
      hfr hb hlen hunw hcore hte_k hcl_eq hm Js hJs

private theorem sc_wlp_push_bin {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wvec0 wstk0 wvec1 wstk1 : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hs0 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk0 l (watchOff wvec0 l) (watchSize wvec0 l))
    (hlit : lit < 2 * cv) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hsz1 : watchSize wvec1 lit = watchSize wvec0 lit + 1)
    (hpre1 : ∀ k < watchSize wvec0 lit,
      wstk1[watchOff wvec1 lit + k]? = wstk0[watchOff wvec0 lit + k]?)
    (hw0 : wstk1[watchOff wvec1 lit + watchSize wvec0 lit]? = some w0)
    (hoth : ∀ l < 2 * cv, l ≠ lit →
      watchSize wvec1 l = watchSize wvec0 l ∧
      ∀ k < watchSize wvec0 l,
        wstk1[watchOff wvec1 l + k]? = wstk0[watchOff wvec0 l + k]?) :
    ∀ l < 2 * cv,
      Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l) =
      Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 l) (watchSize wvec0 l) := fun l hl => by
  by_cases he : l = lit
  · subst he; rw [hsz1]
    exact fb_wlp_append_bin hpre1 (hs0 l hl) hw0 hbin
  · have h := hoth l hl he
    rw [h.1]
    exact fb_wlp_congr h.2

private theorem sc_pop_watch_restore_core {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wvec0 wstk0 wvec1 wstk1 wvec2 wstk2 wvec3 wstk3 : List (BitVec 32)} {l0 l1 : Nat}
    (hs0 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk0 l (watchOff wvec0 l) (watchSize wvec0 l))
    (hs2 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk2 l (watchOff wvec2 l) (watchSize wvec2 l))
    (hl0 : l0 < 2 * cv) (hl1 : l1 < 2 * cv)
    (hs1 : watchSize wvec1 l0 = watchSize wvec0 l0 + 1)
    (hp1 : ∀ k < watchSize wvec0 l0,
      wstk1[watchOff wvec1 l0 + k]? = wstk0[watchOff wvec0 l0 + k]?)
    (hoth2 : ∀ l < 2 * cv, l ≠ l1 →
      watchSize wvec2 l = watchSize wvec1 l ∧
      ∀ k < watchSize wvec1 l, wstk2[watchOff wvec2 l + k]? = wstk1[watchOff wvec1 l + k]?)
    (hf2 : l1 < 2 * cv →
      watchSize wvec2 l1 = watchSize wvec1 l1 ∧
      ∀ k < watchSize wvec1 l1, wstk2[watchOff wvec2 l1 + k]? = wstk1[watchOff wvec1 l1 + k]?)
    (hoth3 : ∀ l < 2 * cv, l ≠ l0 →
      watchOff wvec3 l = watchOff wvec2 l ∧ watchSize wvec3 l = watchSize wvec2 l ∧
      ∀ k < watchSize wvec2 l, wstk3[watchOff wvec3 l + k]? = wstk2[watchOff wvec2 l + k]?)
    (hsz3 : watchSize wvec3 l0 = watchSize wvec2 l0 - 1)
    (hpre3 : ∀ k < watchSize wvec2 l0 - 1,
      wstk3[watchOff wvec3 l0 + k]? = wstk2[watchOff wvec2 l0 + k]?) :
    ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk3 l (watchOff wvec3 l) (watchSize wvec3 l) := by
  have h2_0 : watchSize wvec2 l0 = watchSize wvec1 l0 ∧
      ∀ k < watchSize wvec1 l0, wstk2[watchOff wvec2 l0 + k]? = wstk1[watchOff wvec1 l0 + k]? := by
    by_cases he : l0 = l1
    · rw [he] at hl0 ⊢; exact hf2 hl1
    · exact hoth2 l0 hl0 he
  exact sweep_watchSliceLtOk_pop_bin hs0 hs2 hl0 ⟨by omega, fun k hk =>
    ((hpre3 k (by omega)).trans (h2_0.2 k (by omega))).trans (hp1 k hk)⟩ hoth3

private abbrev scBinBranchAst (hp : BitVec 64) (l0 l1 : BitVec 32) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var l1, Arg.imm 2147483647, ()) }
    fun p =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.or i32,
        args := (Arg.var p.fst, Arg.imm 2147483648, ()) }
      fun p =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var l0, Arg.imm 2147483647, ()) }
        fun p_1 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.or i32,
            args := (Arg.var p_1.fst, Arg.imm 2147483648, ()) }
          fun p_2 =>
          Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
            (Arg.var hp, Arg.var l0, Arg.var p.fst, Arg.imm 0, Arg.imm 1, PUnit.unit)
            fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
                (Arg.var hp, Arg.var l1, Arg.var p_2.fst, Arg.imm 0, Arg.imm 1, PUnit.unit)
                fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hp, Arg.imm 504, PUnit.unit) }
                    fun p =>
                    Expr.load i64 (Arg.var p.fst) fun ld =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ld, Arg.imm 1, PUnit.unit) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var hp, Arg.imm 504, PUnit.unit) }
                          fun p_3 =>
                          Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_3.fst)
                            (Expr.ret (Arg.imm 4294967295, PUnit.unit)))
                  (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_pop_watch"
                    (Arg.var hp, Arg.var l0, Arg.imm 1, PUnit.unit) fun _ =>
                    scBt0OomGroup hp))
              (scBt0OomGroup hp)

private theorem sc_bin_branch_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec)
    (hp src dst : BitVec 64) (old_sz : BitVec 32) (mR : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    (hnz2 : 2 ≤ old_sz.toNat) (arL rsnsBin : List (BitVec 32))
    (harL : arL.length = h.arena_cap.toNat) (hrsBin : rsnsBin.length = h.max_vars.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + 2 ≤ k → arL[k]? = vs.arena[k]?)
    (hcoreBin : SweepClauseCoreInv F0 F_cur dst.toNat h ((vs.set .arena arL).set .reason rsnsBin))
    (hl0_lt : (arL[dst.toNat + 3]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hl1_lt : (arL[dst.toNat + 4]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hsub01 : List.Sublist
      [(arL[dst.toNat + 3]?.getD 0#32).toNat, (arL[dst.toNat + 4]?.getD 0#32).toNat]
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
    (hmem0 : (arL[dst.toNat + 3]?.getD 0#32).toNat ∈
      ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)
    (hmem1 : (arL[dst.toNat + 4]?.getD 0#32).toNat ∈
      ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)
    (hdrop : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l = (arL[dst.toNat + 3]?.getD 0#32).toNat ∨ l = (arL[dst.toNat + 4]?.getD 0#32).toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8))
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(arL[dst.toNat + 3]?.getD 0#32).toNat, (arL[dst.toNat + 4]?.getD 0#32).toNat]))
    (hrsn_eq : rsnsBin = scBinRsn vs.arena src h.cur_vars.toNat vs.reason
      (arL[dst.toNat + 3]?.getD 0#32) (arL[dst.toNat + 4]?.getD 0#32))
    (hmR : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
      ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mR) :
    wp Γ Q X
      (scBinBranchAst hp (arL[dst.toNat + 3]?.getD 0#32) (arL[dst.toNat + 4]?.getD 0#32))
      mR := by
  let l0 := arL[dst.toNat + 3]?.getD 0#32
  let l1 := arL[dst.toNat + 4]?.getD 0#32
  let vs0 := (vs.set .arena arL).set .reason rsnsBin
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hmv_lt : h.max_vars.toNat < 2 ^ 29 := by have := hb.max_vars_lt; omega
  have hcv_le := hb.cur_vars_le
  have hcv_bd : 2 * h.cur_vars.toNat ≤ 2 ^ 30 := by omega
  have hb0_p := sc_bv32_bin_watch_props (l := l1) (by dsimp only [l1]; omega)
  have hb1_p := sc_bv32_bin_watch_props (l := l0) (by dsimp only [l0]; omega)
  have hlen0 : ArrLensOk h collectSweepClauseArrs vs0 :=
    arrLensOk_sweep_set_rsns (arrLensOk_sweep_set_arena hlen harL) hrsBin
  have har0_len : vs0.arena.length = h.arena_cap.toNat := harL
  have hunw0 : ∀ a, a ∉ collectSweepClauseArrs → vs0 a = vs a := fun a ha => by
    have h1 : a ≠ .reason := fun e => ha (by rw [e]; decide)
    have h2 : a ≠ .arena := fun e => ha (by rw [e]; decide)
    exact (ArrVals.get_set_ne _ h1 _).trans (ArrVals.get_set_ne _ h2 _)
  have hout0 : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs0.arena[i]? = vs.arena[i]? := fun i hi => hout i (hi.elim Or.inl fun h => Or.inr (by omega))
  have hsl0 : ∀ l < 2 * h.cur_vars.toNat,
      WatchSliceLtOk dst.toNat F_cur h.cur_vars.toNat dst.toNat arL vs0.watch_stk l
        (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l) := hcoreBin.watch_slices
  dsimp only [scBinBranchAst]
  sym =>
    fsteps
    fcall (pushWatchSweepSpec_of_spec hPush)
    · ftactic =>
        rename_i ok1 wvec1 wstk1 wsort1 wlen1 wu1 m1 hwb1 hlen1 hlay1 hoth1 hok1t hok1f
        let h1 := pushWatchHdr h wlen1 wu1
        let vs1 := ((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1
        have hsl1 := sweep_watchSliceLtOk_push_bin hsl0 hl0_lt hl1_lt hcv_bd
          hent hoth1 (fun ht => let ⟨ha, _, hb, hc, hd, _⟩ := hok1t ht; ⟨ha, hb, hc, hd⟩)
          (fun hf hl => (hok1f hf).1 hl)
        have har1_eq : vs1.arena = arL := rfl
        have hcore1 : SweepClauseCoreInv F0 F_cur dst.toNat h1 vs1 :=
          sweepClauseCoreInv_with_ar_watch hcoreBin
            (by have := hb.arena_len_le; omega) har0_len harL (fun _ _ => rfl)
            (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
            rfl rfl rfl rfl rfl rfl
            (by have hcv : h1.cur_vars = h.cur_vars := by cases h; rfl
                have hwl : h1.wlen = wlen1 := by cases h; rfl
                rw [hcv, hwl]; exact hlay1)
            (by have hcv : h1.cur_vars = h.cur_vars := by cases h; rfl
                rw [hcv, har1_eq]; exact hsl1)
        have hunw1 : ∀ a, a ∉ collectSweepClauseArrs → vs1 a = vs a := fun a ha => by
          have ha1 : a ≠ .wsort := fun e => ha (by rw [e]; decide)
          have ha2 : a ≠ .watch_stk := fun e => ha (by rw [e]; decide)
          have ha3 : a ≠ .watch_vec := fun e => ha (by rw [e]; decide)
          exact (ArrVals.get_set_ne _ ha1 _).trans ((ArrVals.get_set_ne _ ha2 _).trans
            ((ArrVals.get_set_ne _ ha3 _).trans (hunw0 a ha)))
        have hwlp1 : ∀ l < 2 * h.cur_vars.toNat,
            Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l) =
            Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
              (watchSize vs.watch_vec l) := fun l hl => by
          by_cases hok : ok1 = true
          · obtain ⟨_, _, hs1, hp1, hw1, _⟩ := hok1t hok
            exact sc_wlp_push_bin hsl0 hl0_lt hb0_p.1 hs1 hp1 hw1 hoth1 l hl
          · have hf : ok1 = false := Bool.eq_false_iff.mpr hok
            by_cases he : l = l0.toNat
            · subst he
              have hs := (hok1f hf).1 hl0_lt
              rw [hs.1]; exact fb_wlp_congr hs.2
            · have hs := hoth1 l hl he
              rw [hs.1]; exact fb_wlp_congr hs.2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hok1_t : ok1 = true := by assumption
              sym =>
                fcall (pushWatchSweepSpec_of_spec hPush)
                · ftactic =>
                    rename_i ok2 wvec2 wstk2 wsort2 wlen2 wu2 m2 hwb2 hlen2 hlay2 hoth2
                      hok2t hok2f
                    let h2 := pushWatchHdr h1 wlen2 wu2
                    let vs2 := ((vs1.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2
                    have hsl2 := sweep_watchSliceLtOk_push_bin hsl1 hl1_lt hl0_lt hcv_bd
                      (sc_entails_swap2 hent) hoth2
                      (fun ht => let ⟨ha, _, hb, hc, hd, _⟩ := hok2t ht; ⟨ha, hb, hc, hd⟩)
                      (fun hf hl => (hok2f hf).1 hl)
                    have hw12_len : pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2 =
                        pushWatchHdr h wlen2 wu2 := by cases h; rfl
                    have hvs12 :
                        ((((((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort
                          wsort1).set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2) =
                        (((vs0.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2) := by
                      cases vs; rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hok2_t : ok2 = true := by assumption
                          obtain ⟨_, _, hs2, hp2, hw2, _⟩ := hok2t hok2_t
                          have hwlp2 : ∀ l < 2 * h.cur_vars.toNat,
                              Arena.arenaWatchLargePairs wstk2 (watchOff wvec2 l)
                                (watchSize wvec2 l) =
                              Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                                (watchSize vs.watch_vec l) := fun l hl =>
                            (sc_wlp_push_bin hsl1 hl1_lt hb1_p.1 hs2 hp2 hw2 hoth2 l hl).trans
                              (hwlp1 l hl)
                          sym =>
                            fsteps
                            ftactic =>
                              rw [hw12_len, hvs12] at hlen2
                              have hnb_eq :
                                  (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
                                      (h.num_binary + 1#64) =
                                    (pushWatchHdr h wlen2 wu2).set_num_binary
                                      (h.num_binary + 1#64) := by
                                cases h; rfl
                              exact sc_q_bin_ok hb hlen hds hsro hQ hnz2 harL hout hcoreBin
                                hl0_lt hl1_lt hsub01 hmem0 hmem1 hdrop hent hrsn_eq (wlen' := wlen2)
                                (wu' := wu2) (hw12_len ▸ hwb2) hlay2 hsl2 hlen2 hwlp2
                                (by rw [← hnb_eq, ← hvs12]; framecalc)
                      · ftactic =>
                          have hok2_f : ok2 = false := by assumption
                          have hsz_l0 : 1 ≤ watchSize wvec2 l0.toNat := by
                            obtain ⟨_, _, hs1, _, _⟩ := hok1t hok1_t
                            have hs2 : watchSize wvec2 l0.toNat = watchSize wvec1 l0.toNat := by
                              by_cases h01 : l0.toNat = l1.toNat
                              · rw [h01] at hl0_lt ⊢; exact ((hok2f hok2_f).1 hl0_lt).1
                              · exact (hoth2 l0.toNat hl0_lt h01).1
                            rw [hs2, hs1]; omega
                          sym =>
                            fcall (popWatchSweepSpec_of_spec hPop)
                            · ftactic =>
                                rename_i wvec3 wstk3 wu3 m3 hlen3 hlay3 hoth3 _ hsz3 hpre3
                                have h2_3 :
                                    ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable
                                      wu3) = pushWatchHdr h wlen2 wu3 := by cases h; rfl
                                have hvs23 :
                                    ((((((((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set
                                      .wsort wsort1).set .watch_vec wvec2).set .watch_stk
                                      wstk2).set .wsort wsort2).set .watch_vec wvec3).set
                                      .watch_stk wstk3) =
                                    (((vs0.set .watch_vec wvec3).set .watch_stk wstk3).set
                                      .wsort wsort2) := by cases vs; rfl
                                have hsl3 := sc_pop_watch_restore_core hsl0 hsl2
                                  hl0_lt hl1_lt (hok1t hok1_t).2.2.1 (hok1t hok1_t).2.2.2.1 hoth2
                                  (hok2f hok2_f).1 hoth3 hsz3 hpre3
                                have hwlp3 : ∀ l < 2 * h.cur_vars.toNat,
                                    Arena.arenaWatchLargePairs wstk3 (watchOff wvec3 l)
                                      (watchSize wvec3 l) =
                                    Arena.arenaWatchLargePairs vs.watch_stk
                                      (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) := by
                                  intro l hl
                                  have hs2_all : ∀ q < 2 * h.cur_vars.toNat,
                                      watchSize wvec2 q = watchSize wvec1 q ∧
                                      ∀ k < watchSize wvec1 q,
                                        wstk2[watchOff wvec2 q + k]? =
                                          wstk1[watchOff wvec1 q + k]? := fun q hq => by
                                    by_cases hq1 : q = l1.toNat
                                    · rw [hq1] at hq ⊢; exact (hok2f hok2_f).1 hq
                                    · exact hoth2 q hq hq1
                                  by_cases hl0' : l = l0.toNat
                                  · rw [hl0'] at hl ⊢
                                    obtain ⟨_, _, hs1, hp1, _⟩ := hok1t hok1_t
                                    have hsz2 : watchSize wvec2 l0.toNat =
                                        watchSize wvec1 l0.toNat := (hs2_all l0.toNat hl).1
                                    have hsz3_w : watchSize wvec3 l0.toNat =
                                        watchSize wvec2 l0.toNat - 1 := hsz3
                                    have hsz1_w : watchSize wvec1 l0.toNat =
                                        watchSize vs.watch_vec l0.toNat + 1 := hs1
                                    have hsz3' : watchSize wvec3 l0.toNat =
                                        watchSize vs.watch_vec l0.toNat := by omega
                                    rw [hsz3']
                                    have hpre3_c : ∀ k < watchSize wvec2 l0.toNat - 1,
                                        wstk3[watchOff wvec3 l0.toNat + k]? =
                                          wstk2[watchOff wvec2 l0.toNat + k]? := hpre3
                                    exact fb_wlp_congr fun k hk =>
                                      ((hpre3_c k (by omega)).trans
                                        ((hs2_all l0.toNat hl).2 k (by omega))).trans (hp1 k hk)
                                  · obtain ⟨_, hsz3', hpre3'⟩ := hoth3 l hl hl0'
                                    have hsz3'' : watchSize wvec3 l = watchSize wvec2 l := hsz3'
                                    have hsz2'' : watchSize wvec2 l = watchSize wvec1 l :=
                                      (hs2_all l hl).1
                                    have hpre3'' : ∀ k < watchSize wvec2 l,
                                        wstk3[watchOff wvec3 l + k]? =
                                          wstk2[watchOff wvec2 l + k]? := hpre3'
                                    have h23 :
                                        Arena.arenaWatchLargePairs wstk3 (watchOff wvec3 l)
                                          (watchSize wvec3 l) =
                                        Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l)
                                          (watchSize wvec1 l) := by
                                      rw [hsz3'', hsz2'']
                                      exact fb_wlp_congr fun k hk =>
                                        (hpre3'' k (by rw [hsz2'']; exact hk)).trans
                                          ((hs2_all l hl).2 k hk)
                                    exact h23.trans (hwlp1 l hl)
                                have hwb3 : WatchHdrBounds (pushWatchHdr h wlen2 wu3) :=
                                  ⟨hwb2.max_vars_lt, hwb2.wcap_lt, hwb2.cur_vars_le, hwb2.wlen_le⟩
                                have hfr3 := collectSweepHdrFrame_pushWatch h wlen2 wu3
                                have hcore3 : SweepClauseCoreInv F0 F_cur dst.toNat
                                    (pushWatchHdr h wlen2 wu3)
                                    (((vs0.set .watch_vec wvec3).set .watch_stk wstk3).set
                                      .wsort wsort2) :=
                                  sweepClauseCoreInv_with_ar_watch hcoreBin
                                    (by have := hb.arena_len_le; omega) har0_len harL
                                    (fun _ _ => rfl) (by cases h; rfl) (by cases h; rfl)
                                    (by cases h; rfl) (by cases h; rfl) rfl rfl rfl rfl rfl rfl
                                    (by have hcv : (pushWatchHdr h wlen2 wu3).cur_vars =
                                            h.cur_vars := by cases h; rfl
                                        have hwl : (pushWatchHdr h wlen2 wu3).wlen = wlen2 := by
                                          cases h; rfl
                                        rw [hcv, hwl]; exact hlay3)
                                    (by have hcv : (pushWatchHdr h wlen2 wu3).cur_vars =
                                            h.cur_vars := by cases h; rfl
                                        rw [hcv]; exact hsl3)
                                rw [h2_3, hvs23] at hlen3
                                exact sc_bt0_oom_group_wp Γ hBt hp src dst old_sz
                                  h (pushWatchHdr h wlen2 wu3) F0 F_cur vs
                                  (((vs0.set .watch_vec wvec3).set .watch_stk wstk3).set
                                    .wsort wsort2)
                                  R Q X hb hds hsro hQ hfr3 (denseHdrBounds_pushWatch hb hwb3)
                                  hlen3 (fun a ha => by
                                    have ha1 : a ≠ .wsort := fun e => ha (by rw [e]; decide)
                                    have ha2 : a ≠ .watch_stk := fun e => ha (by rw [e]; decide)
                                    have ha3 : a ≠ .watch_vec := fun e => ha (by rw [e]; decide)
                                    exact (ArrVals.get_set_ne _ ha1 _).trans
                                      ((ArrVals.get_set_ne _ ha2 _).trans
                                        ((ArrVals.get_set_ne _ ha3 _).trans (hunw0 a ha))))
                                  hout0 hcore3 (fun _ => Nat.le_refl _)
                                  (fun h0 => by cases h; exact h0) (fun _ => rfl)
                                  (by have hcv : (pushWatchHdr h wlen2 wu3).cur_vars =
                                          h.cur_vars := by cases h; rfl
                                      intro l hl
                                      rw [hcv] at hl
                                      change Arena.arenaWatchLargePairs wstk3 (watchOff wvec3 l)
                                        (watchSize wvec3 l) = _
                                      exact hwlp3 l hl)
                                  (by rw [← h2_3, ← hvs23]; framecalc using hm)
                            · ftactic => exact hlay2
                            · ftactic => exact hl0_lt
                            · ftactic => exact hsz_l0
                · ftactic => exact hlay1
          · ftactic =>
              exact sc_bt0_oom_group_wp Γ hBt hp src dst old_sz h h1 F0 F_cur vs vs1 R Q X hb hds
                hsro hQ (collectSweepHdrFrame_pushWatch h wlen1 wu1)
                (denseHdrBounds_pushWatch hb hwb1) hlen1 hunw1 hout0 hcore1
                (fun _ => Nat.le_refl _) (fun h0 => by cases h; exact h0) (fun _ => rfl)
                (by have hcv : h1.cur_vars = h.cur_vars := by cases h; rfl
                    intro l hl
                    rw [hcv] at hl
                    change Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l)
                      (watchSize wvec1 l) = _
                    exact hwlp1 l hl) (by framecalc)
    · ftactic => exact denseHdrBounds_to_watch hb
    · ftactic => exact hcoreBin.watch_layout

private theorem sc_bt0_unsat_wp (Γ : Env) (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hp src dst : BitVec 64) (old_sz : BitVec 32)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (Q : Post [i64]) (X : XPost)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hdm : h.dense_mode = 0#64) (hcore : SweepClauseCoreInv F0 F_cur dst.toNat h vs)
    (horig : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)))
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    (arL : List (BitVec 32)) (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 ≤ k → arL[k]? = vs.arena[k]?)
    (hdrop0 : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs.values[l]?.getD 0#8 = 0xFF#8)
    {mL : Mem 64}
    (hm_ar : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons (ts := [])
          (fun (_ : Tup Val []) => Expr.ret (Arg.imm 4294967294, PUnit.unit)) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 160, PUnit.unit) }
          fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                args := (Arg.var ld, Arg.imm 0, PUnit.unit) }
              fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                  (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ =>
                  Expr.jump Js.fst (PUnit.unit : Tup (Arg Val) []))
                (Expr.jump Js.fst (PUnit.unit : Tup (Arg Val) []))) mL := by
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat :=
    col_arrLensOk_get hlen (a := .arena) (by decide)
  have hrefs : arenaClauseRefs arL dst.toNat = arenaClauseRefs vs.arena dst.toNat :=
    arenaClauseRefs_congr fun r hr =>
      let hwf := hcore.arena.refs_wf r hr
      arenaNextOff_congr_block (hout r (Or.inl (by omega))) (hout (r + 2) (Or.inl (by omega)))
        fun k hk1 hk2 => hout k (Or.inl (by
          have : k < dst.toNat := Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1; omega))
  have hcore_ar := sweepClauseCoreInv_with_ar_watch (vs' := vs.set .arena arL) hcore (by omega)
    har_len harL (fun k hk => hout k (Or.inl (by omega)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore.watch_layout
    (fun l hl => sc_watchSliceLtOk_ar_congr hrefs (hcore.watch_slices l hl))
  refine wp_join0 (fun mBt => ∃ hBt vsBt,
      ScBt0Ok F0 F_cur dst.toNat h vs R hp h (vs.set .arena arL) hBt vsBt mBt) ?_ ?_
  · rintro Js mBt ⟨hBt, vsBt, hok⟩
    rw [Blocks.get_here]
    have : dimacsBound = 2 ^ 28 := rfl
    have := hok.bounds.max_vars_lt; have := hok.bounds.arena_cap_lt; have := hok.bounds.arena_len_le
    have htl_bt : vsBt.trail.length = hBt.max_vars.toNat :=
      col_arrLensOk_get hok.lens (a := .trail) (by decide)
    have hdst_lt : dst.toNat < 2 ^ 64 := by omega
    have hw_bt := sweepClauseCoreInv_to_level0 hok.core hok.cl0 (hok.frame.dense_mode.trans hdm)
      hdst_lt (by have := hok.bounds.trail_end_le; have := hok.bounds.cur_vars_le; omega)
    have hdrop0' : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
        l < 2 * (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars.toNat ∧
        vsBt.values[l]?.getD 0#8 = 0xFF#8 := fun l hl => by
      obtain ⟨hlt, hl0, hff⟩ := hdrop0 l hl
      have hcv_bt : (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars = h.cur_vars := by
        cases hBt; exact hok.frame.cur_vars
      refine ⟨by rw [hcv_bt]; exact hlt, ?_⟩
      rw [hok.lvl0_val l hlt hl0]; exact hff
    sym =>
      fsteps
      ftactic =>
        exact sc_q_unsat hb hds hsro hQ hok.frame hok.bounds hok.lens hok.unw
          (fun i hi => by
            rw [hok.arena_eq]; exact hout i (hi.elim Or.inl fun h1 => Or.inr (by omega)))
          hok.core hok.cl0 hok.oom_eq hok.te_keep (fun h0 l _ _ => by rw [hok.val_eq0 h0]; rfl)
          (sc_unsat_of_filter_nil hw_bt horig hdrop0')
          hok.wvec_eq hok.wstk_eq hok.mem
  · intro Js hJs
    exact sc_bt0_body_wp Γ hBt hp dst.toNat h h F0 F_cur vs (vs.set .arena arL) R Q X
      (collectSweepHdrFrame_refl h) hb (arrLensOk_sweep_set_arena hlen harL)
      (fun a ha => by
        have hne : a ≠ .arena := fun e => ha (by rw [e]; decide)
        exact ArrVals.get_set_ne vs hne arL)
      hcore_ar (fun _ => Nat.le_refl _) (fun h0 => h0) hm_ar Js hJs

private abbrev scUnitAfterBtAst (hp : BitVec 64) (hBt : FullHdr) (ulit : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ulit, PUnit.unit) }
    fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var hBt.values, Arg.var p.fst, PUnit.unit) }
      fun p =>
      Expr.load (t := i8) (Arg.var p.fst) fun ld =>
        Expr.let_
          { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, PUnit.unit) }
          fun p =>
          Expr.let_
            { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, PUnit.unit) }
            fun p_1 =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, PUnit.unit) }
              fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.slt i32 .bool rfl,
                  args := (Arg.var p_1.fst, Arg.var p.fst, PUnit.unit) }
                fun p =>
                Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 4294967294, PUnit.unit))
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var ulit, PUnit.unit) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hBt.values, Arg.var p.fst, PUnit.unit) }
                      fun p =>
                      Expr.load (t := i8) (Arg.var p.fst) fun ld =>
                        Expr.let_
                          { sig := [i32], code := OpCode.trunc 32 8,
                            args := (Arg.imm 0, PUnit.unit) }
                          fun p =>
                          Expr.let_
                            { sig := [i8], code := OpCode.sext 8 32,
                              args := (Arg.var ld, PUnit.unit) }
                            fun p_2 =>
                            Expr.let_
                              { sig := [i8], code := OpCode.sext 8 32,
                                args := (Arg.var p.fst, PUnit.unit) }
                              fun p =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool rfl,
                                  args := (Arg.var p_2.fst, Arg.var p.fst, PUnit.unit) }
                                fun p =>
                                Expr.jnz (Arg.var p.fst)
                                  (Expr.call (as := [i64, i32, i32, i32]) (bs := [])
                                    "kissat_assign_at_level"
                                    (Arg.var hp, Arg.var ulit, Arg.imm 4294967295, Arg.imm 0,
                                      PUnit.unit)
                                    fun _ => Expr.ret (Arg.imm 1, PUnit.unit))
                                  (Expr.ret (Arg.imm 4294967295, PUnit.unit)))

private theorem sc_unit_after_bt_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hp src dst : BitVec 64) (old_sz : BitVec 32) (Q : Post [i64]) (X : XPost)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (hb : DenseHdrBounds h) (hds : dst.toNat ≤ src.toNat)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat) (hdm : h.dense_mode = 0#64)
    (horig : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)))
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    {arL : List (BitVec 32)} {mBt : Mem 64} {hBt : FullHdr} {vsBt : ArrVals}
    (hnz1_le : 1 ≤ old_sz.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + 1 ≤ k → arL[k]? = vs.arena[k]?)
    (hulit_lt : (arL[dst.toNat + 3]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (_hsub : List.Sublist (((arL.drop (dst.toNat + 3)).take 1).map BitVec.toNat)
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ ((arL.drop (dst.toNat + 3)).take 1).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8))
    (har_bd : dst.toNat + 3 < arL.length)
    (hok : ScBt0Ok F0 F_cur dst.toNat h vs R hp h (vs.set .arena arL) hBt vsBt mBt) :
    wp Γ Q X (scUnitAfterBtAst hp hBt (arL[dst.toNat + 3]'har_bd)) mBt := by
  let ulit := arL[dst.toNat + 3]'har_bd
  have hulit_lt' : ulit.toNat < 2 * h.cur_vars.toNat := by
    rwa [List.getElem?_eq_getElem har_bd, Option.getD_some] at hulit_lt
  have hac_lt := hok.bounds.arena_cap_lt; have hal_le := hok.bounds.arena_len_le
  have hdst_lt : dst.toNat < 2 ^ 64 := by
    have : dimacsBound = 2 ^ 28 := rfl
    have := hb.arena_cap_lt; have := hb.arena_len_le; omega
  have htl_bt : vsBt.trail.length = hBt.max_vars.toNat :=
    col_arrLensOk_get hok.lens (a := .trail) (by decide)
  have hva_bt : vsBt.values.length = 2 * hBt.max_vars.toNat :=
    col_arrLensOk_get hok.lens (a := .values) (by decide)
  have hcv_bt : hBt.cur_vars = h.cur_vars := hok.frame.cur_vars
  have hcv_le_bt := hok.bounds.cur_vars_le
  have hulit_lt_bt : ulit.toNat < 2 * hBt.cur_vars.toNat := by rw [hcv_bt]; exact hulit_lt'
  have hval_bd : ulit.toNat < vsBt.values.length := by omega
  have hdom := hok.core.trail_inv.vals_domain ulit.toNat hulit_lt_bt
  rw [List.getElem?_eq_getElem hval_bd, Option.getD_some] at hdom
  have htake1 : ((arL.drop (dst.toNat + 3)).take 1).map BitVec.toNat = [ulit.toNat] := by
    rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem har_bd,
      Option.toList_some, List.map_singleton]
  have hw_bt := sweepClauseCoreInv_to_level0 hok.core hok.cl0
    (hok.frame.dense_mode.trans hdm) hdst_lt (by have := hok.bounds.trail_end_le; omega)
  have hdrop1 : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ [ulit.toNat] ∨
      (l < 2 * (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars.toNat ∧
        vsBt.values[l]?.getD 0#8 = 0xFF#8) := fun l hl => by
    rcases hdrop l hl with hin | ⟨hlt, hl0, hff⟩
    · left; rwa [htake1] at hin
    · right
      have hcv_s : (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars = h.cur_vars := by
        cases hBt; exact hcv_bt
      refine ⟨by rw [hcv_s]; exact hlt, ?_⟩
      rw [hok.lvl0_val l hlt hl0]; exact hff
  have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [ulit.toNat]) :=
    sc_entails_of_filter hw_bt horig hdrop1
  have hout_bt : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsBt.arena[i]? = vs.arena[i]? := fun i hi => by
    rw [hok.arena_eq]; exact hout i (hi.elim Or.inl fun h1 => Or.inr (by omega))
  have hmBt_val : (array (t := i8) hBt.values vsBt.values ⋆
      (Eq (hBt.At hp) ⋆ ArrSet hBt (collectSweepClauseArrs.filter (· ≠ .values))
        vsBt ⋆ R)) mBt := by
    have hm0 := hok.mem
    rw [ArrSet.extract_filter (a := .values) (by decide) collectSweepClauseArrs_nodup] at hm0
    simp only [arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get] at hm0
    framecalc using hm0
  dsimp only [scUnitAfterBtAst]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hbv_lt : BitVec.slt (BitVec.signExtend 32 (vsBt.values[ulit.toNat]'hval_bd)) 0#32 =
            true := by assumption
        have hff : vsBt.values[ulit.toNat]?.getD 0#8 = 0xFF#8 := by
          rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
          exact (sc_bv8_dom_lt0 hdom).mp hbv_lt
        have hcv_s : (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars =
            hBt.cur_vars := by cases hBt; rfl
        exact sc_q_unsat hb hds hsro hQ hok.frame hok.bounds hok.lens hok.unw
          hout_bt hok.core hok.cl0 hok.oom_eq hok.te_keep
          (fun h0 l _ _ => by rw [hok.val_eq0 h0]; rfl)
          (sc_unsat_of_unit_false hw_bt (by rw [hcv_s]; exact hulit_lt_bt) hent_u hff)
          hok.wvec_eq hok.wstk_eq hok.mem
    · ftactic =>
        have heq0 : BitVec.signExtend 32 (vsBt.values[ulit.toNat]'hval_bd) = 0#32 := by assumption
        have hval0 : vsBt.values[ulit.toNat]?.getD 0#8 = 0#8 := by
          rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
          exact (sc_bv8_dom_eq0 hdom).mp heq0
        clear hmBt_val
        have hmBt := hok.mem
        sym =>
          fcall (assignAtLevelSweepSpec_of_spec hAssign)
          · ftactic =>
              have hte_lt : hBt.trail_end.toNat < hBt.cur_vars.toNat :=
                level0WitnessInv_trail_end_lt_of_unassigned
                  (h := hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)) hw_bt
                  (by cases hBt; exact hulit_lt_bt) hval0
              have hcond : ¬ (hBt.cur_vars.toNat ≤ ulit.toNat / 2 ∨
                  hBt.max_vars.toNat ≤ hBt.trail_end.toNat ∨
                  vsBt.values[ulit.toNat]?.getD 0#8 ≠ 0#8) := by
                rintro (h1 | h2 | h3)
                · exact absurd h1 (by omega)
                · omega
                · exact h3 hval0
              rw [ite_eq_right (fun hp => absurd hp hcond)]
              intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m'
                hfl' hqp' hqn' hhp' hps' hm'
              have hfl_n : fl'.length = hBt.max_vars.toNat :=
                hfl'.trans (col_arrLensOk_get hok.lens (a := .flags) (by decide))
              have hqp_n : qp'.length = hBt.max_vars.toNat :=
                hqp'.trans (col_arrLensOk_get hok.lens (a := .q_prev) (by decide))
              have hqn_n : qn'.length = hBt.max_vars.toNat :=
                hqn'.trans (col_arrLensOk_get hok.lens (a := .q_next) (by decide))
              have hhp_n : hp'.length = hBt.max_vars.toNat :=
                hhp'.trans (col_arrLensOk_get hok.lens (a := .heap) (by decide))
              have hps_n : ps'.length = hBt.max_vars.toNat :=
                hps'.trans (col_arrLensOk_get hok.lens (a := .pos) (by decide))
              sym =>
                fsteps
                ftactic =>
                  exact sc_q_assign0 hb hdm hds hsro hQ hok.frame hok.bounds hok.lens
                    hok.unw hout_bt hok.core hok.cl0 hok.oom_eq hok.te_keep hok.val_eq0
                    hulit_lt_bt hval0 hent_u hfl_n hqp_n hqn_n hhp_n hps_n
                    hok.wvec_eq hok.wstk_eq hm'
          · ftactic => exact hok.bounds
          · ftactic => exact hok.lens
    · ftactic =>
        exact sc_q_sat_unit hb hsro hQ hok.frame hok.bounds hok.lens hok.unw
          hout_bt hok.core hok.cl0 hok.oom_eq hok.te_keep
          (fun h0 l _ _ => by rw [hok.val_eq0 h0]; rfl) hok.wvec_eq hok.wstk_eq hok.mem

private theorem sc_bin_prepare {src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hcore : SweepClauseCoreInv F0 F_cur dst.toNat h vs)
    (horig : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)))
    (hnz2 : 2 ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + 2 ≤ k → arL[k]? = vs.arena[k]?)
    (hlits : ∀ j < 2, (arL[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hsub : List.Sublist (((arL.drop (dst.toNat + 3)).take 2).map BitVec.toNat)
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ ((arL.drop (dst.toNat + 3)).take 2).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8)) :
    let l0 := arL[dst.toNat + 3]?.getD 0#32
    let l1 := arL[dst.toNat + 4]?.getD 0#32
    let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
    dst.toNat + 3 < arL.length ∧ dst.toNat + 4 < arL.length ∧
    l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
    List.Sublist [l0.toNat, l1.toNat]
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
    l0.toNat ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat ∧
    l1.toNat ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat ∧
    (∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l = l0.toNat ∨ l = l1.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
    rsnsBin.length = h.max_vars.toNat ∧
    SweepClauseCoreInv F0 F_cur dst.toNat h ((vs.set .arena arL).set .reason rsnsBin) := by
  intro l0 l1 rsnsBin
  have hal_le := hb.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat :=
    col_arrLensOk_get hlen (a := .arena) (by decide)
  have hbd0 : dst.toNat + 3 < arL.length := by omega
  have hbd1 : dst.toNat + 4 < arL.length := by omega
  have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := hlits 0 (by omega)
  have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := hlits 1 (by omega)
  have htake2 : ((arL.drop (dst.toNat + 3)).take 2).map BitVec.toNat = [l0.toNat, l1.toNat] := by
    rw [sc_drop_take_add_one arL (off := dst.toNat + 3) (n := 1) (by omega),
      List.take_one, List.head?_drop, List.getElem?_eq_getElem hbd0,
      Option.toList_some, List.map_append, List.map_singleton, List.map_singleton]
    have e0 : arL[dst.toNat + 3]'hbd0 = l0 := by
      dsimp only [l0]; rw [List.getElem?_eq_getElem hbd0, Option.getD_some]
    have e1 : arL[dst.toNat + 3 + 1]'hbd1 = l1 := by
      dsimp only [l1]; rw [List.getElem?_eq_getElem hbd1, Option.getD_some]
    rw [e0, e1]; rfl
  have hsub01 : List.Sublist [l0.toNat, l1.toNat]
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) := by
    rw [← htake2]; exact hsub
  have hmem0 : l0.toNat ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat := by
    have : l0.toNat ∈ [l0.toNat, l1.toNat] := by simp
    rw [← htake2] at this; exact hsub.mem this
  have hmem1 : l1.toNat ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat := by
    have : l1.toNat ∈ [l0.toNat, l1.toNat] := by simp
    rw [← htake2] at this; exact hsub.mem this
  have hdrop2 : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l = l0.toNat ∨ l = l1.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8) := fun l hl => by
    rcases hdrop l hl with hin | hfl
    · rw [htake2] at hin
      rcases List.mem_cons.mp hin with rfl | hin2
      · exact Or.inl rfl
      · rw [List.mem_singleton] at hin2; exact Or.inr (Or.inl hin2)
    · exact Or.inr (Or.inr hfl)
  have hent01 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) :=
    sc_entails_of_filter_core hcore horig fun l hl => by
      rcases hdrop2 l hl with rfl | rfl | hfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr hfl
  have hrefs : arenaClauseRefs arL dst.toNat = arenaClauseRefs vs.arena dst.toNat :=
    arenaClauseRefs_congr fun r hr =>
      let hwf := hcore.arena.refs_wf r hr
      arenaNextOff_congr_block (hout r (Or.inl (by omega))) (hout (r + 2) (Or.inl (by omega)))
        fun k hk1 hk2 => hout k (Or.inl (by
          have : k < dst.toNat := Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1; omega))
  have hfold := sc_fold_bin_rsn_core hb hlen hsro hcore hl0_lt hl1_lt
  have hcoreBin : SweepClauseCoreInv F0 F_cur dst.toNat h
      ((vs.set .arena arL).set .reason rsnsBin) := by
    have hsw_v : ((vs.set .arena arL).set .reason rsnsBin) =
        ((vs.set .reason rsnsBin).set .arena arL) := by cases vs; rfl
    rw [hsw_v]
    exact sweepClauseCoreInv_with_ar_watch hfold.2 (by omega) har_len harL
      (fun k hk => hout k (Or.inl (by omega)))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore.watch_layout
      (fun l hl => sc_watchSliceLtOk_ar_congr hrefs (hcore.watch_slices l hl))
  exact ⟨hbd0, hbd1, hl0_lt, hl1_lt, hsub01, hmem0, hmem1, hdrop2, hent01, hfold.1, hcoreBin⟩

private abbrev scBinRsnBodyAst (hp src cv : BitVec 64) (l0 l1 : BitVec 32)
    (Js : Cont []) : Expr Val Cont [i64] :=
  Expr.load i64 (Arg.var (hp + 88#64)) fun ld =>
    Expr.group (fun _ => Blocks.cons (ts := [])
        (fun (_ : Tup Val []) => Expr.jump Js (PUnit.unit : Tup (Arg Val) []))
        Blocks.nil)
      fun Js_mid =>
      Expr.group (fun _ => Blocks.cons (ts := [])
          (fun (_ : Tup Val []) =>
            Expr.group (fun _ => Blocks.cons (ts := [])
                (fun (_ : Tup Val []) => Expr.jump Js_mid.fst (PUnit.unit : Tup (Arg Val) []))
                Blocks.nil)
              fun Js_fin =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.lshr i32,
                  args := (Arg.var l1, Arg.imm 1, PUnit.unit) }
                fun p =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p.fst, PUnit.unit) }
                  fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl,
                      args := (Arg.var p.fst, Arg.var cv, PUnit.unit) }
                    fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.lshr i32,
                          args := (Arg.var l1, Arg.imm 1, PUnit.unit) }
                        fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p.fst, PUnit.unit) }
                          fun p =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                            fun p =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var ld, Arg.var p.fst, PUnit.unit) }
                              fun p =>
                              Expr.load i32 (Arg.var p.fst) fun ld_1 =>
                                Expr.let_
                                  { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var ld_1, PUnit.unit) }
                                  fun p =>
                                  Expr.let_
                                    { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                                      args := (Arg.var p.fst, Arg.var src, PUnit.unit) }
                                    fun p =>
                                    Expr.jnz (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [i32, i32], code := OpCode.lshr i32,
                                          args := (Arg.var l1, Arg.imm 1, PUnit.unit) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i32], code := OpCode.zext 32 64,
                                            args := (Arg.var p.fst, PUnit.unit) }
                                          fun p =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.mul i64,
                                              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                                            fun p =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var ld, Arg.var p.fst, PUnit.unit) }
                                              fun p =>
                                              Expr.let_
                                                { sig := [i32, i32], code := OpCode.and i32,
                                                  args := (Arg.var l0, Arg.imm 2147483647,
                                                    PUnit.unit) }
                                                fun p_1 =>
                                                Expr.let_
                                                  { sig := [i32, i32], code := OpCode.or i32,
                                                    args := (Arg.var p_1.fst, Arg.imm 2147483648,
                                                      PUnit.unit) }
                                                  fun p_2 =>
                                                  Expr.store (t := i32) (Arg.var p_2.fst)
                                                    (Arg.var p.fst)
                                                    (Expr.jump Js_fin.fst
                                                      (PUnit.unit : Tup (Arg Val) [])))
                                      (Expr.jump Js_fin.fst (PUnit.unit : Tup (Arg Val) [])))
                      (Expr.jump Js_fin.fst (PUnit.unit : Tup (Arg Val) [])))
          Blocks.nil)
        fun Js_1 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32,
            args := (Arg.var l0, Arg.imm 1, PUnit.unit) }
          fun p =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64,
              args := (Arg.var p.fst, PUnit.unit) }
            fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl,
                args := (Arg.var p.fst, Arg.var cv, PUnit.unit) }
              fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.lshr i32,
                    args := (Arg.var l0, Arg.imm 1, PUnit.unit) }
                  fun p =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.fst, PUnit.unit) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                      fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ld, Arg.var p.fst, PUnit.unit) }
                        fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld_1 =>
                          Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var ld_1, PUnit.unit) }
                            fun p =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                                args := (Arg.var p.fst, Arg.var src, PUnit.unit) }
                              fun p =>
                              Expr.jnz (Arg.var p.fst)
                                (Expr.let_
                                  { sig := [i32, i32], code := OpCode.lshr i32,
                                    args := (Arg.var l0, Arg.imm 1, PUnit.unit) }
                                  fun p =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var p.fst, PUnit.unit) }
                                    fun p =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                                      fun p =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var ld, Arg.var p.fst, PUnit.unit) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i32, i32], code := OpCode.and i32,
                                            args := (Arg.var l1, Arg.imm 2147483647, PUnit.unit) }
                                          fun p_1 =>
                                          Expr.let_
                                            { sig := [i32, i32], code := OpCode.or i32,
                                              args := (Arg.var p_1.fst, Arg.imm 2147483648,
                                                PUnit.unit) }
                                            fun p_2 =>
                                            Expr.store (t := i32) (Arg.var p_2.fst) (Arg.var p.fst)
                                              (Expr.jump Js_mid.fst
                                                (PUnit.unit : Tup (Arg Val) [])))
                                (Expr.jump Js_1.fst (PUnit.unit : Tup (Arg Val) [])))
                (Expr.jump Js_1.fst (PUnit.unit : Tup (Arg Val) []))

private theorem sc_bin_rsn_wp (Γ : Env) (hp src : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs) (arL : List (BitVec 32))
    (l0 l1 : BitVec 32) (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat)
    (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (h_rsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (mL : Mem 64)
    (hm_ar : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL)
    (Js : Cont [])
    (hJs : ∀ mR, (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
        ((vs.set .arena arL).set .reason
          (scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1)) ⋆ R) mR →
      Js () mR) :
    wp Γ Q X (scBinRsnBodyAst hp src h.cur_vars l0 l1 Js) mL := by
  let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
  have hrs_len : vs.reason.length = h.max_vars.toNat :=
    col_arrLensOk_get hlen (a := .reason) (by decide)
  have hcv_le := hb.cur_vars_le
  have hv0_lt : (l0 >>> 1#32).toNat < h.cur_vars.toNat := by rw [lit_ushiftRight_one]; omega
  have hv1_lt : (l1 >>> 1#32).toNat < h.cur_vars.toNat := by rw [lit_ushiftRight_one]; omega
  have hrs0_lt : (l0 >>> 1#32).toNat < vs.reason.length := by
    have := Nat.lt_of_lt_of_le hv0_lt (by omega : h.cur_vars.toNat ≤ h.max_vars.toNat)
    omega
  have hrs1_lt : (l1 >>> 1#32).toNat < vs.reason.length := by
    have := Nat.lt_of_lt_of_le hv1_lt (by omega : h.cur_vars.toNat ≤ h.max_vars.toNat)
    omega
  have hmemR : (Eq (h.At hp) ⋆ array (t := i32) h.reason vs.reason ⋆
      (ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) ⋆ R)) mL := by
    rw [ArrSet.extract_filter (a := .reason) (by decide) collectSweepClauseArrs_nodup] at hm_ar
    simp only [arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get,
      ArrVals.set] at hm_ar
    framecalc using hm_ar
  have hpackR : ∀ (rsns' : List (BitVec 32)) (mX : Mem 64),
      (Eq (h.At hp) ⋆ array (t := i32) h.reason rsns' ⋆
        (ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) ⋆ R)) mX →
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
        ((vs.set .arena arL).set .reason rsns') ⋆ R) mX := by
    intro rsns' mX hmX
    have hre : ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) =
        ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason))
          ((vs.set .arena arL).set .reason rsns') :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .reason := by
          simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
        exact (ArrVals.get_set_ne _ hne _).symm
    rw [ArrSet.extract_filter (a := .reason) (by decide) collectSweepClauseArrs_nodup, ← hre]
    simp only [arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
    framecalc using hmX
  clear hm_ar
  have hrs0_lt' : l0.toNat / 2 < vs.reason.length := by rw [← lit_ushiftRight_one]; exact hrs0_lt
  have hrs1_lt' : l1.toNat / 2 < vs.reason.length := by rw [← lit_ushiftRight_one]; exact hrs1_lt
  have hc0_iff : (l0.toNat / 2 < h.cur_vars.toNat ∧
      (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat) ↔
      (l0.toNat / 2 < h.cur_vars.toNat ∧
        BitVec.setWidth 64 (vs.reason[l0.toNat / 2]'hrs0_lt') = src) := by
    rw [List.getElem?_eq_getElem hrs0_lt', Option.getD_some]
    have hlt64 : (vs.reason[l0.toNat / 2]'hrs0_lt').toNat < 2 ^ 64 :=
      Nat.lt_trans (vs.reason[l0.toNat / 2]'hrs0_lt').isLt (by decide)
    exact ⟨fun ⟨a, b⟩ => ⟨a, BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]; exact b)⟩,
      fun ⟨a, b⟩ => ⟨a, by
        have ht := congrArg BitVec.toNat b
        rwa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64] at ht⟩⟩
  have hc1_iff : (l1.toNat / 2 < h.cur_vars.toNat ∧
      (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat) ↔
      (l1.toNat / 2 < h.cur_vars.toNat ∧
        BitVec.setWidth 64 (vs.reason[l1.toNat / 2]'hrs1_lt') = src) := by
    rw [List.getElem?_eq_getElem hrs1_lt', Option.getD_some]
    have hlt64 : (vs.reason[l1.toNat / 2]'hrs1_lt').toNat < 2 ^ 64 :=
      Nat.lt_trans (vs.reason[l1.toNat / 2]'hrs1_lt').isLt (by decide)
    exact ⟨fun ⟨a, b⟩ => ⟨a, BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]; exact b)⟩,
      fun ⟨a, b⟩ => ⟨a, by
        have ht := congrArg BitVec.toNat b
        rwa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64] at ht⟩⟩
  have hv0_div : l0.toNat / 2 < h.cur_vars.toNat := by rw [← lit_ushiftRight_one]; exact hv0_lt
  have hv1_div : l1.toNat / 2 < h.cur_vars.toNat := by rw [← lit_ushiftRight_one]; exact hv1_lt
  dsimp only [scBinRsnBodyAst]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
          ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mR) ?_ ?_
      · intro _ mR hmR
        rw [Blocks.get_here]; sym => fsteps; ftactic => exact hmR
      · intro Js_mid _
        refine wp_join0 (fun mE => mE = mL ∧
            ¬ (l0.toNat / 2 < h.cur_vars.toNat ∧
              (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat)) ?_ ?_
        · rintro Js_1 mE ⟨rfl, hcond0⟩
          rw [Blocks.get_here]
          refine wp_join0 (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
              ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mR) ?_ ?_
          · intro _ mR hmR
            rw [Blocks.get_here]; sym => fsteps; ftactic => exact hmR
          · intro Js_fin _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcond1 : l1.toNat / 2 < h.cur_vars.toNat ∧
                      (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat :=
                    hc1_iff.mpr ⟨hv1_div, by assumption⟩
                  have hbin_eq : rsnsBin = vs.reason.set (l1.toNat / 2)
                      ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
                    dsimp only [rsnsBin, scBinRsn]
                    rw [ite_eq_right h_rsn, ite_eq_right hcond0, ite_eq_left hcond1]
                  have hidx1 : (BitVec.setWidth 64 (l1 >>> 1#32) * 4#64).toNat / 4 =
                      l1.toNat / 2 := by
                    rw [← lit_ushiftRight_one]; bv_omega
                  rw [hbin_eq]
                  refine hpackR _ _ ?_
                  rw [← hidx1]; framecalc
              · ftactic =>
                  have hcond1 : ¬ (l1.toNat / 2 < h.cur_vars.toNat ∧
                      (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat) :=
                    fun h => absurd (hc1_iff.mp h).2 (by assumption)
                  have hbin_eq : rsnsBin = vs.reason := by
                    dsimp only [rsnsBin, scBinRsn]
                    rw [ite_eq_right h_rsn, ite_eq_right hcond0, ite_eq_right hcond1]
                  rw [hbin_eq]; exact hpackR _ _ hmemR
        · intro Js_1 _
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hcond0 : l0.toNat / 2 < h.cur_vars.toNat ∧
                    (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat :=
                  hc0_iff.mpr ⟨hv0_div, by assumption⟩
                have hbin_eq : rsnsBin = vs.reason.set (l0.toNat / 2)
                    ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
                  dsimp only [rsnsBin, scBinRsn]; rw [ite_eq_right h_rsn, ite_eq_left hcond0]
                have hidx0 : (BitVec.setWidth 64 (l0 >>> 1#32) * 4#64).toNat / 4 =
                    l0.toNat / 2 := by
                  rw [← lit_ushiftRight_one]; bv_omega
                rw [hbin_eq]
                refine hpackR _ _ ?_
                rw [← hidx0]; framecalc
            · ftactic =>
                exact ⟨rfl, fun h => absurd (hc0_iff.mp h).2 (by assumption)⟩

public theorem kissat_sparse_sweep_clause_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec) :
    ∀ xs m Q X, sparseSweepClauseSpec xs m Q X →
      Func.wp Γ kissat_sparse_sweep_clause_body xs m Q X := by
  rintro ⟨hp, src, dst, old_sz, _at_root, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hds, hsz3, hsro, hdm, hlits0, hcore, horig, hm, hQ⟩
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hmv_lt : h.max_vars.toNat < 2 ^ 29 := by have := hb.max_vars_lt; omega
  have hac_lt : h.arena_cap.toNat < 2 ^ 29 := by have := hb.arena_cap_lt; omega
  have hwc_lt : h.wcap.toNat < 2 ^ 29 := by have := hb.wcap_lt; omega
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat :=
    col_arrLensOk_get hlen (a := .arena) (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat :=
    col_arrLensOk_get hlen (a := .flags) (by decide)
  have hlv_len : vs.level.length = h.max_vars.toNat :=
    col_arrLensOk_get hlen (a := .level) (by decide)
  have hva_len : vs.values.length = 2 * h.max_vars.toNat :=
    col_arrLensOk_get hlen (a := .values) (by decide)
  let sweepRoot4 : List ArrayFieldTag := [.arena, .flags, .level, .values]
  let sweepRootRest : List ArrayFieldTag := collectSweepClauseArrs.filter (· ∉ sweepRoot4)
  have hsub4 : sweepRoot4 ⊆ collectSweepClauseArrs := by decide
  have hnd4 : sweepRoot4.Nodup := by decide
  have pack4 : ∀ (arL : List (BitVec 32)) (mX : Mem 64),
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i8) h.values vs.values ⋆
        (ArrSet h sweepRootRest vs ⋆ R)) mX →
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mX := by
    intro arL mX hmX
    have hrest_eq : ArrSet h sweepRootRest vs =
        ArrSet h sweepRootRest (vs.set .arena arL) :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .arena := by
          have hmem : a ∉ sweepRoot4 := by
            simpa only [sweepRootRest, List.mem_filter, decide_eq_true_eq] using
              (List.mem_filter.mp ha).2
          exact fun e => hmem (e ▸ by decide)
        exact (ArrVals.get_set_ne vs hne arL).symm
    rw [ArrSet.carve sweepRoot4 hsub4 collectSweepClauseArrs_nodup hnd4, ← hrest_eq]
    simp only [sweepRoot4, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
    framecalc using hmX
  have hm_carve : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i8) h.values vs.values ⋆ (ArrSet h sweepRootRest vs ⋆ R)) m := by
    rw [ArrSet.carve sweepRoot4 hsub4 collectSweepClauseArrs_nodup hnd4] at hm
    simp only [sweepRoot4, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get] at hm
    framecalc using hm
  clear hm
  let SweepInv : (Nat × Nat) → Mem 64 → Prop := fun (new_sz, i) mL =>
    new_sz ≤ i ∧ i ≤ old_sz.toNat ∧
    ∃ arL : List (BitVec 32), arL.length = h.arena_cap.toNat ∧
      (∀ k, k < dst.toNat + 3 ∨ dst.toNat + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?) ∧
      (∀ j < new_sz, (arL[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      List.Sublist (((arL.drop (dst.toNat + 3)).take new_sz).map BitVec.toNat)
        (((vs.arena.drop (src.toNat + 3)).take i).map BitVec.toNat) ∧
      (∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take i).map BitVec.toNat,
        l ∈ ((arL.drop (dst.toNat + 3)).take new_sz).map BitVec.toNat ∨
          (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
            vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i8) h.values vs.values ⋆
        (ArrSet h sweepRootRest vs ⋆ R)) mL
  have hsrc_lt : src.toNat < vs.arena.length := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i32, i32])
        (fun (new_sz, i) => (BitVec.ofNat 32 new_sz, BitVec.ofNat 32 i, ()))
        (fun (_, i) => old_sz.toNat - i) SweepInv ?_ ?_
      · intro J hJ
        sym =>
          fsteps
          ftactic =>
            exact hJ (0, 0) m ⟨Nat.zero_le _, Nat.zero_le _, vs.arena, har_len, fun _ _ => rfl,
              fun _ hj => absurd hj (Nat.not_lt_zero _), List.nil_sublist _,
              fun _ h => by simp at h, hm_carve⟩
      · intro J ⟨new_sz, i⟩ mL ⟨hnz_i, hi_le, arL, harL, hout, hlits, hsub, hdrop, hmL⟩ hJ
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i < old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hc : i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              have hi32 : i < 2 ^ 32 := Nat.lt_trans hi_lt old_sz.isLt
              have hnz32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i hi32
              have hs_ag : arL[src.toNat + 3 + i]? = vs.arena[src.toNat + 3 + i]? :=
                hout (src.toNat + 3 + i) (Or.inr (by omega))
              have hs_orig_lt : src.toNat + 3 + i < vs.arena.length := by omega
              have hs_eq : arL[src.toNat + 3 + i]'(by omega) =
                  vs.arena[src.toNat + 3 + i]'hs_orig_lt := by
                rw [List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem hs_orig_lt] at hs_ag
                exact Option.some.inj hs_ag
              have hlit_lt := hlits0 i hi_lt
              rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some] at hlit_lt
              have hv_lt : (arL[src.toNat + 3 + i]'(by omega) >>> 1#32).toNat <
                  h.cur_vars.toNat := by
                rw [hs_eq, lit_ushiftRight_one]; omega
              have hv_lt' : (arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat <
                  h.cur_vars.toNat := by
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv_lt
              have hlvl_lt :
                  (arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat < vs.level.length := by
                rw [hlv_len]; omega
              have hfl_lt :
                  (arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat < vs.flags.length := by
                rw [hfl_len]; omega
              have hval_lt :
                  (arL[src.toNat + i + 3]'(by omega)).toNat < vs.values.length := by
                rw [hva_len]
                have hl_eq : arL[src.toNat + i + 3]'(by omega) =
                    vs.arena[src.toNat + 3 + i]'hs_orig_lt := by
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs_eq
                rw [hl_eq]; omega
              have hs_lit_eq : (arL[src.toNat + i + 3]'(by omega)).toNat =
                  (vs.arena[src.toNat + 3 + i]'hs_orig_lt).toNat := by
                congr 1; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs_eq
              have hlit_lt' :
                  (vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
                rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some]; exact hlit_lt
              have hdom := hcore.trail_inv.vals_domain (arL[src.toNat + i + 3]'(by omega)).toNat
                (by rw [hs_lit_eq]; exact hlit_lt)
              rw [List.getElem?_eq_getElem hval_lt, Option.getD_some] at hdom
              refine wp_join_state1 (t := i32) (fun nsz => BitVec.ofNat 32 nsz)
                (fun nsz m2 => SweepInv (nsz, i + 1) m2) ?_ ?_
              · intro Js_next nsz m2 hInv2
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps
                  ftactic =>
                    have hbi : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by bv_omega
                    rw [hbi]
                    exact hJ (nsz, i + 1) m2
                      (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i)) hInv2
              · intro Js_next _
                refine wp_join0 (fun m1 => m1 = mL) ?_ ?_
                · intro Js_else m1 hm1; subst m1
                  rw [Blocks.get_here]; dsimp only
                  refine wp_join0 (fun m2 => m2 = mL) ?_ ?_
                  · intro Js_keep m2 hm2; subst m2
                    rw [Blocks.get_here]
                    sym =>
                      fsteps
                      ftactic =>
                        let lit := vs.arena[src.toNat + 3 + i]'hs_orig_lt
                        have hlit_eq : vs.arena[src.toNat + 3 + i]? = some lit :=
                          List.getElem?_eq_getElem hs_orig_lt
                        have hstep := sc_step_keep_core hsro har_len hal_le hds hi_lt hnz_i
                          harL hout hlits hsub hdrop hlit_eq hlit_lt
                        let ar' := arL.set (dst.toNat + 3 + new_sz) lit
                        have h_idx :
                            ((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)) * 4).toNat /
                              4 = dst.toNat + 3 + new_sz := by bv_omega
                        have har'_eq :
                            arL.set
                              (((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)) *
                                4).toNat / 4)
                              (arL[src.toNat + i + 3]'(by omega)) = ar' := by
                          dsimp only [ar', lit]; rw [h_idx]; congr 1
                          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs_eq
                        have h_nsz : (BitVec.ofNat 32 new_sz).toNat +
                            BitVec.toNat (1 : BitVec 32) = new_sz + 1 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnz32]; rfl
                        rw [h_nsz]
                        refine ⟨by omega, by omega, ar', hstep.1, hstep.2.1, hstep.2.2.1,
                          hstep.2.2.2.1, hstep.2.2.2.2, ?_⟩
                        rw [← har'_eq]; framecalc
                  · intro Js_keep _
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic =>
                          have hn_rsn : vs.arena[src.toNat] &&& 2097152#32 = 0#32 := by assumption
                          have hn_rsn' :
                              (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 := by
                            rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]
                            exact hn_rsn
                          exact sc_q_sat_early hb hlen hds hsro hcore hQ (Or.inl hn_rsn')
                            (by omega) harL hout (pack4 arL mL hmL)
                      · ftactic => rfl
                      · ftactic => rfl
                · intro Js_else _
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlvl0 : vs.level[(arL[src.toNat + i + 3]'(by omega) >>>
                            1#32).toNat]'hlvl_lt = 0#32 := by assumption
                        have hgt0 : BitVec.slt 0#32 (BitVec.signExtend 32
                            (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt)) =
                            true := by
                          have hc : BitVec.slt 0#32 (BitVec.signExtend 32
                              vs.values[arL[src.toNat + i + 3].toNat]) = true := by assumption
                          simpa only using hc
                        have hval1 := (sc_bv8_dom_gt0 hdom).mp hgt0
                        have hval1' :
                            vs.values[(vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat]?.getD 0#8 =
                              1#8 := by
                          rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some, ← hs_lit_eq,
                            List.getElem?_eq_getElem hval_lt, Option.getD_some]; exact hval1
                        have hl0' :
                            (vs.level[(vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat / 2]?.getD
                              0#32).toNat = 0 := by
                          rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some,
                            ← hs_lit_eq, ← lit_ushiftRight_one,
                            List.getElem?_eq_getElem hlvl_lt, Option.getD_some, hlvl0]; rfl
                        exact sc_q_sat_early hb hlen hds hsro hcore hQ
                          (Or.inr ⟨i, hi_lt, by omega, hl0', hval1'⟩)
                          (by omega) harL hout (pack4 arL mL hmL)
                    · ftactic =>
                        have hlvl0 : vs.level[(arL[src.toNat + i + 3]'(by omega) >>>
                            1#32).toNat]'hlvl_lt = 0#32 := by assumption
                        have hbv_gt : BitVec.slt 0#32 (BitVec.signExtend 32
                            (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt)) ≠
                            true := by
                          have hc_f : BitVec.slt 0#32 (BitVec.signExtend 32
                              vs.values[arL[src.toNat + i + 3].toNat]) = false := by assumption
                          have hc_f' : BitVec.slt 0#32 (BitVec.signExtend 32
                              (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt)) =
                              false := by simpa only using hc_f
                          exact fun ht => Bool.false_ne_true (hc_f'.symm.trans ht)
                        have hbv_ne : BitVec.signExtend 32
                            (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt) ≠
                            0#32 := by
                          have hc_ne : ¬ BitVec.signExtend 32
                              (vs.values[arL[src.toNat + i + 3].toNat]) = 0#32 := by assumption
                          exact fun he => hc_ne (by simpa only using he)
                        have hval_ff :
                            vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt =
                              0xFF#8 := by
                          rcases hdom with h0 | h1 | hff
                          · exact absurd (h0 ▸ rfl) hbv_ne
                          · exact absurd (h1 ▸ rfl) hbv_gt
                          · exact hff
                        have hval_ff' :
                            vs.values[(vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat]?.getD 0#8 =
                              0xFF#8 := by
                          rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some, ← hs_lit_eq,
                            List.getElem?_eq_getElem hval_lt, Option.getD_some]; exact hval_ff
                        have hl0' :
                            (vs.level[(vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat / 2]?.getD
                              0#32).toNat = 0 := by
                          rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some,
                            ← hs_lit_eq, ← lit_ushiftRight_one,
                            List.getElem?_eq_getElem hlvl_lt, Option.getD_some, hlvl0]; rfl
                        have hstep := sc_step_drop_core hsro har_len hal_le hi_lt hsub hdrop
                          hlit_lt' hl0' hval_ff'
                        exact ⟨by omega, by omega, arL, harL, hout, hlits, hstep.1, hstep.2, hmL⟩
                    · ftactic => rfl
                    · ftactic => rfl
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hc : ¬ i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              subst hi_eq
              have hnz0 : new_sz = 0 := by
                have he : BitVec.ofNat 32 new_sz = 0#32 := by assumption
                have h32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i old_sz.isLt
                simpa [Nat.mod_eq_of_lt h32] using congrArg BitVec.toNat he
              have hdrop0 : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map
                  BitVec.toNat,
                  l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
                    vs.values[l]?.getD 0#8 = 0xFF#8 := fun l hl => by
                rcases hdrop l hl with hin | hfl
                · simp [hnz0] at hin
                · exact hfl
              exact sc_bt0_unsat_wp Γ hBt hp src dst old_sz h F0 F_cur vs R Q X hb hlen hds hsro
                hdm hcore horig hQ arL harL (fun k hk => hout k (hk.elim Or.inl fun h1 =>
                  Or.inr (by omega))) hdrop0 (pack4 arL mL hmL)
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hc : ¬ i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              subst hi_eq
              have hnz1 : new_sz = 1 := by
                have he : BitVec.ofNat 32 new_sz = 1#32 := by assumption
                have h32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i old_sz.isLt
                simpa [Nat.mod_eq_of_lt h32] using congrArg BitVec.toNat he
              subst hnz1
              have har_bd : dst.toNat + 3 < arL.length := by omega
              have hulit_lt : (arL[dst.toNat + 3]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
                hlits 0 (by omega)
              have hm_ar := pack4 arL mL hmL
              have hrefs : arenaClauseRefs arL dst.toNat = arenaClauseRefs vs.arena dst.toNat :=
                arenaClauseRefs_congr fun r hr =>
                  let hwf := hcore.arena.refs_wf r hr
                  arenaNextOff_congr_block (hout r (Or.inl (by omega)))
                    (hout (r + 2) (Or.inl (by omega)))
                    fun k hk1 hk2 => hout k (Or.inl (by
                      have : k < dst.toNat := Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1; omega))
              have hcore_ar := sweepClauseCoreInv_with_ar_watch (vs' := vs.set .arena arL) hcore
                (by omega) har_len harL (fun k hk => hout k (Or.inl (by omega)))
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore.watch_layout
                (fun l hl => sc_watchSliceLtOk_ar_congr hrefs (hcore.watch_slices l hl))
              refine wp_join0 (fun mBt => ∃ hBt vsBt,
                  ScBt0Ok F0 F_cur dst.toNat h vs R hp h (vs.set .arena arL) hBt vsBt mBt) ?_ ?_
              · rintro Js mBt ⟨hBt, vsBt, hok⟩
                rw [Blocks.get_here]
                rw [← hok.vals_ptr]
                exact sc_unit_after_bt_wp Γ hAssign hp src dst old_sz Q X h F0 F_cur vs R hb hds
                  hsro hdm horig hQ hnz_i hout hulit_lt hsub hdrop har_bd hok
              · intro Js hJs
                exact sc_bt0_body_wp Γ hBt hp dst.toNat h h F0 F_cur vs (vs.set .arena arL) R Q X
                  (collectSweepHdrFrame_refl h) hb (arrLensOk_sweep_set_arena hlen harL)
                  (fun a ha => by
                    have hne : a ≠ .arena := fun e => ha (by rw [e]; decide)
                    exact ArrVals.get_set_ne vs hne arL)
                  hcore_ar (fun _ => Nat.le_refl _) (fun h0 => h0) hm_ar Js hJs
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hlt : ¬ i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              subst hi_eq
              have hnz2 : new_sz = 2 := by
                have he : BitVec.ofNat 32 new_sz = 2#32 := by assumption
                have h32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i old_sz.isLt
                simpa [Nat.mod_eq_of_lt h32] using congrArg BitVec.toNat he
              subst hnz2
              have hprep := sc_bin_prepare hb hlen hds hsro hcore horig hnz_i harL hout hlits
                hsub hdrop
              rcases hprep with ⟨har_bd0, har_bd1, hl0_lt, hl1_lt, hsub01, hmem0, hmem1, hdrop2,
                hent01, hrs_bin_len, hcoreBin⟩
              let l0 := arL[dst.toNat + 3]?.getD 0#32
              let l1 := arL[dst.toNat + 4]?.getD 0#32
              have hl0_eq_g : l0 = arL[dst.toNat + 3]'har_bd0 := by
                dsimp only [l0]; rw [List.getElem?_eq_getElem har_bd0, Option.getD_some]
              have hl1_eq_g : l1 = arL[dst.toNat + 4]'har_bd1 := by
                dsimp only [l1]; rw [List.getElem?_eq_getElem har_bd1, Option.getD_some]
              let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
              have hm_ar := pack4 arL mL hmL
              refine wp_join0 (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
                  ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mR) ?_ ?_
              · intro Js mR hmR
                rw [Blocks.get_here]
                have hcall := sc_bin_branch_wp Γ hBt hPush hPop hp src dst old_sz mR Q X h F0
                  F_cur vs R hb hlen hds hsro hQ hnz_i arL rsnsBin harL hrs_bin_len hout
                  hcoreBin hl0_lt hl1_lt hsub01 hmem0 hmem1 hdrop2 hent01 rfl hmR
                have he0 : arL[dst.toNat + 3]?.getD 0#32 = arL[dst.toNat + 3]'har_bd0 := hl0_eq_g
                have he1 : arL[dst.toNat + 4]?.getD 0#32 = arL[dst.toNat + 4]'har_bd1 := hl1_eq_g
                rw [he0, he1] at hcall
                exact hcall
              · intro Js hJs
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h_rsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 := by
                        have hc : ¬ vs.arena[src.toNat] &&& 2097152#32 = 0#32 := by assumption
                        rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]
                        exact hc
                      have hcall := sc_bin_rsn_wp Γ hp src h vs R Q X hb hlen arL l0 l1 hl0_lt
                        hl1_lt h_rsn mL hm_ar Js hJs
                      rw [hl0_eq_g, hl1_eq_g] at hcall
                      exact hcall
                  · ftactic =>
                      have hn_rsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 := by
                        have hc : vs.arena[src.toNat] &&& 2097152#32 = 0#32 := by assumption
                        rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]
                        exact hc
                      have hbin_eq : rsnsBin = vs.reason := by
                        dsimp only [rsnsBin, scBinRsn]; rw [ite_eq_left hn_rsn]
                      rw [hbin_eq]; exact hm_ar
          · ftactic =>
              have hi_eq : i = old_sz.toNat := by
                have hm : i % 2 ^ 32 = i :=
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hlt : ¬ i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              subst hi_eq
              have hnz3 : 3 ≤ new_sz := by
                have h0 : BitVec.ofNat 32 new_sz ≠ 0#32 := by assumption
                have h1 : BitVec.ofNat 32 new_sz ≠ 1#32 := by assumption
                have h2 : BitVec.ofNat 32 new_sz ≠ 2#32 := by assumption
                have h32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i old_sz.isLt
                have hn0 : new_sz ≠ 0 := fun e => h0 (by subst e; rfl)
                have hn1 : new_sz ≠ 1 := fun e => h1 (by subst e; rfl)
                have hn2 : new_sz ≠ 2 := fun e => h2 (by subst e; rfl)
                omega
              exact sc_q_keep hb hlen hds hsro hcore horig hQ hnz3 hnz_i harL hout
                hlits hsub hdrop (pack4 arL mL hmL)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
