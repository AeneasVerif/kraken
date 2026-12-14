/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Sweep
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps

/-!
# Shared Pure Helpers, Invariants & `ArrSet` Carves for `Proofs.Analyze` (`Proofs.Analyze.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Provides:
1. Pure `BitVec` / `Nat` / `List` / arena indexing lemmas.
2. Small-footprint `AnaMarksCov` predicate and push/pop/clear lemmas.
3. `AnalyzeCutInvW`, `FailedLit*` / `Analyze*` header-frame and level-`0` UNSAT / assign lemmas.
4. `ArrSet` carving & merging theorems for `AnalyzeReasonsMem`, `RestoreBumpMem`, `FailedLitMem`,
   and `AnalyzeMem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Analyze

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Reduce

public theorem M6ExtW2aRel.refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

public theorem M6ExtW2aRel.trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : M6ExtW2aRel e1 e2) (h23 : M6ExtW2aRel e2 e3) : M6ExtW2aRel e1 e3 := by
  intro hi
  obtain ⟨hi2, hp12⟩ := h12 hi
  obtain ⟨hi3, hp23⟩ := h23 hi2
  exact ⟨hi3, fun k h1 h8 => (hp23 k h1 h8).trans (hp12 k h1 h8)⟩

namespace RestoreBumpHdrFrame

public theorem refl (h : FullHdr) : RestoreBumpHdrFrame h h := ⟨rfl, rfl, rfl⟩

public theorem trans {h1 h2 h3 : FullHdr}
    (h12 : RestoreBumpHdrFrame h1 h2) (h23 : RestoreBumpHdrFrame h2 h3) :
    RestoreBumpHdrFrame h1 h3 :=
  ⟨h12.cfg.trans h23.cfg, h23.core.trans h12.core, h23.extend_len.trans h12.extend_len⟩

end RestoreBumpHdrFrame

public theorem restoreBumpArrays_nodup : restoreBumpArrays.Nodup := by decide
public theorem failedLitArrays_nodup : failedLitArrays.Nodup := by decide
public theorem analyzeArrays_nodup : analyzeArrays.Nodup := by decide
public theorem restoreBumpArrays_subset_failedLit :
    restoreBumpArrays ⊆ failedLitArrays := by decide
public theorem failedLitArrays_subset_analyze : failedLitArrays ⊆ analyzeArrays := by decide
public theorem oneLitArrays_subset_analyze : oneLitArrays ⊆ analyzeArrays := by decide
public theorem learnClauseArrays_subset_analyze : learnClauseArrays ⊆ analyzeArrays := by decide

public theorem AnalyzeLengthsOk.toFailedLit {h : FullHdr} {vs : ArrVals}
    (hl : AnalyzeLengthsOk h vs) : FailedLitLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt
    arena_cap_lt := hl.arena_cap_lt
    scratch_cap_lt := hl.scratch_cap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le
    tmp_len_le := hl.tmp_len_le
    min_clr_len_le := hl.min_clr_len_le
    values_len := hl.values_len
    mark_len := hl.mark_len
    flags_len := hl.flags_len
    level_len := hl.level_len
    reason_len := hl.reason_len
    tmp_lits_len := hl.tmp_lits_len
    repr_len := hl.repr_len
    arena_len_arr := hl.arena_len_arr
    heap_len_arr := hl.heap_len_arr
    pos_len := hl.pos_len
    q_prev_len := hl.q_prev_len
    q_next_len := hl.q_next_len
    q_stamp_len := hl.q_stamp_len
    wsort_len := hl.wsort_len
    work_stk1_len := hl.work_stk1_len
    score_len := hl.score_len
    scratch_buf_len := hl.scratch_buf_len
    trail_end_le := hl.trail_end_le
    propagated_le := hl.propagated_le
    trail_len := hl.trail_len
    trail_pos_len := hl.trail_pos_len
    frame_trail_len := hl.frame_trail_len
    frame_dec_len := hl.frame_dec_len
    phases_len := hl.phases_len
    phases_target_len := hl.phases_target_len
    phases_best_len := hl.phases_best_len }

public theorem LearnCutCoreInvW.toFailedLit {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hc : LearnCutCoreInvW F0 F_cur cut h vs) :
    FailedLitCutCoreInvW F0 F_cur cut h vs :=
  ⟨⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.cur_level_le,
    hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain, hc.vals_neg_iff, hc.trail_vals_true,
    hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest, hc.levels_inhabited,
    hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none, hc.frame_trail_lt,
    hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv_below, hc.reason_lit_mem_below⟩,
   hc.cut_le, hc.reason_inv_cut, hc.reason_lit_mem_cut⟩

public theorem AnalyzeOtfsInvW.toLearnClause {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeOtfsInvW F0 F_cur hp h ext vs) :
    LearnClauseOtfsInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths.toLearnClauseLengthsOk, hi.core, hi.last_learned, hi.first_red_ok,
   hi.frame_dec_ok, hi.lit_mark_zero⟩

public theorem AnalyzeSparseInvW.toLearnClause {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeSparseInvW F0 F_cur hp h ext vs) :
    LearnClauseSparseInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths.toLearnClauseLengthsOk, hi.core, hi.first_red_ok, hi.frame_dec_ok,
   hi.lit_mark_zero⟩

public theorem AnalyzeSparseInvW.toOtfs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeSparseInvW F0 F_cur hp h ext vs) :
    AnalyzeOtfsInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths, (ReduceSparseCoreInvW.toLearnSparse hi.core).toLearnOtfsCoreInvW,
   hi.core.last_learned, hi.first_red_ok, hi.frame_dec_ok, hi.mrk_zero, hi.lit_mark_zero⟩

public theorem AnalyzePost.otfsInvW {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h' : FullHdr} {ext' : List (BitVec 64)} {vs vs' : ArrVals} {r : BitVec 64}
    (hpst : AnalyzePost F0 F_cur hp h h' ext' vs vs' r) :
    AnalyzeOtfsInvW F0 F_cur hp h' ext' vs' := by
  rcases hpst.ret_cases with rfl | rfl | rfl
  · exact hpst.on_0 rfl
  · exact (hpst.on_1 rfl).1.toOtfs
  · exact (hpst.on_20 rfl).2.1

end LeanQbe.T.Examples.Kissat.Spec.Analyze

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

/-! ## 1. Pure `BitVec`, `Nat`, `List` & Arena Helpers -/

public theorem bv32_add1_toNat {x : BitVec 32} {ub : Nat} (hx : x.toNat < ub) (hub : ub < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  have : x.toNat + 1 < 2 ^ 32 := by omega
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt this]

public theorem bv32_lit_ne_ff {l cv : Nat} (hlt : l < 2 * cv) (hcv : cv ≤ 2 ^ 30) :
    BitVec.ofNat 32 l ≠ 0xFFFFFFFF#32 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  have hlt32 : l < 2 ^ 32 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at h1
  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
  omega

public theorem bv8_zext32_eq0_iff : ∀ x : BitVec 8, x.setWidth 32 = 0#32 ↔ x = 0#8 := by
  decide

public theorem bv8_slt0_neg_iff {x : BitVec 8} (hx : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8) :
    BitVec.slt x 0#8 = true ↔ x.signExtend 32 ≠ 0#32 ∧ x ≠ 1#8 := by
  rcases hx with rfl | rfl | rfl <;> decide

public theorem bv8_pos_of_not_sle {x : BitVec 8} (hx : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8)
    (hs : BitVec.slt x 0#8 = false) (hz : x.signExtend 32 ≠ 0#32) : x = 1#8 := by
  rcases hx with rfl | rfl | rfl <;> simp_all <;> revert hs hz <;> decide

public theorem bv8_eq1_of_not_sle0 {x : BitVec 8} (hx : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8)
    (h : ¬ BitVec.sle (x.signExtend 32) 0#32 = true) : x = 1#8 := by
  rcases hx with rfl | rfl | rfl <;> first | rfl | exact absurd (by decide) h

public theorem bv8_eqff_of_slt0 {x : BitVec 8} (hx : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8)
    (h : BitVec.slt (x.signExtend 32) 0#32 = true) : x = 0xFF#8 := by
  rcases hx with rfl | rfl | rfl <;> first | rfl | exact absurd h (by decide)

public theorem take_succ_forall_pure {α : Type} [Inhabited α] {xs : List α} {P : α → Prop}
    {k : Nat} (hpre : ∀ j < k, P (xs[j]?.getD default))
    (hkP : P (xs[k]?.getD default)) : ∀ j < k + 1, P (xs[j]?.getD default) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
  · exact hpre j hlt
  · exact hkP

public theorem arenaClauseLits_length {ar : List (BitVec 32)} {cref : Nat}
    (h : cref + 3 + arenaClauseSize ar cref ≤ ar.length) :
    (arenaClauseLits ar cref).length = arenaClauseSize ar cref := by
  unfold arenaClauseLits
  rw [List.length_map, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

public theorem arenaClauseLits_getElem {ar : List (BitVec 32)} {cref j : Nat}
    (_hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length)
    (_hj : j < arenaClauseSize ar cref)
    (hj_len : j < (arenaClauseLits ar cref).length := by
      rw [arenaClauseLits_length _hbd]; exact _hj)
    (hk_ar : cref + 3 + j < ar.length := by omega) :
    (arenaClauseLits ar cref)[j]'hj_len = (ar[cref + 3 + j]'hk_ar).toNat := by
  unfold arenaClauseLits
  simp [List.getElem_take, List.getElem_drop]

public theorem fl_unsat_of_unit_pair {F_cur : List (List Nat)} {F0 : CNF Nat}
    (hunsat : (cnfOfClauses F_cur).Unsat → F0.Unsat)
    {u : Nat} (hu1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [u]))
    (hu2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [u ^^^ 1])) :
    F0.Unsat := by
  refine hunsat (unsat_of_entails_nil (entails_of_mem_or_false hu1 fun l hl => ?_))
  rw [List.mem_singleton.mp hl]
  right
  simpa [litNeg] using hu2

/-! ## 2. Conflict-Analysis Mark Coverage (`AnaMarksCov`) -/

/-- Small-footprint variable-mark coverage: `ws1[0 ..< h.min_clr_len)` is a `Nodup` list of
`< h.cur_vars` marked variables covering every nonzero `mrk[v]` for `v < h.max_vars`. -/
@[expose] public def AnaMarksCov (h : FullHdr) (mrk : List (BitVec 8))
    (ws1 : List (BitVec 32)) : Prop :=
  h.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
  ((ws1.take h.min_clr_len.toNat).map BitVec.toNat).Nodup ∧
  (∀ k < h.min_clr_len.toNat,
    (ws1[k]?.getD 0#32).toNat < h.cur_vars.toNat ∧
    mrk[(ws1[k]?.getD 0#32).toNat]?.getD 0#8 ≠ 0#8) ∧
  (∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 ≠ 0#8 →
    ∃ i < h.min_clr_len.toNat, (ws1[i]?.getD 0#32).toNat = v)

public theorem anaMarksCov_empty {h : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hz : MrkZero h mrk) (hmcl : h.min_clr_len = 0#64) : AnaMarksCov h mrk ws1 := by
  have hm0 : h.min_clr_len.toNat = 0 := by rw [hmcl]; rfl
  refine ⟨by rw [hm0]; exact Nat.zero_le _, by simp [hm0], fun k hk => by omega, ?_⟩
  intro v hv hnz
  exact absurd (hz v hv) hnz

public theorem mrkZero_of_anaMarksCov_zero {h : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} (hcov : AnaMarksCov h mrk ws1) (hmcl : h.min_clr_len = 0#64) :
    MrkZero h mrk := by
  have hm0 : h.min_clr_len.toNat = 0 := by rw [hmcl]; rfl
  intro v hv
  by_cases h0 : mrk[v]?.getD 0#8 = 0#8
  · exact h0
  · obtain ⟨i, hi, _⟩ := hcov.2.2.2 v hv h0
    omega

public theorem anaMarksCov_lt_cur_vars {h : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hcov : AnaMarksCov h mrk ws1)
    {v : Nat} (hv : v < h.cur_vars.toNat) (hun : mrk[v]?.getD 0#8 = 0#8) :
    h.min_clr_len.toNat < h.cur_vars.toNat := by
  rcases hcov with ⟨hmcl_le, hnd, hent, _⟩
  have hwlen : h.min_clr_len.toNat ≤ ws1.length := by omega
  have htk_len : (ws1.take h.min_clr_len.toNat).length = h.min_clr_len.toNat := by
    rw [List.length_take, Nat.min_eq_left hwlen]
  have hmap_len : ((ws1.take h.min_clr_len.toNat).map BitVec.toNat).length =
      h.min_clr_len.toNat := by rw [List.length_map, htk_len]
  refine inj_lt_of_missing (fun i => (ws1[i]?.getD 0#32).toNat) ?_
    (fun i hi => (hent i hi).1) hv fun i hi heq => ?_
  · intro i j hi hj heq
    by_cases hij : i = j
    · exact hij
    · have hpw := List.pairwise_iff_getElem.mp hnd
      have hi_stk := Nat.lt_of_lt_of_le hi hwlen
      have hj_stk := Nat.lt_of_lt_of_le hj hwlen
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have hne := hpw i j (by rw [hmap_len]; exact hi) (by rw [hmap_len]; exact hj) hlt
        simp [List.getElem_take, List.getElem?_eq_getElem hi_stk,
          List.getElem?_eq_getElem hj_stk] at heq hne
        exact absurd heq hne
      · have hne := hpw j i (by rw [hmap_len]; exact hj) (by rw [hmap_len]; exact hi) hgt
        simp [List.getElem_take, List.getElem?_eq_getElem hi_stk,
          List.getElem?_eq_getElem hj_stk] at heq hne
        exact absurd heq.symm hne
  · have hm := (hent i hi).2
    rw [heq, hun] at hm
    exact hm rfl

public theorem anaMarksCov_push {h : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : AnaMarksCov h mrk ws1) {v : Nat} (hv : v < h.cur_vars.toNat)
    (hun : mrk[v]?.getD 0#8 = 0#8) {val : BitVec 8} (hval : val ≠ 0#8) :
    h.min_clr_len.toNat < h.cur_vars.toNat ∧
    AnaMarksCov (h.set_min_clr_len (h.min_clr_len + 1#64)) (mrk.set v val)
      (ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)) := by
  have hmcl_lt : h.min_clr_len.toNat < h.cur_vars.toNat :=
    anaMarksCov_lt_cur_vars hcv_le hws1_len hcov hv hun
  refine ⟨hmcl_lt, ?_⟩
  rcases hcov with ⟨hmcl_le, hnd, hent, hcov_b⟩
  unfold dimacsBound at hmv_lt
  have hv32 : v < 2 ^ 32 := by omega
  have hmcl1 : (h.min_clr_len + 1#64).toNat = h.min_clr_len.toNat + 1 :=
    bv64_add1_toNat_lt hmcl_lt
  have hmiss : ∀ i < h.min_clr_len.toNat, (ws1[i]?.getD 0#32).toNat ≠ v := by
    intro i hi heq
    have hm := (hent i hi).2; rw [heq, hun] at hm; exact hm rfl
  have hwlen : h.min_clr_len.toNat ≤ ws1.length := by omega
  have hstk_len : h.min_clr_len.toNat < ws1.length := by omega
  have hmrk_lt : v < mrk.length := by omega
  have htk_eq : (ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)).take h.min_clr_len.toNat =
      ws1.take h.min_clr_len.toNat := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_take, List.length_set, Nat.min_eq_left hwlen]
    · intro i hi1 _
      have him : i < h.min_clr_len.toNat := by
        have := List.length_take_le h.min_clr_len.toNat ws1; omega
      simp [List.getElem_take, List.getElem_set_ne (by omega : h.min_clr_len.toNat ≠ i)]
  have htake : ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)).take
      (h.min_clr_len.toNat + 1)).map BitVec.toNat =
      (ws1.take h.min_clr_len.toNat).map BitVec.toNat ++ [v] := by
    have hlt : h.min_clr_len.toNat <
        (ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)).length := by
      simpa [List.length_set] using hstk_len
    rw [List.take_succ_eq_append_getElem hlt]
    simp only [List.map_append, List.map_singleton]
    rw [List.getElem_set_self (by simpa [List.length_set] using hstk_len),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32, htk_eq]
  change (h.min_clr_len + 1#64).toNat ≤ h.cur_vars.toNat ∧
    (((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v)).take
      (h.min_clr_len + 1#64).toNat).map BitVec.toNat).Nodup ∧
    (∀ k < (h.min_clr_len + 1#64).toNat,
      ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[k]?.getD 0#32).toNat < h.cur_vars.toNat ∧
      (mrk.set v val)[((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[k]?.getD
        0#32).toNat]?.getD 0#8 ≠ 0#8) ∧
    (∀ w < h.max_vars.toNat, (mrk.set v val)[w]?.getD 0#8 ≠ 0#8 →
      ∃ i < (h.min_clr_len + 1#64).toNat,
        ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[i]?.getD 0#32).toNat = w)
  rw [hmcl1]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [htake, List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq
    rw [List.mem_map] at ha
    obtain ⟨x, hx, hxv⟩ := ha
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    have hilen : i < h.min_clr_len.toNat := by
      rw [List.length_take, Nat.min_eq_left hwlen] at hi; exact hi
    have hix' : ws1[i]'(by omega) = x := by simpa [List.getElem_take] using hix
    have heq' : (ws1[i]?.getD 0#32).toNat = v := by
      rw [List.getElem?_eq_getElem (by omega : i < ws1.length)]
      simpa [hix', heq] using hxv
    exact hmiss i hilen heq'
  · intro k hk
    by_cases hlt : k < h.min_clr_len.toNat
    · have hk1 : ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[k]?.getD 0#32).toNat =
          (ws1[k]?.getD 0#32).toNat := by
        simp [List.getElem?_set_ne (by omega : h.min_clr_len.toNat ≠ k)]
      have hne_v : (ws1[k]?.getD 0#32).toNat ≠ v := hmiss k hlt
      refine ⟨by simpa [hk1] using (hent k hlt).1, ?_⟩
      simpa [hk1, List.getElem?_set_ne (Ne.symm hne_v)] using (hent k hlt).2
    · have hk_eq : k = h.min_clr_len.toNat := by omega
      subst hk_eq
      have hsk : ((ws1.set h.min_clr_len.toNat (BitVec.ofNat 32 v))[
          h.min_clr_len.toNat]?.getD 0#32).toNat = v := by
        simp [List.getElem?_set_self hstk_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]
      refine ⟨by simpa [hsk] using hv, ?_⟩
      simpa [hsk, List.getElem?_set_self hmrk_lt] using hval
  · intro w hw hmw
    by_cases hwv : w = v
    · subst hwv
      refine ⟨h.min_clr_len.toNat, by omega, ?_⟩
      simp [List.getElem?_set_self hstk_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]
    · have hmw0 : mrk[w]?.getD 0#8 ≠ 0#8 := by
        simpa [List.getElem?_set_ne (Ne.symm hwv)] using hmw
      obtain ⟨i, hi, hieq⟩ := hcov_b w hw hmw0
      refine ⟨i, by omega, ?_⟩
      simpa [List.getElem?_set_ne (by omega : h.min_clr_len.toNat ≠ i)] using hieq

public theorem anaMarksCov_pop {h : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : AnaMarksCov h mrk ws1) (hpos : 0 < h.min_clr_len.toNat) :
    let mcl' := h.min_clr_len - 1#64
    let rv := (ws1[mcl'.toNat]?.getD 0#32).toNat
    rv < h.cur_vars.toNat ∧
    AnaMarksCov (h.set_min_clr_len mcl') (mrk.set rv 0#8) ws1 := by
  intro mcl' rv
  rcases hcov with ⟨hmcl_le, hnd, hent, hcov_b⟩
  have hmcl'_eq : mcl'.toNat = h.min_clr_len.toNat - 1 := bv64_sub1_toNat_of_pos hpos
  have hmcl'_lt : mcl'.toNat < h.min_clr_len.toNat := by omega
  have hrv_lt : rv < h.cur_vars.toNat := (hent mcl'.toNat hmcl'_lt).1
  have hwlen : h.min_clr_len.toNat ≤ ws1.length := by omega
  have htk_len : (ws1.take h.min_clr_len.toNat).length = h.min_clr_len.toNat := by
    rw [List.length_take, Nat.min_eq_left hwlen]
  have hmap_len : ((ws1.take h.min_clr_len.toNat).map BitVec.toNat).length =
      h.min_clr_len.toNat := by rw [List.length_map, htk_len]
  have hrv_ne : ∀ k < mcl'.toNat, (ws1[k]?.getD 0#32).toNat ≠ rv := by
    intro k hk heq
    have hpw := List.pairwise_iff_getElem.mp hnd
    have hne := hpw k mcl'.toNat (by rw [hmap_len]; omega) (by rw [hmap_len]; exact hmcl'_lt) hk
    have hk_stk : k < ws1.length := by omega
    have hm_stk : mcl'.toNat < ws1.length := by omega
    simp only [List.getElem_map, List.getElem_take] at hne
    have h1 : (ws1[k]?.getD 0#32).toNat = (ws1[k]'hk_stk).toNat := by
      simp [List.getElem?_eq_getElem hk_stk]
    have h2 : rv = (ws1[mcl'.toNat]'hm_stk).toNat := by
      dsimp only [rv]; simp [List.getElem?_eq_getElem hm_stk]
    rw [h1, h2] at heq
    exact hne heq
  refine ⟨hrv_lt, ?_⟩
  change mcl'.toNat ≤ h.cur_vars.toNat ∧
    ((ws1.take mcl'.toNat).map BitVec.toNat).Nodup ∧
    (∀ k < mcl'.toNat,
      (ws1[k]?.getD 0#32).toNat < h.cur_vars.toNat ∧
      (mrk.set rv 0#8)[(ws1[k]?.getD 0#32).toNat]?.getD 0#8 ≠ 0#8) ∧
    (∀ v < h.max_vars.toNat, (mrk.set rv 0#8)[v]?.getD 0#8 ≠ 0#8 →
      ∃ i < mcl'.toNat, (ws1[i]?.getD 0#32).toNat = v)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have htake : (ws1.take h.min_clr_len.toNat).map BitVec.toNat =
        (ws1.take mcl'.toNat).map BitVec.toNat ++ [rv] := by
      have hsucc : h.min_clr_len.toNat = mcl'.toNat + 1 := by omega
      have hlt : mcl'.toNat < ws1.length := by omega
      rw [hsucc, List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton]
      simp [rv, List.getElem?_eq_getElem hlt]
    rw [htake, List.nodup_append] at hnd
    exact hnd.1
  · intro k hk
    have hne := hrv_ne k hk
    refine ⟨(hent k (by omega)).1, ?_⟩
    simpa [List.getElem?_set_ne (Ne.symm hne)] using (hent k (by omega)).2
  · intro v hv hnz
    have hne_rv : v ≠ rv := by
      intro heq; subst heq
      have hrv_len : rv < mrk.length := by omega
      simp [List.getElem?_set_self hrv_len] at hnz
    have hnz0 : mrk[v]?.getD 0#8 ≠ 0#8 := by
      simpa [List.getElem?_set_ne (Ne.symm hne_rv)] using hnz
    obtain ⟨i, hi, hieq⟩ := hcov_b v hv hnz0
    have hi_ne : i ≠ mcl'.toNat := by
      intro heq; subst heq; exact hne_rv hieq.symm
    exact ⟨i, by omega, hieq⟩

public theorem anaMarksCov_congr_hdr {h h' : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} (hmv : h'.max_vars = h.max_vars)
    (hcv : h'.cur_vars = h.cur_vars) (hmcl : h'.min_clr_len = h.min_clr_len)
    (hcov : AnaMarksCov h mrk ws1) : AnaMarksCov h' mrk ws1 := by
  unfold AnaMarksCov at hcov ⊢
  rw [hmv, hcv, hmcl]
  exact hcov

/-! ## 3. Small-Footprint `AnalyzeCutInvW`, Header-Frame & Level-`0` Soundness Lemmas -/

/-- Cut-strengthened witnessed OTFS invariant over `analyzeArrays` (`35` arrays) + `M6HdrExt`. -/
public structure AnalyzeCutInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : AnalyzeLengthsOk h vs
  core : LearnCutCoreInvW F0 F_cur cut h vs
  last_learned : LastLearnedWf h vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h vs.arena
  frame_dec_ok : FrameDecOk h vs.frame_dec
  mrk_zero : MrkZero h vs.mark
  lit_mark_zero : LitMarkZero h vs.lit_mark

public theorem AnalyzeSparseInvW.toCut {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeSparseInvW F0 F_cur hp h ext vs) :
    AnalyzeCutInvW F0 F_cur h.trail_end.toNat hp h ext vs :=
  let hs := ReduceSparseCoreInvW.toLearnSparse hi.core
  ⟨hi.m6, hi.lengths,
   ⟨hs.toLearnOtfsCoreInvW, Nat.le_refl _, hs.reason_inv, hs.reason_lit_mem⟩,
   hi.core.last_learned, hi.first_red_ok, hi.frame_dec_ok, hi.mrk_zero, hi.lit_mark_zero⟩

public theorem AnalyzeCutInvW.toOtfs {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeCutInvW F0 F_cur cut hp h ext vs) :
    AnalyzeOtfsInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths, hi.core.toLearnOtfsCoreInvW, hi.last_learned, hi.first_red_ok,
   hi.frame_dec_ok, hi.mrk_zero, hi.lit_mark_zero⟩

public theorem AnalyzeCutInvW.toFailedLitPre {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeCutInvW F0 F_cur cut hp h ext vs) (hpos : 0 < h.cur_level.toNat)
    (hcf : LearnConflictOkCut F_cur cut h vs) :
    FailedLitPre F0 F_cur cut hp h ext vs :=
  ⟨hi.m6, hi.lengths.toFailedLit, Spec.Analyze.LearnCutCoreInvW.toFailedLit hi.core,
   hi.frame_dec_ok, hi.mrk_zero, hpos, hcf⟩

public theorem learnConflictOkW_toCut_full {F_cur : List (List Nat)} {F0 : CNF Nat}
    {h : FullHdr} {vs : ArrVals}
    (hc : ReduceSparseCoreInvW F0 F_cur h vs) (hpos : 0 < h.cur_level.toNat)
    (hcf : LearnConflictOkW F_cur h vs) :
    LearnConflictOkCut F_cur h.trail_end.toNat h vs := by
  refine ⟨hcf, ?_⟩
  by_cases hct : h.confl_type = 1#64
  · rw [ite_eq_left hct]
    rcases hcf with ⟨_, h0lt, h1lt, hf0, hf1, _⟩ | ⟨h2, _⟩
    · exact ⟨fun hl0 => hc.vals_pos_on_trail _ (litNeg_lt_two_mul h0lt)
               ((hc.vals_neg_iff _ h0lt).mp hf0) (by rw [nat_xor1_div2, hl0]; exact hpos),
             fun hl1 => hc.vals_pos_on_trail _ (litNeg_lt_two_mul h1lt)
               ((hc.vals_neg_iff _ h1lt).mp hf1) (by rw [nat_xor1_div2, hl1]; exact hpos)⟩
    · exact absurd hct (by rw [h2]; decide)
  · rw [ite_eq_right hct]
    rcases hcf with ⟨h1, _⟩ | ⟨_, href, hng, hfals⟩
    · exact absurd h1 hct
    · intro l hl hll
      have hlt := hc.arena.lits_lt _ href hng l hl
      exact hc.vals_pos_on_trail _ (litNeg_lt_two_mul hlt)
        ((hc.vals_neg_iff l hlt).mp (hfals l hl)) (by rw [nat_xor1_div2, hll]; exact hpos)

public theorem level0_unsat_of_conflict_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) (hcf : LearnConflictOkW F_cur h vs) : F0.Unsat := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hfalse : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
    intro l hl hfl
    have ht := (hc.vals_neg_iff l hl).mp hfl
    have hlt := litNeg_lt_two_mul hl
    have hlv := hc.vals_lvl_le _ hlt ht
    have hlv0 : (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by omega
    exact hc.vals_level0_sound _ hlt ht hlv0
  refine hc.ext_sound.2 (unsat_of_entails_nil ?_)
  rcases hcf with ⟨_, h0lt, h1lt, hf0, hf1, hent⟩ | ⟨_, href, hng, hfals⟩
  · refine entails_of_mem_or_false hent fun l hl => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · right; simpa [litNeg] using hfalse _ h0lt hf0
    · right; simpa [litNeg] using hfalse _ h1lt hf1
  · refine entails_of_mem_or_false (hc.arena.entails _ href hng) fun l hl => ?_
    right
    simpa [litNeg] using hfalse l (hc.arena.lits_lt _ href hng l hl) (hfals l hl)

public theorem failedLitOtfs_vals_zero_not_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : FailedLitOtfsCoreInvW F0 F_cur h vs) {l : Nat}
    (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi hvar
  rcases (litVar_eq_iff _ l).mp hvar with h1 | h2
  · have ht := hc.trail_vals_true i hi
    rw [h1, hz] at ht; cases ht
  · have ht := hc.trail_vals_true i hi
    have hlt := hc.trail_lits_lt i hi
    have hf := (hc.vals_neg_iff l (by omega)).mpr
      (by change vs.values[litNeg l]?.getD 0#8 = 1#8; rw [← h2]; exact ht)
    rw [hz] at hf; cases hf

public theorem failedLitOtfs_trail_end_lt_of_unassigned {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hc : FailedLitOtfsCoreInvW F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat := by
  refine inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj hvar => hc.trail_vars_nodup i j hi hj hvar)
    (fun i hi => by have := hc.trail_lits_lt i hi; omega)
    (by omega : l / 2 < h.cur_vars.toNat)
    (failedLitOtfs_vals_zero_not_trail hc hun)

public theorem fl_assign0_preserves_failedLitSparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hlen : FailedLitLengthsOk h vs)
    (hc : FailedLitSparseCoreInvW F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    {lit : BitVec 32} (hlt : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {flags' : List (BitVec 32)} {phases' : List (BitVec 8)} {unass' : BitVec 64}
    (hfll : flags'.length = h.max_vars.toNat) (hphl : phases'.length = h.max_vars.toNat) :
    let v := lit.toNat / 2
    let h' : FullHdr :=
      { h with trail_end := h.trail_end + 1#64, unassigned := unass',
               unflushed := h.unflushed + 1#64 }
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set v 0#32
        reason := vs.reason.set v 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32)
        phases := phases' }
    FailedLitLengthsOk h' vs' ∧ FailedLitSparseCoreInvW F0 F_cur h' vs' := by
  intro v h' vs'
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    failedLitOtfs_trail_end_lt_of_unassigned hc.toFailedLitOtfsCoreInvW hlt hun
  have hmv_lt := hlen.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hlen.cur_vars_le
  have hte1 : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := bv64_add1_toNat_lt hte_lt
  have hnlit_lt : (lit.toNat ^^^ 1) < 2 * h.cur_vars.toNat := litNeg_lt_two_mul hlt
  have hne_lit : lit.toNat ^^^ 1 ≠ lit.toNat := litNeg_ne_self lit.toNat
  have hv_lt : v < h.max_vars.toNat := by omega
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_lt32 : h.trail_end.toNat < 2 ^ 32 := by omega
  have hnot_var : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v :=
    failedLitOtfs_vals_zero_not_trail hc.toFailedLitOtfsCoreInvW hun
  have htrl_len : h.trail_end.toNat < vs.trail.length := by rw [hlen.trail_len]; exact hte_max
  have hval_len : lit.toNat < vs.values.length := by rw [hlen.values_len]; omega
  have hnval_len : (lit.toNat ^^^ 1) < (vs.values.set lit.toNat 1#8).length := by
    rw [List.length_set, hlen.values_len]; omega
  have hlvl_len : v < vs.level.length := by rw [hlen.level_len]; exact hv_lt
  have hrsn_len : v < vs.reason.length := by rw [hlen.reason_len]; exact hv_lt
  have htp_len : v < vs.trail_pos.length := by rw [hlen.trail_pos_len]; exact hv_lt
  have hlen' : FailedLitLengthsOk h' vs' :=
    { hlen with
      trail_end_le := by change (h.trail_end + 1#64).toNat ≤ h.cur_vars.toNat; omega
      propagated_le := by
        change h.propagated.toNat ≤ (h.trail_end + 1#64).toNat; have := hlen.propagated_le; omega
      values_len := by change ((vs.values.set _ _).set _ _).length = 2 * h.max_vars.toNat
                       simp [List.length_set, hlen.values_len]
      flags_len := hfll
      level_len := by change (vs.level.set _ _).length = h.max_vars.toNat
                      simp [List.length_set, hlen.level_len]
      reason_len := by change (vs.reason.set _ _).length = h.max_vars.toNat
                       simp [List.length_set, hlen.reason_len]
      trail_len := by change (vs.trail.set _ _).length = h.max_vars.toNat
                      simp [List.length_set, hlen.trail_len]
      trail_pos_len := by change (vs.trail_pos.set _ _).length = h.max_vars.toNat
                          simp [List.length_set, hlen.trail_pos_len]
      phases_len := hphl }
  have htrl_lt : ∀ i < h'.trail_end.toNat,
      (vs'.trail[i]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat := by
    intro i hi; change i < (h.trail_end + 1#64).toNat at hi; rw [hte1] at hi
    by_cases he : i = h.trail_end.toNat
    · subst he; simpa [vs', List.getElem?_set_self htrl_len] using hlt
    · simpa [vs', List.getElem?_set_ne (Ne.symm he)] using hc.trail_lits_lt i (by omega)
  have hnodup : ∀ i j, i < h'.trail_end.toNat → j < h'.trail_end.toNat →
      (vs'.trail[i]?.getD 0#32).toNat / 2 = (vs'.trail[j]?.getD 0#32).toNat / 2 → i = j := by
    intro i j hi hj heq
    change i < (h.trail_end + 1#64).toNat at hi; change j < (h.trail_end + 1#64).toNat at hj
    rw [hte1] at hi hj
    by_cases hie : i = h.trail_end.toNat <;> by_cases hje : j = h.trail_end.toNat
    · omega
    · subst hie
      have h1 : (vs'.trail[h.trail_end.toNat]?.getD 0#32).toNat / 2 = v := by
        simp [vs', List.getElem?_set_self htrl_len, v]
      have h2 : (vs'.trail[j]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 := by
        simp [vs', List.getElem?_set_ne (Ne.symm hje)]
      rw [h1, h2] at heq; exact absurd heq.symm (hnot_var j (by omega))
    · subst hje
      have h1 : (vs'.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[i]?.getD 0#32).toNat / 2 := by
        simp [vs', List.getElem?_set_ne (Ne.symm hie)]
      have h2 : (vs'.trail[h.trail_end.toNat]?.getD 0#32).toNat / 2 = v := by
        simp [vs', List.getElem?_set_self htrl_len, v]
      rw [h1, h2] at heq; exact absurd heq (hnot_var i (by omega))
    · simp only [vs', List.getElem?_set_ne (Ne.symm hie), List.getElem?_set_ne (Ne.symm hje)] at heq
      exact hc.trail_vars_nodup i j (by omega) (by omega) heq
  have hlvl_all0 : ∀ i < h'.trail_end.toNat,
      (vs'.level[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
    intro i hi; change i < (h.trail_end + 1#64).toNat at hi; rw [hte1] at hi
    by_cases he : i = h.trail_end.toNat
    · subst he
      have htr : (vs'.trail[h.trail_end.toNat]?.getD 0#32).toNat / 2 = v := by
        simp [vs', List.getElem?_set_self htrl_len, v]
      rw [htr]; simp [vs', List.getElem?_set_self hlvl_len]
    · have htr : (vs'.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[i]?.getD 0#32).toNat / 2 := by
        simp [vs', List.getElem?_set_ne (Ne.symm he)]
      rw [htr]; simp only [vs', List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
      have hle := hc.vals_lvl_le _ (hc.trail_lits_lt i (by omega)) (hc.trail_vals_true i (by omega))
      omega
  have hrsn_all_none : ∀ i < h'.trail_end.toNat,
      vs'.reason[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro i hi; change i < (h.trail_end + 1#64).toNat at hi; rw [hte1] at hi
    by_cases he : i = h.trail_end.toNat
    · subst he
      have htr : (vs'.trail[h.trail_end.toNat]?.getD 0#32).toNat / 2 = v := by
        simp [vs', List.getElem?_set_self htrl_len, v]
      rw [htr]; simp [vs', List.getElem?_set_self hrsn_len]
    · have htr : (vs'.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[i]?.getD 0#32).toNat / 2 := by
        simp [vs', List.getElem?_set_ne (Ne.symm he)]
      rw [htr]; simp only [vs', List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
      have hvt := hc.trail_vals_true i (by omega)
      have hle := hc.vals_lvl_le _ (hc.trail_lits_lt i (by omega)) hvt
      exact hc.vals_level0_rsn_none _ (hc.trail_lits_lt i (by omega)) hvt (by omega)
  have har' : ArenaClausesInv F_cur h' vs'.arena :=
    ⟨hc.arena.len_ok, hc.arena.refs_wf, hc.arena.shrk_term, hc.arena.lits_lt, hc.arena.entails⟩
  refine ⟨hlen', ⟨⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, har',
    by change h.cur_level.toNat ≤ (h.trail_end + 1#64).toNat; omega,
    htrl_lt, hnodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro l hl
    by_cases h1 : l = lit.toNat ^^^ 1
    · subst h1; right; right; simp [vs', List.getElem?_set_self hnval_len]
    · by_cases h2 : l = lit.toNat
      · subst h2; right; left
        simp [vs', List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_self hval_len]
      · simp only [vs', List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h2)]
        exact hc.vals_domain l hl
  · intro l hl
    change vs'.values[l]?.getD 0#8 = 0xFF#8 ↔ vs'.values[l ^^^ 1]?.getD 0#8 = 1#8
    by_cases h1 : l = lit.toNat ^^^ 1
    · subst h1
      rw [nat_xor1_xor1]
      simp [vs', List.getElem?_set_self hnval_len, List.getElem?_set_ne hne_lit,
        List.getElem?_set_self hval_len]
    · by_cases h2 : l = lit.toNat
      · subst h2
        simp [vs', List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_self hval_len,
          List.getElem?_set_self hnval_len]
      · have h3 : l ^^^ 1 ≠ lit.toNat ^^^ 1 := fun heq =>
          h2 (by rw [← nat_xor1_xor1 l, heq, nat_xor1_xor1])
        have h4 : l ^^^ 1 ≠ lit.toNat := fun heq =>
          h1 (by rw [← nat_xor1_xor1 l, heq])
        simp only [vs', List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h2),
          List.getElem?_set_ne (Ne.symm h3), List.getElem?_set_ne (Ne.symm h4)]
        exact hc.vals_neg_iff l hl
  · intro i hi
    change i < (h.trail_end + 1#64).toNat at hi; rw [hte1] at hi
    by_cases hie : i = h.trail_end.toNat
    · subst hie
      simp [vs', List.getElem?_set_self htrl_len, List.getElem?_set_ne hne_lit,
        List.getElem?_set_self hval_len]
    · have htr : (vs'.trail[i]?.getD 0#32).toNat = (vs.trail[i]?.getD 0#32).toNat := by
        simp [vs', List.getElem?_set_ne (Ne.symm hie)]
      have hnv : (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v := hnot_var i (by omega)
      have h1 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat ^^^ 1 := fun heq => by
        have := congrArg (· / 2) heq; rw [nat_xor1_div2] at this; exact hnv this
      have h2 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat := fun heq => by
        have := congrArg (· / 2) heq; exact hnv this
      change vs'.values[(vs'.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
      rw [htr]
      simp only [vs', List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h2)]
      exact hc.trail_vals_true i (by omega)
  · intro l hl hv1 hpos
    by_cases h1 : l = lit.toNat ^^^ 1
    · subst h1; simp [vs', List.getElem?_set_self hnval_len] at hv1
    · by_cases h2 : l = lit.toNat
      · subst h2
        refine ⟨h.trail_end.toNat, ?_, by simp [vs', List.getElem?_set_self htrl_len]⟩
        change h.trail_end.toNat < (h.trail_end + 1#64).toNat; omega
      · have hlv_ne : l / 2 ≠ v := fun hd => by
          rcases (litVar_eq_iff l lit.toNat).mp hd with h | h
          · exact h2 h
          · exact h1 h
        have hv_old : vs.values[l]?.getD 0#8 = 1#8 := by
          simpa [vs', List.getElem?_set_ne (Ne.symm h1),
            List.getElem?_set_ne (Ne.symm h2)] using hv1
        have hpos_old : 0 < (vs.level[l / 2]?.getD 0#32).toNat := by
          simpa [vs', List.getElem?_set_ne (Ne.symm hlv_ne)] using hpos
        obtain ⟨i, hi, heq⟩ := hc.vals_pos_on_trail l hl hv_old hpos_old
        refine ⟨i, ?_, by simpa [vs', List.getElem?_set_ne (by omega : h.trail_end.toNat ≠ i)]⟩
        change i < (h.trail_end + 1#64).toNat; omega
  · intro l hl hv1
    by_cases h1 : l = lit.toNat ^^^ 1
    · subst h1; simp [vs', List.getElem?_set_self hnval_len] at hv1
    · by_cases h2 : l = lit.toNat
      · subst h2
        have hlv0 : (vs'.level[lit.toNat / 2]?.getD 0#32).toNat = 0 := by
          simp [vs', v, List.getElem?_set_self hlvl_len]
        rw [hlv0]; exact Nat.zero_le _
      · have hlv_ne : l / 2 ≠ v := fun hd => by
          rcases (litVar_eq_iff l lit.toNat).mp hd with h | h
          · exact h2 h
          · exact h1 h
        have hv_old : vs.values[l]?.getD 0#8 = 1#8 := by
          simpa [vs', List.getElem?_set_ne (Ne.symm h1),
            List.getElem?_set_ne (Ne.symm h2)] using hv1
        have hle := hc.vals_lvl_le l hl hv_old
        simpa [vs', List.getElem?_set_ne (Ne.symm hlv_ne)] using hle
  · intro _ j _ hj _ ⟨hpos, _⟩; rw [hlvl_all0 j hj] at hpos; omega
  · intro L h1 hle; change L ≤ h.cur_level.toNat at hle; omega
  · intro l hl hv1 hlv0
    by_cases h1 : l = lit.toNat ^^^ 1
    · subst h1; simp [vs', List.getElem?_set_self hnval_len] at hv1
    · by_cases h2 : l = lit.toNat
      · subst h2; exact hent
      · have hlv_ne : l / 2 ≠ v := fun hd => by
          rcases (litVar_eq_iff l lit.toNat).mp hd with h | h
          · exact h2 h
          · exact h1 h
        have hv_old : vs.values[l]?.getD 0#8 = 1#8 := by
          simpa [vs', List.getElem?_set_ne (Ne.symm h1),
            List.getElem?_set_ne (Ne.symm h2)] using hv1
        have hlv_old : (vs.level[l / 2]?.getD 0#32).toNat = 0 := by
          simpa [vs', List.getElem?_set_ne (Ne.symm hlv_ne)] using hlv0
        exact hc.vals_level0_sound l hl hv_old hlv_old
  · intro i hi
    change i < (h.trail_end + 1#64).toNat at hi; rw [hte1] at hi
    by_cases hie : i = h.trail_end.toNat
    · subst hie
      have htr : (vs'.trail[h.trail_end.toNat]?.getD 0#32).toNat / 2 = v := by
        simp [vs', List.getElem?_set_self htrl_len, v]
      rw [htr]; simp [vs', List.getElem?_set_self htp_len, bv64_setWidth32_toNat hte_lt32]
    · have htr : (vs'.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[i]?.getD 0#32).toNat / 2 := by
        simp [vs', List.getElem?_set_ne (Ne.symm hie)]
      rw [htr]; simp only [vs', List.getElem?_set_ne (Ne.symm (hnot_var i (by omega)))]
      exact hc.trail_pos_inv i (by omega)
  · intro l hl hv1 hlv0
    by_cases h1 : l = lit.toNat ^^^ 1
    · subst h1; simp [vs', List.getElem?_set_self hnval_len] at hv1
    · by_cases h2 : l = lit.toNat
      · subst h2; simp [vs', v, List.getElem?_set_self hrsn_len]
      · have hlv_ne : l / 2 ≠ v := fun hd => by
          rcases (litVar_eq_iff l lit.toNat).mp hd with h | h
          · exact h2 h
          · exact h1 h
        have hv_old : vs.values[l]?.getD 0#8 = 1#8 := by
          simpa [vs', List.getElem?_set_ne (Ne.symm h1),
            List.getElem?_set_ne (Ne.symm h2)] using hv1
        have hlv_old : (vs.level[l / 2]?.getD 0#32).toNat = 0 := by
          simpa [vs', List.getElem?_set_ne (Ne.symm hlv_ne)] using hlv0
        simpa [vs', List.getElem?_set_ne (Ne.symm hlv_ne)] using
          hc.vals_level0_rsn_none l hl hv_old hlv_old
  · intro L hL
    have := hc.frame_trail_lt L hL
    change (if L = 0 then 0 else (vs.frame_trail[L]?.getD 0#32).toNat) ≤ (h.trail_end + 1#64).toNat
    omega
  · exact hc.frame_trail_mono
  · intro L h1 hle; change L ≤ h.cur_level.toNat at hle; omega
  · intro idx hidx; dsimp only; intro _ hne; exact absurd (hrsn_all_none idx hidx) hne
  · intro idx hidx; dsimp only; intro _ hne; exact absurd (hrsn_all_none idx hidx) hne
  · intro idx hidx; dsimp only; intro hne; exact absurd (hrsn_all_none idx hidx) hne
  · intro idx hidx; dsimp only; intro hne; exact absurd (hrsn_all_none idx hidx) hne

/-! ## 4. Header-Frame Preservation Lemmas for `LengthsOk` & `Analyze*InvW` -/

private theorem sparseWatchSliceOk_congr_hdr {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hs : SparseWatchSliceOk F_cur h ar wstk lit p rem) :
    SparseWatchSliceOk F_cur h' ar wstk lit p rem := by
  have hrefs : arenaClauseRefs h' ar = arenaClauseRefs h ar := by
    unfold arenaClauseRefs; rw [hal]
  induction hs with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 (hcv.symm ▸ h4) h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs.symm ▸ h5) ih

public theorem arenaClausesInv_congr_hdr {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar : List (BitVec 32)} (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (ha : ArenaClausesInv F_cur h ar) : ArenaClausesInv F_cur h' ar := by
  have hrefs : arenaClauseRefs h' ar = arenaClauseRefs h ar := by
    unfold arenaClauseRefs; rw [hal]
  exact ⟨hal.symm ▸ ha.len_ok,
    fun r hr => hal.symm ▸ ha.refs_wf r (hrefs ▸ hr),
    fun r hr => hal.symm ▸ ha.shrk_term r (hrefs ▸ hr),
    fun r hr => hcv.symm ▸ ha.lits_lt r (hrefs ▸ hr),
    fun r hr => ha.entails r (hrefs ▸ hr)⟩

public theorem arenaVarsNodup_congr_hdr {h h' : FullHdr} {ar : List (BitVec 32)}
    (hal : h'.arena_len = h.arena_len) (hnd : ArenaVarsNodup h ar) :
    ArenaVarsNodup h' ar := by
  unfold ArenaVarsNodup arenaClauseRefs at hnd ⊢; rw [hal]; exact hnd

public theorem lastLearnedWf_congr_hdr {h h' : FullHdr} {ar ll : List (BitVec 32)}
    (hal : h'.arena_len = h.arena_len) (hll : LastLearnedWf h ar ll) :
    LastLearnedWf h' ar ll := by
  unfold LastLearnedWf arenaClauseRefs at hll ⊢; rw [hal]; exact hll

public theorem firstReducibleOk_congr_hdr {h h' : FullHdr} {ar : List (BitVec 32)}
    (hal : h'.arena_len = h.arena_len) (hfr : h'.first_reducible = h.first_reducible)
    (hf : FirstReducibleOk h ar) : FirstReducibleOk h' ar := by
  unfold FirstReducibleOk arenaClauseRefs at hf ⊢; rw [hal, hfr]; exact hf

public theorem sparseWatchesInv_congr_hdr {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wvec wstk : List (BitVec 32)}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hoom : h'.oom = h.oom)
    (hw : SparseWatchesInv F_cur h ar wvec wstk) :
    SparseWatchesInv F_cur h' ar wvec wstk :=
  ⟨hcv.symm ▸ hwl.symm ▸ hw.bounds, hcv.symm ▸ hw.pos_off, hcv.symm ▸ hw.disjoint,
   hcv.symm ▸ hw.no_sentinel,
   fun l hl => sparseWatchSliceOk_congr_hdr hcv hal (hw.slices l (hcv ▸ hl)),
   by unfold arenaClauseRefs; rw [hal]; exact hw.srch_ok,
   fun l hl => by
     have hlp := hw.large_pairs_ok l (hcv ▸ hl)
     unfold arenaClauseRefs at hlp ⊢
     rw [hoom, hal, hcv]; exact hlp⟩

public theorem failedLitLengthsOk_congr_hdr {h h' : FullHdr} {vs : ArrVals}
    (hcfg : h.CfgEq h') (hcore : coreHdrExceptMcl h' = coreHdrExceptMcl h)
    (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat) (hl : FailedLitLengthsOk h vs) :
    FailedLitLengthsOk h' vs := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hcore
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hcore
  have htl : h'.tmp_len = h.tmp_len := congrArg CoreHdrExceptMcl.tmp_len hcore
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hcore
  have hpr : h'.propagated = h.propagated := congrArg CoreHdrExceptMcl.propagated hcore
  exact
    { max_vars_lt := hmv.symm ▸ hl.max_vars_lt
      arena_cap_lt := hac.symm ▸ hl.arena_cap_lt
      scratch_cap_lt := hsc.symm ▸ hl.scratch_cap_lt
      cur_vars_le := hcv.symm ▸ hmv.symm ▸ hl.cur_vars_le
      arena_len_le := hal.symm ▸ hac.symm ▸ hl.arena_len_le
      tmp_len_le := htl.symm ▸ hmv.symm ▸ hl.tmp_len_le
      min_clr_len_le := hmcl
      values_len := hmv.symm ▸ hl.values_len
      mark_len := hmv.symm ▸ hl.mark_len
      flags_len := hmv.symm ▸ hl.flags_len
      level_len := hmv.symm ▸ hl.level_len
      reason_len := hmv.symm ▸ hl.reason_len
      tmp_lits_len := hmv.symm ▸ hl.tmp_lits_len
      repr_len := hmv.symm ▸ hl.repr_len
      arena_len_arr := hac.symm ▸ hl.arena_len_arr
      heap_len_arr := hmv.symm ▸ hl.heap_len_arr
      pos_len := hmv.symm ▸ hl.pos_len
      q_prev_len := hmv.symm ▸ hl.q_prev_len
      q_next_len := hmv.symm ▸ hl.q_next_len
      q_stamp_len := hmv.symm ▸ hl.q_stamp_len
      wsort_len := hmv.symm ▸ hl.wsort_len
      work_stk1_len := hmv.symm ▸ hl.work_stk1_len
      score_len := hmv.symm ▸ hl.score_len
      scratch_buf_len := hsc.symm ▸ hl.scratch_buf_len
      trail_end_le := hte.symm ▸ hcv.symm ▸ hl.trail_end_le
      propagated_le := hpr.symm ▸ hte.symm ▸ hl.propagated_le
      trail_len := hmv.symm ▸ hl.trail_len
      trail_pos_len := hmv.symm ▸ hl.trail_pos_len
      frame_trail_len := hmv.symm ▸ hl.frame_trail_len
      frame_dec_len := hmv.symm ▸ hl.frame_dec_len
      phases_len := hmv.symm ▸ hl.phases_len
      phases_target_len := hmv.symm ▸ hl.phases_target_len
      phases_best_len := hmv.symm ▸ hl.phases_best_len }

public theorem failedLitSparseCoreInvW_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hcore : coreHdrExceptMcl h' = coreHdrExceptMcl h)
    (hc : FailedLitSparseCoreInvW F0 F_cur h vs) : FailedLitSparseCoreInvW F0 F_cur h' vs := by
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hcore
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hcore
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hcore
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hcore
  have hdm : h'.dense_mode = h.dense_mode := congrArg CoreHdrExceptMcl.dense_mode hcore
  have hinc : h'.inconsistent = h.inconsistent := congrArg CoreHdrExceptMcl.inconsistent hcore
  have hrefs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  exact
    ⟨⟨hcv.symm ▸ hc.ext_sound, hinc.symm ▸ hc.inconsistent_sound, hdm.symm ▸ hc.dense_zero,
      arenaClausesInv_congr_hdr hcv hal hc.arena, hcl.symm ▸ hte.symm ▸ hc.cur_level_le,
      hte.symm ▸ hcv.symm ▸ hc.trail_lits_lt, hte.symm ▸ hc.trail_vars_nodup,
      hcv.symm ▸ hc.vals_domain, hcv.symm ▸ hc.vals_neg_iff,
      hte.symm ▸ hc.trail_vals_true, hcv.symm ▸ hte.symm ▸ hc.vals_pos_on_trail,
      hcv.symm ▸ hcl.symm ▸ hc.vals_lvl_le,
      hte.symm ▸ hc.dec_earliest, hcl.symm ▸ hte.symm ▸ hc.levels_inhabited,
      hcv.symm ▸ hc.vals_level0_sound, hte.symm ▸ hc.trail_pos_inv,
      hcv.symm ▸ hc.vals_level0_rsn_none,
      hcl.symm ▸ hte.symm ▸ hc.frame_trail_lt, hcl.symm ▸ hc.frame_trail_mono,
      hcl.symm ▸ hc.frame_trail_before_lt,
      fun idx hi hlv hne => by
        rw [hte] at hi; rw [hcl] at hlv; rw [hcv, hrefs]; exact hc.reason_inv_below idx hi hlv hne,
      fun idx hi hlv hne hlg => hc.reason_lit_mem_below idx (hte ▸ hi) (hcl ▸ hlv) hne hlg⟩,
     fun idx hi hne => by rw [hte] at hi; rw [hcv, hrefs]; exact hc.reason_inv idx hi hne,
     fun idx hi hne hlg => hc.reason_lit_mem idx (hte ▸ hi) hne hlg⟩

public theorem analyzeLengthsOk_congr_hdr {h h' : FullHdr} {vs : ArrVals}
    (hf : RestoreBumpHdrFrame h h') (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat)
    (hl : AnalyzeLengthsOk h vs) : AnalyzeLengthsOk h' vs := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hf.cfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hf.cfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hf.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hf.cfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hf.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hf.cfg
  have hdmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hf.cfg
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hf.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hf.core
  have hwl : h'.wlen = h.wlen := congrArg CoreHdrExceptMcl.wlen hf.core
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hf.core
  have hpr : h'.propagated = h.propagated := congrArg CoreHdrExceptMcl.propagated hf.core
  have htl : h'.tmp_len = h.tmp_len := congrArg CoreHdrExceptMcl.tmp_len hf.core
  have hel : h'.extend_len = h.extend_len := hf.extend_len
  exact
    ⟨⟨⟨⟨hmv.symm ▸ hl.max_vars_lt, hac.symm ▸ hl.arena_cap_lt, hwc.symm ▸ hl.wcap_lt,
        hdc.symm ▸ hl.delayed_cap_lt, hsc.symm ▸ hl.scratch_cap_lt,
        hcv.symm ▸ hmv.symm ▸ hl.cur_vars_le, hal.symm ▸ hac.symm ▸ hl.arena_len_le,
        hwl.symm ▸ hwc.symm ▸ hl.wlen_le, hte.symm ▸ hcv.symm ▸ hl.trail_end_le,
        hpr.symm ▸ hte.symm ▸ hl.propagated_le,
        hmv.symm ▸ hl.values_len, hmv.symm ▸ hl.flags_len, hmv.symm ▸ hl.level_len,
        hmv.symm ▸ hl.reason_len, hmv.symm ▸ hl.trail_len, hmv.symm ▸ hl.trail_pos_len,
        hmv.symm ▸ hl.frame_trail_len, hmv.symm ▸ hl.watch_vec_len, hac.symm ▸ hl.arena_len_arr,
        hwc.symm ▸ hl.watch_stk_len, hmv.symm ▸ hl.phases_len, hmv.symm ▸ hl.phases_target_len,
        hmv.symm ▸ hl.phases_best_len, hmv.symm ▸ hl.heap_len_arr, hmv.symm ▸ hl.pos_len,
        hmv.symm ▸ hl.q_prev_len, hmv.symm ▸ hl.q_next_len, hmv.symm ▸ hl.q_stamp_len,
        hmv.symm ▸ hl.wsort_len, hmv.symm ▸ hl.score_len, hl.glue_used_len,
        hl.last_learned_len, hdc.symm ▸ hl.delayed_len_arr, hsc.symm ▸ hl.scratch_buf_len⟩,
       hrc.symm ▸ hl.red_cap_lt, hec.symm ▸ hl.extend_cap_lt,
       hel.symm ▸ hec.symm ▸ hl.extend_len_le, hdmv.symm ▸ hmv.symm ▸ hl.mv_le_max,
       hbva.symm ▸ hmv.symm ▸ hdmv.symm ▸ hl.bva_cap_eq, hmv.symm ▸ hl.frame_dec_len,
       hmv.symm ▸ hl.walk_best_len, hmv.symm ▸ hl.work_stk1_len, hmv.symm ▸ hl.work_stk2_len,
       hrc.symm ▸ hl.red_refs_len, hec.symm ▸ hl.extend_stk_len⟩,
      htl.symm ▸ hmv.symm ▸ hl.tmp_len_le, hmv.symm ▸ hl.lit_mark_len, hmv.symm ▸ hl.tmp_lits_len⟩,
     hmcl, hmv.symm ▸ hl.mark_len, hmv.symm ▸ hl.min_clr_len_arr, hmv.symm ▸ hl.repr_len,
     hmv.symm ▸ hl.shrink_stk_len⟩

public theorem learnOtfsCoreInvW_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hcore : coreHdrExceptMcl h' = coreHdrExceptMcl h)
    (hc : LearnOtfsCoreInvW F0 F_cur h vs) : LearnOtfsCoreInvW F0 F_cur h' vs := by
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hcore
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hcore
  have hwl : h'.wlen = h.wlen := congrArg CoreHdrExceptMcl.wlen hcore
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hcore
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hcore
  have hdm : h'.dense_mode = h.dense_mode := congrArg CoreHdrExceptMcl.dense_mode hcore
  have hoom : h'.oom = h.oom := congrArg CoreHdrExceptMcl.oom hcore
  have hinc : h'.inconsistent = h.inconsistent := congrArg CoreHdrExceptMcl.inconsistent hcore
  have hrefs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  exact
    ⟨hcv.symm ▸ hc.ext_sound, hinc.symm ▸ hc.inconsistent_sound, hdm.symm ▸ hc.dense_zero,
     arenaClausesInv_congr_hdr hcv hal hc.arena, arenaVarsNodup_congr_hdr hal hc.arena_nodup,
     sparseWatchesInv_congr_hdr hcv hal hwl hoom hc.watches,
     hcl.symm ▸ hte.symm ▸ hc.cur_level_le, hte.symm ▸ hcv.symm ▸ hc.trail_lits_lt,
     hte.symm ▸ hc.trail_vars_nodup, hcv.symm ▸ hc.vals_domain,
     hcv.symm ▸ hc.vals_neg_iff, hte.symm ▸ hc.trail_vals_true,
     hcv.symm ▸ hte.symm ▸ hc.vals_pos_on_trail,
     hcv.symm ▸ hcl.symm ▸ hc.vals_lvl_le, hte.symm ▸ hc.dec_earliest,
     hcl.symm ▸ hte.symm ▸ hc.levels_inhabited, hcv.symm ▸ hc.vals_level0_sound,
     hte.symm ▸ hc.trail_pos_inv, hcv.symm ▸ hc.vals_level0_rsn_none,
     hcl.symm ▸ hte.symm ▸ hc.frame_trail_lt, hcl.symm ▸ hc.frame_trail_mono,
     hcl.symm ▸ hc.frame_trail_before_lt,
     fun idx hi hlv hne => by
       rw [hte] at hi; rw [hcl] at hlv; rw [hcv, hrefs]; exact hc.reason_inv_below idx hi hlv hne,
     fun idx hi hlv hne hlg => hc.reason_lit_mem_below idx (hte ▸ hi) (hcl ▸ hlv) hne hlg⟩

public theorem learnCutCoreInvW_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs : ArrVals} (hcore : coreHdrExceptMcl h' = coreHdrExceptMcl h)
    (hc : LearnCutCoreInvW F0 F_cur cut h vs) : LearnCutCoreInvW F0 F_cur cut h' vs := by
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hcore
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hcore
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hcore
  have hrefs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  exact ⟨learnOtfsCoreInvW_congr_hdr hcore hc.toLearnOtfsCoreInvW, hte.symm ▸ hc.cut_le,
    fun idx hi hne => by rw [hcv, hrefs]; exact hc.reason_inv_cut idx hi hne,
    hc.reason_lit_mem_cut⟩

public theorem reduceSparseCoreInvW_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hcore : coreHdrExceptMcl h' = coreHdrExceptMcl h)
    (hc : ReduceSparseCoreInvW F0 F_cur h vs) : ReduceSparseCoreInvW F0 F_cur h' vs := by
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hcore
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hcore
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hcore
  have hrefs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  have ho := learnOtfsCoreInvW_congr_hdr hcore
    (ReduceSparseCoreInvW.toLearnSparse hc).toLearnOtfsCoreInvW
  exact
    ⟨ho.ext_sound, ho.inconsistent_sound, ho.dense_zero, ho.arena, ho.arena_nodup, ho.watches,
     lastLearnedWf_congr_hdr hal hc.last_learned, ho.cur_level_le, ho.trail_lits_lt,
     ho.trail_vars_nodup, ho.vals_domain, ho.vals_neg_iff, ho.trail_vals_true,
     ho.vals_pos_on_trail, ho.vals_lvl_le,
     ho.dec_earliest, ho.levels_inhabited, ho.vals_level0_sound, ho.trail_pos_inv,
     ho.vals_level0_rsn_none,
     ho.frame_trail_lt, ho.frame_trail_mono, ho.frame_trail_before_lt,
     fun idx hi hne => by rw [hte] at hi; rw [hcv, hrefs]; exact hc.reason_inv idx hi hne,
     fun idx hi hne hlg => hc.reason_lit_mem idx (hte ▸ hi) hne hlg⟩

public theorem learnConflictOkW_congr_hdr {F_cur : List (List Nat)} {h h' : FullHdr} {vs : ArrVals}
    (hcore : coreHdrExceptMcl h' = coreHdrExceptMcl h) (hc : LearnConflictOkW F_cur h vs) :
    LearnConflictOkW F_cur h' vs := by
  have hct : h'.confl_type = h.confl_type := congrArg CoreHdrExceptMcl.confl_type hcore
  have hcr : h'.confl_ref = h.confl_ref := congrArg CoreHdrExceptMcl.confl_ref hcore
  have hc0 : h'.confl_lit0 = h.confl_lit0 := congrArg CoreHdrExceptMcl.confl_lit0 hcore
  have hc1 : h'.confl_lit1 = h.confl_lit1 := congrArg CoreHdrExceptMcl.confl_lit1 hcore
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hcore
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hcore
  unfold LearnConflictOkW arenaClauseRefs at hc ⊢
  rw [hct, hcr, hc0, hc1, hcv, hal]; exact hc

public theorem learnConflictOkCut_congr_hdr {F_cur : List (List Nat)} {cut : Nat} {h h' : FullHdr}
    {vs : ArrVals} (hcore : coreHdrExceptMcl h' = coreHdrExceptMcl h)
    (hc : LearnConflictOkCut F_cur cut h vs) : LearnConflictOkCut F_cur cut h' vs := by
  have hct : h'.confl_type = h.confl_type := congrArg CoreHdrExceptMcl.confl_type hcore
  have hcr : h'.confl_ref = h.confl_ref := congrArg CoreHdrExceptMcl.confl_ref hcore
  have hc0 : h'.confl_lit0 = h.confl_lit0 := congrArg CoreHdrExceptMcl.confl_lit0 hcore
  have hc1 : h'.confl_lit1 = h.confl_lit1 := congrArg CoreHdrExceptMcl.confl_lit1 hcore
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hcore
  refine ⟨learnConflictOkW_congr_hdr hcore hc.1, ?_⟩
  have h2 := hc.2
  rw [hct, hcr, hc0, hc1, hcl]; exact h2

public theorem analyzeCutInvW_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h' : FullHdr} {ext ext' : List (BitVec 64)} {vs : ArrVals}
    (hf : RestoreBumpHdrFrame h h') (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat)
    (hm6 : M6Geom hp ext') (hi : AnalyzeCutInvW F0 F_cur cut hp h ext vs) :
    AnalyzeCutInvW F0 F_cur cut hp h' ext' vs := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hf.core
  have hfr : h'.first_reducible = h.first_reducible :=
    congrArg CoreHdrExceptMcl.first_reducible hf.core
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hf.core
  exact ⟨hm6, analyzeLengthsOk_congr_hdr hf hmcl hi.lengths,
    learnCutCoreInvW_congr_hdr hf.core hi.core,
    lastLearnedWf_congr_hdr hal hi.last_learned,
    firstReducibleOk_congr_hdr hal hfr hi.first_red_ok,
    fun L h1 hle => hcv.symm ▸ hi.frame_dec_ok L h1 (hcl ▸ hle),
    fun v hv => hi.mrk_zero v (hmv ▸ hv),
    fun l hl => hi.lit_mark_zero l (hmv ▸ hl)⟩

public theorem analyzeOtfsInvW_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h' : FullHdr} {ext ext' : List (BitVec 64)} {vs : ArrVals}
    (hf : RestoreBumpHdrFrame h h') (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat)
    (hm6 : M6Geom hp ext') (hi : AnalyzeOtfsInvW F0 F_cur hp h ext vs) :
    AnalyzeOtfsInvW F0 F_cur hp h' ext' vs := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hf.core
  have hfr : h'.first_reducible = h.first_reducible :=
    congrArg CoreHdrExceptMcl.first_reducible hf.core
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hf.core
  exact ⟨hm6, analyzeLengthsOk_congr_hdr hf hmcl hi.lengths,
    learnOtfsCoreInvW_congr_hdr hf.core hi.core,
    lastLearnedWf_congr_hdr hal hi.last_learned,
    firstReducibleOk_congr_hdr hal hfr hi.first_red_ok,
    fun L h1 hle => hcv.symm ▸ hi.frame_dec_ok L h1 (hcl ▸ hle),
    fun v hv => hi.mrk_zero v (hmv ▸ hv),
    fun l hl => hi.lit_mark_zero l (hmv ▸ hl)⟩

public theorem analyzeSparseInvW_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h' : FullHdr} {ext ext' : List (BitVec 64)} {vs : ArrVals}
    (hf : RestoreBumpHdrFrame h h') (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat)
    (hm6 : M6Geom hp ext') (hi : AnalyzeSparseInvW F0 F_cur hp h ext vs) :
    AnalyzeSparseInvW F0 F_cur hp h' ext' vs := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hf.core
  have hfr : h'.first_reducible = h.first_reducible :=
    congrArg CoreHdrExceptMcl.first_reducible hf.core
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hf.core
  exact ⟨hm6, analyzeLengthsOk_congr_hdr hf hmcl hi.lengths,
    reduceSparseCoreInvW_congr_hdr hf.core hi.core,
    firstReducibleOk_congr_hdr hal hfr hi.first_red_ok,
    fun L h1 hle => hcv.symm ▸ hi.frame_dec_ok L h1 (hcl ▸ hle),
    fun v hv => hi.mrk_zero v (hmv ▸ hv),
    fun l hl => hi.lit_mark_zero l (hmv ▸ hl)⟩

/-! ## 5. `ArrSet` Tag Lists & Carving / Merging Theorems -/

@[expose] public def reasonsArrays : List ArrayFieldTag :=
  [.mark, .level, .reason, .tmp_lits, .arena, .work_stk1]

@[expose] public def restoreFocusTags : List ArrayFieldTag :=
  [.mark, .level, .tmp_lits, .work_stk1]

@[expose] public def restoreRestTags : List ArrayFieldTag :=
  restoreBumpArrays.filter (· ∉ restoreFocusTags)

@[expose] public def resetFocusTags : List ArrayFieldTag :=
  [.mark, .work_stk1]

@[expose] public def restoreResetRestTags : List ArrayFieldTag :=
  restoreBumpArrays.filter (· ∉ resetFocusTags)

@[expose] public def failedLitFocusTags : List ArrayFieldTag :=
  [.values, .mark, .level, .reason, .trail, .tmp_lits, .frame_dec, .arena, .work_stk1]

@[expose] public def failedLitRestTags : List ArrayFieldTag :=
  failedLitArrays.filter (· ∉ failedLitFocusTags)

@[expose] public def failedLitBumpRestTags : List ArrayFieldTag :=
  failedLitArrays.filter (· ∉ restoreBumpArrays)

@[expose] public def failedLitResetRestTags : List ArrayFieldTag :=
  failedLitArrays.filter (· ∉ resetFocusTags)

@[expose] public def backtrackArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases_target, .phases_best, .heap, .pos, .q_stamp, .score]

@[expose] public def failedLitBtRestTags : List ArrayFieldTag :=
  failedLitArrays.filter (· ∉ backtrackArrays)

@[expose] public def assignArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .phases]

@[expose] public def failedLitAssignRestTags : List ArrayFieldTag :=
  failedLitArrays.filter (· ∉ assignArrays)

@[expose] public def analyzeCoreFocusTags : List ArrayFieldTag :=
  [.level, .tmp_lits, .arena]

@[expose] public def analyzeCoreRestTags : List ArrayFieldTag :=
  analyzeArrays.filter (· ∉ analyzeCoreFocusTags)

@[expose] public def minShrinkTags : List ArrayFieldTag :=
  [.tmp_lits, .mark, .level, .reason, .trail, .trail_pos,
   .shrink_stk, .work_stk2, .wsort, .min_clr, .arena, .work_stk1]

@[expose] public def analyzeMinShrinkRestTags : List ArrayFieldTag :=
  analyzeArrays.filter (· ∉ minShrinkTags)

@[expose] public def analyzeOneLitRestTags : List ArrayFieldTag :=
  analyzeArrays.filter (· ∉ oneLitArrays)

@[expose] public def analyzeFailedLitRestTags : List ArrayFieldTag :=
  analyzeArrays.filter (· ∉ failedLitArrays)

@[expose] public def analyzeRestoreBumpRestTags : List ArrayFieldTag :=
  analyzeArrays.filter (· ∉ restoreBumpArrays)

@[expose] public def analyzeReasonsRestTags : List ArrayFieldTag :=
  analyzeArrays.filter (· ∉ reasonsArrays)

@[expose] public def analyzeLearnRestTags : List ArrayFieldTag :=
  analyzeArrays.filter (· ∉ learnClauseArrays)

@[expose] public def analyzeResetRestTags : List ArrayFieldTag :=
  analyzeArrays.filter (· ∉ resetFocusTags)

public theorem reasonsArrays_nodup : reasonsArrays.Nodup := by decide
public theorem backtrackArrays_nodup : backtrackArrays.Nodup := by decide
public theorem assignArrays_nodup : assignArrays.Nodup := by decide
public theorem minShrinkTags_nodup : minShrinkTags.Nodup := by decide
public theorem reasonsArrays_subset_analyze : reasonsArrays ⊆ analyzeArrays := by decide
public theorem backtrackArrays_subset_failedLit : backtrackArrays ⊆ failedLitArrays := by decide
public theorem assignArrays_subset_failedLit : assignArrays ⊆ failedLitArrays := by decide
public theorem minShrinkTags_subset_analyze : minShrinkTags ⊆ analyzeArrays := by decide

private theorem sep_swap_23 (A B C D : Mem 64 → Prop) :
    ((A ⋆ B) ⋆ (C ⋆ D)) = ((A ⋆ C) ⋆ (B ⋆ D)) := by
  rw [sep_assoc A B, ← sep_assoc B C, sep_comm B C, sep_assoc C B, ← sep_assoc A C]

public theorem analyzeReasonsMem_eq_arrSet (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeReasonsMem hp h ext vs.mark vs.level vs.reason vs.tmp_lits vs.arena vs.work_stk1 =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reasonsArrays vs) := by
  dsimp only [AnalyzeReasonsMem]
  simp only [reasonsArrays, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem restoreBumpMem_carve_focus (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    RestoreBumpMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        ArrSet h restoreRestTags vs) := by
  have hc := ArrSet.carve (h := h) (as := restoreBumpArrays) (vs := vs) restoreFocusTags
    (by decide) restoreBumpArrays_nodup (by decide)
  dsimp only [RestoreBumpMem]; rw [hc]
  simp only [restoreFocusTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, restoreRestTags,
    sep_assoc]

public theorem restoreBumpMem_carve_reset (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    RestoreBumpMem hp h ext vs =
      ((Eq (h.At hp) ⋆ array (t := i8) h.mark vs.mark ⋆
        array (t := i32) h.work_stk1 vs.work_stk1) ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h restoreResetRestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := restoreBumpArrays) (vs := vs) resetFocusTags
    (by decide) restoreBumpArrays_nodup (by decide)
  dsimp only [RestoreBumpMem]; rw [hc]
  simp only [resetFocusTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    restoreResetRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]
  simp only [sep_assoc]

public theorem failedLitMem_carve_focus (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    FailedLitMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i8) h.mark vs.mark ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ ArrSet h failedLitRestTags vs) := by
  have hc := ArrSet.carve (h := h) (as := failedLitArrays) (vs := vs) failedLitFocusTags
    (by decide) failedLitArrays_nodup (by decide)
  dsimp only [FailedLitMem]; rw [hc]
  simp only [failedLitFocusTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    failedLitRestTags, sep_assoc]

public theorem failedLitMem_carve_bump (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    FailedLitMem hp h ext vs =
      (RestoreBumpMem hp h ext vs ⋆ ArrSet h failedLitBumpRestTags vs) := by
  have hc := ArrSet.carve (h := h) (as := failedLitArrays) (vs := vs) restoreBumpArrays
    restoreBumpArrays_subset_failedLit failedLitArrays_nodup restoreBumpArrays_nodup
  dsimp only [FailedLitMem, RestoreBumpMem]; rw [hc]
  simp only [failedLitBumpRestTags, sep_assoc]

public theorem failedLitMem_carve_reset (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    FailedLitMem hp h ext vs =
      ((Eq (h.At hp) ⋆ array (t := i8) h.mark vs.mark ⋆
        array (t := i32) h.work_stk1 vs.work_stk1) ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitResetRestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := failedLitArrays) (vs := vs) resetFocusTags
    (by decide) failedLitArrays_nodup (by decide)
  dsimp only [FailedLitMem]; rw [hc]
  simp only [resetFocusTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    failedLitResetRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]
  simp only [sep_assoc]

public theorem failedLitMem_carve_backtrack (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    FailedLitMem hp h ext vs =
      ((Eq (h.At hp) ⋆ ArrSet h backtrackArrays vs) ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitBtRestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := failedLitArrays) (vs := vs) backtrackArrays
    backtrackArrays_subset_failedLit failedLitArrays_nodup backtrackArrays_nodup
  dsimp only [FailedLitMem]; rw [hc]
  simp only [failedLitBtRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]

public theorem failedLitMem_carve_assign (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    FailedLitMem hp h ext vs =
      ((Eq (h.At hp) ⋆ ArrSet h assignArrays vs) ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h failedLitAssignRestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := failedLitArrays) (vs := vs) assignArrays
    assignArrays_subset_failedLit failedLitArrays_nodup assignArrays_nodup
  dsimp only [FailedLitMem]; rw [hc]
  simp only [failedLitAssignRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]

public theorem analyzeMem_carve_coreFocus (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.arena vs.arena ⋆ ArrSet h analyzeCoreRestTags vs) := by
  have hc := ArrSet.carve (h := h) (as := analyzeArrays) (vs := vs) analyzeCoreFocusTags
    (by decide) analyzeArrays_nodup (by decide)
  dsimp only [AnalyzeMem]; rw [hc]
  simp only [analyzeCoreFocusTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    analyzeCoreRestTags, sep_assoc]

public theorem analyzeMem_carve_oneLit (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeMem hp h ext vs =
      (OneLitMem hp h vs ⋆ (array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeOneLitRestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := analyzeArrays) (vs := vs) oneLitArrays
    oneLitArrays_subset_analyze analyzeArrays_nodup oneLitArrays_nodup
  dsimp only [AnalyzeMem, OneLitMem]; rw [hc]
  simp only [analyzeOneLitRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]

public theorem analyzeMem_carve_failedLit (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeMem hp h ext vs =
      (FailedLitMem hp h ext vs ⋆ ArrSet h analyzeFailedLitRestTags vs) := by
  have hc := ArrSet.carve (h := h) (as := analyzeArrays) (vs := vs) failedLitArrays
    failedLitArrays_subset_analyze analyzeArrays_nodup failedLitArrays_nodup
  dsimp only [AnalyzeMem, FailedLitMem]; rw [hc]
  simp only [analyzeFailedLitRestTags, sep_assoc]

public theorem analyzeMem_carve_restoreBump (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeMem hp h ext vs =
      (RestoreBumpMem hp h ext vs ⋆ ArrSet h analyzeRestoreBumpRestTags vs) := by
  have hc := ArrSet.carve (h := h) (as := analyzeArrays) (vs := vs) restoreBumpArrays
    (by decide) analyzeArrays_nodup restoreBumpArrays_nodup
  dsimp only [AnalyzeMem, RestoreBumpMem]; rw [hc]
  simp only [analyzeRestoreBumpRestTags, sep_assoc]

public theorem analyzeMem_carve_reasons (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeMem hp h ext vs =
      (AnalyzeReasonsMem hp h ext vs.mark vs.level vs.reason vs.tmp_lits vs.arena vs.work_stk1 ⋆
        ArrSet h analyzeReasonsRestTags vs) := by
  have hc := ArrSet.carve (h := h) (as := analyzeArrays) (vs := vs) reasonsArrays
    reasonsArrays_subset_analyze analyzeArrays_nodup reasonsArrays_nodup
  rw [analyzeReasonsMem_eq_arrSet]
  dsimp only [AnalyzeMem]; rw [hc]
  simp only [analyzeReasonsRestTags, sep_assoc]

public theorem analyzeMem_carve_learnClause (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeMem hp h ext vs =
      (LearnClauseMem hp h ext vs ⋆ ArrSet h analyzeLearnRestTags vs) := by
  have hc := ArrSet.carve (h := h) (as := analyzeArrays) (vs := vs) learnClauseArrays
    learnClauseArrays_subset_analyze analyzeArrays_nodup learnClauseArrays_nodup
  dsimp only [AnalyzeMem, LearnClauseMem]; rw [hc]
  simp only [analyzeLearnRestTags, sep_assoc]

public theorem analyzeMem_carve_minShrink (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeMem hp h ext vs =
      ((Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.trail_pos vs.trail_pos ⋆ array (t := i32) h.shrink_stk vs.shrink_stk ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.work_stk1 vs.work_stk1) ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeMinShrinkRestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := analyzeArrays) (vs := vs) minShrinkTags
    minShrinkTags_subset_analyze analyzeArrays_nodup minShrinkTags_nodup
  dsimp only [AnalyzeMem]; rw [hc]
  simp only [minShrinkTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    analyzeMinShrinkRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]
  simp only [sep_assoc]

public theorem analyzeMem_carve_reset (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    AnalyzeMem hp h ext vs =
      ((Eq (h.At hp) ⋆ array (t := i8) h.mark vs.mark ⋆
        array (t := i32) h.work_stk1 vs.work_stk1) ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeResetRestTags vs)) := by
  have hc := ArrSet.carve (h := h) (as := analyzeArrays) (vs := vs) resetFocusTags
    (by decide) analyzeArrays_nodup (by decide)
  dsimp only [AnalyzeMem]; rw [hc]
  simp only [resetFocusTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    analyzeResetRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]
  simp only [sep_assoc]

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
