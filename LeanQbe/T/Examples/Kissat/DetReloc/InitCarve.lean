/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocBoundary
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
import LeanQbe.T.Det.DetTactics
public import LeanQbe.T.Examples.Kissat.Spec.Internal
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# Kissat Cross-Region Carve Relocation Lemma (`Kissat.DetReloc.InitCarve`)

Proves the `PR-V0`-independent relocation lemmas for Kissat's sole non-relocatable carve function
`kissat_init_ptrs` (`1/421`) and its immediate wrapper `kissat_init_arenas`:
1. `relocateFullHdr`: shifts `d.cur` by `δ_in` and all `41` `R_DATA` pointers by `δ_data`, leaving
   all `102` scalar `FullHdr` fields bit-for-bit identical.
2. `initPtrsUpd_relocate` & `initArenasUpd_relocate`: pure carve commutativity when
   `ρ_i.base 2 = ρ_i.base 1 + 3456#64` (so `ρ₁.delta ρ₂ 2 = ρ₁.delta ρ₂ 1`).
3. `memRel_fullHdr_extract` & `memRel_fullHdr_replace`: general `MemRel kissatRelocCfg`
   extraction and replacement for `Eq (hd.At (ρ.base 1 + 2304#64))`.
4. `kissat_init_ptrs_calleeBoundary` & `kissat_init_arenas_calleeBoundary`: directly discharge
   `CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ Γ M` for `Fn.relocCheckEntry_sound` from any
   `ModuleOk Γ M` satisfying `kissatInitPtrsSpec` / `kissatInitArenasSpec` (ZERO `Kissat.Proof.*`
   imports!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal

@[expose] public section

/-! ## 1. `relocateFullHdr` and Word-Level Byte View (`fullHdrWords`) -/

/-- Relocate a `FullHdr` snapshot across buffer placements: shift `d.cur` by `δ_in` (`R_IN`) and
all `41` data-array pointer fields by `δ_data` (`R_DATA`), leaving every scalar field identical. -/
def relocateFullHdr (hd : FullHdr) (δ_in δ_data : BitVec 64) : FullHdr :=
  { hd with
    d := { hd.d with cur := hd.d.cur + δ_in }
    values := hd.values + δ_data
    mark := hd.mark + δ_data
    level := hd.level + δ_data
    reason := hd.reason + δ_data
    trail := hd.trail + δ_data
    watch_vec := hd.watch_vec + δ_data
    arena := hd.arena + δ_data
    watch_stk := hd.watch_stk + δ_data
    delayed := hd.delayed + δ_data
    tmp_lits := hd.tmp_lits + δ_data
    heap := hd.heap + δ_data
    pos := hd.pos + δ_data
    score := hd.score + δ_data
    phases := hd.phases + δ_data
    min_stk := hd.min_stk + δ_data
    min_clr := hd.min_clr + δ_data
    trail_pos := hd.trail_pos + δ_data
    q_prev := hd.q_prev + δ_data
    q_next := hd.q_next + δ_data
    q_stamp := hd.q_stamp + δ_data
    phases_target := hd.phases_target + δ_data
    phases_best := hd.phases_best + δ_data
    wsort := hd.wsort + δ_data
    shrink_stk := hd.shrink_stk + δ_data
    red_refs := hd.red_refs + δ_data
    glue_used := hd.glue_used + δ_data
    flags := hd.flags + δ_data
    lit_mark := hd.lit_mark + δ_data
    repr := hd.repr + δ_data
    sim_sig := hd.sim_sig + δ_data
    frame_trail := hd.frame_trail + δ_data
    frame_dec := hd.frame_dec + δ_data
    work_stk1 := hd.work_stk1 + δ_data
    work_stk2 := hd.work_stk2 + δ_data
    tarjan_mark := hd.tarjan_mark + δ_data
    tarjan_reach := hd.tarjan_reach + δ_data
    walk_vals := hd.walk_vals + δ_data
    walk_best := hd.walk_best + δ_data
    extend_stk := hd.extend_stk + δ_data
    scratch_buf := hd.scratch_buf + δ_data
    last_learned := hd.last_learned + δ_data }

def fullHdrWords0 (h : FullHdr) : List (BitVec 64) :=
  [h.d.mv, h.d.nc, h.d.cur, h.d.val,
   h.arena_cap, h.wcap, h.arena_len, h.wlen,
   h.values, h.mark, h.level, h.reason, h.trail,
   h.watch_vec, h.arena, h.watch_stk, h.delayed, h.tmp_lits,
   h.trail_end, h.propagated, h.cur_level, h.fuel, h.confl_ref,
   h.tmp_cnt, h.tmp_len, h.heap, h.pos, h.score,
   h.phases, h.min_stk, h.min_clr, h.heap_len, h.scinc,
   h.min_depth, h.min_clr_len, h.min_clr_full]

def fullHdrWords1 (h : FullHdr) : List (BitVec 64) :=
  [h.rel_period, h.rel_limit, h.rel_wait, h.rel_u, h.rel_v, h.rel_trigger,
   h.conflicts, h.learned_lits, h.min_removed, h.trail_pos, h.q_prev, h.q_next,
   h.q_stamp, h.phases_target, h.phases_best, h.wsort, h.shrink_stk, h.red_refs,
   h.glue_used, h.red_cap, h.delayed_cap, h.delayed_len, h.wusable, h.arena_garbage,
   h.first_reducible, h.num_irred, h.num_redundant, h.num_binary, h.unflushed, h.probing,
   h.confl_type, h.confl_lit0, h.confl_lit1, h.stable, h.switched, h.mode_count]

def fullHdrWords2 (h : FullHdr) : List (BitVec 64) :=
  [h.mode_confl_lim, h.mode_tick_lim, h.mode_saved_ticks, h.search_ticks, h.q_first, h.q_last,
   h.q_search_idx, h.q_search_stamp, h.q_cur_stamp, h.target_assigned, h.best_assigned,
   h.rephase_limit, h.rephased, h.reduce_limit, h.reductions, h.tier1, h.tier2, h.restarts,
   h.restart_limit, h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased, h.ema_slow_exp, h.oom,
   h.max_vars, h.cur_vars, h.bva_cap, h.unassigned, h.flags, h.lit_mark, h.repr, h.sim_sig,
   h.frame_trail, h.frame_dec, h.work_stk1, h.work_stk2]

def fullHdrWords3 (h : FullHdr) : List (BitVec 64) :=
  [h.tarjan_mark, h.tarjan_reach, h.walk_vals, h.walk_best,
   h.extend_stk, h.extend_cap, h.extend_len,
   h.scratch_buf, h.scratch_cap, h.last_learned,
   h.rng_state, h.chrono_levels, h.otfs_cnt, h.eager_sub_cnt,
   h.probe_limit, h.probings, h.elim_limit, h.eliminations,
   h.elim_bound, h.dense_mode, h.inconsistent, h.iterating,
   h.hbr_cnt, h.trans_cnt, h.viv_cnt, h.subst_cnt,
   h.cong_cnt, h.sweep_cnt, h.bve_cnt, h.bce_cnt,
   h.bva_cnt, h.walk_cnt_stat, h.fwd_sub_cnt, h.fwd_str_cnt,
   h.ant_sz, h.res_sz]

/-- All `144` `u64` words of `FullHdr` in exact C struct order (`4 × 36` chunks). -/
def fullHdrWords (h : FullHdr) : List (BitVec 64) :=
  fullHdrWords0 h ++ fullHdrWords1 h ++ fullHdrWords2 h ++ fullHdrWords3 h

/-- Convert a list of 64-bit words into little-endian bytes (`Int.toBytes 8 w.toInt`). -/
def wordsToBytes (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap fun w => Int.toBytes 8 w.toInt

/-- Per-slot relocation of word `j` (`0 ≤ j < 144`) matching `fullM6HdrDesc.slotKind (288 + j)`. -/
def relocateFullHdrWord (j : Nat) (w δ_in δ_data : BitVec 64) : BitVec 64 :=
  match fullM6HdrDesc.slotKind (288 + j) with
  | .ptrSlack 0 _ => w + δ_in
  | .ptr 2 false => w + δ_data
  | _ => w

end

public section

/-! ## 2. Pure Carve Algebra (`initPtrsUpd_relocate`, `initArenasUpd_relocate`) -/

theorem delta_data_eq_delta_hdr {ρ₁ ρ₂ : Placement}
    (h1 : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (h2 : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    ρ₁.delta ρ₂ 2 = ρ₁.delta ρ₂ 1 ∧
      ρ₂.base 1 + 2304#64 = (ρ₁.base 1 + 2304#64) + ρ₁.delta ρ₂ 2 := by
  have hd : ρ₁.delta ρ₂ 2 = ρ₁.delta ρ₂ 1 := by
    simp only [Placement.delta, h1, h2]
    exact LeanQbe.T.DetGrind.bv64_sub_cancel_delta
  refine ⟨hd, ?_⟩
  rw [hd, Placement.delta]
  exact (LeanQbe.T.DetGrind.bv64_shift_add (ρ₁.base 1) (ρ₂.base 1) 2304#64).symm

private theorem wordsToBytes_singleton (w : BitVec 64) :
    wordsToBytes [w] = Int.toBytes 8 w.toInt := List.append_nil _
private theorem wordsToBytes_append (a b : List (BitVec 64)) :
    wordsToBytes (a ++ b) = wordsToBytes a ++ wordsToBytes b := List.flatMap_append
theorem fullHdrWords_length (hd : FullHdr) : (fullHdrWords hd).length = 144 := by
  simp only [fullHdrWords, List.length_append]; rfl
theorem fullHdrWords_relocate (hd : FullHdr) (δ_in δ_data : BitVec 64) :
    fullHdrWords (relocateFullHdr hd δ_in δ_data) =
      (fullHdrWords hd).mapIdx (fun j w => relocateFullHdrWord j w δ_in δ_data) := by
  t_kernel_rfl

theorem fullHdrToBytes_eq_wordsToBytes (hd : FullHdr) :
    hd.toBytes = wordsToBytes (fullHdrWords hd) := by
  conv => lhs; simp only [FullHdr.toBytes, KissatDimacs.toBytes, ← wordsToBytes_singleton,
    ← wordsToBytes_append]
  t_kernel_rfl

private theorem fullHdr_eq_of_words {h₁ h₂ : FullHdr} (h : fullHdrWords h₁ = fullHdrWords h₂) :
    h₁ = h₂ :=
  FullHdr.toBytes_inj (by rw [fullHdrToBytes_eq_wordsToBytes, fullHdrToBytes_eq_wordsToBytes, h])

private theorem relocateFullHdrWord_eq {j : Nat} {w δi δd : BitVec 64} :
    (fullM6HdrDesc.slotKind (288 + j) = .ptrSlack 0 8 → relocateFullHdrWord j w δi δd = w + δi) ∧
    (fullM6HdrDesc.slotKind (288 + j) = .ptr 2 false → relocateFullHdrWord j w δi δd = w + δd) ∧
    (fullM6HdrDesc.slotKind (288 + j) = .scal → relocateFullHdrWord j w δi δd = w) :=
  ⟨fun h => by unfold relocateFullHdrWord; rw [h]; rfl,
   fun h => by unfold relocateFullHdrWord; rw [h]; rfl,
   fun h => by unfold relocateFullHdrWord; rw [h]⟩

private theorem foldl_ptrCells_find? (qs : List Nat) (t : Trie CellKind) (k : Nat) :
    (qs.foldl (fun acc q => acc.insert (288 + q) (.ptr 2 false)) t).find? k =
      if qs.any (fun q => 288 + q == k) then some (.ptr 2 false) else t.find? k := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases h1 : qs.any (fun q' => 288 + q' == k) = true
    · simp only [h1, Bool.or_true, ↓reduceIte]
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : 288 + q = k
      · subst hq; simp only [beq_self_eq_true, ↓reduceIte, Trie.find?_insert_self]
      · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte]
        exact Trie.find?_insert_ne t (.ptr 2 false) (Ne.symm hq)

private theorem fullHdr_slotKind_cases (j : Nat) (hj : j < 144) :
    (j = 2 ∧ fullM6HdrDesc.slotKind (288 + j) = .ptrSlack 0 8) ∨
    (j ≠ 2 ∧ fullM6HdrDesc.slotKind (288 + j) = .ptr 2 false) ∨
    (fullM6HdrDesc.slotKind (288 + j) = .scal) := by
  unfold fullM6HdrDesc StructDesc.slotKind
  have hbd : 8 * (288 + j) + 8 ≤ 3456 := Nat.mul_le_mul_left 8 (Nat.add_le_add_left hj 288)
  simp only [hbd, ↓reduceIte]
  cases h : fullM6HdrPtrCells.find? (288 + j) with
  | none => exact Or.inr (Or.inr rfl)
  | some ck =>
    have hmem : ∀ q ∈ fullHdrDataPtrQs, q ≠ 2 := by decide
    unfold fullM6HdrPtrCells at h
    rw [foldl_ptrCells_find?] at h
    by_cases hany : fullHdrDataPtrQs.any (fun q => 288 + q == 288 + j) = true
    · rw [ite_eq_left hany] at h; cases h
      obtain ⟨q, hq_mem, hq_eq⟩ := List.any_eq_true.mp hany
      obtain rfl : q = j := Nat.add_left_cancel (beq_iff_eq.mp hq_eq)
      exact Or.inr (Or.inl ⟨hmem q hq_mem, rfl⟩)
    · rw [ite_eq_right hany] at h
      by_cases hj2 : j = 2
      · subst hj2
        rw [Trie.find?_insert_self] at h; cases h
        exact Or.inl ⟨rfl, rfl⟩
      · have hne : 288 + j ≠ 290 := fun heq => hj2 (Nat.add_left_cancel heq)
        rw [Trie.find?_insert_ne Trie.empty (i := 290) (j := 288 + j)
          (CellKind.ptrSlack 0 8) hne, Trie.find?_empty] at h
        cases h

theorem relocateFullHdr_zero (hd : FullHdr) : relocateFullHdr hd 0#64 0#64 = hd := by
  apply fullHdr_eq_of_words; rw [fullHdrWords_relocate]
  refine List.ext_getElem (List.length_mapIdx ..) fun j _ hj2 => ?_
  rw [List.getElem_mapIdx]
  rcases fullHdr_slotKind_cases j (fullHdrWords_length hd ▸ hj2) with ⟨_, h⟩ | ⟨_, h⟩ | h
  · rw [relocateFullHdrWord_eq.1 h, BitVec.add_zero]
  · rw [relocateFullHdrWord_eq.2.1 h, BitVec.add_zero]
  · rw [relocateFullHdrWord_eq.2.2 h]

theorem relocateFullHdr_add (hd : FullHdr) (δi₁ δd₁ δi₂ δd₂ : BitVec 64) :
    relocateFullHdr (relocateFullHdr hd δi₁ δd₁) δi₂ δd₂ =
      relocateFullHdr hd (δi₁ + δi₂) (δd₁ + δd₂) := by
  apply fullHdr_eq_of_words
  rw [fullHdrWords_relocate, fullHdrWords_relocate, fullHdrWords_relocate]
  refine List.ext_getElem (by simp only [List.length_mapIdx]) fun j _ hj2 => ?_
  simp only [List.getElem_mapIdx]
  have hj : j < 144 := by rw [List.length_mapIdx, fullHdrWords_length] at hj2; exact hj2
  rcases fullHdr_slotKind_cases j hj with ⟨_, h⟩ | ⟨_, h⟩ | h
  · rw [relocateFullHdrWord_eq.1 h, relocateFullHdrWord_eq.1 h,
      relocateFullHdrWord_eq.1 h, BitVec.add_assoc]
  · rw [relocateFullHdrWord_eq.2.1 h, relocateFullHdrWord_eq.2.1 h,
      relocateFullHdrWord_eq.2.1 h, BitVec.add_assoc]
  · rw [relocateFullHdrWord_eq.2.2 h, relocateFullHdrWord_eq.2.2 h,
      relocateFullHdrWord_eq.2.2 h]

/-- Pure carve relocation commutativity for `kissat_init_ptrs`: shifting `hdr_addr` by `δ_data`
shifts all `36` newly carved `R_DATA` pointers by `δ_data` while preserving `d.cur + δ_in`, the
`5` remaining `R_DATA` pointers, and all scalar fields (`min_depth`, etc.). -/
theorem initPtrsUpd_relocate (hd : FullHdr) (hdr_addr δ_in δ_data : BitVec 64) (mx : Nat) :
    initPtrsUpd (relocateFullHdr hd δ_in δ_data) (hdr_addr + δ_data) mx =
      relocateFullHdr (initPtrsUpd hd hdr_addr mx) δ_in δ_data := by
  have hsh : ∀ x y : BitVec 64, x + δ_data + y = x + y + δ_data :=
    fun x y => LeanQbe.T.DetGrind.bv_add_right_comm x δ_data y
  simp only [initPtrsUpd, relocateFullHdr, hsh]

/-- Pure carve relocation commutativity for `kissat_init_arenas`: shifting `hdr_addr` by `δ_data`
shifts all `41` `R_DATA` pointers (`36` from `initPtrsUpd` + `5` arena pointers) by `δ_data` while
producing bit-for-bit identical `arena_cap`, `wcap`, `red_cap`, and `min_depth`. -/
theorem initArenasUpd_relocate (hd : FullHdr) (hdr_addr δ_in δ_data : BitVec 64)
    (mx avail_dyn : Nat) :
    initArenasUpd (relocateFullHdr hd δ_in δ_data) (hdr_addr + δ_data) mx avail_dyn =
      relocateFullHdr (initArenasUpd hd hdr_addr mx avail_dyn) δ_in δ_data := by
  have hsh : ∀ x y : BitVec 64, x + δ_data + y = x + y + δ_data :=
    fun x y => LeanQbe.T.DetGrind.bv_add_right_comm x δ_data y
  dsimp only [initArenasUpd]
  rw [initPtrsUpd_relocate]
  generalize initPtrsUpd hd hdr_addr mx = hd1
  simp only [relocateFullHdr, hsh]

/-! ## 3. Byte-Level Decomposition of `FullHdr.toBytes` -/

private theorem div8_lt {i n : Nat} (h : i < 8 * n) : i / 8 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 8 n ▸ h)

private theorem mul8_add_lt {j i n : Nat} (hj : j < n) (hi : i < 8) : 8 * j + i < 8 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (8 * j)) (Nat.mul_le_mul_left 8 hj)

private theorem mul8_add_div8 (j : Nat) {i : Nat} (hi : i < 8) : (8 * j + i) / 8 = j := by
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hi, Nat.add_zero]

private theorem mul8_add_mod8 (j : Nat) {i : Nat} (hi : i < 8) : (8 * j + i) % 8 = i := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem slot288_eq (j : Nat) : 8 * (288 + j) = 2304 + 8 * j := by
  rw [Nat.mul_add]

private theorem slot288_div_mod (i : Nat) : 8 * (288 + i / 8) + i % 8 = 2304 + i := by
  rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod]

private theorem add2304_div8 (i : Nat) : (2304 + i) / 8 = 288 + i / 8 :=
  Nat.mul_add_div (by decide : 0 < 8) 288 i

private theorem wordsToBytes_length (ws : List (BitVec 64)) :
    (wordsToBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsToBytes, List.flatMap_cons, List.length_append, Int.toBytes_length,
      List.length_cons] at ih ⊢
    rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem wordsToBytes_fullHdr_length (hd : FullHdr) :
    (wordsToBytes (fullHdrWords hd)).length = 1152 := by
  rw [wordsToBytes_length, fullHdrWords_length]

private theorem fullHdrToBytes_length (hd : FullHdr) : hd.toBytes.length = 1152 := by
  rw [fullHdrToBytes_eq_wordsToBytes, wordsToBytes_fullHdr_length]

private theorem wordsToBytes_getElem (ws : List (BitVec 64)) (i : Nat) (hi : i < 8 * ws.length) :
    (wordsToBytes ws)[i]'(by rw [wordsToBytes_length]; exact hi) =
      (Int.toBytes 8 (ws[i / 8]'(div8_lt hi)).toInt)[i % 8]'(by
        rw [Int.toBytes_length]; exact Nat.mod_lt i (by decide)) := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w ws ih =>
    simp only [wordsToBytes, List.flatMap_cons]
    by_cases hlt : i < 8
    · rw [List.getElem_append_left (by rw [Int.toBytes_length]; exact hlt)]
      simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, List.getElem_cons_zero]
    · have hge : 8 ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by rw [Int.toBytes_length]; exact hge)]
      simp only [Int.toBytes_length]
      have hhi' : i < 8 + 8 * ws.length := by
        rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm] at hi; exact hi
      have hrec := ih (i - 8) (Nat.sub_lt_left_of_lt_add hge hhi')
      have hdiv : i / 8 = (i - 8) / 8 + 1 := Nat.div_eq_sub_div (by decide) hge
      have hmod : (i - 8) % 8 = i % 8 := (Nat.mod_eq_sub_mod hge).symm
      simp only [hdiv, hmod, List.getElem_cons_succ] at hrec ⊢
      exact hrec

private theorem fullHdr_slotKind_lt288 {q : Nat} (hq : q < 288) :
    fullM6HdrDesc.slotKind q = .scal := by
  unfold fullM6HdrDesc StructDesc.slotKind
  have hlt : 8 * q + 8 ≤ 3456 := Nat.le_trans (Nat.mul_le_mul_left 8 hq) (by decide)
  simp only [hlt, ↓reduceIte]
  have hany : fullHdrDataPtrQs.any (fun x => 288 + x == q) = false := by
    rw [List.any_eq_false]
    intro x _ hbeq
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hq (Nat.le_add_right 288 x)) (beq_iff_eq.mp hbeq)
  have hne290 : q ≠ 290 := Nat.ne_of_lt (Nat.lt_trans hq (by decide))
  have hnone : fullM6HdrPtrCells.find? q = none := by
    unfold fullM6HdrPtrCells
    rw [foldl_ptrCells_find?, hany, ite_eq_right Bool.false_ne_true,
      Trie.find?_insert_ne Trie.empty (i := 290) (j := q) (CellKind.ptrSlack 0 8) hne290,
      Trie.find?_empty]
  rw [hnone]; rfl

private theorem fullHdr_at_get?_in (hd : FullHdr) (hp : BitVec 64) {i : Nat} (hi : i < 1152) :
    (hd.At hp)[hp + BitVec.ofNat 64 i]? =
      some ((wordsToBytes (fullHdrWords hd))[i]'(wordsToBytes_fullHdr_length hd ▸ hi)) := by
  change (hd.toBytes.At hp).get? (hp + BitVec.ofNat 64 i) = _
  rw [get?_At_idx hd.toBytes hp i (Nat.lt_trans hi (by decide))
      (fullHdrToBytes_length hd ▸ (by decide : 1152 ≤ 2 ^ 64)),
    fullHdrToBytes_eq_wordsToBytes,
    List.getElem?_eq_getElem (wordsToBytes_fullHdr_length hd ▸ hi)]

private theorem fullHdr_union_get?_in {hd : FullHdr} {hp : BitVec 64} {r : Mem 64}
    (hdj : (hd.At hp).inter r = ∅) {i : Nat} (hi : i < 1152) :
    ((hd.At hp).union r).get? (hp + BitVec.ofNat 64 i) =
      some ((wordsToBytes (fullHdrWords hd))[i]'(wordsToBytes_fullHdr_length hd ▸ hi)) := by
  rw [union_comm_of_disjoint _ _ hdj]
  change (r.union (hd.At hp))[hp + BitVec.ofNat 64 i]? = _
  have hga := fullHdr_at_get?_in hd hp hi
  have hnot : hp + BitVec.ofNat 64 i ∉ r := by
    intro hmr
    have hbot := eq_empty_iff_forall_not_mem.mp hdj (hp + BitVec.ofNat 64 i)
    rw [inter_eq, mem_inter_iff] at hbot
    exact hbot ⟨mem_iff_isSome_getElem?.mpr (by rw [hga]; rfl), hmr⟩
  rw [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hnot, Option.or_none, hga]

private theorem fullHdr_loadVal_slot {hd : FullHdr} {hp : BitVec 64} {r : Mem 64} {m : Mem 64}
    (hu : (hd.At hp).union r = m) (hdj : (hd.At hp).inter r = ∅)
    {j : Nat} (hj : j < 144) :
    loadVal m i64 (hp + BitVec.ofNat 64 (8 * j)) =
      some ((fullHdrWords hd)[j]'(by rw [fullHdrWords_length]; exact hj)) := by
  have hbs : m.loadBytes (hp + BitVec.ofNat 64 (8 * j)) 8 =
      some (Int.toBytes 8
        ((fullHdrWords hd)[j]'(by rw [fullHdrWords_length]; exact hj)).toInt) := by
    rw [loadBytes_eq_some_iff]
    refine ⟨Int.toBytes_length _ _, fun i hi => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hu, fullHdr_union_get?_in hdj (mul8_add_lt hj hi),
      wordsToBytes_getElem (fullHdrWords hd) (8 * j + i)
        (by rw [fullHdrWords_length]; exact mul8_add_lt hj hi)]
    simp only [mul8_add_div8 j hi, mul8_add_mod8 j hi]
    rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hi)]
  have hlv := loadVal_i64_of_loadBytes hbs
  rwa [BitVec.ofInt_ofBytes_toBytes 64 8 rfl _] at hlv

private theorem fullHdr_at_addr_mem_iff {hd : FullHdr} {hp p : BitVec 64} :
    p ∈ hd.At hp ↔ ∃ i < 1152, p = hp + BitVec.ofNat 64 i :=
  (mem_At_iff hd.toBytes hp p).trans (by rw [fullHdrToBytes_length])

private theorem fullHdr_inter_empty {hd hd' : FullHdr} {hp : BitVec 64} {r : Mem 64}
    (hdj : (hd.At hp).inter r = ∅) : (hd'.At hp).inter r = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro p; rw [inter_eq, mem_inter_iff]; rintro ⟨h1, h2⟩
  have hbot := eq_empty_iff_forall_not_mem.mp hdj p; rw [inter_eq, mem_inter_iff] at hbot
  exact hbot ⟨fullHdr_at_addr_mem_iff.mpr (fullHdr_at_addr_mem_iff.mp h1), h2⟩

private theorem fullHdr_union_get?_out {hd hd' : FullHdr} {hp : BitVec 64} {r m : Mem 64}
    (hu : (hd.At hp).union r = m) {p : BitVec 64} (hnot : p ∉ hd'.At hp) :
    ((hd'.At hp).union r).get? p = m.get? p := by
  have hnot1 : p ∉ hd.At hp := fun h =>
    hnot (fullHdr_at_addr_mem_iff.mpr (fullHdr_at_addr_mem_iff.mp h))
  rw [← hu]
  change ((hd'.At hp).union r)[p]? = ((hd.At hp).union r)[p]?
  rw [union_eq, getElem?_union, union_eq, getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hnot, Std.ExtHashMap.getElem?_eq_none hnot1]

public theorem toBytes8_ofBytes_ofInt {bs : List UInt8} (hlen : bs.length = 8) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt = bs := by
  have h1 : Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt =
      Int.toBytes 8 (Int.ofBytes bs) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := Int.ofBytes bs)]
    congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hpos : (0 : Int) < 2 ^ 64 := by decide
    have hx : ((BitVec.ofInt 64 (Int.ofBytes bs)).toNat : Int) =
        Int.ofBytes bs % (2 ^ 64 : Int) := by
      rw [BitVec.toNat_ofInt]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
    rw [hx]
    cases (BitVec.ofInt 64 (Int.ofBytes bs)).msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.emod_emod (Int.ofBytes bs) (2 ^ 64)
    · simp only [↓reduceIte]
      have h64 : ((2 ^ 64 : Nat) : Int) = (2 ^ (8 * 8) : Int) := by decide
      have h64' : (2 ^ 64 : Int) = (2 ^ (8 * 8) : Int) := by decide
      rw [h64, h64', Int.sub_emod_right, Int.emod_emod]
  rw [h1, ← hlen, Int.toBytes_ofBytes_all]

private theorem fullHdr_addr_eq (base : BitVec 64) (i : Nat) :
    (base + 2304#64) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (2304 + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem kissat_struct_eq1 {r : RegionId} (hr : r < kissatRelocCfg.numRegions)
    {sd : StructDesc} (hsd : kissatRelocCfg.struct? r = some sd) :
    r = 1 ∧ sd = fullM6HdrDesc := by
  change r < 3 at hr
  match r, hr, hsd with
  | 0, _, hsd => cases hsd
  | 1, _, hsd => exact ⟨rfl, (Option.some.inj hsd).symm⟩
  | 2, _, hsd => cases hsd
  | n + 3, hr, _ => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 n))

private theorem not_hdr_band {r off : Nat} (h : ¬(r = 1 ∧ 2304 ≤ off ∧ off < 3456)) :
    r ≠ 1 ∨ off < 2304 ∨ 3456 ≤ off := by
  by_cases hr : r = 1
  · by_cases hlo : 2304 ≤ off
    · exact .inr (.inr (Nat.le_of_not_lt fun hhi => h ⟨hr, hlo, hhi⟩))
    · exact .inr (.inl (Nat.lt_of_not_ge hlo))
  · exact .inl hr

private theorem extract_ptr_byte {ρ₁ ρ₂ : Placement} {m₂ : Mem 64} {hd₁ : FullHdr}
    {i : Nat} (hi : i < 1152) {bs₂ : List UInt8}
    (hbs₂ : m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + i / 8))) 8 = some bs₂)
    (hvrel : BitVec.ofInt 64 (Int.ofBytes bs₂) =
      relocateFullHdrWord (i / 8)
        ((fullHdrWords hd₁)[i / 8]'(by rw [fullHdrWords_length]; exact div8_lt hi))
        (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) :
    let hd₂ := relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    m₂.get? ((ρ₂.base 1 + 2304#64) + BitVec.ofNat 64 i) =
      some ((wordsToBytes (fullHdrWords hd₂))[i]'(wordsToBytes_fullHdr_length hd₂ ▸ hi)) := by
  intro hd₂
  have hj : i / 8 < 144 := div8_lt hi
  have hrem : i % 8 < 8 := Nat.mod_lt i (by decide)
  obtain ⟨hbs2_len, hbs2_get⟩ := loadBytes_eq_some_iff.mp hbs₂
  have hbi := hbs2_get (i % 8) hrem
  have haddr_eq : ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + i / 8)) + BitVec.ofNat 64 (i % 8) =
      (ρ₂.base 1 + 2304#64) + BitVec.ofNat 64 i := by
    rw [fullHdr_addr_eq (ρ₂.base 1) i, BitVec.add_assoc, ← BitVec.ofNat_add, slot288_div_mod]
  rw [haddr_eq] at hbi
  have hword_rel : (fullHdrWords hd₂)[i / 8]'(by rw [fullHdrWords_length]; exact hj) =
      BitVec.ofInt 64 (Int.ofBytes bs₂) := by
    rw [hvrel]; simp only [hd₂, fullHdrWords_relocate, List.getElem_mapIdx]
  rw [hbi, (toBytes8_ofBytes_ofInt hbs2_len).symm,
    wordsToBytes_getElem (fullHdrWords hd₂) i (by rw [fullHdrWords_length]; exact hi),
    hword_rel, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hrem)]

/-! ## 4. `MemRel` FullHdr Extraction & Replacement (`memRel_fullHdr_{extract,replace}`) -/

/-- Extract a relocated `FullHdr` snapshot and disjoint frame from `m₂` whenever `m₁` contains
`Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ R₁` and `MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂`. -/
theorem memRel_fullHdr_extract {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {R₁ : Mem 64 → Prop}
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ R₁) m₁) :
    ValRel kissatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 hd₁.d.cur
      (hd₁.d.cur + ρ₁.delta ρ₂ 0) ∧
    ∃ r₂ : Mem 64,
      (Eq ((relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)).At
        (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂) m₂ := by
  rw [sep_iff] at h1
  obtain ⟨_, r₁, hu1, hdj1, rfl, _⟩ := h1
  let hp₁ := ρ₁.base 1 + 2304#64
  let hp₂ := ρ₂.base 1 + 2304#64
  let hd₂ := relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc hsd1
  have h2_slot_some : ∀ j < 144,
      (m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + j))) 8).isSome := by
    intro j hj
    rw [loadBytes_isSome_iff]
    intro k hk
    have hlt := mul8_add_lt hj hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, slot288_eq, Nat.add_assoc]
    refine (hm.mappedEq 1 hr1 (2304 + (8 * j + k))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt 2304) hsz1)).mp ?_
    rw [← fullHdr_addr_eq (ρ₁.base 1) (8 * j + k), ← hu1, fullHdr_union_get?_in hdj1 hlt]
    rfl
  have hbyte2 : ∀ (i : Nat) (hi : i < 1152),
      m₂.get? (hp₂ + BitVec.ofNat 64 i) =
        some ((wordsToBytes (fullHdrWords hd₂))[i]'(wordsToBytes_fullHdr_length hd₂ ▸ hi)) := by
    intro i hi
    have hj : i / 8 < 144 := div8_lt hi
    rcases fullHdr_slotKind_cases (i / 8) hj with ⟨_, hsk⟩ | ⟨_, hsk⟩ | hsk
    · have hl1 := fullHdr_loadVal_slot hu1 hdj1 hj
      rw [fullHdr_addr_eq (ρ₁.base 1) (8 * (i / 8)), ← slot288_eq] at hl1
      rcases Option.isSome_iff_exists.mp (h2_slot_some (i / 8) hj) with ⟨bs₂, hbs₂⟩
      have hvrel := hm.ptrSlots 1 hr1 fullM6HdrDesc hsd1 (288 + i / 8)
        (by rw [hsk]; intro h; cases h) _ _ hl1 (loadVal_i64_of_loadBytes hbs₂)
      rw [hsk] at hvrel; rcases hvrel with ⟨_, _, off, _, _, hv1_eq, hv2_eq⟩
      refine extract_ptr_byte hi hbs₂ ?_
      rw [relocateFullHdrWord_eq.1 hsk, hv1_eq, hv2_eq, Placement.delta]
      exact (LeanQbe.T.DetGrind.bv64_shift_add _ _ _).symm
    · have hl1 := fullHdr_loadVal_slot hu1 hdj1 hj
      rw [fullHdr_addr_eq (ρ₁.base 1) (8 * (i / 8)), ← slot288_eq] at hl1
      rcases Option.isSome_iff_exists.mp (h2_slot_some (i / 8) hj) with ⟨bs₂, hbs₂⟩
      have hvrel := hm.ptrSlots 1 hr1 fullM6HdrDesc hsd1 (288 + i / 8)
        (by rw [hsk]; intro h; cases h) _ _ hl1 (loadVal_i64_of_loadBytes hbs₂)
      rw [hsk] at hvrel
      exact extract_ptr_byte hi hbs₂ (by rw [relocateFullHdrWord_eq.2.1 hsk]; exact hvrel.2)
    · have hsb : kissatRelocCfg.isScalarByte 1 (2304 + i) = true := by
        unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
        rw [hsd1]; dsimp only
        simp only [show 2304 + i < fullM6HdrDesc.size from Nat.add_lt_add_left hi 2304,
          ↓reduceIte, add2304_div8, hsk]; rfl
      have hget1_i : m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 (2304 + i)) =
          some ((wordsToBytes (fullHdrWords hd₁))[i]'(wordsToBytes_fullHdr_length hd₁ ▸ hi)) := by
        rw [← fullHdr_addr_eq (ρ₁.base 1) i, ← hu1]; exact fullHdr_union_get?_in hdj1 hi
      rw [fullHdr_addr_eq (ρ₂.base 1) i,
        ← hm.scalarBytes 1 hr1 (2304 + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi 2304) hsz1)
          hsb, hget1_i]
      apply congrArg some
      rw [wordsToBytes_getElem (fullHdrWords hd₁) i (by rw [fullHdrWords_length]; exact hi),
          wordsToBytes_getElem (fullHdrWords hd₂) i (by rw [fullHdrWords_length]; exact hi)]
      have hw : (fullHdrWords hd₂)[i / 8]'(by rw [fullHdrWords_length]; exact hj) =
          (fullHdrWords hd₁)[i / 8]'(by rw [fullHdrWords_length]; exact hj) := by
        simp only [hd₂, fullHdrWords_relocate, List.getElem_mapIdx]
        exact relocateFullHdrWord_eq.2.2 hsk
      rw [hw]
  have hcur : ValRel kissatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 hd₁.d.cur
      (hd₁.d.cur + ρ₁.delta ρ₂ 0) := by
    have hl1 := fullHdr_loadVal_slot hu1 hdj1 (j := 2) (by decide)
    rw [fullHdr_addr_eq (ρ₁.base 1) 16] at hl1
    have hl2 : loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * 290)) = some hd₂.d.cur := by
      have hbs : m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 (8 * 290)) 8 =
          some (Int.toBytes 8 hd₂.d.cur.toInt) := by
        rw [loadBytes_eq_some_iff]
        refine ⟨Int.toBytes_length _ _, fun k hk => ?_⟩
        have h16k : 16 + k < 1152 := Nat.lt_trans (Nat.add_lt_add_left hk 16) (by decide)
        have heq : ρ₂.base 1 + BitVec.ofNat 64 (8 * 290) + BitVec.ofNat 64 k =
            hp₂ + BitVec.ofNat 64 (16 + k) := by
          rw [fullHdr_addr_eq (ρ₂.base 1) (16 + k), BitVec.add_assoc, ← BitVec.ofNat_add]
          exact congrArg (ρ₂.base 1 + BitVec.ofNat 64 ·) (Nat.add_assoc 2304 16 k)
        rw [heq, hbyte2 (16 + k) h16k,
          wordsToBytes_getElem (fullHdrWords hd₂) (16 + k)
            (by rw [fullHdrWords_length]; exact h16k)]
        simp only [mul8_add_div8 2 hk, mul8_add_mod8 2 hk]
        rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]; rfl
      have hlv := loadVal_i64_of_loadBytes hbs
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl _] at hlv
      exact hlv
    have hsk290 : fullM6HdrDesc.slotKind 290 = .ptrSlack 0 8 := rfl
    have hq_ne : fullM6HdrDesc.slotKind 290 ≠ .scal := by rw [hsk290]; intro h; cases h
    have hv := hm.ptrSlots 1 hr1 fullM6HdrDesc hsd1 290 hq_ne hd₁.d.cur hd₂.d.cur hl1 hl2
    rw [hsk290] at hv; exact hv
  let r₂ : Mem 64 := m₂.filter fun k _ => decide (k ∉ hd₂.At hp₂)
  refine ⟨hcur, r₂, sep_iff.mpr ⟨hd₂.At hp₂, r₂, ?_, ?_, rfl, rfl⟩⟩
  · apply Std.ExtHashMap.ext_getElem?; intro p; rw [union_eq, getElem?_union]
    by_cases hp_in : p ∈ hd₂.At hp₂
    · rcases fullHdr_at_addr_mem_iff.mp hp_in with ⟨i, hi, rfl⟩
      have hnot_r2 : hp₂ + BitVec.ofNat 64 i ∉ r₂ := fun hmem => by
        simp only [r₂, Std.ExtHashMap.mem_filter, Std.ExtHashMap.getKey_eq,
          decide_eq_true_eq] at hmem
        exact hmem.2 (fullHdr_at_addr_mem_iff.mpr ⟨i, hi, rfl⟩)
      rw [fullHdr_at_get?_in hd₂ hp₂ hi, Std.ExtHashMap.getElem?_eq_none hnot_r2, Option.none_or]
      exact (hbyte2 i hi).symm
    · rw [Std.ExtHashMap.getElem?_eq_none hp_in, Option.or_none]
      dsimp only [r₂]; rw [Std.ExtHashMap.getElem?_filter]
      simp only [Std.ExtHashMap.getKey_eq, hp_in, not_false_eq_true, decide_true]
      cases m₂[p]? <;> rfl
  · rw [eq_empty_iff_forall_not_mem]; intro p; rw [inter_eq, mem_inter_iff]; rintro ⟨h1p, h2p⟩
    simp only [r₂, Std.ExtHashMap.mem_filter, Std.ExtHashMap.getKey_eq, decide_eq_true_eq] at h2p
    exact h2p.2 h1p

private theorem fullHdr_dom_replace {ρ : Placement} {hd hd' : FullHdr} {r m : Mem 64}
    (hsz : 3456 ≤ ρ.size 1) (hu : (hd.At (ρ.base 1 + 2304#64)).union r = m)
    (hdom : ∀ p, (m.get? p).isSome → inDom kissatRelocCfg ρ p) :
    ∀ p, (((hd'.At (ρ.base 1 + 2304#64)).union r).get? p).isSome →
      inDom kissatRelocCfg ρ p := by
  intro p hp
  by_cases h1 : p ∈ hd'.At (ρ.base 1 + 2304#64)
  · rcases fullHdr_at_addr_mem_iff.mp h1 with ⟨i, hi, rfl⟩
    rw [fullHdr_addr_eq (ρ.base 1) i]
    exact ⟨1, by decide, 2304 + i, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi 2304) hsz, rfl⟩
  · rw [fullHdr_union_get?_out hu h1] at hp; exact hdom p hp

private theorem fullHdr_not_in_other {ρ : Placement} (hV : ValidPlacement kissatRelocCfg ρ)
    (hd : FullHdr) {r : RegionId} (hr : r < kissatRelocCfg.numRegions)
    {off : Nat} (hoff : off < ρ.size r) (hcond : r ≠ 1 ∨ off < 2304 ∨ 3456 ≤ off) :
    ρ.base r + BitVec.ofNat 64 off ∉ hd.At (ρ.base 1 + 2304#64) := by
  intro hmem
  rcases fullHdr_at_addr_mem_iff.mp hmem with ⟨i, hi, heq⟩
  rw [fullHdr_addr_eq (ρ.base 1) i] at heq
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hszr1 : 3456 ≤ ρ.size 1 := hV.structSize 1 hr1 fullM6HdrDesc rfl
  have hi_sz : 2304 + i < ρ.size 1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi 2304) hszr1
  by_cases hreq : r = 1
  · subst hreq
    have ho := hV.add_ofNat_inj hr1
      (Nat.le_trans (Nat.le_of_lt hoff) (Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_of_lt hi_sz) (Nat.le_add_right _ _)) heq
    rcases hcond with hne | hlt | hge
    · exact hne rfl
    · exact Nat.not_lt.mpr (Nat.le_add_right 2304 i) (ho ▸ hlt)
    · exact Nat.not_le.mpr (Nat.add_lt_add_left hi 2304) (ho ▸ hge)
  · exact hV.disjoint r hr 1 hr1 hreq (ρ.base r + BitVec.ofNat 64 off)
      ⟨off, hoff, rfl⟩ ⟨2304 + i, hi_sz, heq⟩

/-- Replacing `hd₁ → hd₁'` at `ρ₁.base 1 + 2304#64` and `hd₂ → relocateFullHdr hd₁' δ₀ δ₂` at
`ρ₂.base 1 + 2304#64` (preserving the disjoint frames `r₁, r₂`) preserves
`MemRel kissatRelocCfg ρ₁ ρ₂`. -/
theorem memRel_fullHdr_replace {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ r₁ r₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ hd₂ hd₁' : FullHdr}
    (hu1 : (hd₁.At (ρ₁.base 1 + 2304#64)).union r₁ = m₁)
    (hdj1 : (hd₁.At (ρ₁.base 1 + 2304#64)).inter r₁ = ∅)
    (hu2 : (hd₂.At (ρ₂.base 1 + 2304#64)).union r₂ = m₂)
    (hdj2 : (hd₂.At (ρ₂.base 1 + 2304#64)).inter r₂ = ∅)
    (hcur' : ValRel kissatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 hd₁'.d.cur
      (hd₁'.d.cur + ρ₁.delta ρ₂ 0)) :
    let hd₂' := relocateFullHdr hd₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    MemRel kissatRelocCfg ρ₁ ρ₂
      ((hd₁'.At (ρ₁.base 1 + 2304#64)).union r₁)
      ((hd₂'.At (ρ₂.base 1 + 2304#64)).union r₂) := by
  intro hd₂'
  let hp₁ := ρ₁.base 1 + 2304#64
  let hp₂ := ρ₂.base 1 + 2304#64
  have hr1 : 1 < kissatRelocCfg.numRegions := by decide
  have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc hsd1
  have hsz2 : 3456 ≤ ρ₂.size 1 := hvp.valid₂.structSize 1 hr1 fullM6HdrDesc hsd1
  have hdj1' : (hd₁'.At hp₁).inter r₁ = ∅ := fullHdr_inter_empty hdj1
  have hdj2' : (hd₂'.At hp₂).inter r₂ = ∅ := fullHdr_inter_empty hdj2
  refine
    { dom₁ := fullHdr_dom_replace hsz1 hu1 hm.dom₁
      dom₂ := fullHdr_dom_replace hsz2 hu2 hm.dom₂
      mappedEq := fun r hr off hoff => by
        by_cases hband : r = 1 ∧ 2304 ≤ off ∧ off < 3456
        · rcases hband with ⟨rfl, hlo, hhi⟩
          have hi : off - 2304 < 1152 := Nat.sub_lt_left_of_lt_add hlo hhi
          have h1 : ρ₁.base 1 + BitVec.ofNat 64 off = hp₁ + BitVec.ofNat 64 (off - 2304) := by
            rw [fullHdr_addr_eq (ρ₁.base 1), Nat.add_sub_cancel' hlo]
          have h2 : ρ₂.base 1 + BitVec.ofNat 64 off = hp₂ + BitVec.ofNat 64 (off - 2304) := by
            rw [fullHdr_addr_eq (ρ₂.base 1), Nat.add_sub_cancel' hlo]
          rw [h1, h2, fullHdr_union_get?_in hdj1' hi, fullHdr_union_get?_in hdj2' hi]
          simp only [Option.isSome_some]
        · have hcond := not_hdr_band hband
          rw [fullHdr_union_get?_out hu1 (fullHdr_not_in_other hvp.valid₁ hd₁' hr hoff hcond),
              fullHdr_union_get?_out hu2 (fullHdr_not_in_other hvp.valid₂ hd₂' hr
                (hvp.sameSize r hr ▸ hoff) hcond)]
          exact hm.mappedEq r hr off hoff
      scalarBytes := fun r hr off hoff hsc => by
        by_cases hband : r = 1 ∧ 2304 ≤ off ∧ off < 3456
        · rcases hband with ⟨rfl, hlo, hhi⟩
          let i := off - 2304
          have hi : i < 1152 := Nat.sub_lt_left_of_lt_add hlo hhi
          have h1 : ρ₁.base 1 + BitVec.ofNat 64 off = hp₁ + BitVec.ofNat 64 i := by
            rw [fullHdr_addr_eq (ρ₁.base 1) i, Nat.add_sub_cancel' hlo]
          have h2 : ρ₂.base 1 + BitVec.ofNat 64 off = hp₂ + BitVec.ofNat 64 i := by
            rw [fullHdr_addr_eq (ρ₂.base 1) i, Nat.add_sub_cancel' hlo]
          rw [h1, h2, fullHdr_union_get?_in hdj1' hi, fullHdr_union_get?_in hdj2' hi]
          apply congrArg some
          rw [wordsToBytes_getElem (fullHdrWords hd₁') i (by rw [fullHdrWords_length]; exact hi),
              wordsToBytes_getElem (fullHdrWords hd₂') i (by rw [fullHdrWords_length]; exact hi)]
          have hsk : fullM6HdrDesc.slotKind (288 + i / 8) = .scal := by
            unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot at hsc
            rw [hsd1] at hsc; dsimp only at hsc
            have hq : off / 8 = 288 + i / 8 := by rw [← add2304_div8, Nat.add_sub_cancel' hlo]
            simp only [show off < fullM6HdrDesc.size from hhi, ↓reduceIte, hq, beq_iff_eq] at hsc
            exact hsc
          have hw : (fullHdrWords hd₂')[i / 8]'(by rw [fullHdrWords_length]; exact div8_lt hi) =
              (fullHdrWords hd₁')[i / 8]'(by rw [fullHdrWords_length]; exact div8_lt hi) := by
            simp only [hd₂', fullHdrWords_relocate, List.getElem_mapIdx]
            exact relocateFullHdrWord_eq.2.2 hsk
          rw [hw]
        · have hcond := not_hdr_band hband
          rw [fullHdr_union_get?_out hu1 (fullHdr_not_in_other hvp.valid₁ hd₁' hr hoff hcond),
              fullHdr_union_get?_out hu2 (fullHdr_not_in_other hvp.valid₂ hd₂' hr
                (hvp.sameSize r hr ▸ hoff) hcond)]
          exact hm.scalarBytes r hr off hoff hsc
      ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl1 hl2 => by
        obtain ⟨rfl, rfl⟩ := kissat_struct_eq1 hr hsd
        have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
        by_cases hq288 : q < 288
        · exact absurd (fullHdr_slotKind_lt288 hq288) hq
        · have hge : 288 ≤ q := Nat.le_of_not_lt hq288
          obtain ⟨j, rfl⟩ : ∃ j, q = 288 + j := ⟨q - 288, (Nat.add_sub_cancel' hge).symm⟩
          have hq432 : 288 + j < 432 := Nat.lt_of_mul_lt_mul_left (a := 8)
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hq_bd)
          have hj : j < 144 := Nat.add_lt_add_iff_left.mp hq432
          have h1s := fullHdr_loadVal_slot (r := r₁) rfl hdj1' hj
          have h2s := fullHdr_loadVal_slot (r := r₂) rfl hdj2' hj
          rw [fullHdr_addr_eq (ρ₁.base 1) (8 * j), ← slot288_eq] at h1s
          rw [fullHdr_addr_eq (ρ₂.base 1) (8 * j), ← slot288_eq] at h2s
          rw [h1s, Option.some.injEq] at hl1; subst hl1
          rw [h2s, Option.some.injEq] at hl2; subst hl2
          rcases fullHdr_slotKind_cases j hj with ⟨rfl, hsk⟩ | ⟨_, hsk⟩ | hsk
          · rw [hsk]; exact hcur'
          · rw [hsk]
            dsimp only [RKind.ofCellKind, ValRel]
            refine ⟨by decide, ?_⟩
            simp only [hd₂', fullHdrWords_relocate, List.getElem_mapIdx]
            exact relocateFullHdrWord_eq.2.1 hsk
          · exact absurd hsk hq
      fieldRanges₁ := fun r hr sd hsd fr hfr => by
        obtain ⟨rfl, rfl⟩ := kissat_struct_eq1 hr hsd; cases hfr
      fieldRanges₂ := fun r hr sd hsd fr hfr => by
        obtain ⟨rfl, rfl⟩ := kissat_struct_eq1 hr hsd; cases hfr }

/-! ## 5. `kissat_init_ptrs` & `kissat_init_arenas` Carve Relocation & `CalleeBoundaryReloc` -/

private theorem valRel_kHdr_eq {ρ₁ ρ₂ : Placement} {v₁ v₂ : BitVec 64}
    (h : ValRel kissatRelocCfg ρ₁ ρ₂ kHdr i64 v₁ v₂) :
    v₁ = ρ₁.base 1 + 2304#64 ∧ v₂ = ρ₂.base 1 + 2304#64 := by
  dsimp only [kHdr, ValRel] at h
  rcases h with ⟨_, o, hlo, hhi, _, _, rfl, rfl⟩
  obtain rfl : o = 2304 := Nat.le_antisymm hhi hlo
  exact ⟨rfl, rfl⟩

private theorem fullHdr_carve_reloc_core {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {nm : String} {as : List Ty} {body : Func as []}
    (hfn : (⟨nm, as, [], body⟩ : Fn) ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {xs₁ xs₂ : Tup Val as} {m₁ m₂ : Mem 64}
    (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {R₁ : Mem 64 → Prop}
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ R₁) m₁)
    (upd : FullHdr → BitVec 64 → FullHdr)
    (hcur_upd : (upd hd₁ (ρ₁.base 1 + 2304#64)).d.cur = hd₁.d.cur)
    (hrel_upd : upd (relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2))
        ((ρ₁.base 1 + 2304#64) + ρ₁.delta ρ₂ 2) =
      relocateFullHdr (upd hd₁ (ρ₁.base 1 + 2304#64)) (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2))
    (hspec₁ : ∀ rf₁ : Mem 64, (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ Eq rf₁) m₁ →
      Γ nm as [] xs₁ m₁
        (fun _ m' => (Eq ((upd hd₁ (ρ₁.base 1 + 2304#64)).At (ρ₁.base 1 + 2304#64)) ⋆
          Eq rf₁) m') (fun _ _ _ _ => False))
    (hspec₂ : ∀ rf₂ : Mem 64,
      (Eq ((relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)).At (ρ₂.base 1 + 2304#64)) ⋆
        Eq rf₂) m₂ →
      Γ nm as [] xs₂ m₂
        (fun _ m' =>
          (Eq ((upd (relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2))
            (ρ₂.base 1 + 2304#64)).At (ρ₂.base 1 + 2304#64)) ⋆ Eq rf₂) m')
        (fun _ _ _ _ => False)) :
    ∀ fuel₁ r₁ m₁',
      interpFn M fuel₁ ⟨nm, as, [], body⟩ xs₁ m₁ = .ok r₁ m₁' →
      ∃ fuel₂ r₂ m₂',
        interpFn M fuel₂ ⟨nm, as, [], body⟩ xs₂ m₂ = .ok r₂ m₂' ∧
        TupValRel kissatRelocCfg ρ₁ ρ₂ [] [] r₁ r₂ ∧
        MemRel kissatRelocCfg ρ₁ ρ₂ m₁' m₂' := by
  let fn : Fn := ⟨nm, as, [], body⟩
  obtain ⟨_, hstep_hdr⟩ := delta_data_eq_delta_hdr hcarve₁ hcarve₂
  obtain ⟨hcur, r₂, h2_sep⟩ := memRel_fullHdr_extract hvp hm h1
  rw [sep_iff] at h1 h2_sep
  obtain ⟨_, rf₁, hu1, hdj1, rfl, _⟩ := h1
  obtain ⟨_, rf₂, hu2, hdj2, rfl, rfl⟩ := h2_sep
  have hs1 := hspec₁ rf₁ (sep_iff.mpr ⟨_, rf₁, hu1, hdj1, rfl, rfl⟩)
  have hs2 := hspec₂ r₂ (sep_iff.mpr ⟨_, r₂, hu2, hdj2, rfl, rfl⟩)
  obtain ⟨hpost1, _, _⟩ := detOutcome_spec hM hext hfn hs1
  obtain ⟨hpost2, f2_s, hrun2_s⟩ := detOutcome_spec hM hext hfn hs2
  intro fuel₁ ⟨⟩ m₁' hrun1
  have hm1_eq : m₁' = (detOutcome M fn xs₁ m₁).2 :=
    (Prod.mk.inj (detOutcome_eq_of_interpFn hrun1)).2.symm
  rw [← hm1_eq] at hpost1
  rw [sep_iff] at hpost1 hpost2
  obtain ⟨_, rf₁', hu1', _, rfl, hrf1_eq⟩ := hpost1; subst hrf1_eq
  obtain ⟨_, rf₂', hu2', _, rfl, hrf2_eq⟩ := hpost2; subst hrf2_eq
  refine ⟨f2_s, (), _, hrun2_s, trivial, ?_⟩
  have hupd : upd (relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) (ρ₂.base 1 + 2304#64) =
      relocateFullHdr (upd hd₁ (ρ₁.base 1 + 2304#64)) (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) := by
    rw [hstep_hdr]; exact hrel_upd
  rw [← hu1', ← hu2', hupd]
  exact memRel_fullHdr_replace (hd₁' := upd hd₁ (ρ₁.base 1 + 2304#64))
    hvp hm hu1 hdj1 hu2 hdj2 (hcur_upd.symm ▸ hcur)

/-- Direct carve relocation lemma for `kissat_init_ptrs(hp, hdr_addr, max_v)` (ZERO `Kissat.Proof.*`
imports, parameterized over any `ModuleOk Γ M` whose `Γ` satisfies `kissatInitPtrsSpec`). -/
theorem kissat_init_ptrs_carve_reloc {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hSpec : Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec)
    {body : Func [i64, i64, i64] []}
    (hfn : (⟨"kissat_init_ptrs", [i64, i64, i64], [], body⟩ : Fn) ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {xs₁ xs₂ : Tup Val [i64, i64, i64]} {m₁ m₂ : Mem 64}
    (hargs : TupValRel kissatRelocCfg ρ₁ ρ₂ [kHdr, kHdr, kScal] [i64, i64, i64] xs₁ xs₂)
    (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {R₁ : Mem 64 → Prop}
    (hmx : xs₁.2.2.1.toNat < 2 * Kissat.Ref.dimacsBound)
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ R₁) m₁) :
    ∀ fuel₁ r₁ m₁',
      interpFn M fuel₁ ⟨"kissat_init_ptrs", [i64, i64, i64], [], body⟩ xs₁ m₁ = .ok r₁ m₁' →
      ∃ fuel₂ r₂ m₂',
        interpFn M fuel₂ ⟨"kissat_init_ptrs", [i64, i64, i64], [], body⟩ xs₂ m₂ = .ok r₂ m₂' ∧
        TupValRel kissatRelocCfg ρ₁ ρ₂ [] [] r₁ r₂ ∧
        MemRel kissatRelocCfg ρ₁ ρ₂ m₁' m₂' := by
  rcases xs₁ with ⟨hp₁, hdr₁, mv₁, ⟨⟩⟩
  rcases xs₂ with ⟨hp₂, hdr₂, mv₂, ⟨⟩⟩
  rcases hargs with ⟨hhp, hhdr, hmv, _⟩
  obtain ⟨rfl, rfl⟩ := valRel_kHdr_eq hhp
  obtain ⟨rfl, rfl⟩ := valRel_kHdr_eq hhdr
  rcases hmv with ⟨rfl, _⟩
  exact fullHdr_carve_reloc_core hM hext hfn hvp hcarve₁ hcarve₂ hm h1
    (fun hd p => initPtrsUpd hd p mv₁.toNat) rfl
    (initPtrsUpd_relocate hd₁ (ρ₁.base 1 + 2304#64) (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) mv₁.toNat)
    (fun rf₁ hrf => hSpec _ m₁ _ _ ⟨hd₁, Eq rf₁, hmx, hrf, fun _ hm' => hm'⟩)
    (fun rf₂ hrf => hSpec _ m₂ _ _ ⟨_, Eq rf₂, hmx, hrf, fun _ hm' => hm'⟩)

/-- Package `kissat_init_ptrs` directly as a `CalleeBoundaryReloc` entry for
`Fn.relocCheckEntry_sound` (any `ModuleOk Γ M` whose `"kissat_init_ptrs"` spec matches
`kissatInitPtrsSpec`). -/
theorem kissat_init_ptrs_calleeBoundary {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hSpec : ∀ xs m Q X,
      Γ "kissat_init_ptrs" [i64, i64, i64] [] xs m Q X ↔ kissatInitPtrsSpec xs m Q X)
    {body : Func [i64, i64, i64] []}
    (hfn : (⟨"kissat_init_ptrs", [i64, i64, i64], [], body⟩ : Fn) ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ Γ M
      (fun g => if g == "kissat_init_ptrs" then some (mkSig [kHdr, kHdr, kScal] []) else none) := by
  have hhas : Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec :=
    fun xs m Q X hS => (hSpec xs m Q X).mpr hS
  refine calleeBoundary_of_fn hM.nodup hfn fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm => ?_
  obtain ⟨hd₁, R₁, hmx, h1, _⟩ := (hSpec xs₁ m₁ Q₁ _).mp hΓ
  rw [(valRel_kHdr_eq hargs.1).1] at h1
  exact kissat_init_ptrs_carve_reloc hM hext hhas hfn hvp hcarve₁ hcarve₂ hargs hm hmx h1

/-- Direct carve relocation lemma for `kissat_init_arenas(hp, hdr_addr, max_v, avail_dyn)`
(ZERO `Kissat.Proof.*` imports, parameterized over any `ModuleOk Γ M` satisfying
`kissatInitArenasSpec`). -/
theorem kissat_init_arenas_carve_reloc {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hSpec : Γ.Has "kissat_init_arenas" kissatInitArenasSpec)
    {body : Func [i64, i64, i64, i64] []}
    (hfn : (⟨"kissat_init_arenas", [i64, i64, i64, i64], [], body⟩ : Fn) ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {xs₁ xs₂ : Tup Val [i64, i64, i64, i64]} {m₁ m₂ : Mem 64}
    (hargs : TupValRel kissatRelocCfg ρ₁ ρ₂ [kHdr, kHdr, kScal, kScal]
      [i64, i64, i64, i64] xs₁ xs₂)
    (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {R₁ : Mem 64 → Prop}
    (hmx : xs₁.2.2.1.toNat < 2 * Kissat.Ref.dimacsBound)
    (hdel : hd₁.delayed_cap.toNat < Kissat.Ref.dimacsBound)
    (hext_cap : hd₁.extend_cap.toNat < Kissat.Ref.dimacsBound)
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ R₁) m₁) :
    ∀ fuel₁ r₁ m₁',
      interpFn M fuel₁ ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], body⟩ xs₁ m₁ = .ok r₁ m₁' →
      ∃ fuel₂ r₂ m₂',
        interpFn M fuel₂ ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], body⟩ xs₂ m₂ =
          .ok r₂ m₂' ∧
        TupValRel kissatRelocCfg ρ₁ ρ₂ [] [] r₁ r₂ ∧
        MemRel kissatRelocCfg ρ₁ ρ₂ m₁' m₂' := by
  rcases xs₁ with ⟨hp₁, hdr₁, mv₁, ad₁, ⟨⟩⟩
  rcases xs₂ with ⟨hp₂, hdr₂, mv₂, ad₂, ⟨⟩⟩
  rcases hargs with ⟨hhp, hhdr, hmv, had, _⟩
  obtain ⟨rfl, rfl⟩ := valRel_kHdr_eq hhp
  obtain ⟨rfl, rfl⟩ := valRel_kHdr_eq hhdr
  rcases hmv with ⟨rfl, _⟩
  rcases had with ⟨rfl, _⟩
  exact fullHdr_carve_reloc_core hM hext hfn hvp hcarve₁ hcarve₂ hm h1
    (fun hd p => initArenasUpd hd p mv₁.toNat ad₁.toNat) rfl
    (initArenasUpd_relocate hd₁ (ρ₁.base 1 + 2304#64) (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
      mv₁.toNat ad₁.toNat)
    (fun rf₁ hrf => hSpec _ m₁ _ _ ⟨hd₁, Eq rf₁, hmx, hdel, hext_cap, hrf, fun _ hm' => hm'⟩)
    (fun rf₂ hrf => hSpec _ m₂ _ _
      ⟨relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2), Eq rf₂, hmx, hdel, hext_cap, hrf,
        fun _ hm' => hm'⟩)

/-- Package `kissat_init_arenas` directly as a `CalleeBoundaryReloc` entry for
`Fn.relocCheckEntry_sound`. -/
theorem kissat_init_arenas_calleeBoundary {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hSpec : ∀ xs m Q X,
      Γ "kissat_init_arenas" [i64, i64, i64, i64] [] xs m Q X ↔
        kissatInitArenasSpec xs m Q X)
    {body : Func [i64, i64, i64, i64] []}
    (hfn : (⟨"kissat_init_arenas", [i64, i64, i64, i64], [], body⟩ : Fn) ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ Γ M
      (fun g => if g == "kissat_init_arenas" then
        some (mkSig [kHdr, kHdr, kScal, kScal] []) else none) := by
  have hhas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec :=
    fun xs m Q X hS => (hSpec xs m Q X).mpr hS
  refine calleeBoundary_of_fn hM.nodup hfn fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm => ?_
  obtain ⟨hd₁, R₁, hmx, hdel, hext_cap, h1, _⟩ := (hSpec xs₁ m₁ Q₁ _).mp hΓ
  rw [(valRel_kHdr_eq hargs.1).1] at h1
  exact kissat_init_arenas_carve_reloc hM hext hhas hfn hvp hcarve₁ hcarve₂
    hargs hm hmx hdel hext_cap h1

end

end LeanQbe.T.Examples.Kissat.DetReloc
