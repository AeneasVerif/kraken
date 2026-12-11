/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Transitive Binary Implication Reduction Invariants (`Spec.Transitive.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), Option D header frame relations (`FullHdr.CfgEq`),
small-footprint candidate-sort bounds, and `ArenaPermEq` transport lemmas shared by the `3`
per-function specifications under `Spec/Transitive/*.lean`, reusing the canonical arena, watch,
witness, and M6 invariants from `Spec.Dense.Base`.

Zero `Spec` function contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `5`-array footprint of `kissat_transitive_sort_candidates` (`work_stk1` and `work_stk2`
mutable; `flags`, `score`, and `q_stamp` read-only). -/
@[expose] def transSortArrs : List ArrayFieldTag :=
  [.work_stk1, .work_stk2, .flags, .score, .q_stamp]

/-- Exact `18`-array transitive footprint of `kissat_transitive_reduce_literal`
(`values`, `flags`, `trail`, `watch_vec`, `watch_stk` + `Watch.remove_binary_watch` +
`Clause.assign_unit`; `arena`, `work_stk1`, `work_stk2`, `mark`, `lit_mark`, `last_learned`,
`wsort`, `delayed`, `scratch_buf` framed out). -/
@[expose] def transLitArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .watch_vec, .watch_stk, .phases, .phases_target, .phases_best,
   .heap, .pos, .q_prev, .q_next, .q_stamp, .score]

/-- Exact `25`-array transitive footprint of `kissat_transitive_reduction`
(`transLitArrs` + `arena`, `wsort`, `work_stk1`, `work_stk2`, `glue_used`,
`delayed`, `scratch_buf` via `PropSearch.search_propagate`, `PropSearch.flush_trail`, and
`Watch.defrag_vectors`; `mark`, `lit_mark`, `last_learned`, `frame_dec`, `extend_stk`, `red_refs`
framed out). -/
@[expose] def transReductionArrs : List ArrayFieldTag :=
  transLitArrs ++ [.arena, .wsort, .work_stk1, .work_stk2, .glue_used,
    .delayed, .scratch_buf]

theorem transSortArrs_length : transSortArrs.length = 5 := by decide
theorem transSortArrs_nodup : transSortArrs.Nodup := by decide
theorem transLitArrs_length : transLitArrs.length = 18 := by decide
theorem transLitArrs_nodup : transLitArrs.Nodup := by decide
theorem transReductionArrs_length : transReductionArrs.length = 25 := by decide
theorem transReductionArrs_nodup : transReductionArrs.Nodup := by decide

theorem transSortArrs_subset_transReductionArrs :
    transSortArrs ⊆ transReductionArrs := by decide

theorem transLitArrs_subset_transReductionArrs :
    transLitArrs ⊆ transReductionArrs := by decide

/-! ## 2. Small-Footprint Candidate-Sort Bounds & Subset Preservation -/

/-- Every entry in `ws1'[0 ..< n)` comes from `ws1[0 ..< n)`. -/
@[expose] def TransCandsSubset (ws1 ws1' : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ i < n, ∃ j < n, ws1'[i]? = ws1[j]?

namespace TransCandsSubset

theorem refl (ws1 : List (BitVec 32)) (n : Nat) : TransCandsSubset ws1 ws1 n :=
  fun i hi => ⟨i, hi, rfl⟩

theorem trans {ws1 ws2 ws3 : List (BitVec 32)} {n : Nat}
    (h12 : TransCandsSubset ws1 ws2 n) (h23 : TransCandsSubset ws2 ws3 n) :
    TransCandsSubset ws1 ws3 n := fun i hi => by
  obtain ⟨j, hj, h23'⟩ := h23 i hi
  obtain ⟨k, hk, h12'⟩ := h12 j hj
  exact ⟨k, hk, h23'.trans h12'⟩

theorem lt_bound {ws1 ws1' : List (BitVec 32)} {n bound : Nat}
    (hsub : TransCandsSubset ws1 ws1' n)
    (hlt : ∀ j < n, (ws1[j]?.getD 0#32).toNat < bound) :
    ∀ i < n, (ws1'[i]?.getD 0#32).toNat < bound := fun i hi => by
  obtain ⟨j, hj, heq⟩ := hsub i hi
  rw [heq]
  exact hlt j hj

end TransCandsSubset

/-- Minimal `3`-array read-only bounds for `kissat_transitive_less(h, a, b)`. -/
structure TransLessOk (fl : List (BitVec 32)) (sc : List (BitVec 64))
    (qs : List (BitVec 32)) (a b : BitVec 32) : Prop where
  a_lt_fl : a.toNat < fl.length
  b_lt_fl : b.toNat < fl.length
  a_lt_sc : a.toNat < sc.length
  b_lt_sc : b.toNat < sc.length
  a_lt_qs : a.toNat < qs.length
  b_lt_qs : b.toNat < qs.length
  fl_lt : fl.length < 2 ^ 62
  sc_lt : sc.length < 2 ^ 61
  qs_lt : qs.length < 2 ^ 62

/-- Minimal `5`-array bounds for `kissat_transitive_sort_candidates(h, n)`
(quicksort + insertion sort over `work_stk1[0 ..< n)` using `work_stk2` scratch stack, keyed by
`kissat_transitive_less` over `flags`/`score`/`q_stamp`). -/
structure TransSortOk (ws1 ws2 fl : List (BitVec 32)) (sc : List (BitVec 64))
    (qs : List (BitVec 32)) (n : BitVec 64) : Prop where
  n_le : n.toNat ≤ ws1.length
  n_le_ws2 : n.toNat ≤ ws2.length
  n_lt_u32 : n.toNat < 2 ^ 32
  ws1_lt : ws1.length < 2 ^ 62
  ws2_lt : ws2.length < 2 ^ 62
  fl_lt : fl.length < 2 ^ 62
  sc_lt : sc.length < 2 ^ 61
  qs_lt : qs.length < 2 ^ 62
  cands_lt_fl : ∀ i < n.toNat, (ws1[i]?.getD 0#32).toNat < fl.length
  cands_lt_sc : ∀ i < n.toNat, (ws1[i]?.getD 0#32).toNat < sc.length
  cands_lt_qs : ∀ i < n.toNat, (ws1[i]?.getD 0#32).toNat < qs.length

/-- Derive `TransSortOk` directly from `DenseHdrBounds`, `ArrLensOk`, and candidate bounds
`< h.cur_vars`. -/
theorem transSortOk_of_bounds {h : FullHdr} {vs : ArrVals} {n : BitVec 64}
    (hb : DenseHdrBounds h) (hlens : ArrLensOk h transReductionArrs vs)
    (hn : n.toNat ≤ h.cur_vars.toNat)
    (hcands : ∀ i < n.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) :
    TransSortOk vs.work_stk1 vs.work_stk2 vs.flags vs.score vs.q_stamp n := by
  have hmx := hb.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  have hws1 : vs.work_stk1.length = 2 * h.max_vars.toNat :=
    hlens .work_stk1 (by decide)
  have hws2 : vs.work_stk2.length = 2 * h.max_vars.toNat :=
    hlens .work_stk2 (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat :=
    hlens .flags (by decide)
  have hsc : vs.score.length = h.max_vars.toNat :=
    hlens .score (by decide)
  have hqs : vs.q_stamp.length = h.max_vars.toNat :=
    hlens .q_stamp (by decide)
  exact
    { n_le := by omega
      n_le_ws2 := by omega
      n_lt_u32 := by omega
      ws1_lt := by omega
      ws2_lt := by omega
      fl_lt := by omega
      sc_lt := by omega
      qs_lt := by omega
      cands_lt_fl := fun i hi => by have := hcands i hi; omega
      cands_lt_sc := fun i hi => by have := hcands i hi; omega
      cands_lt_qs := fun i hi => by have := hcands i hi; omega }

/-! ## 3. Option D Header Frame Relations & `ArenaPermEq` Transport Helpers -/

/-- Header frame preserved by `kissat_transitive_reduce_literal`: Option D `DenseHdrFrame`
(`h'.cfg = h.cfg` plus untouched length/cursor/DIMACS words), `arena_len`, `wlen`, `fuel`,
`probing`, `oom`, `dense_mode = 0#64`, and `cur_level = 0#64`. -/
structure TransLitFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  first_reducible : h'.first_reducible = h.first_reducible
  wlen : h'.wlen = h.wlen
  fuel : h'.fuel = h.fuel
  probing : h'.probing = h.probing
  oom : h'.oom = h.oom
  dense_mode : h'.dense_mode = 0#64
  cur_level_zero : h'.cur_level = 0#64

namespace TransLitFrame

theorem refl {h : FullHdr} (hdm : h.dense_mode = 0#64) (hl0 : h.cur_level = 0#64) :
    TransLitFrame h h :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl, rfl, hdm, hl0⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : TransLitFrame h₁ h₂) (h₂₃ : TransLitFrame h₂ h₃) : TransLitFrame h₁ h₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible, h₂₃.wlen.trans h₁₂.wlen,
   h₂₃.fuel.trans h₁₂.fuel, h₂₃.probing.trans h₁₂.probing, h₂₃.oom.trans h₁₂.oom,
   h₂₃.dense_mode, h₂₃.cur_level_zero⟩

end TransLitFrame

/-- Header frame preserved by `kissat_transitive_reduction`: Option D `DenseHdrFrame`
(`h'.cfg = h.cfg` plus untouched length/cursor/DIMACS words), `arena_len`, `probing`,
`dense_mode = 0#64`, `cur_level = 0#64`, and non-increasing `fuel`. -/
structure TransReductionFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  first_reducible : h'.first_reducible = h.first_reducible
  probing : h'.probing = h.probing
  dense_mode : h'.dense_mode = 0#64
  cur_level_zero : h'.cur_level = 0#64
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat

namespace TransReductionFrame

theorem refl {h : FullHdr} (hdm : h.dense_mode = 0#64) (hl0 : h.cur_level = 0#64) :
    TransReductionFrame h h :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, hdm, hl0, Nat.le_refl _⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : TransReductionFrame h₁ h₂) (h₂₃ : TransReductionFrame h₂ h₃) :
    TransReductionFrame h₁ h₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible, h₂₃.probing.trans h₁₂.probing,
   h₂₃.dense_mode, h₂₃.cur_level_zero, Nat.le_trans h₂₃.fuel_le h₁₂.fuel_le⟩

theorem of_transLitFrame {h h' : FullHdr} (hf : TransLitFrame h h') :
    TransReductionFrame h h' :=
  ⟨hf.hdr, hf.arena_len, hf.first_reducible, hf.probing, hf.dense_mode, hf.cur_level_zero,
   hf.fuel ▸ Nat.le_refl _⟩

end TransReductionFrame

/-- Reflexivity of `Spec.Dense.ArenaPermEq`. -/
theorem arenaPermEq_refl (alen : Nat) (ar : List (BitVec 32)) :
    ArenaPermEq alen ar ar :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩

/-- Transitivity of `Spec.Dense.ArenaPermEq`. -/
theorem arenaPermEq_trans {alen : Nat} {ar₁ ar₂ ar₃ : List (BitVec 32)}
    (h12 : ArenaPermEq alen ar₁ ar₂) (h23 : ArenaPermEq alen ar₂ ar₃) :
    ArenaPermEq alen ar₁ ar₃ := by
  refine ⟨h23.1.trans h12.1, fun r hr => ?_⟩
  have h1 := h12.2 r hr
  have h2 := h23.2 r (h12.1.symm ▸ hr)
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- `ArenaPermEq` preserves `ArenaVarsNodup`. -/
theorem arenaPermEq_arenaVarsNodup {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr
  have hmeta := hperm.2 r hr
  rw [hmeta.2.1] at hng
  exact (hmeta.2.2.map (· / 2)).nodup_iff.mpr (hnd r hr hng)

end LeanQbe.T.Examples.Kissat.Spec.Transitive
