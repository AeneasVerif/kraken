/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_literal
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.Basic
public import LeanQbe.T.Logic.FrameCalc.Registry
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Combinatorial DFS Stack & State Invariants for `kissat_minimize_literal`

Purely structural `DfsFrameCov`, `DfsMinStkInv`, `DfsScratch`, and pop/leaf/push lemmas over
`Spec.Minimize.Base` and `Proofs.Minimize.Basic` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize

/-! ## 1. BitVector Masks & Shift Helpers -/

public theorem m8_bv32_mask31_hi_eq0 :
    ((0x80000000#32 : BitVec 32) &&& 0x7FFFFFFF#32).toNat = 0 := by
  decide

public theorem m8_bv32_and_mask31_lt (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat < 2147483648 := by
  grind

public theorem m8_bv32_mask31_zero_eq0 : ((0#32 : BitVec 32) &&& 0x7FFFFFFF#32).toNat = 0 := by
  decide

public theorem m8_bv32_mask31_or1_eq {pword : BitVec 32} (h : (pword &&& 0x7FFFFFFF#32) = 0#32) :
    ((pword ||| 1#32) &&& 0x7FFFFFFF#32).toNat = 1 := by
  rw [BitVec.and_or_distrib_right, h, BitVec.zero_or]; decide

public theorem m8_bv32_mask31_hi_or_add1 (pword y : BitVec 32) (hy : y.toNat < 2 ^ 31) :
    (((pword &&& 0x80000000#32) ||| y) &&& 0x7FFFFFFF#32).toNat = y.toNat := by
  apply congrArg BitVec.toNat; c0_bv_bit_grind

public theorem m8_bv64_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)).toNat = 2 * x.toNat := by
  grind

public theorem m8_bv64_shl1_add1_toNat {x : BitVec 64} (hx : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) + 1).toNat = 2 * x.toNat + 1 := by
  grind

public theorem min_bv64_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  grind

public theorem min_bv64_shl1_add1_toNat {x : BitVec 64} (hx : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< (1 : Nat) + 1).toNat = 2 * x.toNat + 1 := by
  grind

/-! ## 2. Frame Coverage & Stack Invariant (`DfsFrameCov`, `DfsMinStkInv`) -/

public noncomputable abbrev dfsRsnLit (ar : List (BitVec 32)) (rsn : BitVec 32)
    (pos : Nat) : Nat :=
  if (rsn &&& 0x80000000#32) ≠ 0#32 then (rsn &&& 0x7FFFFFFF#32).toNat
  else (ar[rsn.toNat + 3 + pos]?.getD 0#32).toNat

public abbrev DfsFrameCov (h : FullHdr) (vals : List (BitVec 8))
    (lvl rsns trl ar : List (BitVec 32)) (mrk1 : List (BitVec 8)) (idx lim : Nat) : Prop :=
  let p0 := (trl[idx]?.getD 0#32).toNat
  let rsn := rsns[p0 / 2]?.getD 0xFFFFFFFF#32
  rsn ≠ 0xFFFFFFFF#32 ∧
  if (rsn &&& 0x80000000#32) ≠ 0#32 then
    let ot := (rsn &&& 0x7FFFFFFF#32).toNat
    ot < 2 * h.cur_vars.toNat ∧
    (1 ≤ lim →
      ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
      ∃ j < idx, (trl[j]?.getD 0#32).toNat = ot ^^^ 1 ∧
        ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∨ (mrk1[ot / 2]?.getD 0#8 &&& 2#8) ≠ 0#8))
  else
    rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
    arenaClauseGarb ar rsn.toNat = false ∧
    2 < arenaClauseSize ar rsn.toNat ∧
    (2147483648 ≤ arenaClauseSize ar rsn.toNat ∨
     ∀ j < lim, j < arenaClauseSize ar rsn.toNat →
      let q := (ar[rsn.toNat + 3 + j]?.getD 0#32).toNat
      q / 2 = p0 / 2 ∨
      ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ m < idx, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk1[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8))

private theorem dfsFrameCov_arena_lits_bd {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {cref : Nat}
    (href : cref ∈ arenaClauseRefs ar h.arena_len.toNat) :
    cref + 3 + arenaClauseSize ar cref ≤ ar.length := by
  have hwf := htr.arena.refs_wf cref href
  omega

private theorem dfsFrameCov_zero {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) (mrk1 : List (BitVec 8)) {idx : Nat}
    (hi : idx < h.trail_end.toNat)
    (hlvl : (lvl[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hrsn : rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    DfsFrameCov h vals lvl rsns trl ar mrk1 idx 0 := by
  have hrs := htr.reason_inv_below idx hi hlvl hrsn
  dsimp only [DfsFrameCov] at hrs ⊢
  refine ⟨hrsn, ?_⟩
  by_cases hbin : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at hrs ⊢
    exact ⟨hrs.1, fun h1 => by omega⟩
  · simp only [eq_false hbin, ↓reduceIte] at hrs ⊢
    have hwf := htr.arena.refs_wf _ hrs.1
    exact ⟨hrs.1, hrs.2.1, hwf.2.1, Or.inr fun _ hj => by omega⟩

private theorem dfsFrameCov_mono {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk1 mrk2 : List (BitVec 8)} {idx lim : Nat}
    (hmono : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hc : DfsFrameCov h vals lvl rsns trl ar mrk1 idx lim) :
    DfsFrameCov h vals lvl rsns trl ar mrk2 idx lim := by
  dsimp only [DfsFrameCov] at hc ⊢
  rcases hc with ⟨hne, hif⟩; refine ⟨hne, ?_⟩
  by_cases hbin : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at hif ⊢
    refine ⟨hif.1, fun h1 => ?_⟩
    rcases hif.2 h1 with hl0 | ⟨j, hj, hjeq, hdep⟩
    · exact Or.inl hl0
    · exact Or.inr ⟨j, hj, hjeq, hdep.elim Or.inl fun hm2 => Or.inr (hmono _ (by omega) hm2)⟩
  · simp only [eq_false hbin, ↓reduceIte] at hif ⊢
    refine ⟨hif.1, hif.2.1, hif.2.2.1, hif.2.2.2.elim Or.inl fun hf => Or.inr fun j hj1 hj2 => ?_⟩
    rcases hf j hj1 hj2 with hvar | hl0 | ⟨m, hm, hmeq, hdep⟩
    · exact Or.inl hvar
    · exact Or.inr (Or.inl hl0)
    · have hl_mem := arena_lits_mem htr hal hif.1 hj2
      have hlt2 := htr.arena.lits_lt _ hif.1 hif.2.1 _ hl_mem
      exact Or.inr (Or.inr ⟨m, hm, hmeq,
        hdep.elim Or.inl fun hm2 => Or.inr (hmono _ (by omega) hm2)⟩)

public theorem dfsFrameCov_step {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk1 : List (BitVec 8)} {idx pos : Nat}
    (hi : idx < h.trail_end.toNat)
    (hlvl : (lvl[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hcov : DfsFrameCov h vals lvl rsns trl ar mrk1 idx pos)
    (hlt : pos < if (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (hstep :
      let q := dfsRsnLit ar (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos
      q / 2 = (trl[idx]?.getD 0#32).toNat / 2 ∨
      ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ j < idx, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk1[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)) :
    DfsFrameCov h vals lvl rsns trl ar mrk1 idx (pos + 1) := by
  dsimp only [DfsFrameCov] at hcov ⊢
  rcases hcov with ⟨hne, hif⟩
  have hrs := htr.reason_inv_below idx hi hlvl hne
  refine ⟨hne, ?_⟩
  dsimp only [dfsRsnLit] at hstep ⊢
  dsimp only at hif hrs hlt hstep ⊢
  by_cases hbin : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at hif hrs hlt hstep ⊢
    refine ⟨hif.1, fun _ => ?_⟩
    rcases hstep with hvar | hl0 | ⟨j, hj, hjeq, hdep⟩
    · rcases hrs.2.2 with hl0_ot | ⟨j, hj, hjeq, _⟩
      · exact Or.inl hl0_ot
      · have hln := litVar_litNeg (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat
        unfold litVar litNeg at hln
        have hjp := htr.trail_vars_nodup j idx (by omega) hi (by rw [hjeq, hln]; exact hvar)
        omega
    · exact Or.inl hl0
    · exact Or.inr ⟨j, hj, hjeq, hdep⟩
  · simp only [eq_false hbin, ↓reduceIte] at hif hrs hlt hstep ⊢
    refine ⟨hif.1, hif.2.1, hif.2.2.1, hif.2.2.2.elim Or.inl fun hf => Or.inr fun j hj1 hj2 => ?_⟩
    by_cases hjp : j < pos
    · exact hf j hjp hj2
    · have hjeq : j = pos := by omega
      subst hjeq
      rcases hstep with hvar | hl0 | hok
      · have hmem := arena_lits_mem htr hal hif.1 hj2
        rcases hrs.2.2 _ hmem with hqeq | hl0_q | ⟨k, hk, hkeq, _⟩
        · exact Or.inl (congrArg (· / 2) hqeq)
        · exact Or.inr (Or.inl hl0_q)
        · have hln := litVar_litNeg (ar[(rsns[(trl[idx]?.getD
            0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat + 3 + j]?.getD 0#32).toNat
          unfold litVar litNeg at hln
          have hkp := htr.trail_vars_nodup k idx (by omega) hi (by rw [hkeq, hln]; exact hvar)
          omega
      · exact Or.inr (Or.inl hl0)
      · exact Or.inr (Or.inr hok)

private theorem dfsFrameCov_to_hrsn {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk1 : List (BitVec 8)} {idx lim : Nat}
    (hi : idx < h.trail_end.toNat)
    (hlvl : (lvl[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hcov : DfsFrameCov h vals lvl rsns trl ar mrk1 idx lim) (hlim_lt : lim < 2147483648)
    (hlim : (if (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) ≤ lim) :
    let p0 := (trl[idx]?.getD 0#32).toNat
    let rsn := rsns[p0 / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 ∧
    if (rsn &&& 0x80000000#32) ≠ 0#32 then
      let ot := (rsn &&& 0x7FFFFFFF#32).toNat
      ot < 2 * h.cur_vars.toNat ∧
      (((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
        ∃ j < idx, (trl[j]?.getD 0#32).toNat = ot ^^^ 1 ∧
          ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∨ (mrk1[ot / 2]?.getD 0#8 &&& 2#8) ≠ 0#8))
    else
      rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      arenaClauseGarb ar rsn.toNat = false ∧
      ∀ q ∈ arenaClauseLits ar rsn.toNat,
        q = p0 ∨
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ j < idx, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
          ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk1[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) := by
  dsimp only [DfsFrameCov] at hcov
  rcases hcov with ⟨hne, hif⟩; refine ⟨hne, ?_⟩
  dsimp only at hif hlim ⊢
  by_cases hbin : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at hif hlim ⊢
    exact ⟨hif.1, hif.2 (by omega)⟩
  · have hrs := htr.reason_inv_below idx hi hlvl hne
    simp only [eq_false hbin, ↓reduceIte] at hif hrs hlim ⊢
    refine ⟨hif.1, hif.2.1, fun q hq => ?_⟩
    have hbd := dfsFrameCov_arena_lits_bd htr hal hif.1
    obtain ⟨j, hj, hjeq⟩ := (mem_arenaClauseLits_iff hbd).mp hq
    have hf := hif.2.2.2.resolve_left (by omega)
    have hq' := hf j (by omega) hj
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hjeq] at hq'
    rcases hq' with hdiv | hl0 | hex
    · rcases hrs.2.2 q hq with hqp | hl0_q | ⟨k, hk, hkeq, _⟩
      · exact Or.inl hqp
      · exact Or.inr (Or.inl hl0_q)
      · have hln := litVar_litNeg q
        unfold litVar litNeg at hln
        have hkp := htr.trail_vars_nodup k idx (by omega) hi (by rw [hkeq, hln]; exact hdiv)
        omega
    · exact Or.inr (Or.inl hl0)
    · exact Or.inr (Or.inr hex)

public theorem dfsFrameCov_edge_exists {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk1 : List (BitVec 8)} {idx pos : Nat}
    (hi : idx < h.trail_end.toNat)
    (hlvl : (lvl[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hcov : DfsFrameCov h vals lvl rsns trl ar mrk1 idx pos)
    (hlt : pos < if (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (hneq : dfsRsnLit ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos / 2 ≠
      (trl[idx]?.getD 0#32).toNat / 2)
    (hlv_nz : (lvl[dfsRsnLit ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos / 2]?.getD
          0#32).toNat ≠ 0) :
    let q := dfsRsnLit ar
      (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos
    q < 2 * h.cur_vars.toNat ∧
    ∃ cidx < idx, (trl[cidx]?.getD 0#32).toNat = q ^^^ 1 ∧
      (lvl[q / 2]?.getD 0#32).toNat ≤ (lvl[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
  dsimp only [DfsFrameCov, dfsRsnLit] at hcov hlt hneq hlv_nz ⊢
  rcases hcov with ⟨hne, hif⟩
  have hrs := htr.reason_inv_below idx hi hlvl hne
  dsimp only at hif hrs hlt hneq hlv_nz ⊢
  by_cases hbin : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at hif hrs hlt hneq hlv_nz ⊢
    rcases hrs.2.2 with ⟨hl0, _⟩ | hdep
    · exact absurd hl0 hlv_nz
    · exact ⟨hrs.1, hdep⟩
  · simp only [eq_false hbin, ↓reduceIte] at hif hrs hlt hneq hlv_nz ⊢
    have hmem := arena_lits_mem htr hal hif.1 hlt
    have hq_lt := htr.arena.lits_lt _ hif.1 hif.2.1 _ hmem
    rcases hrs.2.2 _ hmem with hqeq | ⟨hl0, _⟩ | hdep
    · exact absurd (by rw [hqeq]) hneq
    · exact absurd hl0 hlv_nz
    · exact ⟨hq_lt, hdep⟩

public theorem dfsFrameCov_lit_lt {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk1 : List (BitVec 8)} {idx pos : Nat}
    (hi : idx < h.trail_end.toNat)
    (hlvl : (lvl[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hcov : DfsFrameCov h vals lvl rsns trl ar mrk1 idx pos)
    (hlt : pos < if (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) :
    dfsRsnLit ar (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos <
      2 * h.cur_vars.toNat := by
  dsimp only [DfsFrameCov, dfsRsnLit] at hcov hlt ⊢
  rcases hcov with ⟨hne, hif⟩
  have hrs := htr.reason_inv_below idx hi hlvl hne
  dsimp only at hif hrs hlt ⊢
  by_cases hbin : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at hif hrs hlt ⊢; exact hrs.1
  · simp only [eq_false hbin, ↓reduceIte] at hif hrs hlt ⊢
    exact htr.arena.lits_lt _ hif.1 hif.2.1 _ (arena_lits_mem htr hal hif.1 hlt)

public theorem dfsFrameCov_lvl0_falsified {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk1 : List (BitVec 8)} {idx pos : Nat}
    (hi : idx < h.trail_end.toNat)
    (hlvl : (lvl[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hcov : DfsFrameCov h vals lvl rsns trl ar mrk1 idx pos)
    (hlt : pos < if (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (hneq : dfsRsnLit ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos / 2 ≠
      (trl[idx]?.getD 0#32).toNat / 2)
    (hl0 : (lvl[dfsRsnLit ar
        (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos / 2]?.getD 0#32).toNat =
      0) :
    let q := dfsRsnLit ar
      (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos
    (lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8 := by
  dsimp only [DfsFrameCov, dfsRsnLit] at hcov hlt hneq hl0 ⊢
  rcases hcov with ⟨hne, hif⟩
  have hrs := htr.reason_inv_below idx hi hlvl hne
  dsimp only at hif hrs hlt hneq hl0 ⊢
  by_cases hbin : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at hif hrs hlt hneq hl0 ⊢
    rcases hrs.2.2 with hok0 | ⟨j, hj, hjeq, _⟩
    · exact hok0
    · refine ⟨hl0, (htr.vals_neg_iff _ hrs.1).mpr ?_⟩
      have ht := htr.trail_vals_true j (Nat.lt_trans hj hi)
      rwa [← hjeq]
  · simp only [eq_false hbin, ↓reduceIte] at hif hrs hlt hneq hl0 ⊢
    have hmem := arena_lits_mem htr hal hif.1 hlt
    have hq_lt := htr.arena.lits_lt _ hif.1 hif.2.1 _ hmem
    rcases hrs.2.2 _ hmem with hqeq | hok0 | ⟨j, hj, hjeq, _⟩
    · exact absurd (by rw [hqeq]) hneq
    · exact hok0
    · refine ⟨hl0, (htr.vals_neg_iff _ hq_lt).mpr ?_⟩
      have ht := htr.trail_vals_true j (Nat.lt_trans hj hi)
      rwa [← hjeq]

public abbrev DfsEdgeChild (rsns trl ar : List (BitVec 32))
    (pidx pos cidx : Nat) : Prop :=
  let rsn := rsns[(trl[pidx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
  let q := dfsRsnLit ar rsn pos
  cidx < pidx ∧ (trl[cidx]?.getD 0#32).toNat = q ^^^ 1

private theorem dfs_dec_chain_lt {idxs : List Nat}
    (hdec : ∀ j (hj : j + 1 < idxs.length), idxs[j + 1] < idxs[j]'(by omega))
    {i j : Nat} (hij : i < j) (hj : j < idxs.length) :
    idxs[j] < idxs[i]'(Nat.lt_trans hij hj) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj_lt := hdec j hj
    by_cases heq : i = j
    · subst heq; exact hj_lt
    · exact Nat.lt_trans hj_lt (ih (by omega) (by omega))

public structure DfsMinStkInv (h : FullHdr) (vals : List (BitVec 8))
    (lvl rsns trl ar wsort1 : List (BitVec 32)) (mrk1 : List (BitVec 8))
    (sp idx0 : Nat) (idxs : List Nat) (reqCov : Bool) : Prop where
  len : idxs.length = sp + 1
  idx0_eq : idxs[0]? = some idx0
  bd : ∀ j (hj : j < idxs.length), idxs[j] < h.trail_end.toNat
  dec : ∀ j (hj : j + 1 < idxs.length), idxs[j + 1] < idxs[j]
  lvl_le_root : ∀ j (hj : j < idxs.length),
    (lvl[(trl[idxs[j]]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
  slot : ∀ j (hj : j < idxs.length),
    let vj := (trl[idxs[j]]?.getD 0#32).toNat / 2
    (wsort1[2 * j]?.getD 0#32).toNat = vj ∧ (1 ≤ j → mrk1[vj]?.getD 0#8 = 0#8)
  cov : reqCov = true → ∀ j (hj : j < idxs.length),
    let posj := (wsort1[2 * j + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat
    let rsn := rsns[(trl[idxs[j]]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
    let csz := if (rsn &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar rsn.toNat
    (∀ _hj1 : j + 1 < idxs.length, 2147483648 ≤ csz ∨ (1 ≤ posj ∧ posj ≤ csz ∧
      DfsEdgeChild rsns trl ar idxs[j] (posj - 1) idxs[j + 1])) ∧
    DfsFrameCov h vals lvl rsns trl ar mrk1 idxs[j] (if j + 1 = idxs.length then posj else posj - 1)

public theorem dfsMinStkInv_drop_cov {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar wsort1 : List (BitVec 32)} {mrk1 : List (BitVec 8)}
    {sp idx0 : Nat} {idxs : List Nat}
    (hc : DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk1 sp idx0 idxs true) :
    DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk1 sp idx0 idxs false :=
  ⟨hc.len, hc.idx0_eq, hc.bd, hc.dec, hc.lvl_le_root, hc.slot, fun hfalse => by cases hfalse⟩

private theorem dfsMinStkInv_poison_other {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar wsort1 : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {mrk1 mrk2 : List (BitVec 8)} {sp idx0 u_idx : Nat} {idxs : List Nat}
    (hst : DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk1 sp idx0 idxs false)
    (hu_idx : ∀ j (hj : j < idxs.length), u_idx < idxs[j])
    (hmrk_eq : ∀ w < h.cur_vars.toNat, w ≠ (trl[u_idx]?.getD 0#32).toNat / 2 →
      mrk1[w]?.getD 0#8 = mrk2[w]?.getD 0#8) :
    DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk2 sp idx0 idxs false := by
  refine ⟨hst.len, hst.idx0_eq, hst.bd, hst.dec, hst.lvl_le_root, fun j hj => ?_,
    fun hc => by cases hc⟩
  refine ⟨(hst.slot j hj).1, fun hj1 => ?_⟩
  have hvj : (trl[idxs[j]]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
    have := htr.trail_lits_lt idxs[j] (hst.bd j hj); omega
  have hne :
      (trl[idxs[j]]?.getD 0#32).toNat / 2 ≠ (trl[u_idx]?.getD 0#32).toNat / 2 := fun heq => by
    have hlt := hu_idx j hj
    have := htr.trail_vars_nodup idxs[j] u_idx (hst.bd j hj) (Nat.lt_trans hlt (hst.bd j hj)) heq
    omega
  rw [← hmrk_eq _ hvj hne]
  exact (hst.slot j hj).2 hj1

public theorem dfsMinStkInv_step_top {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar wsort1 : List (BitVec 32)} {mrk1 : List (BitVec 8)}
    {sp idx0 : Nat} {idxs : List Nat}
    (hst : DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk1 sp idx0 idxs true)
    (hw_len : 2 * h.max_vars.toNat ≤ wsort1.length) (hsp : sp < h.max_vars.toNat)
    (newPos : BitVec 32)
    (hcov_top : ∀ hk : sp < idxs.length,
      DfsFrameCov h vals lvl rsns trl ar mrk1 idxs[sp] (newPos &&& 0x7FFFFFFF#32).toNat) :
    DfsMinStkInv h vals lvl rsns trl ar (wsort1.set (2 * sp + 1) newPos) mrk1
      sp idx0 idxs true := by
  have hlt_stk : 2 * sp + 1 < wsort1.length := by omega
  refine ⟨hst.len, hst.idx0_eq, hst.bd, hst.dec, hst.lvl_le_root, fun j hj => ?_,
    fun _ j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hst.slot j hj
  · have hlen := hst.len
    by_cases htop : j = sp
    · subst htop
      rw [List.getElem?_set_self hlt_stk, Option.getD_some]
      refine ⟨fun hk1 => by omega, ?_⟩
      simp only [show j + 1 = idxs.length by omega, ↓reduceIte]
      exact hcov_top hj
    · have hne_len : ¬ (j + 1 = idxs.length) := by omega
      rw [List.getElem?_set_ne (by omega)]
      simpa only [hne_len, ↓reduceIte] using hst.cov rfl j hj

private theorem dfsMinStkInv_push {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar wsort1 : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {mrk1 : List (BitVec 8)} {sp idx0 u_idx : Nat} {idxs : List Nat}
    (hst : DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk1 sp idx0 idxs true)
    (hroot_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hw_len : 2 * h.max_vars.toNat ≤ wsort1.length) (hsp1 : sp + 1 < h.max_vars.toNat)
    {u_bv par_pw ch_pw : BitVec 32}
    (hpos_eq : (if (rsns[(trl[idxs[sp]'(by have := hst.len; omega)]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1
        else arenaClauseSize ar (rsns[(trl[idxs[sp]'(by
          have := hst.len; omega)]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) <
        2147483648 →
      (par_pw &&& 0x7FFFFFFF#32).toNat =
        (wsort1[2 * sp + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat + 1)
    (hch_eq : (ch_pw &&& 0x7FFFFFFF#32).toNat = 0)
    (hu_bd : u_idx < idxs[sp]'(by have := hst.len; omega))
    (hu_eq : u_bv.toNat = (trl[u_idx]?.getD 0#32).toNat / 2)
    (hu_lvl : (lvl[(trl[u_idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hpos_lt : (wsort1[2 * sp + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat <
      (if (rsns[(trl[idxs[sp]'(by have := hst.len; omega)]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1
        else arenaClauseSize ar (rsns[(trl[idxs[sp]'(by
          have := hst.len; omega)]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat))
    (hmrk_u : mrk1[u_bv.toNat]?.getD 0#8 = 0#8)
    (hrsn_u : rsns[u_bv.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hedge : DfsEdgeChild rsns trl ar (idxs[sp]'(by have := hst.len; omega))
      (wsort1[2 * sp + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat u_idx) :
    let wsort3 := ((wsort1.set (2 * sp + 1) par_pw).set (2 * (sp + 1)) u_bv).set
      (2 * (sp + 1) + 1) ch_pw
    DfsMinStkInv h vals lvl rsns trl ar wsort3 mrk1 (sp + 1) idx0 (idxs ++ [u_idx]) true := by
  have hlen := hst.len
  have hsp_lt : sp < idxs.length := by omega
  have hbd_sp := hst.bd sp hsp_lt
  have hsp_cov := hst.cov rfl sp hsp_lt
  simp only [show sp + 1 = idxs.length by omega, ↓reduceIte] at hsp_cov
  refine ⟨by simp [hlen], by rw [List.getElem?_append_left (by omega)]; exact hst.idx0_eq,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun _ j hj => ?_⟩
  · by_cases hj_last : j < idxs.length
    · rw [List.getElem_append_left hj_last]; exact hst.bd j hj_last
    · have hj_eq : j = idxs.length := by simp at hj; omega
      subst hj_eq; rw [List.getElem_append_right (Nat.le_refl _)]; simp; omega
  · by_cases hj_in : j + 1 < idxs.length
    · rw [List.getElem_append_left hj_in, List.getElem_append_left (by omega)]
      exact hst.dec j hj_in
    · have hj_eq : j = sp := by simp at hj; omega
      subst hj_eq
      rw [List.getElem_append_right (by omega), List.getElem_append_left hsp_lt]
      simp [hlen]; exact hu_bd
  · by_cases hj_lt : j < idxs.length
    · rw [List.getElem_append_left hj_lt]; exact hst.lvl_le_root j hj_lt
    · have hj_eq : j = idxs.length := by simp at hj; omega
      subst hj_eq; rw [List.getElem_append_right (Nat.le_refl _)]
      simpa [hlen] using hu_lvl
  · by_cases hj_lt : j < idxs.length
    · rw [List.getElem_append_left hj_lt]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
      exact hst.slot j hj_lt
    · have hj_eq : j = sp + 1 := by simp at hj; omega
      subst hj_eq; rw [List.getElem_append_right (by omega)]; simp only [hlen, Nat.sub_self,
        List.getElem_cons_zero]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega),
        Option.getD_some]
      refine ⟨hu_eq, fun _ => by rw [← hu_eq]; exact hmrk_u⟩
  · have h_len2 : (idxs ++ [u_idx]).length = sp + 2 := by simp [hlen]
    by_cases hj_sp : j = sp
    · subst hj_sp
      rw [List.getElem_append_left hsp_lt]
      have hne_end : ¬ (j + 1 = (idxs ++ [u_idx]).length) := by omega
      simp only [hne_end, ↓reduceIte]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega), Option.getD_some]
      by_cases hcsz_lt : (if (rsns[(trl[idxs[j]]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar (rsns[(trl[idxs[j]]?.getD
          0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) < 2147483648
      · have hpe := hpos_eq hcsz_lt
        rw [hpe]
        refine ⟨fun _ => Or.inr ?_, ?_⟩
        · rw [List.getElem_append_right (by omega)]; simp only [hlen, Nat.sub_self,
            List.getElem_cons_zero]
          refine ⟨by omega, hpos_lt, ?_⟩
          simpa [Nat.add_sub_cancel] using hedge
        · simpa only [Nat.add_sub_cancel] using hsp_cov.2
      · refine ⟨fun _ => Or.inl (by omega), ?_⟩
        have hcov0 := hsp_cov.2
        dsimp only [DfsFrameCov] at hcov0 ⊢
        rcases hcov0 with ⟨hne, hif⟩
        refine ⟨hne, ?_⟩
        by_cases hbin : (rsns[(trl[idxs[j]]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) ≠ 0#32
        · simp only [eq_true hbin, ↓reduceIte] at hcsz_lt; omega
        · simp only [eq_false hbin, ↓reduceIte] at hcsz_lt hif ⊢
          exact ⟨hif.1, hif.2.1, hif.2.2.1, Or.inl (by omega)⟩
    · by_cases hj_last : j = sp + 1
      · subst hj_last
        rw [List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_cons_zero, h_len2, ↓reduceIte]
        rw [List.getElem?_set_self (by simp; omega), Option.getD_some, hch_eq]
        refine ⟨fun h1 => by omega, ?_⟩
        exact dfsFrameCov_zero htr mrk1 (Nat.lt_trans hu_bd hbd_sp)
          (Nat.lt_of_le_of_lt hu_lvl hroot_lvl) (by rwa [← hu_eq])
      · have hj_lt : j < sp := by simp at hj; omega
        have hj1_lt : j + 1 < idxs.length := by omega
        have hne1 : ¬ (j + 1 = idxs.length) := by omega
        have hne2 : ¬ (j + 1 = (idxs ++ [u_idx]).length) := by omega
        have hprev := hst.cov rfl j (by omega)
        simp only [hne1, ↓reduceIte] at hprev
        simp only [hne2, ↓reduceIte]
        rw [List.getElem_append_left (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
        refine ⟨fun _ => ?_, hprev.2⟩
        rw [List.getElem_append_left hj1_lt]; exact hprev.1 hj1_lt

private theorem dfsMinStkInv_pop {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar wsort1 : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk1 mrk2 : List (BitVec 8)}
    {sp idx0 : Nat} {idxs : List Nat}
    (hst : DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk1 sp idx0 idxs true) (hsp : 0 < sp)
    (hroot_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hmrk_len : h.cur_vars.toNat ≤ mrk1.length)
    (hmrk_set : mrk2 = mrk1.set ((trl[idxs[sp]'(by have := hst.len; omega)]?.getD 0#32).toNat / 2)
      (mrk1[(trl[idxs[sp]'(by have := hst.len; omega)]?.getD 0#32).toNat / 2]?.getD 0#8 ||| 2#8))
    (hmrk_eq : ∀ w < h.cur_vars.toNat, w ≠ (trl[idxs[sp]'(by have := hst.len; omega)]?.getD
        0#32).toNat / 2 →
      mrk1[w]?.getD 0#8 = mrk2[w]?.getD 0#8)
    (hmono : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8) :
    DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk2 (sp - 1) idx0 (idxs.take sp) true := by
  have hlen := hst.len
  have hsp_lt : sp < idxs.length := by omega
  have htake_len : (idxs.take sp).length = sp := by rw [List.length_take]; omega
  refine ⟨by omega, by rw [List.getElem?_take_of_lt (by omega)]; exact hst.idx0_eq,
    fun j hj => by rw [List.getElem_take]; exact hst.bd j (by omega),
    fun j hj => by
      rw [List.getElem_take, List.getElem_take]
      exact hst.dec j (by rw [htake_len] at hj; omega),
    fun j hj => by rw [List.getElem_take]; exact hst.lvl_le_root j (by omega),
    fun j hj => ?_, fun _ j hj => ?_⟩
  · rw [List.getElem_take]
    have hslot := hst.slot j (by omega)
    refine ⟨hslot.1, fun hj1 => ?_⟩
    have hvj : (trl[idxs[j]]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
      have := htr.trail_lits_lt idxs[j] (hst.bd j (by omega)); omega
    have hne : (trl[idxs[j]]?.getD 0#32).toNat / 2 ≠
        (trl[idxs[sp]]?.getD 0#32).toNat / 2 := fun heq => by
      have hlt := dfs_dec_chain_lt hst.dec (by rw [htake_len] at hj; omega : j < sp) hsp_lt
      have := htr.trail_vars_nodup idxs[j] idxs[sp] (hst.bd j (by omega)) (hst.bd sp hsp_lt) heq
      omega
    rw [← hmrk_eq _ hvj hne]; exact hslot.2 hj1
  · have hne1 : ¬ (j + 1 = idxs.length) := by rw [htake_len] at hj; omega
    have hprev := hst.cov rfl j (by omega)
    simp only [hne1, ↓reduceIte] at hprev
    rw [List.getElem_take]
    by_cases htop : j + 1 = (idxs.take sp).length
    · simp only [htop, ↓reduceIte]
      have hj_sp1 : j = sp - 1 := by omega
      subst hj_sp1
      refine ⟨fun hk => by omega, ?_⟩
      rcases hprev.1 (by omega) with hbig | hchild
      · have hcov_prev := hprev.2
        dsimp only [DfsFrameCov] at hcov_prev ⊢
        rcases hcov_prev with ⟨hne, hif⟩; refine ⟨hne, ?_⟩
        by_cases hbin : (rsns[(trl[idxs[sp - 1]]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) ≠ 0#32
        · simp only [eq_true hbin, ↓reduceIte] at hbig; omega
        · simp only [eq_false hbin, ↓reduceIte] at hbig hif ⊢
          exact ⟨hif.1, hif.2.1, hif.2.2.1, Or.inl hbig⟩
      · simp only [show sp - 1 + 1 = sp by omega] at hchild
        have hcov_step : DfsFrameCov h vals lvl rsns trl ar mrk2
            idxs[sp - 1] ((wsort1[2 * (sp - 1) + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat - 1 + 1) :=
          dfsFrameCov_step htr hal (hst.bd (sp - 1) (by omega))
            (Nat.lt_of_le_of_lt (hst.lvl_le_root (sp - 1) (by omega)) hroot_lvl)
            (dfsFrameCov_mono htr hal hmono hprev.2)
            (by have := hchild.1; have := hchild.2.1; omega)
            (Or.inr (Or.inr ⟨idxs[sp], hchild.2.2.1, hchild.2.2.2, Or.inr (by
              have hl := litVar_litNeg (dfsRsnLit ar (rsns[(trl[idxs[sp - 1]]?.getD
                0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
                ((wsort1[2 * (sp - 1) + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat - 1))
              unfold litVar litNeg at hl
              have hvar : dfsRsnLit ar (rsns[(trl[idxs[sp - 1]]?.getD
                  0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
                  ((wsort1[2 * (sp - 1) + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat - 1) / 2 =
                  (trl[idxs[sp]]?.getD 0#32).toNat / 2 := by
                rw [← hl, ← hchild.2.2.2]
              have hbd_sp : (trl[idxs[sp]]?.getD 0#32).toNat / 2 < mrk1.length := by
                have := htr.trail_lits_lt idxs[sp] (hst.bd sp hsp_lt); omega
              rw [hmrk_set, hvar, List.getElem?_set_self hbd_sp, Option.getD_some]
              exact bv8_and2_of_or2 _)⟩))
        have hpos_ge1 := hchild.1
        rwa [Nat.sub_add_cancel hpos_ge1] at hcov_step
    · simp only [htop, ↓reduceIte]
      refine ⟨fun _ => ?_, dfsFrameCov_mono htr hal hmono hprev.2⟩
      rw [List.getElem_take]; exact hprev.1 (by omega)

/-! ## 3. `DfsScratch` & `MinMarkPost` Helpers -/

/-- Mutable scratch fields threaded through `kissat_minimize_literal`. -/
public structure DfsScratch where
  mrk : List (BitVec 8)
  wsort : List (BitVec 32)
  min_clr : List (BitVec 32)
  mcl : BitVec 64
  mcf : BitVec 64
  ticks : BitVec 64

public noncomputable abbrev DfsScratch.hdr (d : DfsScratch) (h : FullHdr) : FullHdr :=
  minDfsHdrUpd h d.mcl d.mcf d.ticks

public noncomputable abbrev DfsScratch.ofHdr (h : FullHdr) (mrk : List (BitVec 8))
    (wsort mclr : List (BitVec 32)) : DfsScratch :=
  ⟨mrk, wsort, mclr, h.min_clr_len, h.min_clr_full, h.search_ticks⟩

public abbrev DfsScratch.Inv (d : DfsScratch) (h : FullHdr)
    (vals mrk0 : List (BitVec 8)) (mclr0 wsort0 trl lvl rsns ar : List (BitVec 32))
    (keepSet : List Nat) : Prop :=
  MinMarkPost h vals mrk0 d.mrk mclr0 d.min_clr wsort0 d.wsort trl lvl rsns ar d.mcl d.mcf keepSet

public abbrev DfsMem (hp : Val i64) (h : FullHdr) (d : DfsScratch)
    (rsns lvl ar ws2 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((d.hdr h).At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark d.mrk ⋆
  array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
  array (t := i32) h.wsort d.wsort ⋆ array (t := i32) h.work_stk2 ws2 ⋆
  array (t := i32) h.min_clr d.min_clr ⋆ R

/-- `framecalc` definitional equation for `DfsMem`. -/
@[framecalc] public theorem dfsMem_eq (hp : Val i64) (h : FullHdr) (d : DfsScratch)
    (rsns lvl ar ws2 : List (BitVec 32)) (R : Mem 64 → Prop) :
    DfsMem hp h d rsns lvl ar ws2 R =
      (Eq ((d.hdr h).At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark d.mrk ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort d.wsort ⋆ array (t := i32) h.work_stk2 ws2 ⋆
        array (t := i32) h.min_clr d.min_clr ⋆ R) :=
  rfl

public theorem minTrailInv_hdrUpd {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (mcl mcf ticks : BitVec 64)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) :
    MinTrailInv F_cur (minDfsHdrUpd h mcl mcf ticks) vals lvl rsns trl ar :=
  { arena := htr.arena
    cur_level_le := htr.cur_level_le
    trail_lits_lt := htr.trail_lits_lt
    trail_vars_nodup := htr.trail_vars_nodup
    vals_neg_iff := htr.vals_neg_iff
    trail_vals_true := htr.trail_vals_true
    vals_pos_on_trail := htr.vals_pos_on_trail
    vals_lvl_le := htr.vals_lvl_le
    vals_level0_sound := htr.vals_level0_sound
    reason_inv_below := htr.reason_inv_below }

private theorem minDfsHdrUpd_fields (h : FullHdr) (mcl mcf ticks : BitVec 64) :
    (minDfsHdrUpd h mcl mcf ticks).cur_vars = h.cur_vars ∧
    (minDfsHdrUpd h mcl mcf ticks).cur_level = h.cur_level ∧
    (minDfsHdrUpd h mcl mcf ticks).trail_end = h.trail_end ∧
    (minDfsHdrUpd h mcl mcf ticks).arena_len = h.arena_len ∧
    (minDfsHdrUpd h mcl mcf ticks).max_vars = h.max_vars :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem minMarkHdr_hdrUpd (h : FullHdr) (mcl mcf ticks : BitVec 64)
    (mrk : List (BitVec 8)) (v : Nat) (tag : BitVec 8) :
    minMarkHdr (minDfsHdrUpd h mcl mcf ticks) mrk v tag =
      minDfsHdrUpd h (minMarkHdr (minDfsHdrUpd h mcl mcf ticks) mrk v tag).min_clr_len
        (minMarkHdr (minDfsHdrUpd h mcl mcf ticks) mrk v tag).min_clr_full ticks := by
  dsimp only [minMarkHdr]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

public theorem dfsScratch_hdr_ofHdr (h : FullHdr) (mrk : List (BitVec 8))
    (wsort mclr : List (BitVec 32)) :
    (DfsScratch.ofHdr h mrk wsort mclr).hdr h = h := by
  rfl

public theorem dfsScratch_inv_init {h : FullHdr} {vals mrk0 : List (BitVec 8)}
    {mclr0 wsort0 trl lvl rsns ar : List (BitVec 32)} {keepSet : List Nat}
    (hmcl : h.min_clr_len.toNat ≤ h.max_vars.toNat)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h.min_clr_len.toNat h.min_clr_full vals mrk0 mclr0 trl lvl rsns ar keepSet) :
    (DfsScratch.ofHdr h mrk0 wsort0 mclr0).Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet :=
  ⟨rfl, rfl, rfl, hmcl, fun _ _ => rfl, fun _ _ h2 => h2, fun _ _ => rfl, hmin⟩

public theorem minMarkPost_with_wsort {h : FullHdr} {vals mrk0 mrk1 : List (BitVec 8)}
    {mclr0 mclr1 wsort0 wsort1 wsort' trl lvl rsns ar : List (BitVec 32)}
    {mcl1 mcf1 : BitVec 64} {keepSet : List Nat}
    (hp : MinMarkPost h vals mrk0 mrk1 mclr0 mclr1 wsort0 wsort1 trl lvl rsns ar mcl1 mcf1 keepSet)
    (hw' : wsort'.length = wsort0.length) :
    MinMarkPost h vals mrk0 mrk1 mclr0 mclr1 wsort0 wsort' trl lvl rsns ar mcl1 mcf1 keepSet :=
  { hp with wsort_len := hw' }

private theorem minMarkPost_mark {h : FullHdr} {vals mrk0 mrk1 : List (BitVec 8)}
    {mclr0 mclr1 wsort0 wsort1 trl lvl rsns ar : List (BitVec 32)}
    {mcl1 mcf1 ticks1 : BitVec 64} {keepSet : List Nat}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hsi : MinMarkPost h vals mrk0 mrk1 mclr0 mclr1 wsort0 wsort1 trl lvl rsns ar mcl1 mcf1 keepSet)
    (hmrk0_len : h.max_vars.toNat ≤ mrk0.length)
    {v : Nat} (hv : v < h.cur_vars.toNat) (hz : mrk1[v]?.getD 0#8 = 0#8) (tag : BitVec 8)
    (htag : tag = 2#8 ∨ tag = 4#8)
    (hmin' :
      let h1 := minDfsHdrUpd h mcl1 mcf1 ticks1
      let h' := minMarkHdr h1 mrk1 v tag
      let mrk' := minMarkMrk h1 mrk1 v tag
      let mclr' := minMarkMclr h1 mrk1 mclr1 v tag
      MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
        h'.min_clr_len.toNat h'.min_clr_full vals mrk' mclr' trl lvl rsns ar keepSet) :
    let h1 := minDfsHdrUpd h mcl1 mcf1 ticks1
    let h' := minMarkHdr h1 mrk1 v tag
    let mrk' := minMarkMrk h1 mrk1 v tag
    let mclr' := minMarkMclr h1 mrk1 mclr1 v tag
    MinMarkPost h vals mrk0 mrk' mclr0 mclr' wsort0 wsort1 trl lvl rsns ar
      h'.min_clr_len h'.min_clr_full keepSet ∧
    (∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[w]?.getD 0#8 &&& 2#8) ≠ 0#8) := by
  intro h1 h' mrk' mclr'
  have hmrk1_len : h.cur_vars.toNat ≤ mrk1.length := by
    rw [hsi.mrk_len]; exact Nat.le_trans hcv_le hmrk0_len
  have hnot_oob : ¬ (h1.cur_vars.toNat ≤ v ∨ (mrk1[v]?.getD 0#8 &&& tag) ≠ 0#8) := by
    change ¬ (h.cur_vars.toNat ≤ v ∨ (mrk1[v]?.getD 0#8 &&& tag) ≠ 0#8)
    simp [Nat.not_le.mpr hv, hz]
  have hmono_prev : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[w]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
    intro w _ hw2
    dsimp only [mrk', minMarkMrk]; rw [ite_eq_right hnot_oob]
    by_cases hweq : w = v
    · subst w; rw [hz] at hw2; exact absurd rfl hw2
    · rwa [List.getElem?_set_ne (Ne.symm hweq)]
  have hbit8' : ∀ w < h.cur_vars.toNat,
      (mrk'[w]?.getD 0#8 &&& 8#8) = (mrk0[w]?.getD 0#8 &&& 8#8) := by
    intro w hw
    dsimp only [mrk', minMarkMrk]; rw [ite_eq_right hnot_oob]
    by_cases hweq : w = v
    · subst w
      rw [List.getElem?_set_self (by omega), Option.getD_some, hz, ← hsi.bit8_pres v hv, hz]
      rcases htag with rfl | rfl <;> decide
    · rw [List.getElem?_set_ne (Ne.symm hweq)]; exact hsi.bit8_pres w hw
  have hab' : ∀ w, h.cur_vars.toNat ≤ w → mrk'[w]? = mrk0[w]? := fun w hw => by
    dsimp only [mrk', minMarkMrk]; rw [ite_eq_right hnot_oob, List.getElem?_set_ne (by omega)]
    exact hsi.mrk_hi_pres w hw
  have hmclr' : mclr'.length = mclr0.length := by
    rw [minMarkMclr_length, hsi.mclr_len]
  have hmcl' : h'.min_clr_len.toNat ≤ h.max_vars.toNat := by
    have h1_le : h1.min_clr_len.toNat ≤ h.max_vars.toNat := hsi.mcl_le
    have h1_cv : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hcv_le
    exact minMarkHdr_min_clr_len_le h1_le h1_cv mrk1 v tag
  have hmrk' : mrk'.length = mrk0.length := by
    rw [minMarkMrk_length, hsi.mrk_len]
  exact ⟨⟨hmrk', hmclr', hsi.wsort_len, hmcl', hab',
    fun w hw hws => hmono_prev w hw (hsi.bit2_mono w hw hws), hbit8', hmin'⟩, hmono_prev⟩

private theorem dfsScratch_lens {h : FullHdr} {vals mrk0 : List (BitVec 8)}
    {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)} {keepSet : List Nat}
    {d : DfsScratch}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet) :
    (d.hdr h).cur_vars.toNat < 2 ^ 32 ∧
      (d.hdr h).cur_vars.toNat ≤ d.mrk.length ∧
      (d.hdr h).cur_vars.toNat ≤ d.min_clr.length := by
  have := hb.cv_le; have := hb.mv_lt; have := hb.mrk_len; have := hb.mclr_len
  have := hsi.mrk_len; have := hsi.mclr_len
  change h.cur_vars.toNat < 2 ^ 32 ∧
    h.cur_vars.toNat ≤ d.mrk.length ∧ h.cur_vars.toNat ≤ d.min_clr.length
  omega

public theorem dfs_minMarkSpec_zero_inv {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {hp : Val i64} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q' : Post []} {X' : XPost}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hm1 : DfsMem hp h d rsns lvl ar ws2 R m1)
    {v : BitVec 32} (tag : BitVec 8)
    (hpost : ∀ m',
      let h' := minMarkHdr (d.hdr h) d.mrk v.toNat tag
      let d' : DfsScratch :=
        { d with
          mrk := minMarkMrk (d.hdr h) d.mrk v.toNat tag
          min_clr := minMarkMclr (d.hdr h) d.mrk d.min_clr v.toNat tag
          mcl := h'.min_clr_len
          mcf := h'.min_clr_full }
      DfsMem hp h d' rsns lvl ar ws2 R m' → Q' () m') :
    kissatMinimizeMarkSpec (hp, v, tag, ()) m1 Q' X' := by
  have ⟨hcv32, hmrk_len, hmclr_len⟩ := dfsScratch_lens hb hsi
  let R' := array (t := i32) h.reason rsns ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort d.wsort ⋆
    array (t := i32) h.work_stk2 ws2 ⋆ R
  refine ⟨d.hdr h, d.mrk, d.min_clr, R', hcv32, hmrk_len, hmclr_len, ?_, ?_⟩
  · dsimp only [R']
    framecalc
  · intro m' hm'
    refine hpost m' ?_
    dsimp only [DfsMem, DfsScratch.hdr]
    dsimp only [R'] at hm'
    rw [← minMarkHdr_hdrUpd h d.mcl d.mcf d.ticks d.mrk v.toNat tag]
    framecalc

/-! ## 4. Pop / Leaf / Stack Push State Lemmas -/

public theorem dfsMinLitDfs_ok_res {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk1 : List (BitVec 8)} {lvl rsns trl ar wsort1 : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length)
    {sp idx0 : Nat} {idxs : List Nat}
    (hstk : DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk1 sp idx0 idxs true)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hw_len : 2 * h.max_vars.toNat ≤ wsort1.length) (hsp : sp < h.max_vars.toNat)
    (hsp_idxs : sp < idxs.length)
    (newPos : BitVec 32)
    (hpos_eq : (if (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) <
        2147483648 →
      (newPos &&& 0x7FFFFFFF#32).toNat =
        (wsort1[2 * sp + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat + 1)
    (hpos_lt : (wsort1[2 * sp + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat <
      (if (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat))
    {u_idx : Nat}
    (hok :
      let q := dfsRsnLit ar
        (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
        (wsort1[2 * sp + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat
      q / 2 = (trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2 ∨
      ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
      u_idx < idxs[sp]'hsp_idxs ∧ (trl[u_idx]?.getD 0#32).toNat = q ^^^ 1 ∧
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk1[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)) :
    DfsMinStkInv h vals lvl rsns trl ar (wsort1.set (2 * sp + 1) newPos) mrk1
      sp idx0 idxs true := by
  refine dfsMinStkInv_step_top hstk hw_len hsp newPos fun _ => ?_
  have hcov_sp := (hstk.cov rfl sp hsp_idxs).2
  have hlen := hstk.len
  simp only [show sp + 1 = idxs.length by omega, ↓reduceIte] at hcov_sp
  by_cases hcsz_lt : (if (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
      (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) < 2147483648
  · rw [hpos_eq hcsz_lt]
    exact dfsFrameCov_step htr hal (hstk.bd sp hsp_idxs)
      (Nat.lt_of_le_of_lt (hstk.lvl_le_root sp hsp_idxs) hi0_lvl) hcov_sp hpos_lt
      (hok.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h2 => Or.inr (Or.inr ⟨u_idx, h2⟩))
  · dsimp only [DfsFrameCov] at hcov_sp ⊢
    rcases hcov_sp with ⟨hne, hif⟩; refine ⟨hne, ?_⟩
    by_cases hbin : (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32
    · simp only [eq_true hbin, ↓reduceIte] at hcsz_lt; omega
    · simp only [eq_false hbin, ↓reduceIte] at hcsz_lt hif ⊢
      exact ⟨hif.1, hif.2.1, hif.2.2.1, Or.inl (by omega)⟩

public theorem dfsMinLitDfs_poison_leaf {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {sp idx0 u_idx : Nat} {idxs : List Nat}
    {hp : Val i64} {R : Mem 64 → Prop} {m1 : Mem 64} {Q' : Post []} {X' : XPost}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp idx0 idxs false)
    (hsp_idxs : sp < idxs.length)
    (hu_bd : u_idx < idxs[sp]'hsp_idxs)
    {u_bv : BitVec 32}
    (hu_eq : u_bv.toNat = (trl[u_idx]?.getD 0#32).toNat / 2)
    (hu_lt : u_bv.toNat < h.cur_vars.toNat)
    (hno8_u : (d.mrk[u_bv.toNat]?.getD 0#8 &&& 8#8) = 0#8)
    (hno2_u : (d.mrk[u_bv.toNat]?.getD 0#8 &&& 2#8) = 0#8)
    (hno4_u : (d.mrk[u_bv.toNat]?.getD 0#8 &&& 4#8) = 0#8)
    (hm1 : DfsMem hp h d rsns lvl ar ws2 R m1)
    (hpost : ∀ (d' : DfsScratch) (m' : Mem 64),
      d'.wsort = d.wsort → d'.ticks = d.ticks →
      d'.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet →
      DfsMem hp h d' rsns lvl ar ws2 R m' →
      DfsMinStkInv h vals lvl rsns trl ar d'.wsort d'.mrk sp idx0 idxs false → Q' () m') :
    kissatMinimizeMarkSpec (hp, u_bv, (4 : BitVec 32).setWidth 8, ()) m1 Q' X' := by
  have hz : d.mrk[u_bv.toNat]?.getD 0#8 = 0#8 :=
    bv8_zero_of_masks24 _ (hsi.min_inv.mrk_dom _ hu_lt) hno8_u hno2_u hno4_u
  refine dfs_minMarkSpec_zero_inv hb hsi hm1
    ((4 : BitVec 32).setWidth 8) fun m' hm' => ?_
  have h4 : (4 : BitVec 32).setWidth 8 = 4#8 := rfl
  rw [h4] at hm'
  have ⟨hcv32, hmrk_len, hmclr_len⟩ := dfsScratch_lens hb hsi
  have hmin_p := minMarkInv_step_poison hcv32 hmrk_len hmclr_len
    (minTrailInv_hdrUpd d.mcl d.mcf d.ticks htr) hsi.min_inv hu_lt hno8_u
  obtain ⟨hsi', _⟩ := minMarkPost_mark hb.cv_le hsi hb.mrk_len hu_lt hz 4#8 (Or.inr rfl) hmin_p
  let h' := minMarkHdr (d.hdr h) d.mrk u_bv.toNat 4#8
  let d' : DfsScratch :=
    { d with
      mrk := minMarkMrk (d.hdr h) d.mrk u_bv.toNat 4#8
      min_clr := minMarkMclr (d.hdr h) d.mrk d.min_clr u_bv.toNat 4#8
      mcl := h'.min_clr_len
      mcf := h'.min_clr_full }
  refine hpost d' m' rfl rfl hsi' hm' ?_
  have hdec : ∀ j (hj : j < idxs.length), u_idx < idxs[j] := fun j hj => by
    have hlen := hstk.len
    by_cases hje : j = sp
    · subst hje; exact hu_bd
    · exact Nat.lt_trans hu_bd (dfs_dec_chain_lt hstk.dec (by omega : j < sp) hsp_idxs)
  have hnot_oob : ¬ ((d.hdr h).cur_vars.toNat ≤ u_bv.toNat ∨
      (d.mrk[u_bv.toNat]?.getD 0#8 &&& 4#8) ≠ 0#8) := by
    change ¬ (h.cur_vars.toNat ≤ u_bv.toNat ∨ (d.mrk[u_bv.toNat]?.getD 0#8 &&& 4#8) ≠ 0#8)
    simp [Nat.not_le.mpr hu_lt, hz]
  have hmrk_eq : ∀ w < h.cur_vars.toNat, w ≠ (trl[u_idx]?.getD 0#32).toNat / 2 →
      d.mrk[w]?.getD 0#8 = d'.mrk[w]?.getD 0#8 :=
    fun w _ hne => by
      dsimp only [d', minMarkMrk]; rw [ite_eq_right hnot_oob, List.getElem?_set_ne (by omega)]
  exact dfsMinStkInv_poison_other htr hstk hdec hmrk_eq

public theorem dfsMinLitDfs_pop_state {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {sp idx0 : Nat} {idxs : List Nat}
    {hp : Val i64} {R : Mem 64 → Prop} {m1 : Mem 64} {Q' : Post []} {X' : XPost}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp idx0 idxs true) (hsp : 0 < sp)
    (hsp_idxs : sp < idxs.length)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    {v : BitVec 32} (hv_nat : v.toNat = (trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2)
    (hv_lt : v.toNat < h.cur_vars.toNat) {lim : Nat} (hlim_lt : lim < 2147483648)
    (hlim : (if (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
      (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) ≤ lim)
    (hcov : DfsFrameCov h vals lvl rsns trl ar d.mrk (idxs[sp]'hsp_idxs) lim)
    (hm1 : DfsMem hp h d rsns lvl ar ws2 R m1)
    (hpost : ∀ (d' : DfsScratch) (m' : Mem 64),
      d'.wsort = d.wsort → d'.ticks = d.ticks →
      d'.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet →
      DfsMinStkInv h vals lvl rsns trl ar d'.wsort d'.mrk (sp - 1) idx0 (idxs.take sp) true →
      DfsMem hp h d' rsns lvl ar ws2 R m' → Q' () m') :
    kissatMinimizeMarkSpec (hp, v, (2 : BitVec 32).setWidth 8, ()) m1 Q' X' := by
  have hz : d.mrk[v.toNat]?.getD 0#8 = 0#8 := by
    rw [hv_nat]; exact (hstk.slot sp hsp_idxs).2 (by omega)
  refine dfs_minMarkSpec_zero_inv hb hsi hm1
    ((2 : BitVec 32).setWidth 8) fun m' hm' => ?_
  have h2 : (2 : BitVec 32).setWidth 8 = 2#8 := rfl
  rw [h2] at hm'
  have hrs := dfsFrameCov_to_hrsn htr hb.ar_len (hstk.bd sp hsp_idxs)
    (Nat.lt_of_le_of_lt (hstk.lvl_le_root sp hsp_idxs) hi0_lvl) hcov hlim_lt hlim
  have ⟨hcv32, hmrk_len, hmclr_len⟩ := dfsScratch_lens hb hsi
  have hno8_v : (d.mrk[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) = 0#8 := by
    rw [← hv_nat, hz]; decide
  have hmin' := minMarkInv_mark_rem hcv32 hmrk_len hmclr_len
    (minTrailInv_hdrUpd d.mcl d.mcf d.ticks htr) hsi.min_inv (hstk.bd sp hsp_idxs)
    (Nat.lt_of_le_of_lt (hstk.lvl_le_root sp hsp_idxs) hi0_lvl) hno8_v hrs
  rw [← hv_nat] at hmin'
  obtain ⟨hsi', hmono'⟩ := minMarkPost_mark hb.cv_le hsi hb.mrk_len hv_lt hz 2#8 (Or.inl rfl) hmin'
  have hnot_oob : ¬ ((d.hdr h).cur_vars.toNat ≤ v.toNat ∨
      (d.mrk[v.toNat]?.getD 0#8 &&& 2#8) ≠ 0#8) := by
    change ¬ (h.cur_vars.toNat ≤ v.toNat ∨ (d.mrk[v.toNat]?.getD 0#8 &&& 2#8) ≠ 0#8)
    simp [Nat.not_le.mpr hv_lt, hz]
  have hmrk_set : minMarkMrk (d.hdr h) d.mrk v.toNat 2#8 =
      d.mrk.set ((trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2)
        (d.mrk[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0#8 ||| 2#8) := by
    dsimp only [minMarkMrk]; rw [ite_eq_right hnot_oob, hv_nat]
  have hmrk_eq : ∀ w < h.cur_vars.toNat, w ≠ (trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2 →
      d.mrk[w]?.getD 0#8 = (minMarkMrk (d.hdr h) d.mrk v.toNat 2#8)[w]?.getD 0#8 :=
    fun w _ hne => by
      dsimp only [minMarkMrk]; rw [ite_eq_right hnot_oob, List.getElem?_set_ne (by omega)]
  have hstk' := dfsMinStkInv_pop htr hb.ar_len hstk hsp hi0_lvl
    (by rw [hsi.mrk_len]; exact Nat.le_trans hb.cv_le hb.mrk_len) hmrk_set hmrk_eq hmono'
  let h' := minMarkHdr (d.hdr h) d.mrk v.toNat 2#8
  let d' : DfsScratch :=
    { d with
      mrk := minMarkMrk (d.hdr h) d.mrk v.toNat 2#8
      min_clr := minMarkMclr (d.hdr h) d.mrk d.min_clr v.toNat 2#8
      mcl := h'.min_clr_len
      mcf := h'.min_clr_full }
  exact hpost d' m' rfl rfl hsi' hstk' hm'

public theorem dfsMinLitDfs_ok_final {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {idx0 lim : Nat} {root_lit : BitVec 32}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hi0 : idx0 < h.trail_end.toNat)
    (hi0_eq : (trl[idx0]?.getD 0#32).toNat = root_lit.toNat ^^^ 1)
    (hrl_lvl : (lvl[root_lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hno8 : ∀ v < h.cur_vars.toNat,
      (lvl[v]?.getD 0#32).toNat ≤ (lvl[root_lit.toNat / 2]?.getD 0#32).toNat →
      (mrk0[v]?.getD 0#8 &&& 8#8) = 0#8) (hlim_lt : lim < 2147483648)
    (hlim : (if (rsns[root_lit.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      then 1 else arenaClauseSize ar
        (rsns[root_lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat) ≤ lim)
    (hcov : DfsFrameCov h vals lvl rsns trl ar d.mrk idx0 lim) :
    (∀ keep', (∀ l ∈ keepSet, l = root_lit.toNat ∨ l ∈ keep') →
      MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
        d.mcl.toNat d.mcf vals d.mrk d.min_clr trl lvl rsns ar keep') ∧
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      (minMarkHdr (d.hdr h) d.mrk (root_lit.toNat / 2) 2#8).min_clr_len.toNat
      (minMarkHdr (d.hdr h) d.mrk (root_lit.toNat / 2) 2#8).min_clr_full
      vals (minMarkMrk (d.hdr h) d.mrk (root_lit.toNat / 2) 2#8)
      (minMarkMclr (d.hdr h) d.mrk d.min_clr (root_lit.toNat / 2) 2#8)
      trl lvl rsns ar keepSet := by
  have hrv : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2 := by
    have hl := litVar_litNeg root_lit.toNat; unfold litVar litNeg at hl; rw [hi0_eq, hl]
  have hr_bd : root_lit.toNat / 2 < h.cur_vars.toNat := by
    have := htr.trail_lits_lt idx0 hi0; omega
  rw [← hrv] at hlim
  have hrs := dfsFrameCov_to_hrsn htr hb.ar_len hi0 (by rw [hrv]; exact hrl_lvl) hcov hlim_lt hlim
  have hrs_lit : let rsn := rsns[(root_lit.toNat ^^^ 1) / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 ∧ if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx0, (trl[j]?.getD 0#32).toNat = ot ^^^ 1 ∧
            ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∨ (d.mrk[ot / 2]?.getD 0#8 &&& 2#8) ≠ 0#8))
      else rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
        arenaClauseGarb ar rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits ar rsn.toNat, q = root_lit.toNat ^^^ 1 ∨
          ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx0, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
            ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (d.mrk[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) := by
    have hl := litVar_litNeg root_lit.toNat; unfold litVar litNeg at hl
    simpa only [← hl, hi0_eq] using hrs
  have hno8_r : (d.mrk[root_lit.toNat / 2]?.getD 0#8 &&& 8#8) = 0#8 := by
    rw [hsi.bit8_pres (root_lit.toNat / 2) hr_bd]; exact hno8 _ hr_bd (Nat.le_refl _)
  have ⟨hcv32, hmrk_len, hmclr_len⟩ := dfsScratch_lens hb hsi
  refine ⟨fun keep' hsub => minMarkInv_drop htr hsi.min_inv hsub hrl_lvl hi0 hi0_eq hrs_lit, ?_⟩
  have hmr := minMarkInv_mark_rem (h := d.hdr h) hcv32 hmrk_len hmclr_len
    (minTrailInv_hdrUpd d.mcl d.mcf d.ticks htr) hsi.min_inv hi0
    (by change (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat
        rw [hrv]; exact hrl_lvl)
    (by change (d.mrk[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) = 0#8
        rw [hrv]; exact hno8_r)
    hrs
  obtain ⟨h1, h2, h3, h4, _⟩ := minDfsHdrUpd_fields h d.mcl d.mcf d.ticks
  change MinMarkInv (d.hdr h).cur_vars.toNat (d.hdr h).cur_level.toNat
    (d.hdr h).trail_end.toNat (d.hdr h).arena_len.toNat _ _ _ _ _ trl lvl rsns ar keepSet at hmr
  rw [h1, h2, h3, h4] at hmr
  simpa only [hrv] using hmr

public theorem dfsMinLit_unwind_post {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 mrk_b : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {dj : DfsScratch} {idxs_b : List Nat} {sp_b j_bv : BitVec 64}
    {idx0 : Nat} {sv : BitVec 32}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsi_j : dj.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hstk_b : DfsMinStkInv h vals lvl rsns trl ar dj.wsort mrk_b sp_b.toNat idx0 idxs_b false)
    (hj_idxs : j_bv.toNat < idxs_b.length)
    (hsv_nat : sv.toNat = (trl[idxs_b[j_bv.toNat]'hj_idxs]?.getD 0#32).toNat / 2)
    (hsv_lt : sv.toNat < h.cur_vars.toNat)
    (hno8_sv : (dj.mrk[sv.toNat]?.getD 0#8 &&& 8#8) = 0#8)
    (hz_sv : dj.mrk[sv.toNat]?.getD 0#8 = 0#8)
    (hj1_nat : (j_bv + 1#64).toNat = j_bv.toNat + 1)
    (hclr_j : ∀ k, j_bv.toNat ≤ k → ∀ hk : k < idxs_b.length,
      dj.mrk[(trl[idxs_b[k]'hk]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8) :
    let h' := minMarkHdr (dj.hdr h) dj.mrk sv.toNat 4#8
    let dj1 : DfsScratch :=
      { dj with
        mrk := minMarkMrk (dj.hdr h) dj.mrk sv.toNat 4#8
        min_clr := minMarkMclr (dj.hdr h) dj.mrk dj.min_clr sv.toNat 4#8
        mcl := h'.min_clr_len
        mcf := h'.min_clr_full }
    dj1.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet ∧
    ∀ k, (j_bv + 1#64).toNat ≤ k → ∀ hk : k < idxs_b.length,
      dj1.mrk[(trl[idxs_b[k]'hk]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8 := by
  have ⟨hcv32, hmrk_len, hmclr_len⟩ := dfsScratch_lens hb hsi_j
  have hmin_j1 := minMarkInv_step_poison hcv32 hmrk_len hmclr_len
    (minTrailInv_hdrUpd dj.mcl dj.mcf dj.ticks htr) hsi_j.min_inv hsv_lt hno8_sv
  obtain ⟨hsi_j1, _⟩ := minMarkPost_mark hb.cv_le hsi_j hb.mrk_len hsv_lt hz_sv 4#8
    (Or.inr rfl) hmin_j1
  refine ⟨hsi_j1, fun k hk1 hk2 => ?_⟩
  rw [hj1_nat] at hk1
  have hne_v : (trl[idxs_b[k]'hk2]?.getD 0#32).toNat / 2 ≠ sv.toNat := by
    rw [hsv_nat]; intro heq
    have hij := htr.trail_vars_nodup idxs_b[k] idxs_b[j_bv.toNat]
      (hstk_b.bd k hk2) (hstk_b.bd j_bv.toNat hj_idxs) heq
    have := dfs_dec_chain_lt hstk_b.dec (by omega : j_bv.toNat < k) hk2
    omega
  have hnot_oob : ¬ ((dj.hdr h).cur_vars.toNat ≤ sv.toNat ∨
      (dj.mrk[sv.toNat]?.getD 0#8 &&& 4#8) ≠ 0#8) := by
    change ¬ (h.cur_vars.toNat ≤ sv.toNat ∨ (dj.mrk[sv.toNat]?.getD 0#8 &&& 4#8) ≠ 0#8)
    simp [Nat.not_le.mpr hsv_lt, hz_sv]
  dsimp only [minMarkMrk]; rw [ite_eq_right hnot_oob, List.getElem?_set_ne hne_v.symm]
  exact hclr_j k (by omega) hk2

public theorem dfsMinLit_leaf_pre {h : FullHdr} {vals mrk0 : List (BitVec 8)}
    {mclr0 wsort0 lvl rsns trl ar : List (BitVec 32)} {keepSet : List Nat}
    {d : DfsScratch} {idx0 u_idx : Nat} {sp : BitVec 64} {idxs : List Nat}
    {lit root_lit : BitVec 32}
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs true)
    (hsp_idxs : sp.toNat < idxs.length)
    (hu_idx_eq : (trl[u_idx]?.getD 0#32).toNat = lit.toNat ^^^ 1)
    (hu_lvl_le : (lvl[lit.toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hu_bd_lt : (lit >>> 1).toNat < h.cur_vars.toNat)
    (hno8 : ∀ v < h.cur_vars.toNat,
      (lvl[v]?.getD 0#32).toNat ≤ (lvl[root_lit.toNat / 2]?.getD 0#32).toNat →
      (mrk0[v]?.getD 0#8 &&& 8#8) = 0#8)
    (hrv_root : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2) :
    (lit >>> 1).toNat = (trl[u_idx]?.getD 0#32).toNat / 2 ∧
    (lvl[(trl[u_idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
    (d.mrk[(lit >>> 1).toNat]?.getD 0#8 &&& 8#8) = 0#8 := by
  have hu_nat_idx : (lit >>> 1).toNat = (trl[u_idx]?.getD 0#32).toNat / 2 := by
    have hl := litVar_litNeg lit.toNat; unfold litVar litNeg at hl
    rw [Common.bv32_shr1_toNat, ← hl, ← hu_idx_eq]
  have hu_lvl_root : (lvl[(trl[u_idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
    have h1 : (trl[u_idx]?.getD 0#32).toNat / 2 = lit.toNat / 2 := by
      rw [← hu_nat_idx, Common.bv32_shr1_toNat]
    rw [h1]; exact Nat.le_trans hu_lvl_le (hstk.lvl_le_root sp.toNat hsp_idxs)
  have hno8_u : (d.mrk[(lit >>> 1).toNat]?.getD 0#8 &&& 8#8) = 0#8 := by
    rw [hsi.bit8_pres _ hu_bd_lt]; refine hno8 _ hu_bd_lt ?_
    rw [hu_nat_idx, ← hrv_root]; exact hu_lvl_root
  exact ⟨hu_nat_idx, hu_lvl_root, hno8_u⟩

public theorem dfsMinLit_push_stk {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {idx0 u_idx : Nat} {sp : BitVec 64}
    {idxs : List Nat} {rsn lit pos par_pw ch_pw : BitVec 32}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsi2 : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs true)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hsp_idxs : sp.toNat < idxs.length)
    (hsp1_lt : sp.toNat + 1 < h.max_vars.toNat)
    (hpar_eq : (if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) <
        2147483648 →
      (par_pw &&& 0x7FFFFFFF#32).toNat =
        (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat + 1)
    (hch0 : (ch_pw &&& 0x7FFFFFFF#32).toNat = 0)
    (hpos_nat : pos.toNat = (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
    (hpos_lt : pos.toNat < if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
        0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else
        arenaClauseSize ar (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
          0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (hu_bd_lt : (lit >>> 1).toNat < h.cur_vars.toNat)
    (hu_idx_lt : u_idx < idxs[sp.toNat]'hsp_idxs)
    (hu_idx_eq : (trl[u_idx]?.getD 0#32).toNat = lit.toNat ^^^ 1)
    (hu_nat_idx : (lit >>> 1).toNat = (trl[u_idx]?.getD 0#32).toNat / 2)
    (hu_lvl_root : (lvl[(trl[u_idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hno8_u : (d.mrk[(lit >>> 1).toNat]?.getD 0#8 &&& 8#8) = 0#8)
    (h2z : (d.mrk[(lit >>> 1).toNat]?.getD 0#8 &&& 2#8) = 0#8)
    (h4z : (d.mrk[(lit >>> 1).toNat]?.getD 0#8 &&& 4#8) = 0#8)
    (hrsn_u_ne : rsns[(lit >>> 1).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hrsn_eq : rsn = rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32)
    (hlit_eq : lit.toNat = dfsRsnLit ar rsn pos.toNat) :
    let wsort3 := ((d.wsort.set (2 * sp.toNat + 1) par_pw).set (2 * (sp.toNat + 1))
      (lit >>> 1)).set (2 * (sp.toNat + 1) + 1) ch_pw
    ({ d with wsort := wsort3 }.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet) ∧
    DfsMinStkInv h vals lvl rsns trl ar wsort3 d.mrk
      (sp.toNat + 1) idx0 (idxs ++ [u_idx]) true := by
  have hz_u : d.mrk[(lit >>> 1).toNat]?.getD 0#8 = 0#8 :=
    bv8_zero_of_masks24 _ (hsi2.min_inv.mrk_dom _ hu_bd_lt) hno8_u h2z h4z
  have hw_len : 2 * h.max_vars.toNat ≤ d.wsort.length := by
    rw [hsi2.wsort_len]; exact hb.wsort_len
  have hstk3 := dfsMinStkInv_push htr hstk hi0_lvl hw_len hsp1_lt (u_bv := lit >>> 1)
    (par_pw := par_pw) (ch_pw := ch_pw) hpar_eq hch0 hu_idx_lt hu_nat_idx hu_lvl_root
    (by rwa [← hpos_nat]) hz_u hrsn_u_ne
    ⟨hu_idx_lt, by rw [← hpos_nat, ← hrsn_eq, ← hlit_eq]; exact hu_idx_eq⟩
  have hw3_len : (((d.wsort.set (2 * sp.toNat + 1) par_pw).set (2 * (sp.toNat + 1))
      (lit >>> 1)).set (2 * (sp.toNat + 1) + 1) ch_pw).length = wsort0.length := by
    simp [hsi2.wsort_len]
  exact ⟨minMarkPost_with_wsort hsi2 hw3_len, hstk3⟩

public theorem dfsMinLit_init_stk0 {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {lvl rsns trl ar wsort0 : List (BitVec 32)}
    {idx0 : Nat} {root_lit : BitVec 32}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hwl : 2 * h.max_vars.toNat ≤ wsort0.length)
    (hcv_pos : 0 < h.cur_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hi0 : idx0 < h.trail_end.toNat)
    (hrv_root : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hrsn_ne0 : rsns[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    DfsMinStkInv h vals lvl rsns trl ar
      ((wsort0.set (BitVec.signExtend 64 (0 : BitVec 32)).toNat (root_lit >>> 1)).set
        (BitVec.signExtend 64 (1 : BitVec 32)).toNat 0#32)
      mrk0 0 idx0 [idx0] true := by
  have h0se : (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 := rfl
  have h1se : (BitVec.signExtend 64 (1 : BitVec 32)).toNat = 1 := rfl
  refine ⟨rfl, rfl, fun j hj => ?_, fun j hj => by simp at hj, fun j hj => ?_,
    fun j hj => ?_, fun _ j hj => ?_⟩
  · have : j = 0 := by simp at hj; omega
    subst this; exact hi0
  · have : j = 0 := by simp at hj; omega
    subst this; exact Nat.le_refl _
  · have : j = 0 := by simp at hj; omega
    subst this; refine ⟨?_, fun h1 => by omega⟩
    rw [h0se, h1se, List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by omega), Option.getD_some, Common.bv32_shr1_toNat]
    exact hrv_root.symm
  · have : j = 0 := by simp at hj; omega
    subst this; refine ⟨fun h1 => by simp at h1, ?_⟩
    simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte]
    have hpos0 : (((wsort0.set 0 (root_lit >>> 1)).set 1 0#32)[1]?.getD 0#32 &&&
        0x7FFFFFFF#32).toNat = 0 := by grind
    rw [h0se, h1se, hpos0]
    exact dfsFrameCov_zero htr mrk0 hi0 hi0_lvl hrsn_ne0

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
