/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_move_redundant_clauses_to_end`
(`Spec.Collect.kissat_move_redundant_clauses_to_end`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Classical
open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Precondition bounds, clause chain, and reason uniqueness for
`kissat_move_redundant_clauses_to_end`. -/
@[expose] def MoveEndPre (h : FullHdr) (ar scr rsns : List (BitVec 32))
    (vals : List (BitVec 8)) (fr dst rw0 : Nat) : Prop :=
  fr < dst ∧
  dst ≤ h.arena_cap.toNat ∧
  h.arena_cap.toNat < 2 * dimacsBound ∧
  ar.length = h.arena_cap.toNat ∧
  h.scratch_cap.toNat < 2 * dimacsBound ∧
  scr.length = h.scratch_cap.toNat ∧
  h.cur_vars.toNat < 2 * dimacsBound ∧
  2 * h.cur_vars.toNat ≤ vals.length ∧
  vals.length < 4 * dimacsBound ∧
  h.cur_vars.toNat ≤ rsns.length ∧
  rsns.length < 2 * dimacsBound ∧
  0 < rw0 ∧
  MoveRangeChain ar fr dst rw0 ∧
  (∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8) ∧
  MoveRedRsnUnique ar vals rsns h.cur_vars.toNat fr dst

/-- Postcondition relation for `kissat_move_redundant_clauses_to_end`. -/
@[expose] def MoveEndPost (h : FullHdr) (ar ar' scr' rsns rsns' : List (BitVec 32))
    (vals : List (BitVec 8)) (fr dst rwOut : Nat) : Prop :=
  ar'.length = h.arena_cap.toNat ∧
  scr'.length = h.scratch_cap.toNat ∧
  rsns'.length = rsns.length ∧
  (∀ i < fr, ar'[i]? = ar[i]?) ∧
  MoveRangeChain ar' fr dst rwOut ∧
  (∀ r, RefInChain ar' fr dst r →
    (ar'[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
    ∃ src, RefInChain ar fr dst src ∧
      (ar'[r + 1]? = some 2#32 ∨ ar'[r + 1]? = ar[src + 1]?) ∧
      (ar'[r + 2]?.getD 0#32).toNat = (ar[src + 2]?.getD 0#32).toNat ∧
      ∀ j < (ar[src + 2]?.getD 0#32).toNat, ar'[r + 3 + j]? = ar[src + 3 + j]?) ∧
  (∀ v < h.cur_vars.toNat,
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    if MoveLiveRsn ar vals rsns fr dst v then
      let r' := (rsns'[v]?.getD 0xFFFFFFFF#32).toNat
      fr ≤ r' ∧ r' < dst ∧ r' < 0x80000000 ∧
      RefInChain ar' fr dst r' ∧
      (ar'[r' + 2]?.getD 0#32).toNat = (ar[r0.toNat + 2]?.getD 0#32).toNat ∧
      ∀ j < (ar[r0.toNat + 2]?.getD 0#32).toNat,
        ar'[r' + 3 + j]? = ar[r0.toNat + 3 + j]?
    else rsns'[v]?.getD 0xFFFFFFFF#32 = r0)

/-- Small-footprint contract for `kissat_move_redundant_clauses_to_end(h, first_red, dst)`. -/
@[expose] def moveEndSpec : Spec [i64, i64, i64] [] :=
  fun (hp, first_red, dst, ()) m Q _ =>
    ∃ (h : FullHdr) (ar scr rsns : List (BitVec 32)) (vals : List (BitVec 8))
      (rw0 : Nat) (R : Mem 64 → Prop),
      MoveEndPre h ar scr rsns vals first_red.toNat dst.toNat rw0 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆
        array (t := i8) h.values vals ⋆ array (t := i32) h.reason rsns ⋆ R) m ∧
      ∀ (ar' scr' rsns' : List (BitVec 32)) (fred' : BitVec 64) (rwOut : Nat) m',
        MoveEndPost h ar ar' scr' rsns rsns' vals first_red.toNat dst.toNat rwOut →
        (fred' = 0xFFFFFFFF#64 ∨ RefInChain ar' first_red.toNat dst.toNat fred'.toNat) →
        (Eq ((h.set_first_reducible fred').At hp) ⋆ array (t := i32) h.arena ar' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.reason rsns' ⋆ R) m' →
        Q () m'

theorem moveEndSpec_xfree : Spec.XFree moveEndSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
