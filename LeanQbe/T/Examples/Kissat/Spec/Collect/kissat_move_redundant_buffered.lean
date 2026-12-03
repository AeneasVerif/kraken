/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_move_redundant_buffered` (`Spec.Collect.kissat_move_redundant_buffered`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Classical
open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Precondition bounds, clause chain, and reason uniqueness for `kissat_move_redundant_buffered`.
-/
@[expose] def MoveBufPre (h : FullHdr) (arPre buf rsns : List (BitVec 32))
    (vals : List (BitVec 8)) (fr dst redWords : Nat) : Prop :=
  fr ≤ dst ∧
  dst < 2 * dimacsBound ∧
  arPre.length = dst ∧
  redWords ≤ buf.length ∧
  buf.length < 2 * dimacsBound ∧
  h.cur_vars.toNat < 2 * dimacsBound ∧
  2 * h.cur_vars.toNat ≤ vals.length ∧
  vals.length < 4 * dimacsBound ∧
  h.cur_vars.toNat ≤ rsns.length ∧
  rsns.length < 2 * dimacsBound ∧
  MoveRangeChain arPre fr dst redWords ∧
  (∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8) ∧
  MoveRedRsnUnique arPre vals rsns h.cur_vars.toNat fr dst

/-- Postcondition relation for `kissat_move_redundant_buffered`. -/
@[expose] def MoveBufPost (h : FullHdr) (arPre buf rsns arOut bufOut rsns' : List (BitVec 32))
    (vals : List (BitVec 8)) (fr mid dst : Nat) : Prop :=
  arOut.length = dst ∧
  bufOut.length = buf.length ∧
  rsns'.length = rsns.length ∧
  fr ≤ mid ∧
  mid ≤ dst ∧
  (∀ i < fr, arOut[i]? = arPre[i]?) ∧
  MoveRangeChain arOut fr mid 0 ∧
  MoveRangeChain arOut mid dst (dst - mid) ∧
  (∀ r, RefInChain arOut fr mid r ∨ RefInChain arOut mid dst r →
    let sz := (arOut[r + 2]?.getD 0#32).toNat
    (arOut[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
    ∃ src, RefInChain arPre fr dst src ∧
      (mid ≤ r → arOut[r + 1]? = some 2#32) ∧
      (r < mid → arOut[r + 1]? = arPre[src + 1]?) ∧
      (arPre[src + 2]?.getD 0#32).toNat = sz ∧
      ∀ j < sz, arOut[r + 3 + j]? = arPre[src + 3 + j]?) ∧
  (∀ v < h.cur_vars.toNat,
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    if MoveLiveRsn arPre vals rsns fr dst v then
      let r' := (rsns'[v]?.getD 0xFFFFFFFF#32).toNat
      fr ≤ r' ∧ r' < dst ∧ r' < 0x80000000 ∧
      (RefInChain arOut fr mid r' ∨ RefInChain arOut mid dst r') ∧
      (arOut[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
      ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
        arOut[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
    else rsns'[v]?.getD 0xFFFFFFFF#32 = r0)

/-- Small-footprint contract for `kissat_move_redundant_buffered(h, first_red, dst, buf)`. -/
@[expose] def moveBufSpec : Spec [i64, i64, i64, i64] [] :=
  fun (hp, first_red, dst, bufPtr, ()) m Q _ =>
    ∃ (h : FullHdr) (arPre buf rsns : List (BitVec 32)) (vals : List (BitVec 8))
      (redWords : Nat) (R : Mem 64 → Prop),
      MoveBufPre h arPre buf rsns vals first_red.toNat dst.toNat redWords ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arPre ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.reason rsns ⋆ array (t := i32) bufPtr buf ⋆ R) m ∧
      ∀ (arOut bufOut rsns' : List (BitVec 32)) (mid : Nat) m',
        let fred' := if mid < dst.toNat then BitVec.ofNat 64 mid else 0xFFFFFFFF#64
        MoveBufPost h arPre buf rsns arOut bufOut rsns' vals first_red.toNat mid dst.toNat →
        (Eq ((h.set_first_reducible fred').At hp) ⋆ array (t := i32) h.arena arOut ⋆
          array (t := i8) h.values vals ⋆ array (t := i32) h.reason rsns' ⋆
          array (t := i32) bufPtr bufOut ⋆ R) m' →
        Q () m'

theorem moveBufSpec_xfree : Spec.XFree moveBufSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
