/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_move_redundant_pass2` (`Spec.Collect.kissat_move_redundant_pass2`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Precondition bounds and clause-chain invariant for `kissat_move_redundant_pass2`. -/
@[expose] def MovePass2Pre (h : FullHdr) (arIn buf rsnsIn : List (BitVec 32))
    (mid rlen dst : Nat) : Prop :=
  mid + rlen = dst ∧
  dst < 2 * dimacsBound ∧
  arIn.length = dst ∧
  rlen ≤ buf.length ∧
  buf.length < 2 * dimacsBound ∧
  h.cur_vars.toNat ≤ rsnsIn.length ∧
  rsnsIn.length < 2 * dimacsBound ∧
  MoveRangeChain buf 0 rlen rlen

/-- Postcondition relation for `kissat_move_redundant_pass2`. -/
@[expose] def MovePass2Post (h : FullHdr) (arIn buf rsnsIn arOut rsnsOut : List (BitVec 32))
    (mid rlen dst : Nat) : Prop :=
  arOut.length = dst ∧
  rsnsOut.length = rsnsIn.length ∧
  (∀ i < mid, arOut[i]? = arIn[i]?) ∧
  MoveRangeChain arOut mid dst rlen ∧
  (∀ r, RefInChain arOut mid dst r →
    let sz := (arOut[r + 2]?.getD 0#32).toNat
    (arOut[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ arOut[r + 1]? = some 2#32 ∧
    ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
      arOut[r]? = some (buf[rp]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      (buf[rp + 2]?.getD 0#32).toNat = sz ∧
      ∀ j < sz, arOut[r + 3 + j]? = buf[rp + 3 + j]?) ∧
  (∀ v < h.cur_vars.toNat,
    ((∀ rp, RefInChain buf 0 rlen rp →
        (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v) →
      rsnsOut[v]? = rsnsIn[v]?) ∧
    (∀ rp, RefInChain buf 0 rlen rp →
      (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
      buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v →
      (∀ rp2, RefInChain buf 0 rlen rp2 →
        (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) →
      rsnsOut[v]? = some (BitVec.ofNat 32 (mid + rp))))

/-- Small-footprint contract for `kissat_move_redundant_pass2(h, mid, rlen, dst, buf)`. -/
@[expose] def movePass2Spec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (hp, mid, rlen, dst, bufPtr, ()) m Q _ =>
    ∃ (h : FullHdr) (arIn buf rsnsIn : List (BitVec 32)) (R : Mem 64 → Prop),
      MovePass2Pre h arIn buf rsnsIn mid.toNat rlen.toNat dst.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arIn ⋆ array (t := i32) h.reason rsnsIn ⋆
        array (t := i32) bufPtr buf ⋆ R) m ∧
      ∀ (arOut rsnsOut : List (BitVec 32)) m',
        let fred' := if mid.toNat < dst.toNat then mid else 0xFFFFFFFF#64
        MovePass2Post h arIn buf rsnsIn arOut rsnsOut mid.toNat rlen.toNat dst.toNat →
        (Eq ((h.set_first_reducible fred').At hp) ⋆ array (t := i32) h.arena arOut ⋆
          array (t := i32) h.reason rsnsOut ⋆ array (t := i32) bufPtr buf ⋆ R) m' →
        Q () m'

theorem movePass2Spec_xfree : Spec.XFree movePass2Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
