/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Pure Definitions for `Spec.Collect` (`Spec.Collect.Base`)

Pure clause-chain predicates, reason-uniqueness/liveness predicates, and pure C-mirror transition
functions shared across `Spec/Collect/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, `0`
`Spec` function contracts).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Arena Clause-Chain & Reason-Mapping Predicates -/

/-- Inductive specification of a contiguous valid non-garb/non-shrk clause range `[lo, hi)`
inside `arena`, together with the total word length `redWords` of redundant clauses. -/
inductive MoveRangeChain (ar : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | empty {p} : MoveRangeChain ar p p 0
  | step {p hi rw} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      MoveRangeChain ar (p + 3 + (ar[p + 2]?.getD 0#32).toNat) hi rw →
      MoveRangeChain ar p hi
        ((if (ar[p]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
          3 + (ar[p + 2]?.getD 0#32).toNat else 0) + rw)

/-- Clause starts visited along a `MoveRangeChain`. -/
inductive RefInChain (ar : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | head {p hi} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      RefInChain ar p hi p
  | tail {p hi r} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      RefInChain ar (p + 3 + (ar[p + 2]?.getD 0#32).toNat) hi r →
      RefInChain ar p hi r

/-- Uniqueness of variables assigned with a reason inside `ar[lo ..< hi)`. -/
@[expose] def MoveRedRsnUnique (_ar : List (BitVec 32)) (vals : List (BitVec 8))
    (rsns : List (BitVec 32)) (cv lo hi : Nat) : Prop :=
  ∀ r, lo ≤ r → r < hi → ∀ v1 v2 : Nat, v1 < cv → v2 < cv →
    (vals[2 * v1]?.getD 0#8 = 1#8 ∨ vals[2 * v1 + 1]?.getD 0#8 = 1#8) →
    (vals[2 * v2]?.getD 0#8 = 1#8 ∨ vals[2 * v2 + 1]?.getD 0#8 = 1#8) →
    (rsns[v1]?.getD 0xFFFFFFFF#32).toNat = r →
    (rsns[v2]?.getD 0xFFFFFFFF#32).toNat = r → v1 = v2

/-- Predicate characterizing an active arena reason `r0` for `v` inside `ar[fr ..< dst)`. -/
@[expose] def MoveLiveRsn (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (rsns : List (BitVec 32)) (fr dst v : Nat) : Prop :=
  let r0 := rsns[v]?.getD 0xFFFFFFFF#32
  fr ≤ r0.toNat ∧ r0.toNat < dst ∧ RefInChain ar fr dst r0.toNat ∧
  (ar[r0.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
  ∃ j < (ar[r0.toNat + 2]?.getD 0#32).toNat,
    let lit := (ar[r0.toNat + 3 + j]?.getD 0#32).toNat
    lit / 2 = v ∧ vals[lit]?.getD 0#8 = 1#8

/-! ## 2. Pure C-Mirror Transition for `kissat_mark_reason_clauses_impl` -/

/-- Single trail-entry update of `kissat_mark_reason_clauses_impl`. -/
@[expose] def markReasonOne (set_flag : Bool) (cv alen : Nat)
    (lvl rsns ar : List (BitVec 32)) (trl_i : BitVec 32) : List (BitVec 32) :=
  let v := (trl_i >>> 1#32).toNat
  if v < cv && 0 < (lvl[v]?.getD 0#32).toNat then
    let r := rsns[v]?.getD 0xFFFFFFFF#32
    if r.toNat < 0x80000000 && r.toNat + 3 ≤ alen then
      let w := ar[r.toNat]?.getD 0#32
      ar.set r.toNat (if set_flag then w ||| 0x00200000#32 else w &&& ~~~0x00200000#32)
    else ar
  else ar

/-- Pure loop fold over `trl[i ..< i + n)` for `kissat_mark_reason_clauses_impl`. -/
@[expose] def markReasonsLoop (set_flag : Bool) (cv alen : Nat)
    (trl lvl rsns : List (BitVec 32)) :
    Nat → Nat → List (BitVec 32) → List (BitVec 32)
  | 0, _, ar => ar
  | n + 1, i, ar =>
    markReasonsLoop set_flag cv alen trl lvl rsns n (i + 1)
      (markReasonOne set_flag cv alen lvl rsns ar (trl[i]?.getD 0#32))

/-- Total pure transition of `arena` computed by `kissat_mark_reason_clauses_impl`. -/
@[expose] def markReasonsEff (set_flag : Bool) (h : FullHdr)
    (trl lvl rsns ftrl ar : List (BitVec 32)) : List (BitVec 32) :=
  if h.cur_level == 0#64 then ar
  else
    let i0 := (ftrl[1]?.getD 0#32).toNat
    let te := h.trail_end.toNat
    markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat trl lvl rsns (te - i0) i0 ar

end LeanQbe.T.Examples.Kissat.Spec.Collect
