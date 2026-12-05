/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.Base

/-!
# Specification of `kissat_transitive_less` (`Spec.Transitive.kissat_transitive_less`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Pure comparison predicate computed by `kissat_transitive_less(h, a, b)`. -/
@[expose] def transLessBool (h : FullHdr) (fl : List (BitVec 32)) (sc : List (BitVec 64))
    (qs : List (BitVec 32)) (a b : BitVec 32) : Bool :=
  let p := (fl[a.toNat]?.getD 0#32 &&& 0x200#32) != 0#32
  let q := (fl[b.toNat]?.getD 0#32 &&& 0x200#32) != 0#32
  if !p && q then true
  else if p && !q then false
  else if h.stable != 0#64 then
    let sa := (sc[a.toNat]?.getD 0#64).toNat
    let sb := (sc[b.toNat]?.getD 0#64).toNat
    if sa < sb then true
    else if sb < sa then false
    else decide (a.toNat < b.toNat)
  else
    decide ((qs[a.toNat]?.getD 0#32).toNat < (qs[b.toNat]?.getD 0#32).toNat)

/-- Small-footprint `3`-array read-only specification of `kissat_transitive_less(h, a, b)`:
compares transitive candidate variables `a` and `b` using `flags` (`FL_TRANS`), `score` (when
`stable ≠ 0`), and `q_stamp`, modifying nothing. -/
@[expose] def transitiveLessSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (sc : List (BitVec 64))
      (qs : List (BitVec 32)) (R : Mem 64 → Prop),
      TransLessOk fl sc qs a b ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆
        array (t := i32) h.q_stamp qs ⋆ R) m ∧
      ∀ res : Bool, res = transLessBool h fl sc qs a b → Q (res, ()) m

theorem transitiveLessSpec_xfree : Spec.XFree transitiveLessSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Transitive
