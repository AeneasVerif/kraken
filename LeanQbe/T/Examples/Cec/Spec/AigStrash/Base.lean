/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core

/-!
# Shared Predicates for `Cec.Spec.AigStrash` (`Spec.AigStrash.Base`)

Memory slice & semantic AIG / hash-table predicates shared across
`Cec.Spec.AigStrash.*` (`0` `: Spec` contracts, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.AigStrash

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Working AIG + strash hash-table slice footprint for `cec_mk_and` / `cec_aig_{xor,or}`. -/
@[expose] public def strashStateMem (cxPtr : BitVec 64) (s : CecCtxState)
    (newW : List (BitVec 64)) (ht : List (BitVec 32)) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.ht ht

/-- Frame-preserving structural invariant for working AIG `(ng, newW, ht)`. -/
@[expose] public def StrashInv (s : CecCtxState) (newW : List (BitVec 64))
    (ht : List (BitVec 32)) (ng : Aig) : Prop :=
  NewAigInv s newW ng ∧ HtInv s newW ht

/-- All non-strash fields of `CecCtxState` unchanged across AIG gate creation (`new_len` only). -/
@[expose] public def StrashHdrPreserved (s s' : CecCtxState) : Prop :=
  { s with new_len := s'.new_len } = s' ∧ s.new_len.toNat ≤ s'.new_len.toNat

/-- Semantic equivalence of returned AIG literal `out` to `ng'.evalLit` of gate `(op a b)`
with `CEC_NONE` rejection when capacity is exceeded. -/
@[expose] public def MkAndPost (ng ng' : Aig) (lhs rhs out : UInt32) : Prop :=
  (lhs.toNat / 2 < ng.A + 1 + ng.nodes.size) ∧
  (rhs.toNat / 2 < ng.A + 1 + ng.nodes.size) ∧
  (out.toNat ≠ cecNone32.toNat →
    (out.toNat / 2 < ng'.A + 1 + ng'.nodes.size) ∧
    ∀ ρ : Nat → Bool,
      ng'.evalLit ρ out = (ng.evalLit ρ lhs && ng.evalLit ρ rhs))

/-- Forward `STRASH` range memory slice footprint (`cecCtxMem` + `orig` + `new` + `sub` + `ht`). -/
@[expose] public def strashStepMem (cxPtr : BitVec 64) (s : CecCtxState)
    (origW newW : List (BitVec 64)) (sub ht : List (BitVec 32)) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆
  array64 s.orig_aig origW ⋆
  array64 s.new_aig newW ⋆
  array (t := i32) s.subst sub ⋆
  array (t := i32) s.ht ht

end LeanQbe.T.Examples.Cec.Spec.AigStrash
