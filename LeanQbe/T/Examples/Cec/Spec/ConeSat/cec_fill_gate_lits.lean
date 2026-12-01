/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_fill_gate_lits` (`Spec.ConeSat.cec_fill_gate_lits`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Fills `lits[0..2]` with `(o^1, a, b)` local literals for `new_aig[nd]` (`0` Kitten state). -/
@[expose] public def cecFillGateLitsSpec : Spec [i64, i64, i32, i64] [] :=
  fun (aigPtr, n2lPtr, nd, litsPtr, ()) m Q _ =>
    ∃ (newW : List (BitVec 64)) (n2l lits : List (BitVec 32)) (R : Mem 64 → Prop),
      let (l0, l1) := decodeGate64 (newW[nd.toNat]?.getD 0#64)
      nd.toNat < newW.length ∧
      nd.toNat < n2l.length ∧
      l0.toNat / 2 < n2l.length ∧
      l1.toNat / 2 < n2l.length ∧
      (n2l[nd.toNat]?.getD 0#32).toNat < 0x80000000 ∧
      (n2l[l0.toNat / 2]?.getD 0#32).toNat < 0x80000000 ∧
      (n2l[l1.toNat / 2]?.getD 0#32).toNat < 0x80000000 ∧
      lits.length = 4 ∧
      (array64 aigPtr newW ⋆ array (t := i32) n2lPtr n2l ⋆
        array (t := i32) litsPtr lits ⋆ R) m ∧
      ∀ m',
        let oLoc := ((n2l[nd.toNat]?.getD 0#32).toNat) * 2
        let aLoc := (mapLocalLit n2l l0).toNat
        let bLoc := (mapLocalLit n2l l1).toNat
        let lits' := [BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 aLoc,
          BitVec.ofNat 32 bLoc, lits[3]?.getD 0#32]
        (array64 aigPtr newW ⋆ array (t := i32) n2lPtr n2l ⋆
          array (t := i32) litsPtr lits' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
