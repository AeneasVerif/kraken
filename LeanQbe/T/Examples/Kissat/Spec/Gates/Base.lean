/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Structural Predicates & Layouts for `Spec.Gates` (`Spec.Gates.Base`)

Minimal-footprint structural predicates and layout parameters for syntactic gate extraction
(`Src/Gates.lean`, shared by M7 fallback `Gates-G1`, M8 `Gates-G2`, and `Definition`):
- `GatesLayout`, `gatesM7`, `gatesM7Ite`, `gatesM8`, `gatesM8Ite`: scratch-buffer layout constants.
- `LitMarkClear`: `lit_mark` array is all-zero.
- `ScrFrame`: `scratch_buf` preserves length and all slots outside `[lo, hi)`.
- `GateClauseOk`: non-garbage arena clause at `cr` fits in `ar` with literals `< 2 * nv`.
- `GateBinEntryOk`: binary occurrence entry payload literal `< 2 * nv`.
- `GateEntryOk`: canonical witness-free BVE occurrence entry predicate (binary `< 2 * nv` or
  `GateClauseOk` arena reference).

Zero `Src.*` imports, zero `Proof.*` imports, zero theorems, zero `: Spec` declarations.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Layout constants distinguishing M7 fallback (`half = 512`) and M8 (`half = 2001`) gate
extraction scratch windows. -/
structure GatesLayout where
  half : Nat
  capMin : Nat
  winLo : Nat
  winHi : Nat

/-- M7 fallback layout for `find_equivalence_gate_fallback` and `find_and_gate_fallback`. -/
@[expose] def gatesM7 : GatesLayout :=
  { half := 512, capMin := 1088, winLo := 1024, winHi := 1058 }

/-- M7 fallback layout for `find_ite_gate_side_fallback` and `find_if_then_else_gate_fallback`. -/
@[expose] def gatesM7Ite : GatesLayout :=
  { half := 512, capMin := 1066, winLo := 1024, winHi := 1066 }

/-- M8 layout for `find_equivalence_gate` and `find_and_gate`. -/
@[expose] def gatesM8 : GatesLayout :=
  { half := 2001, capMin := 16384, winLo := 4002, winHi := 4132 }

/-- M8 layout for `find_ite_gate_side` and `find_if_then_else_gate`. -/
@[expose] def gatesM8Ite : GatesLayout :=
  { half := 2001, capMin := 16384, winLo := 4002, winHi := 4138 }

/-- All entries of `lit_mark` are zero. -/
@[expose] def LitMarkClear (lm : List (BitVec 8)) : Prop :=
  ∀ l < lm.length, lm[l]?.getD 0#8 = 0#8

/-- `scr'` preserves `scr.length` and every entry outside `[lo, hi)`. -/
@[expose] def ScrFrame (scr scr' : List (BitVec 32)) (lo hi : Nat) : Prop :=
  scr'.length = scr.length ∧
  ∀ i < scr.length, (i < lo ∨ hi ≤ i) → scr'[i]? = scr[i]?

/-- Structural validity of an arena clause at offset `cr`: header + all `sz = ar[cr + 2]` literal
slots lie within `ar`, and every literal `< 2 * nv`. -/
@[expose] def GateClauseOk (ar : List (BitVec 32)) (nv cr : Nat) : Prop :=
  let sz := (ar[cr + 2]?.getD 0#32).toNat
  cr + 3 + sz ≤ ar.length ∧
  ∀ k < sz, (ar[cr + 3 + k]?.getD 0#32).toNat < 2 * nv

/-- Structural validity of a binary occurrence entry `w` (`PW_BIN_FLAG` implies
literal `< 2 * nv`). -/
@[expose] def GateBinEntryOk (nv : Nat) (w : BitVec 32) : Prop :=
  (w &&& 0x80000000#32) ≠ 0#32 → (w &&& 0x7FFFFFFF#32).toNat < 2 * nv

/-- Canonical witness-free BVE occurrence entry predicate for `scratch_buf`: either a binary entry
with literal `< 2 * nv`, or a large arena clause reference satisfying `GateClauseOk ar nv`. -/
@[expose] def GateEntryOk (ar : List (BitVec 32)) (nv : Nat) (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    (w &&& 0x7FFFFFFF#32).toNat < 2 * nv
  else
    GateClauseOk ar nv w.toNat

end LeanQbe.T.Examples.Kissat.Spec.Gates
