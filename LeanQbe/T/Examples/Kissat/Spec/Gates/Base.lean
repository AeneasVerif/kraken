/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Structural Predicates & Layouts for `Spec.Gates` (`Spec.Gates.Base`)

Minimal-footprint structural predicates and layout parameters for syntactic gate extraction
(`Src/Gates.lean`, shared by M7 fallback `Gates-G1`, M8 `Gates-G2`, `Definition`, and `Eliminate`):
- `GatesLayout`, `gatesM7`, `gatesM7Ite`, `gatesM8`, `gatesM8Ite`: scratch-buffer layout constants.
- `LitMarkClear`, `ScrFrame`, `GateClauseOk`, `GateBinEntryOk`, `GateEntryOk`.
- `bveHeapIdx`, `BveVarScoreOk`, `BveHeapOk`, `BveHeapPushOk`, `bveElimClauseArrs`,
  `bveGateM8Arrs`, `GatesBveBounds`, `GatesBveHdrRel`, `BveFlagsRel`, `GateClausesMarkedGarb`,
  `ScrMaskNonBinAt`, `ScrMaskNonBinBoth`.

Zero `Src.*` imports, zero `Proof.*` imports, zero theorems, zero `: Spec` declarations.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits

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

/-- Weak structural validity of a BVE occurrence entry `w`: non-binary entries have their
header+size slot (`w + 2`) inside `ar`. Preserved by `GateClausesMarkedGarb`. -/
@[expose] def GateHdrEntryOk (ar : List (BitVec 32)) (w : BitVec 32) : Prop :=
  (w &&& 0x80000000#32) = 0#32 → w.toNat + 2 < ar.length

/-- Scratch-buffer slot index caching the BVE priority heap length across `bve_elim_clause`
and `Eliminate` helpers (`4133` in M8 mode `16384 ≤ scratch_cap`, `1059` otherwise). -/
@[expose] def bveHeapIdx (h : FullHdr) : Nat :=
  if 16384 ≤ h.scratch_cap.toNat then 4133 else 1059

/-- Small-footprint `4`-array read-only bounds for `kissat_eliminate_variable_score`. -/
structure BveVarScoreOk (h : FullHdr) (wvec wstk qs : List (BitVec 32))
    (sc : List (BitVec 64)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  qs_len : qs.length = h.max_vars.toNat
  sc_len : sc.length = h.max_vars.toNat

/-- Small-footprint `2`-array bounds for `kissat_elim_heap_{up,down,pop}`. -/
structure BveHeapOk (h : FullHdr) (ws1 : List (BitVec 32)) (ss : List (BitVec 64)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat
  ss_len : ss.length = h.max_vars.toNat

/-- Small-footprint `6`-array bounds for `kissat_elim_heap_push`. -/
structure BveHeapPushOk (h : FullHdr) (wvec wstk qs ws1 : List (BitVec 32))
    (sc ss : List (BitVec 64)) : Prop where
  score : BveVarScoreOk h wvec wstk qs sc
  heap : BveHeapOk h ws1 ss

/-- Optional `work_stk2` frame for `kissat_eliminate_variable_score` and `kissat_elim_heap_push`:
empty when `ws2 = none` (requiring `h.ant_sz ≠ 1#64`), or `array h.work_stk2 a` when
`ws2 = some a` (for the O(1) BVE occurrence-count cache). -/
@[expose] def bveOccFrame (h : FullHdr) (ws2 : Option (List (BitVec 32))) : Mem 64 → Prop :=
  match ws2 with
  | none => Std.ExtHashMap.emp
  | some a => array (t := i32) h.work_stk2 a

/-- Side condition pairing `bveOccFrame`: either `h.ant_sz ≠ 1#64` (cache inactive, `ws2 = none`),
or `a.length = 2 * h.max_vars.toNat` (cache buffer present, valid for any `h.ant_sz`). -/
@[expose] def BveOccOk (h : FullHdr) (ws2 : Option (List (BitVec 32))) : Prop :=
  match ws2 with
  | none => h.ant_sz ≠ 1#64
  | some a => a.length = 2 * h.max_vars.toNat

/-- Exact `10`-array footprint of `kissat_bve_elim_clause`, `kissat_bve_get_ternary_clause`, and
`kissat_match_ternary_clause`. -/
@[expose] def bveElimClauseArrs : List ArrayFieldTag :=
  [.values, .flags, .arena, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig,
   .scratch_buf]

/-- Exact `11`-array footprint of `kissat_find_and_gate` (`bveElimClauseArrs` + `lit_mark`). -/
@[expose] def bveGateM8Arrs : List ArrayFieldTag :=
  .lit_mark :: bveElimClauseArrs

/-- Header bounds required by `kissat_bve_elim_clause` and M8 BVE gate extractors. -/
structure GatesBveBounds (h : FullHdr) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  scr_min : 1060 ≤ h.scratch_cap.toNat

/-- Exact `FullHdr` modification envelope of `kissat_bve_elim_clause` and M8 gate extractors
(may update `arena_garbage`, `num_irred`, and `num_redundant` only). -/
@[expose] def GatesBveHdrRel (h h' : FullHdr) : Prop :=
  ∃ ag' ni' nr',
    h' = (((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr')

/-- Exact `flags` modification envelope of `kissat_bve_elim_clause`: only sets `FL_ELIM_C = 16`
on unassigned variables (`values[2 * v] = 0`). -/
@[expose] def BveFlagsRel (vals : List (BitVec 8)) (fl fl' : List (BitVec 32)) : Prop :=
  fl'.length = fl.length ∧
  ∀ v < fl.length,
    fl'[v]? = fl[v]? ∨
    (vals[2 * v]?.getD 0#8 = 0#8 ∧ fl'[v]? = some ((fl[v]?.getD 0#32) ||| 16#32))

/-- Exact `arena` modification envelope of `kissat_bve_elim_clause` and M8 gate extractors:
only sets `PH_GARB = 0x00080000` on header words satisfying `P`. -/
@[expose] def GateClausesMarkedGarb (P : Nat → Prop) (ar ar' : List (BitVec 32)) : Prop :=
  ar'.length = ar.length ∧
  ∀ i < ar.length,
    ar'[i]? = ar[i]? ∨ (P i ∧ ar'[i]? = some ((ar[i]?.getD 0#32) ||| 0x00080000#32))

/-- `cr` appears as a non-binary occurrence entry in `scr[off ..< off + n)`. -/
@[expose] def ScrMaskNonBinAt (scr : List (BitVec 32)) (off n cr : Nat) : Prop :=
  ∃ i < n, (scr[off + i]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
    cr = (scr[off + i]?.getD 0#32).toNat

/-- `cr` appears as a non-binary occurrence entry in `scr[0 ..< np)` or
`scr[gatesM8.half ..< gatesM8.half + nn)`. -/
@[expose] def ScrMaskNonBinBoth (scr : List (BitVec 32)) (np nn cr : Nat) : Prop :=
  ScrMaskNonBinAt scr 0 np cr ∨ ScrMaskNonBinAt scr gatesM8.half nn cr

end LeanQbe.T.Examples.Kissat.Spec.Gates