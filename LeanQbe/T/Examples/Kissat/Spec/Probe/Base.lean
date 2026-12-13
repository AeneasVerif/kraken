/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Probing Footprints, Bounds & Invariants (`Spec.Probe.Base`)

Pure array-footprint tag list (`probeArrs`, `39` arrays), `ProbeHdrBounds`, `ProbeMarksZero`,
`ProbeSparseInvW` / `ProbeSparseInv`, and `ProbeMem` shared by `Spec/Probe/*.lean` and
`Proofs/Probe/*.lean` (`0` theorems, `0` `: Spec` definitions, `0` `Src.*` imports, `0` `Proof.*`
imports, `0` `FullMem`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Probe

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Probing Header/Watermark Constants & `39`-Array Footprint -/

/-- Watermark slot `M6_WM_PROBE_TICKS = 0` read/written by `kissat_probe{,_delta_ticks}`. -/
@[expose] def m6WmProbeTicks : BitVec 64 := 0#64

/-- Delay ID `M6_DELAY_CONGRUENCE = 1` checked/updated by `kissat_probe`. -/
@[expose] def m6DelayCongruence : BitVec 64 := 1#64

/-- Delay ID `M6_DELAY_SWEEP = 2` checked/updated by `kissat_probe`. -/
@[expose] def m6DelaySweep : BitVec 64 := 2#64

/-- `glue_used` word index `SWP_GU_SWEPT = 32` cleared before and read after `kissat_sweep`. -/
@[expose] def swpGuSwept : Nat := 32

/-- Exact `39`-array transitive footprint of `kissat_probe` (all Kissat arrays except
`.min_stk` and `.walk_vals`). -/
@[expose] def probeArrs : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (fun a => a != .min_stk && a != .walk_vals)

/-! ## 2. Small-Footprint Header Bounds & Sparse Invariants -/

/-- Header capacity and cursor bounds required across all `kissat_probe` sub-phases
(`DenseHdrBounds`, `DenseM6CapBounds`, `tmp_len`, `min_clr_len`, `extend_cap`, `red_cap`,
and `extend_len ≤ extend_cap`). -/
structure ProbeHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  caps : DenseM6CapBounds h
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat

/-- Cleared variable and literal mark tables (`mark[0..<max_vars]` and `lit_mark[0..<2*max_vars]`).
-/
@[expose] def ProbeMarksZero (h : FullHdr) (mrk lm : List (BitVec 8)) : Prop :=
  (∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8) ∧
  (∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 = 0#8)

/-- Explicit-witness sparse-mode probing invariant over `FullHdr` + `ArrVals`:
level-`0` `CoreWitnessInv` (preserving `frame_trail[0]`), cleared mark arrays,
non-tautological `ArenaVarsNodup`, valid `LastLearnedWf` hints, and `dense_mode = 0#64`. -/
structure ProbeSparseInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  witness : CoreWitnessInv F0 F_cur h vs
  watch_ok : h.oom = 0#64 → DenseWatchLargeOk h vs
  cur_level_zero : h.cur_level = 0#64
  marks_clear : ProbeMarksZero h vs.mark vs.lit_mark
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  last_learned : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena
  dense_zero : h.dense_mode = 0#64
  swp_sched_len_le : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1

/-- Existentially witnessed sparse-mode probing invariant (`ProbeSparseInv`). -/
@[expose] def ProbeSparseInv (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) : Prop :=
  ∃ F_cur, ProbeSparseInvW F0 F_cur h vs

/-! ## 3. Small-Footprint Spatial Layout (`ProbeMem`) -/

/-- Exact M6 + `ArrSet` (`probeArrs`, `39` arrays) + `swpSchedRegion` separation footprint for
`kissat_probe`: `FullHdr` at `hp`, `M6HdrExt` `288`-word prefix at `hp - 2304#64`, the `39` probing
arrays, and `[h.arena - swpSchedBytes h .. h.arena)`. -/
@[expose] def ProbeMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h probeArrs vs ⋆ swpSchedRegion h

end LeanQbe.T.Examples.Kissat.Spec.Probe
