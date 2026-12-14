/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Sweep` (`Spec.Sweep`)

Coalesced specification module defining all `Sweep` invariants, `19` function contracts, and
`specs` matching `Src.Sweep.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Internal

/-! ## 1. Sweep & PHT Header Constants -/

@[expose] def swpPhtHead : Nat := 256

@[expose] def swpPhtSz : Nat := 1024

@[expose] def swpPhtMask : Nat := 1023

@[expose] def swpPhtNext : Nat := 1280

@[expose] def swpGuFirst : Nat := 6

@[expose] def swpGuLast : Nat := 7

@[expose] def swpGuSchedLen : Nat := 23

@[expose] def swpGuCompleted : Nat := 28

@[expose] def swpGuIncomplete : Nat := 29

@[expose] def swpGuCursor : Nat := 30

@[expose] def swpGuSwept : Nat := 32

@[expose] def swpGuHwm : Nat := 33

@[expose] def swpGuImported : Nat := 35

/-- Slice `k_ext` (`scr[1280 + mv ..< 1280 + 2 * mv)`) mapping Kitten variables to global vars. -/
@[expose] def sweepKExt (L : KittenLayout) (scr : List (BitVec 32)) : List (BitVec 32) :=
  (scr.drop (1280 + L.maxV)).take L.maxV

@[expose] def swpFlActive : BitVec 32 := 1#32

@[expose] def swpFlSweep : BitVec 32 := 1024#32

@[expose] def swpFlSweepInr : BitVec 32 := 0x20000000#32

@[expose] def swpFlSweepInc : BitVec 32 := 0x40000000#32

@[expose] def swpValidEffV (capMaxV mv : Nat) : Prop :=
  256 ≤ mv ∧ mv ≤ capMaxV ∧ mv % 2 = 0

@[expose] def swpAssumpLitsS (L : KittenLayout) (scr : List (BitVec 32)) : List Nat :=
  kittenAssumpLits (kittenStateOfScratch L scr)

@[expose] def swpPutHdr25 (ks : KittenState) (v : BitVec 32) : KittenState :=
  { ks with hdrTail := ks.hdrTail.set 0 v }

/-! ## 2. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `17`-array transitive footprint of `kissat_sweep_apply_core`. -/
@[expose] def sweepApplyCoreArrs : List ArrayFieldTag :=
  assignUnitArrs ++ [.scratch_buf]

/-- Exact `3`-array header footprint of `kissat_sweep_add_imported_clause`. -/
@[expose] def sweepAddImportedArrs : List ArrayFieldTag :=
  [.work_stk1, .glue_used, .scratch_buf]

/-- Exact `12`-array transitive footprint of `kissat_sweep_add_cone`. -/
@[expose] def sweepConeArrs : List ArrayFieldTag :=
  [.values, .flags, .tmp_lits, .watch_vec, .repr, .arena, .watch_stk,
   .shrink_stk, .work_stk1, .tarjan_mark, .glue_used, .scratch_buf]

/-- Exact `4`-array footprint of `kissat_sweep_refine_signatures` and `kissat_sweep_simulate`. -/
@[expose] def sweepSimArrs : List ArrayFieldTag :=
  [.work_stk1, .sim_sig, .glue_used, .scratch_buf]

/-- Exact `5`-array footprint of `kissat_sweep_refine_partition_stack`. -/
@[expose] def sweepRefinePartStackArrs : List ArrayFieldTag :=
  [.values, .min_clr, .wsort, .sim_sig, .scratch_buf]

/-- Exact `25`-array transitive footprint of `kissat_sweep_substitute_arena` and
`kissat_sweep_substitute_literal`. -/
@[expose] def sweepElsArArrs : List ArrayFieldTag :=
  assignUnitArrs ++
    [.lit_mark, .tmp_lits, .watch_vec, .repr, .arena, .watch_stk, .wsort, .glue_used,
     .scratch_buf]

/-- Exact `27`-array transitive footprint of `kissat_sweep_backbone_units`. -/
@[expose] def sweepUnitsArrs : List ArrayFieldTag :=
  assignUnitArrs ++
    [.min_clr, .shrink_stk, .wsort, .work_stk1, .sim_sig, .glue_used, .scratch_buf]

/-- Exact `30`-array transitive footprint of `kissat_sweep_equivalence_classes`. -/
@[expose] def sweepClassesArrs : List ArrayFieldTag :=
  sweepElsArArrs ++ [.min_clr, .shrink_stk, .work_stk1, .work_stk2, .sim_sig]

/-- Exact `31`-array transitive footprint of `kissat_sweep_variable`. -/
@[expose] def sweepVarArrs : List ArrayFieldTag :=
  sweepClassesArrs ++ [.tarjan_mark]

/-- Exact `3`-array footprint of `kissat_sweep_schedule_{inner,outer}` and
`kissat_sweep_next_scheduled`. -/
@[expose] def sweepScheduleArrs : List ArrayFieldTag :=
  [.flags, .tarjan_reach, .glue_used]

/-- Exact `9`-array transitive footprint of `kissat_sweep_collect_candidates`. -/
@[expose] def sweepCollectCandsArrs : List ArrayFieldTag :=
  [.values, .flags, .watch_vec, .watch_stk, .wsort, .work_stk1, .work_stk2,
   .tarjan_reach, .glue_used]

/-- Exact `32`-array transitive footprint of `kissat_sweep_variables` and `kissat_sweep`. -/
@[expose] def sweepVarsArrs : List ArrayFieldTag :=
  sweepVarArrs ++ [.tarjan_reach]

/-! ## 3. Small-Footprint Header Geometry, Bounds, & Framing -/

/-- Workspace geometry and capacity bounds matching `KittenHdrOk` without requiring `scr_ge`.
Upgrades directly to `KittenHdrOk` whenever `0 < kittenMaxVars h.scratch_cap.toNat`. -/
structure SweepHdrBase (h : FullHdr) (hp : BitVec 64) (avail : Nat) : Prop where
  mv_lt : h.d.mv.toNat < dimacsBound
  max_vars_eq : h.max_vars.toNat = h.d.mv.toNat + h.bva_cap.toNat
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  nc_lt : h.d.nc.toNat < dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  avail_ge : 1152 ≤ avail
  hp_fit : hp.toNat + avail < 2 ^ 64
  hsize :
    fullFixedBytes h.max_vars.toNat + 4 * h.arena_cap.toNat + 4 * h.wcap.toNat +
      12 * h.delayed_cap.toNat + 4 * h.red_cap.toNat +
      4 * h.extend_cap.toNat + 4 * h.scratch_cap.toNat ≤ avail
  ptrs_eq : initPtrsUpd h hp h.max_vars.toNat = h
  watch_stk_eq : h.watch_stk = h.arena + BitVec.ofNat 64 (4 * h.arena_cap.toNat)
  delayed_eq : h.delayed = h.watch_stk + BitVec.ofNat 64 (4 * h.wcap.toNat)
  red_refs_eq : h.red_refs = h.delayed + BitVec.ofNat 64 (12 * h.delayed_cap.toNat)
  extend_stk_eq : h.extend_stk = h.red_refs + BitVec.ofNat 64 (4 * h.red_cap.toNat)
  scratch_buf_eq : h.scratch_buf = h.extend_stk + BitVec.ofNat 64 (4 * h.extend_cap.toNat)
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat

/-- Additional scratch/delayed/extend/red bounds carried alongside `DenseHdrBounds`. -/
structure SweepHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat

/-- Required header bounds (`SweepHdrBounds` + `kittenMinScr ≤ scratch_cap`) for `Sweep` helpers. -/
@[expose] def SweepKittenHdr (h : FullHdr) (_hp : BitVec 64) : Prop :=
  SweepHdrBounds h ∧ kittenMinScr ≤ h.scratch_cap.toNat

/-- Top-level header bounds (`SweepHdrBounds`) for `kissat_sweep*` entrypoints. -/
@[expose] def SweepHdrGeom (h : FullHdr) (_hp : BitVec 64) : Prop :=
  SweepHdrBounds h

/-- Common `Sweep` header frame preserved across all dense sweeping operations. -/
structure SweepDenseFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  first_reducible : h'.first_reducible = h.first_reducible
  dense_mode : h'.dense_mode = h.dense_mode
  cur_level_zero : h'.cur_level = 0#64

/-! ## 4. Congruence, Cone, PHT, Partition, Equivalence-Buffer & Dense Invariants -/

/-- Unpack `u32` word `idx` from `u64` array `sig` (`sim_sig` used as `u32[2 * max_vars]`). -/
@[expose] def sweepSimU32At (sig : List (BitVec 64)) (idx : Nat) : BitVec 32 :=
  let w := sig[idx / 2]?.getD 0#64
  if idx % 2 = 0 then w.setWidth 32 else (w >>> 32).setWidth 32

/-- Intrusive acyclic doubly-linked sweep-schedule list over `tarjan_reach[0 ..< 2 * cv)`
(`sw_prev` at `[0 ..< cv)`, `sw_next` at `[cv ..< 2 * cv)`) and `glue_used[6..7]`, witnessed by
the duplicate-free list `nodes` of scheduled variables `< cv`. -/
@[expose] def SweepSchedList (cv : Nat) (gu trc : List (BitVec 32)) (nodes : List Nat) : Prop :=
  nodes.Nodup ∧ (∀ x ∈ nodes, x < cv) ∧
  gu[swpGuFirst]?.getD 0xFFFFFFFF#32 =
    (match nodes.head? with | none => 0xFFFFFFFF#32 | some v => BitVec.ofNat 32 v) ∧
  gu[swpGuLast]?.getD 0xFFFFFFFF#32 =
    (match nodes.getLast? with | none => 0xFFFFFFFF#32 | some v => BitVec.ofNat 32 v) ∧
  (∀ v < cv, v ∉ nodes →
    trc[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
    trc[cv + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
  (∀ (i : Nat) (hi : i < nodes.length),
    trc[nodes[i]'hi]?.getD 0xFFFFFFFF#32 =
      (if h0 : 0 < i then BitVec.ofNat 32 (nodes[i - 1]'(by omega)) else 0xFFFFFFFF#32) ∧
    trc[cv + nodes[i]'hi]?.getD 0xFFFFFFFF#32 =
      (if h1 : i + 1 < nodes.length then BitVec.ofNat 32 (nodes[i + 1]'h1) else 0xFFFFFFFF#32))

/-- Acyclic intrusive doubly-linked sweep-schedule invariant over `tarjan_reach[0 ..< 2 * cv)` and
`glue_used[6..7]`. -/
@[expose] def SweepSchedOk (cv : Nat) (gu trc : List (BitVec 32)) : Prop :=
  ∃ nodes, SweepSchedList cv gu trc nodes

/-- Partition-stack invariant on `sim_sig[0 ..< part_n)` (`0xFFFFFFFF#32`-delimited classes of
Kitten literals `< 2 * ks_nv` with pairwise distinct variables, classes of size `≥ 2` when
`2 < part_n`, terminated by `0xFFFFFFFF#32` when non-empty). -/
@[expose] def SweepPartStackOk (ks_nv max_vars part_n : Nat) (sig : List (BitVec 64)) : Prop :=
  part_n ≤ 2 * max_vars ∧
  (∀ i < part_n,
    let w := sweepSimU32At sig i
    w = 0xFFFFFFFF#32 ∨ w.toNat < 2 * ks_nv) ∧
  (0 < part_n → sweepSimU32At sig (part_n - 1) = 0xFFFFFFFF#32) ∧
  (2 < part_n → ∀ i < part_n, sweepSimU32At sig i = 0xFFFFFFFF#32 →
    2 ≤ i ∧ sweepSimU32At sig (i - 1) ≠ 0xFFFFFFFF#32 ∧
    sweepSimU32At sig (i - 2) ≠ 0xFFFFFFFF#32) ∧
  (∀ i < part_n, ∀ j < part_n, i ≠ j →
    sweepSimU32At sig i ≠ 0xFFFFFFFF#32 → sweepSimU32At sig j ≠ 0xFFFFFFFF#32 →
    (sweepSimU32At sig i).toNat / 2 ≠ (sweepSimU32At sig j).toNat / 2)

/-- Union-find parent monotonicity (`repr[l] ≤ l`) on `0 ..< nlits`. -/
@[expose] def CongReprWf (nlits : Nat) (repr : List (BitVec 32)) : Prop :=
  nlits ≤ repr.length ∧ ∀ l < nlits, (repr[l]?.getD 0#32).toNat ≤ l

/-- Semantic union-find invariant: parent monotonicity plus `F_cur ⊨ (l ↔ repr[l])`. -/
@[expose] def CongReprInv (F_cur : List (List Nat)) (nlits : Nat)
    (repr : List (BitVec 32)) : Prop :=
  CongReprWf nlits repr ∧
  ∀ l < nlits, LitEquiv (cnfOfClauses F_cur) l (repr[l]?.getD 0#32).toNat

/-- Cone projection of global models of `F_cur` onto local variables `0 ..< nv` via `work_stk1`.
-/
@[expose] def ConeModelSet (F_cur : List (List Nat)) (cone_v : List (BitVec 32)) (nv : Nat)
    (β : Nat → Bool) : Prop :=
  ∃ α, (cnfOfClauses F_cur).Sat α ∧ ∀ i < nv, β i = α (cone_v[i]?.getD 0#32).toNat

/-- Probing Hash Table (PHT) linked-bucket structural invariant over `scratch_buf`. -/
@[expose] def SweepPhtOk (nv : Nat) (scr : List (BitVec 32)) : Prop :=
  (∀ b < swpPhtSz,
    let hd := scr[swpPhtHead + b]?.getD 0xFFFFFFFF#32
    hd = 0xFFFFFFFF#32 ∨ hd.toNat < nv) ∧
  (∀ i < nv,
    let nx := scr[swpPhtNext + i]?.getD 0xFFFFFFFF#32
    nx = 0xFFFFFFFF#32 ∨ nx.toNat < i)

/-- Equivalence-class candidate partition invariant over `pht_next` and `shrink_stk` (`heads`). -/
@[expose] def SweepPartitionOk (nv ncls : Nat) (scr heads : List (BitVec 32)) : Prop :=
  ncls ≤ heads.length ∧
  (∀ i < nv,
    let nx := scr[swpPhtNext + i]?.getD 0xFFFFFFFF#32
    nx = 0xFFFFFFFF#32 ∨ nx.toNat < i) ∧
  (∀ ci < ncls, (heads[ci]?.getD 0xFFFFFFFF#32).toNat < nv)

/-- `tarjan_mark` cleared to `0` across all active variables `[0 ..< cur_vars)`. -/
@[expose] def SweepTmkZero (cur_vars : Nat) (tmk : List (BitVec 32)) : Prop :=
  ∀ v < cur_vars, tmk[v]?.getD 0#32 = 0#32

/-- Semantic invariant for the extracted local Kitten sub-problem (`nv` cone vars,
`ks.nv` imported). -/
structure SweepConeOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (nv : Nat) :
    Prop where
  nv_pos : 1 ≤ nv
  nv_le_maxV : nv ≤ kittenMaxVars h.scratch_cap.toNat
  nv_le_cv : nv ≤ h.cur_vars.toNat
  ks_nv_le_cv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
    vs.scratch_buf).nv.toNat ≤ h.cur_vars.toNat
  cone_lt : ∀ i < nv, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat
  cone_nodup : ∀ i < nv, ∀ j < nv, i ≠ j → vs.work_stk1[i]? ≠ vs.work_stk1[j]?
  kimp_ok : ∀ i < nv,
    let ki := vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32
    ki = 0xFFFFFFFF#32 ∨
      (ki.toNat < (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
        vs.scratch_buf).nv.toNat ∧
       vs.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat + ki.toNat]? =
         vs.work_stk1[i]?)
  kext_lt : ∀ ki < (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat,
    (vs.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat + ki]?.getD 0#32).toNat <
      h.cur_vars.toNat
  kext_nodup : ∀ a < (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat,
    ∀ b < (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat,
    a ≠ b →
    vs.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat + a]? ≠
      vs.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat + b]?
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
    (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)

/-- Proven literal-equivalence pairs in `work_stk2[0 ..< 2 * neq)`. -/
@[expose] def SweepEqBufOk (F_cur : List (List Nat)) (cur_vars : Nat)
    (ws2 : List (BitVec 32)) (neq : Nat) : Prop :=
  neq ≤ cur_vars ∧
  ∀ i < neq,
    let la := (ws2[2 * i]?.getD 0#32).toNat
    let lc := (ws2[2 * i + 1]?.getD 0#32).toNat
    la < 2 * cur_vars ∧ lc < 2 * cur_vars ∧
    LitEquiv (cnfOfClauses F_cur) la lc

/-- Level-0 value domain + false-literal soundness for read-only-`values` functions
(`kissat_sweep_equivalence_classes`). -/
structure SweepValsSound (F_cur : List (List Nat)) (cur_vars : Nat)
    (vals : List (BitVec 8)) : Prop where
  domain : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8
  false_sound : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])

/-- Level-0 dense sweeping invariant without `lit_mark` (for `kissat_sweep_backbone_units`). -/
structure SweepCoreInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  witness : CoreWitnessInv F0 F_cur h vs
  cur_level_zero : h.cur_level = 0#64
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  dense_nz : h.dense_mode ≠ 0#64

/-- Level-0 dense sweeping invariant (explicit witness `F_cur`) over `FullHdr` and `ArrVals`
(omits untouched `mark` and `last_learned`, which are framed out in `R`). -/
structure SweepDenseInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  witness : CoreWitnessInv F0 F_cur h vs
  cur_level_zero : h.cur_level = 0#64
  lit_marks_clear : ∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  dense_nz : h.dense_mode ≠ 0#64

/-- Dense watch invariant on all literals except `skipL` (which is mid-compaction in
`kissat_sweep_substitute_literal` while preserving `WatchStackLayout`). -/
structure DenseWatchesExceptL (F_cur : List (List Nat)) (cv al wl : Nat)
    (ar wvec wstk : List (BitVec 32)) (skipL : Nat) : Prop where
  layout : WatchStackLayout cv wl wvec wstk
  slices : ∀ l < 2 * cv, l ≠ skipL →
    DenseWatchSliceOk F_cur cv al ar wstk l (watchOff wvec l) (watchSize wvec l)

/-- Level-0 dense sweeping invariant relaxing `DenseWatchSliceOk` on `skipL` alone (used by
module-internal `kissat_sweep_substitute_arena` during in-place compaction of `skipL`). -/
structure SweepDenseInvExceptL (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (skipL : Nat) : Prop where
  trail_ok : ClauseTrailOk F0 F_cur h vs
  cur_level_zero : h.cur_level = 0#64
  arena : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  watches : DenseWatchesExceptL F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    vs.arena vs.watch_vec vs.watch_stk skipL
  srch_ok : arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
  lit_marks_clear : ∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  dense_nz : h.dense_mode ≠ 0#64

/-- Existentially witnessed dense sweeping invariant (`SweepDenseInv`). -/
@[expose] def SweepDenseInv (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) : Prop :=
  ∃ F_cur, SweepDenseInvW F0 F_cur h vs

/-- `KittenHwmClean` + `glue_used[33]` lower-bound invariant for active sweeping cones. -/
@[expose] def SweepHwmOk (h : FullHdr) (gu scr : List (BitVec 32)) : Prop :=
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L scr
  KittenHwmClean L (gu[swpGuHwm]?.getD 0#32) ks ∧
  (gu[swpGuHwm]? = some 0xFFFFFFFF#32 ∨ ks.nv.toNat ≤ (gu[swpGuHwm]?.getD 0#32).toNat)

/-- Small-footprint `ArrSet` (`17` arrays) specification of
`kissat_sweep_apply_core(h, start_off, core_cnt)`: scans `core_cnt` Kitten core CIDs in
`arena[start_off ..< start_off + core_cnt)` and derives global level-0 units or conflict while
preserving `SweepCoreInvW` and `scratch_buf`. -/
@[expose] def sweepApplyCoreSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, start_off, core_cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      SweepKittenHdr h hp ∧ SweepCoreInvW F0 F_cur h vs ∧ ArrLensOk h sweepApplyCoreArrs vs ∧
      KittenInv L (ConeModelSet F_cur (sweepKExt L vs.scratch_buf) ks.nv.toNat) ks ∧
      (∀ ki < ks.nv.toNat,
        (vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      start_off.toNat + core_cnt.toNat ≤ ks.acap.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepApplyCoreArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
        SweepHdrBounds h' → SweepCoreInvW F0 F_cur h' vs' →
        ArrLensOk h' sweepApplyCoreArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepApplyCoreArrs → vs' a = vs a) →
        vs'.scratch_buf = vs.scratch_buf →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (ok = true → h'.inconsistent = 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepApplyCoreArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`3` header arrays + `array (t := i32) lits_ptr xs`) specification of
`kissat_sweep_add_imported_clause(h, lits, sz)`: lazily maps cone variable indices to Kitten
indices (`k_imp`, `k_ext`, `glue_used[35]`) and adds the clause via `kitten_add_clause`. -/
@[expose] def sweepAddImportedSpec : Spec [i64, i64, i32] [.bool] :=
  fun (hp, lits_ptr, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals)
      (nv_cone : Nat) (xs : List (BitVec 32)) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      let n_imp := (vs.glue_used[swpGuImported]?.getD 0#32).toNat
      SweepKittenHdr h hp ∧ ArrLensOk h sweepAddImportedArrs vs ∧
      nv_cone ≤ L.maxV ∧ nv_cone ≤ h.cur_vars.toNat ∧
      (∀ i < nv_cone, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (∀ i < nv_cone, ∀ j < nv_cone, i ≠ j → vs.work_stk1[i]? ≠ vs.work_stk1[j]?) ∧
      n_imp = (List.range nv_cone).countP
        (fun i => vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) ∧
      (∀ ki < n_imp, ∃ i < nv_cone,
        vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 ki) ∧
      nv_cone ≤ ks.nv.toNat ∧
      (∀ i < nv_cone,
        let ki := vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32
        ki = 0xFFFFFFFF#32 ∨
          (ki.toNat < n_imp ∧
           vs.scratch_buf[1280 + L.maxV + ki.toNat]? = vs.work_stk1[i]?)) ∧
      (∀ ki < n_imp,
        (vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (∀ a < n_imp, ∀ b < n_imp, a ≠ b →
        vs.scratch_buf[1280 + L.maxV + a]? ≠ vs.scratch_buf[1280 + L.maxV + b]?) ∧
      KittenInv L (ConeModelSet F_cur (sweepKExt L vs.scratch_buf) n_imp) ks ∧
      KittenTrailSynced ks ∧ ks.lvl = 0#32 ∧ ks.nassump = 0#32 ∧
      KittenLitsBounded n_imp ks ∧ (∀ l ∈ kittenTrailLits ks, l < 2 * n_imp) ∧
      KittenHwmClean L (vs.glue_used[swpGuHwm]?.getD 0#32) ks ∧
      (vs.glue_used[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
        n_imp ≤ (vs.glue_used[swpGuHwm]?.getD 0#32).toNat) ∧
      sz.toNat ≤ xs.length ∧ xs.length < 2 ^ 61 ∧ sz.toNat < 2 ^ 28 ∧
      (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv_cone) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((xs.take sz.toNat).map fun l =>
        2 * (vs.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepAddImportedArrs vs ⋆ array (t := i32) lits_ptr xs ⋆ R) m ∧
      ∀ (ok : Bool) (gu' scr' xs' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
        let ks' := kittenStateOfScratch L scr'
        let n_imp' := (gu'[swpGuImported]?.getD 0#32).toNat
        gu'.length = 64 → scr'.length = h.scratch_cap.toNat → xs'.length = xs.length →
        (∀ i < 64, i ≠ 5 → i ≠ swpGuHwm → i ≠ swpGuImported →
          gu'[i]? = vs.glue_used[i]?) →
        n_imp' = (List.range nv_cone).countP
          (fun i => scr'[1280 + i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) →
        (∀ ki < n_imp', ∃ i < nv_cone,
          scr'[1280 + i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 ki) →
        ks'.nv = ks.nv →
        (∀ i < nv_cone,
          let ki := scr'[1280 + i]?.getD 0xFFFFFFFF#32
          ki = 0xFFFFFFFF#32 ∨
            (ki.toNat < n_imp' ∧
             scr'[1280 + L.maxV + ki.toNat]? = vs.work_stk1[i]?)) →
        (∀ ki < n_imp',
          (scr'[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) →
        (∀ a < n_imp', ∀ b < n_imp', a ≠ b →
          scr'[1280 + L.maxV + a]? ≠ scr'[1280 + L.maxV + b]?) →
        KittenInv L (ConeModelSet F_cur (sweepKExt L scr') n_imp') ks' ∧
        KittenTrailSynced ks' ∧ ks'.lvl = 0#32 ∧ ks'.nassump = 0#32 ∧
        KittenLitsBounded n_imp' ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * n_imp') ∧
        KittenHwmClean L (gu'[swpGuHwm]?.getD 0#32) ks' ∧
        (gu'[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
          n_imp' ≤ (gu'[swpGuHwm]?.getD 0#32).toNat) →
        (Eq (h.At hp) ⋆ ArrSet h sweepAddImportedArrs vs' ⋆ array (t := i32) lits_ptr xs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`12` arrays) specification of `kissat_sweep_add_cone(h, root_v)`:
extracts a bounded transitive cone into `Kitten` (`nv | nc << 16`) with lazy variable import,
`SweepConeOk`, and `SweepHwmOk`. -/
@[expose] def sweepConeSpec : Spec [i64, i32] [i64] :=
  fun (hp, root_v, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ kittenMinScr ≤ h.scratch_cap.toNat ∧
      SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepConeArrs vs ∧
      root_v.toNat < h.cur_vars.toNat ∧ SweepTmkZero h.cur_vars.toNat vs.tarjan_mark ∧
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (vs.glue_used[swpGuHwm]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        let nv := (r &&& 0xFFFF#64).toNat
        let nc := (r >>> 16).toNat
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen →
        h'.fuel = h.fuel → h'.trail_end = h.trail_end → h'.propagated = h.propagated →
        h'.inconsistent = h.inconsistent → h'.oom = h.oom →
        SweepHdrBounds h' →
        (∀ a : ArrayFieldTag, a ∉ sweepConeArrs → vs' a = vs a) →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec →
        vs'.watch_stk = vs.watch_stk → vs'.repr = vs.repr →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepConeArrs vs' →
        SweepConeOk F_cur h' vs' nv →
        r.toNat = nv + nc * 2 ^ 16 →
        (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
          i ≠ swpGuHwm → i ≠ swpGuImported → vs'.glue_used[i]? = vs.glue_used[i]?) →
        SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
        (∀ v < h.cur_vars.toNat, vs'.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
          ∃ i < nv, (vs'.work_stk1[i]?.getD 0#32).toNat = v) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`4` arrays: `work_stk1`, `sim_sig`, `glue_used`, `scratch_buf`)
specification of `kissat_sweep_refine_signatures(h, nv, bit_idx)`. -/
@[expose] def sweepRefineSigSpec : Spec [i64, i32, i32] [] :=
  fun (hp, nv, _bit_idx, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      h.max_vars.toNat < 2 * dimacsBound ∧ h.scratch_cap.toNat < dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ ArrLensOk h sweepSimArrs vs ∧
      swpValidEffV L.maxV ks.max_v.toNat ∧ nv.toNat ≤ L.maxV ∧
      ks.nv.toNat ≤ ks.max_v.toNat ∧ nv.toNat ≤ 2 * h.max_vars.toNat ∧
      (∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepSimArrs vs ⋆ R) m ∧
      ∀ (sig' : List (BitVec 64)) (m' : Mem 64),
        sig'.length = h.max_vars.toNat →
        (Eq (h.At hp) ⋆ ArrSet h sweepSimArrs { vs with sim_sig := sig' } ⋆ R) m' →
        Q () m'

/-- Small-footprint (`glue_used` + `scratch_buf`) specification of
`kissat_sweep_randomize_phases(h, nv)`: randomizes Kitten variable phases via `glue_used[2..4]`
PRNG while preserving `KittenInv`, `nv`, assumptions, `neq`, and the prefix below `k6Base`. -/
@[expose] def sweepRandPhasesSpec : Spec [i64, i32] [] :=
  fun (hp, nv, ()) m Q _ =>
    ∃ (h : FullHdr) (gu scr : List (BitVec 32)) (P : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L scr
      h.scratch_cap.toNat < dimacsBound ∧ gu.length = 64 ∧ scr.length = h.scratch_cap.toNat ∧
      KittenInv L P ks ∧ nv.toNat ≤ L.maxV ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        let ks' := kittenStateOfScratch L scr'
        gu'.length = 64 → scr'.length = h.scratch_cap.toNat →
        (∀ i < 64, i ≠ 2 → i ≠ 3 → gu'[i]? = gu[i]?) →
        (∀ i < L.k6Base, scr'[i]? = scr[i]?) →
        KittenInv L P ks' → ks'.nv = ks.nv → kittenTailEq L ks ks' →
        ks'.nassump = ks.nassump → kittenAssumpLits ks' = kittenAssumpLits ks →
        ks'.neq = ks.neq →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`glue_used` + `scratch_buf`) specification of
`kissat_sweep_solve(h, nv, tick_lim)`: randomizes phases and invokes `kitten_solve`, preserving
`KittenInv`, `nv`, assumptions, `neq`, `KittenTrailSynced`, and UNSAT soundness (`r = 20#64`). -/
@[expose] def sweepSolveSpec : Spec [i64, i32, i64] [i64] :=
  fun (hp, nv, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (gu scr : List (BitVec 32)) (P : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L scr
      h.scratch_cap.toNat < dimacsBound ∧ gu.length = 64 ∧ scr.length = h.scratch_cap.toNat ∧
      KittenInv L P ks ∧ nv.toNat ≤ L.maxV ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r fuel' : BitVec 64) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let ks' := kittenStateOfScratch L scr'
        gu'.length = 64 → scr'.length = h.scratch_cap.toNat → fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < 64, i ≠ 2 → i ≠ 3 → gu'[i]? = gu[i]?) →
        (∀ i < L.k6Base, scr'[i]? = scr[i]?) →
        KittenInv L P ks' → KittenTrailSynced ks' → ks'.nv = ks.nv → kittenTailEq L ks ks' →
        ks'.nassump = ks.nassump → kittenAssumpLits ks' = kittenAssumpLits ks →
        ks'.neq = ks.neq → (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
        (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`4` arrays: `work_stk1`, `sim_sig`, `glue_used`, `scratch_buf`)
specification of `kissat_sweep_simulate(h, nv, tick_lim)`. Updates `h.fuel`, `sim_sig`,
`glue_used[2..3]`, and `scratch_buf`, returning `0xFFFFFFFF#32` only when `F_cur` is unsatisfiable.
-/
@[expose] def sweepSimSpec : Spec [i64, i32, i64] [i32] :=
  fun (hp, nv, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepKittenHdr h hp ∧ ArrLensOk h sweepSimArrs vs ∧
      SweepConeOk F_cur h vs nv.toNat ∧ SweepHwmOk h vs.glue_used vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepSimArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (fuel' : BitVec 64) (sig' : List (BitVec 64))
        (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' := ((vs.set .sim_sig sig').set .glue_used gu').set .scratch_buf scr'
        let L := kittenLayoutOfCap h.scratch_cap.toNat
        sig'.length = h.max_vars.toNat → gu'.length = 64 →
        scr'.length = h.scratch_cap.toNat → fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < 64, i ≠ 2 → i ≠ 3 → gu'[i]? = vs.glue_used[i]?) →
        (∀ i < L.k6Base, scr'[i]? = vs.scratch_buf[i]?) →
        (kittenStateOfScratch L scr').nv = (kittenStateOfScratch L vs.scratch_buf).nv →
        SweepConeOk F_cur h' vs' nv.toNat → SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
        (r = 0xFFFFFFFF#32 → (cnfOfClauses F_cur).Unsat) →
        (r ≠ 0xFFFFFFFF#32 → r.toNat ≤ 64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepSimArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`5` arrays) specification of
`kissat_sweep_refine_partition_stack(h, nv, part_n)`: splits equivalence classes in `sim_sig`
by the current Kitten assignment `kvals` using `wsort` scratch space while dropping singletons
and assigned/eliminated variables. -/
@[expose] def sweepRefinePartStackSpec : Spec [i64, i32, i32] [i32] :=
  fun (hp, nv, part_n, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      SweepKittenHdr h hp ∧ ArrLensOk h sweepRefinePartStackArrs vs ∧
      nv.toNat ≤ L.maxV ∧ swpValidEffV L.maxV ks.max_v.toNat ∧
      ks.nv.toNat ≤ ks.max_v.toNat ∧ ks.nv.toNat ≤ h.max_vars.toNat ∧
      (∀ ki < ks.nv.toNat,
        (vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      SweepPartStackOk ks.nv.toNat h.max_vars.toNat part_n.toNat vs.sim_sig ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartStackArrs vs ⋆ R) m ∧
      ∀ (out_n : BitVec 32) (wsrt' : List (BitVec 32)) (sig' : List (BitVec 64))
        (m' : Mem 64),
        let vs' := (vs.set .wsort wsrt').set .sim_sig sig'
        wsrt'.length = 2 * h.max_vars.toNat → sig'.length = h.max_vars.toNat →
        SweepPartStackOk ks.nv.toNat h.max_vars.toNat out_n.toNat sig' →
        (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartStackArrs vs' ⋆ R) m' →
        Q (out_n, ()) m'

/-- Small-footprint `ArrSet` (`27` arrays) specification of
`kissat_sweep_backbone_units(h, nv, rbit_in, tick_lim)`: tests cone variable backbones, installs
level-0 unit clauses into the dense formula while preserving `SweepCoreInvW`, and builds the
initial `SweepPartStackOk` equivalence partition in `sim_sig`. -/
@[expose] def sweepUnitsSpec : Spec [i64, i32, i32, i64] [i64] :=
  fun (hp, nv, _rbit_in, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepKittenHdr h hp ∧ SweepCoreInvW F0 F_cur h vs ∧ ArrLensOk h sweepUnitsArrs vs ∧
      SweepConeOk F_cur h vs nv.toNat ∧ SweepHwmOk h vs.glue_used vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        let L := kittenLayoutOfCap h'.scratch_cap.toNat
        let ks' := kittenStateOfScratch L vs'.scratch_buf
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepHdrBounds h' → SweepCoreInvW F0 F_cur h' vs' → ArrLensOk h' sweepUnitsArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs a) →
        vs'.arena = vs.arena → vs'.work_stk1 = vs.work_stk1 →
        (∀ i < 64, i ≠ 2 → i ≠ 3 → vs'.glue_used[i]? = vs.glue_used[i]?) →
        (∀ i < L.k6Base, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        SweepConeOk F_cur h' vs' nv.toNat →
        SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
        (r = 0xFFFFFFFFFFFFFFFF#64 → F0.Unsat) →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          r.toNat ≤ 2 * h'.max_vars.toNat ∧
          SweepPartStackOk ks'.nv.toNat h'.max_vars.toNat r.toNat vs'.sim_sig) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`30` arrays) specification of
`kissat_sweep_equivalence_classes(h, nv, part_n, tick_lim)`: refines partition stack
`sim_sig[0 ..< part_n)` to proven literal equivalences in `repr` and `work_stk2`, substituting
equivalent literals immediately via `kissat_sweep_substitute_literal`. -/
@[expose] def sweepClassesSpec : Spec [i64, i32, i32, i64] [i64] :=
  fun (hp, nv, rbit_in, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      SweepKittenHdr h hp ∧ SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepClassesArrs vs ∧
      SweepConeOk F_cur h vs nv.toNat ∧
      SweepPartStackOk ks.nv.toNat h.max_vars.toNat rbit_in.toNat vs.sim_sig ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      SweepHwmOk h vs.glue_used vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        let L' := kittenLayoutOfCap h'.scratch_cap.toNat
        let ks' := kittenStateOfScratch L' vs'.scratch_buf
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepClassesArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepClassesArrs → vs' a = vs a) →
        vs'.work_stk1 = vs.work_stk1 →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (∀ i < 64, i ≠ 2 → i ≠ 3 → i ≠ 24 → i ≠ 25 → i ≠ swpGuHwm →
          vs'.glue_used[i]? = vs.glue_used[i]?) →
        KittenHwmClean L' (vs'.glue_used[swpGuHwm]?.getD 0#32) ks' →
        (r = 1#64 ∨ r = 20#64) →
        (r = 1#64 → h'.inconsistent = 0#64 ∧
          SweepEqBufOk F_cur h'.cur_vars.toNat vs'.work_stk2 ks'.neq.toNat) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`25` arrays) specification of
`kissat_sweep_substitute_arena(h, cr, l, rl)`: rewrites or deletes large arena clause `cr`
replacing literal `l` with equivalent literal `rl`, preserving `SweepDenseInvW`, `repr`,
`lit_mark`, `scratch_buf`, and `watchSize vs.watch_vec l.toNat`. -/
@[expose] def sweepElsArSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (hp, cr, l, rl, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ SweepDenseInvExceptL F0 F_cur h vs l.toNat ∧
      ArrLensOk h sweepElsArArrs vs ∧
      cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      l.toNat < 2 * h.cur_vars.toNat ∧ rl.toNat < 2 * h.cur_vars.toNat ∧
      l.toNat / 2 ≠ rl.toNat / 2 ∧
      LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
        SweepHdrBounds h' → SweepDenseInvExceptL F0 F_cur h' vs' l.toNat →
        ArrLensOk h' sweepElsArArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs a) →
        vs'.repr = vs.repr → vs'.lit_mark = vs.lit_mark →
        vs'.scratch_buf = vs.scratch_buf →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        watchSize vs'.watch_vec l.toNat = watchSize vs.watch_vec l.toNat →
        (∀ k < watchSize vs.watch_vec l.toNat,
          vs'.watch_stk[watchOff vs'.watch_vec l.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec l.toNat + k]?) →
        (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs.glue_used[i]?) →
        (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨
          r >>> 32 = 3#64 ∨ r >>> 32 = 4#64) →
        (r >>> 32 = 2#64 →
          (r &&& 0xFFFFFFFF#64).toNat < 2 * h'.cur_vars.toNat ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [rl.toNat, (r &&& 0xFFFFFFFF#64).toNat])) →
        (r >>> 32 = 3#64 →
          3 ≤ (r &&& 0xFFFFFFFF#64).toNat ∧ (r &&& 0xFFFFFFFF#64).toNat < 0x80000000) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`25` arrays) specification of
`kissat_sweep_substitute_literal(h, l, rl)`: eliminates occurrences of merged literal `l` in favor
of `rl` under `LitEquiv`, preserving `repr`, `lit_mark`, and `scratch_buf[1280 ..)`. -/
@[expose] def sweepElsLitSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, l, rl, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepElsArArrs vs ∧
      l.toNat < 2 * h.cur_vars.toNat ∧ rl.toNat < 2 * h.cur_vars.toNat ∧
      l.toNat / 2 ≠ rl.toNat / 2 ∧
      LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
        SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs a) →
        vs'.repr = vs.repr → vs'.lit_mark = vs.lit_mark →
        (∀ idx, 1280 ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
        (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs.glue_used[i]?) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `ArrSet` (`31` arrays) specification of
`kissat_sweep_variable(h, root_v, tick_lim)`: sweeps a single root variable `root_v`, restoring
`SweepTmkZero` and preserving `SweepDenseInvW`, `CongReprInv`, and `KittenHwmClean`. -/
@[expose] def sweepVarSpec : Spec [i64, i32, i64] [i64] :=
  fun (hp, root_v, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepKittenHdr h hp ∧ SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepVarArrs vs ∧
      root_v.toNat < h.cur_vars.toNat ∧ SweepTmkZero h.cur_vars.toNat vs.tarjan_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (vs.glue_used[swpGuHwm]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepKittenHdr h' hp → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepVarArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs' a = vs a) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
          i ≠ 24 → i ≠ 25 → i ≠ swpGuHwm → i ≠ swpGuImported →
          vs'.glue_used[i]? = vs.glue_used[i]?) →
        KittenHwmClean (kittenLayoutOfCap h'.scratch_cap.toNat)
          (vs'.glue_used[swpGuHwm]?.getD 0#32)
          (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf) →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepVarArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`3` arrays: `flags`, `tarjan_reach`, `glue_used`) specification of
`kissat_sweep_schedule_inner(h, v)`: moves active variable `v` to the tail (`SWP_GU_LAST`) of the
doubly-linked sweep schedule in `tarjan_reach`, preserving `SweepSchedOk`. -/
@[expose] def sweepScheduleInnerSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ ArrLensOk h sweepScheduleArrs vs ∧
      SweepSchedOk h.cur_vars.toNat vs.glue_used vs.tarjan_reach ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs ⋆ R) m ∧
      ∀ (trc' gu' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
        trc'.length = 2 * h.max_vars.toNat → gu'.length = 64 →
        (∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast → gu'[i]? = vs.glue_used[i]?) →
        SweepSchedOk h.cur_vars.toNat gu' trc' →
        (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`3` arrays: `flags`, `tarjan_reach`, `glue_used`) specification of
`kissat_sweep_schedule_outer(h, v)`: prepends `v` at the head (`SWP_GU_FIRST`) of the
doubly-linked sweep schedule in `tarjan_reach`, preserving `SweepSchedOk`. -/
@[expose] def sweepScheduleOuterSpec : Spec [i64, i32] [] :=
  fun (hp, v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (nodes : List Nat) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ ArrLensOk h sweepScheduleArrs vs ∧
      SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes ∧
      (v.toNat < h.cur_vars.toNat → v.toNat ∉ nodes) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs ⋆ R) m ∧
      ∀ (trc' gu' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
        trc'.length = 2 * h.max_vars.toNat → gu'.length = 64 →
        (∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast → gu'[i]? = vs.glue_used[i]?) →
        SweepSchedList h.cur_vars.toNat gu' trc'
          (if v.toNat < h.cur_vars.toNat then v.toNat :: nodes else nodes) →
        (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `ArrSet` (`3` arrays: `flags`, `tarjan_reach`, `glue_used`) specification of
`kissat_sweep_next_scheduled(h)`: pops and returns the tail variable (`SWP_GU_LAST`) from the
doubly-linked sweep schedule (`0xFFFFFFFF#32` if empty), preserving `SweepSchedOk`. -/
@[expose] def sweepNextScheduledSpec : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (nodes : List Nat) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ ArrLensOk h sweepScheduleArrs vs ∧
      SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (trc' gu' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
        trc'.length = 2 * h.max_vars.toNat → gu'.length = 64 →
        (∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast → gu'[i]? = vs.glue_used[i]?) →
        ((r = 0xFFFFFFFF#32 ∧ nodes = [] ∧ SweepSchedList h.cur_vars.toNat gu' trc' []) ∨
          (r.toNat < h.cur_vars.toNat ∧ ∃ nodes', nodes = nodes' ++ [r.toNat] ∧
            SweepSchedList h.cur_vars.toNat gu' trc' nodes')) →
        (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`9` arrays) specification of
`kissat_sweep_collect_candidates(h)`: collects unscheduled active unassigned candidates into
`work_stk1` and merge-sorts them ascending by occurrence degree via `wsort`. -/
@[expose] def sweepCollectCandsSpec : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ ArrLensOk h sweepCollectCandsArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs ⋆ R) m ∧
      ∀ (nc : BitVec 32) (fl' wsrt' ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
        let vs' :=
          (((vs.set .flags fl').set .wsort wsrt').set .work_stk1 ws1').set .work_stk2 ws2'
        fl'.length = h.max_vars.toNat → wsrt'.length = 2 * h.max_vars.toNat →
        ws1'.length = 2 * h.max_vars.toNat → ws2'.length = 2 * h.max_vars.toNat →
        (∀ v < h.max_vars.toNat,
          (fl'[v]?.getD 0#32 &&& ~~~swpFlSweep) = (vs.flags[v]?.getD 0#32 &&& ~~~swpFlSweep)) →
        nc.toNat ≤ h.cur_vars.toNat →
        (∀ i < nc.toNat, (ws1'[i]?.getD 0#32).toNat < h.cur_vars.toNat) →
        (∀ i < nc.toNat, ∀ j < nc.toNat, i ≠ j → ws1'[i]? ≠ ws1'[j]?) →
        (∀ i < nc.toNat,
          let v := (ws1'[i]?.getD 0#32).toNat
          vs.tarjan_reach[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          vs.tarjan_reach[h.cur_vars.toNat + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v) →
        (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs' ⋆ R) m' →
        Q (nc, ()) m'

/-- Small-footprint `ArrSet` (`32` arrays + `swpSchedRegion`) specification of
`kissat_sweep_variables(h, budget, tick_lim)`: runs budgeted dense variable sweeping with
`SweepTmkZero` and persistent schedule saving into `swpSchedRegion`, preserving `SweepDenseInv`
and `SweepHdrGeom`. -/
@[expose] def sweepVarsSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, _budget, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrGeom h hp ∧ SweepDenseInv F0 h vs ∧ ArrLensOk h sweepVarsArrs vs ∧
      SweepTmkZero h.cur_vars.toNat vs.tarjan_mark ∧
      (vs.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ swpSchedRegion h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepHdrGeom h' hp → SweepDenseInv F0 h' vs' → ArrLensOk h' sweepVarsArrs vs' →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark →
        (vs'.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
        Q (r, ()) m'

/-- Top-level small-footprint `ArrSet` (`32` arrays + `swpSchedRegion`) specification of
`kissat_sweep(h, budget, tick_lim)`: dense SAT-sweeping entry point preserving `SweepDenseInv`
and `SweepHdrGeom`, returning `20#64` only when `F0.Unsat`. -/
@[expose] def sweepDenseSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, _budget, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrGeom h hp ∧ SweepDenseInv F0 h vs ∧ ArrLensOk h sweepVarsArrs vs ∧
      (vs.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ swpSchedRegion h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepHdrGeom h' hp → SweepDenseInv F0 h' vs' → ArrLensOk h' sweepVarsArrs vs' →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        (vs'.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `SpecEntry` table matching `Src.Sweep.fns` `1:1` (`19` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_sweep_apply_core", [i64, i32, i32], [.bool], sweepApplyCoreSpec, true⟩
  , ⟨"kissat_sweep_add_imported_clause", [i64, i64, i32], [.bool], sweepAddImportedSpec, true⟩
  , ⟨"kissat_sweep_add_cone", [i64, i32], [i64], sweepConeSpec, true⟩
  , ⟨"kissat_sweep_refine_signatures", [i64, i32, i32], [], sweepRefineSigSpec, true⟩
  , ⟨"kissat_sweep_randomize_phases", [i64, i32], [], sweepRandPhasesSpec, true⟩
  , ⟨"kissat_sweep_solve", [i64, i32, i64], [i64], sweepSolveSpec, true⟩
  , ⟨"kissat_sweep_simulate", [i64, i32, i64], [i32], sweepSimSpec, true⟩
  , ⟨"kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32],
      sweepRefinePartStackSpec, true⟩
  , ⟨"kissat_sweep_backbone_units", [i64, i32, i32, i64], [i64], sweepUnitsSpec, true⟩
  , ⟨"kissat_sweep_substitute_arena", [i64, i32, i32, i32], [i64], sweepElsArSpec, true⟩
  , ⟨"kissat_sweep_substitute_literal", [i64, i32, i32], [.bool], sweepElsLitSpec, true⟩
  , ⟨"kissat_sweep_equivalence_classes", [i64, i32, i32, i64], [i64], sweepClassesSpec, true⟩
  , ⟨"kissat_sweep_variable", [i64, i32, i64], [i64], sweepVarSpec, true⟩
  , ⟨"kissat_sweep_schedule_inner", [i64, i32], [], sweepScheduleInnerSpec, true⟩
  , ⟨"kissat_sweep_schedule_outer", [i64, i32], [], sweepScheduleOuterSpec, true⟩
  , ⟨"kissat_sweep_next_scheduled", [i64], [i32], sweepNextScheduledSpec, true⟩
  , ⟨"kissat_sweep_collect_candidates", [i64], [i32], sweepCollectCandsSpec, true⟩
  , ⟨"kissat_sweep_variables", [i64, i64, i64], [i64], sweepVarsSpec, true⟩
  , ⟨"kissat_sweep", [i64, i64, i64], [i64], sweepDenseSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Sweep
