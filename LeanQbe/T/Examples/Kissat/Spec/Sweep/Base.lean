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
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Bounded SAT Sweeping Footprints, Bounds & Invariants (`Spec.Sweep.Base`)

Pure array-footprint tag lists (`Spec.ArrSet`), `Kitten` scratchpad geometry, PHT/partition/cone
predicates, congruence representative invariants, and dense sweeping invariants shared across
`Spec/Sweep/*.lean` and `Proofs/Sweep/*.lean`.

Zero `: Spec` function contracts, zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`.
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

theorem sweepApplyCoreArrs_nodup : sweepApplyCoreArrs.Nodup := by decide
theorem sweepAddImportedArrs_nodup : sweepAddImportedArrs.Nodup := by decide
theorem sweepConeArrs_nodup : sweepConeArrs.Nodup := by decide
theorem sweepSimArrs_nodup : sweepSimArrs.Nodup := by decide
theorem sweepRefinePartStackArrs_nodup : sweepRefinePartStackArrs.Nodup := by decide
theorem sweepUnitsArrs_nodup : sweepUnitsArrs.Nodup := by decide
theorem sweepClassesArrs_nodup : sweepClassesArrs.Nodup := by decide
theorem sweepElsArArrs_nodup : sweepElsArArrs.Nodup := by decide
theorem sweepVarArrs_nodup : sweepVarArrs.Nodup := by decide
theorem sweepScheduleArrs_nodup : sweepScheduleArrs.Nodup := by decide
theorem sweepCollectCandsArrs_nodup : sweepCollectCandsArrs.Nodup := by decide
theorem sweepVarsArrs_nodup : sweepVarsArrs.Nodup := by decide

theorem assignUnitArrs_sub_sweepApplyCore : assignUnitArrs ⊆ sweepApplyCoreArrs := by decide
theorem sweepAddImportedArrs_sub_sweepCone : sweepAddImportedArrs ⊆ sweepConeArrs := by decide
theorem assignUnitArrs_sub_sweepUnits : assignUnitArrs ⊆ sweepUnitsArrs := by decide
theorem assignUnitArrs_sub_sweepElsAr : assignUnitArrs ⊆ sweepElsArArrs := by decide
theorem addBinArrs_sub_sweepElsAr : addBinArrs ⊆ sweepElsArArrs := by decide
theorem addBinArrs_sub_sweepClasses : addBinArrs ⊆ sweepClassesArrs := by decide
theorem addBinRawArrs_sub_sweepClasses : addBinRawArrs ⊆ sweepClassesArrs := by decide
theorem sweepApplyCoreArrs_sub_sweepUnits : sweepApplyCoreArrs ⊆ sweepUnitsArrs := by decide
theorem sweepApplyCoreArrs_sub_sweepClasses : sweepApplyCoreArrs ⊆ sweepClassesArrs := by decide
theorem sweepRefinePartStackArrs_sub_sweepUnits :
    sweepRefinePartStackArrs ⊆ sweepUnitsArrs := by decide
theorem sweepRefinePartStackArrs_sub_sweepClasses :
    sweepRefinePartStackArrs ⊆ sweepClassesArrs := by decide
theorem sweepElsArArrs_sub_sweepClasses : sweepElsArArrs ⊆ sweepClassesArrs := by decide
theorem densePropArrs_sub_sweepVars : densePropArrs ⊆ sweepVarsArrs := by decide
theorem sweepSimArrs_sub_sweepUnits : sweepSimArrs ⊆ sweepUnitsArrs := by decide
theorem sweepSimArrs_sub_sweepClasses : sweepSimArrs ⊆ sweepClassesArrs := by decide
theorem sweepConeArrs_sub_sweepVar : sweepConeArrs ⊆ sweepVarArrs := by decide
theorem sweepSimArrs_sub_sweepVar : sweepSimArrs ⊆ sweepVarArrs := by decide
theorem sweepUnitsArrs_sub_sweepVar : sweepUnitsArrs ⊆ sweepVarArrs := by decide
theorem sweepClassesArrs_sub_sweepVar : sweepClassesArrs ⊆ sweepVarArrs := by decide
theorem sweepScheduleArrs_sub_sweepVars : sweepScheduleArrs ⊆ sweepVarsArrs := by decide
theorem sweepCollectCandsArrs_sub_sweepVars : sweepCollectCandsArrs ⊆ sweepVarsArrs := by decide
theorem sweepVarArrs_sub_sweepVars : sweepVarArrs ⊆ sweepVarsArrs := by decide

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

namespace SweepDenseFrame

theorem refl {h : FullHdr} (hl0 : h.cur_level = 0#64) : SweepDenseFrame h h :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, hl0⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : SweepDenseFrame h₁ h₂) (h₂₃ : SweepDenseFrame h₂ h₃) : SweepDenseFrame h₁ h₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible,
   h₂₃.dense_mode.trans h₁₂.dense_mode, h₂₃.cur_level_zero⟩

end SweepDenseFrame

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

/-- Project `SweepValsSound` from `CoreWitnessInv` at `h.cur_level = 0#64`. -/
theorem sweepValsSound_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) :
    SweepValsSound F_cur h.cur_vars.toNat vs.values :=
  let hl := hw.toLevel0 hl0
  { domain := hl.vals_domain
    false_sound := fun l hl_lt hf =>
      hl.vals_level0_sound _ (Spec.Dense.xor1_lt_two_mul hl_lt) ((hl.vals_neg_iff l hl_lt).mp hf) }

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

/-- Project `SweepCoreInvW` from `SweepDenseInvW`. -/
theorem SweepDenseInvW.toCoreInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : SweepDenseInvW F0 F_cur h vs) :
    SweepCoreInvW F0 F_cur h vs :=
  ⟨hd.witness, hd.cur_level_zero, hd.arena_nodup, hd.dense_nz⟩

/-- Combine `SweepCoreInvW` and `lit_marks_clear` into `SweepDenseInvW`. -/
theorem SweepCoreInvW.toDenseInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : SweepCoreInvW F0 F_cur h vs)
    (hlm : ∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) :
    SweepDenseInvW F0 F_cur h vs :=
  ⟨hc.witness, hc.cur_level_zero, hlm, hc.arena_nodup, hc.dense_nz⟩

/-- Existentially witnessed dense sweeping invariant (`SweepDenseInv`). -/
@[expose] def SweepDenseInv (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) : Prop :=
  ∃ F_cur, SweepDenseInvW F0 F_cur h vs

/-- `KittenHwmClean` + `glue_used[33]` lower-bound invariant for active sweeping cones. -/
@[expose] def SweepHwmOk (h : FullHdr) (gu scr : List (BitVec 32)) : Prop :=
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L scr
  KittenHwmClean L (gu[swpGuHwm]?.getD 0#32) ks ∧
  (gu[swpGuHwm]? = some 0xFFFFFFFF#32 ∨ ks.nv.toNat ≤ (gu[swpGuHwm]?.getD 0#32).toNat)

private theorem initPtrsUpd_cfg_eq {a b : FullHdr} {hp : BitVec 64}
    (hcfg : a.CfgEq b) (ha : initPtrsUpd a hp a.max_vars.toNat = a) :
    initPtrsUpd b hp b.max_vars.toNat = b := by
  have hmv : b.max_vars = a.max_vars := congrArg FullHdrCfg.max_vars hcfg
  rw [hmv]
  cases a; cases b
  unfold FullHdr.CfgEq FullHdr.cfg at hcfg
  simp only [FullHdrCfg.mk.injEq] at hcfg
  unfold initPtrsUpd at ha ⊢
  simp only [FullHdr.mk.injEq] at ha ⊢
  grind

/-- Upgrade `SweepHdrBase` to `KittenHdrOk` once `0 < kittenMaxVars h.scratch_cap.toNat`. -/
theorem SweepHdrBase.toKittenHdrOk {h : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hb : SweepHdrBase h hp avail) (hpos : 0 < kittenMaxVars h.scratch_cap.toNat) :
    KittenHdrOk h hp avail (kittenMaxVars h.scratch_cap.toNat) :=
  { mv_lt := hb.mv_lt
    max_vars_eq := hb.max_vars_eq
    max_vars_lt := hb.max_vars_lt
    nc_lt := hb.nc_lt
    arena_cap_lt := hb.arena_cap_lt
    wcap_lt := hb.wcap_lt
    delayed_cap_lt := hb.delayed_cap_lt
    red_cap_lt := hb.red_cap_lt
    extend_cap_lt := hb.extend_cap_lt
    scratch_cap_lt := hb.scratch_cap_lt
    scr_ge := by
      rcases Nat.lt_or_ge h.scratch_cap.toNat kittenMinScr with hlt | hge
      · have h0 : kittenMaxVars h.scratch_cap.toNat = 0 := by
          simp only [kittenMaxVars, hlt, ↓reduceIte]
        omega
      · exact hge
    maxV_eq := rfl
    maxV_pos := hpos
    avail_ge := hb.avail_ge
    hp_fit := hb.hp_fit
    hsize := hb.hsize
    ptrs_eq := hb.ptrs_eq
    watch_stk_eq := hb.watch_stk_eq
    delayed_eq := hb.delayed_eq
    red_refs_eq := hb.red_refs_eq
    extend_stk_eq := hb.extend_stk_eq
    scratch_buf_eq := hb.scratch_buf_eq
    cur_vars_le := hb.cur_vars_le
    arena_len_le := hb.arena_len_le
    wlen_le := hb.wlen_le
    trail_end_le := hb.trail_end_le
    propagated_le := hb.propagated_le
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

/-- Pure `SweepKittenHdr` preservation under `FullHdr.CfgEq` and `SweepHdrBounds`. -/
theorem sweepKittenHdr_of_frame {h h' : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) (hb : SweepHdrBounds h') (hcfg : h.CfgEq h') :
    SweepKittenHdr h' hp :=
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  ⟨hb, hsc ▸ hk.2⟩

/-- Pure `SweepHdrGeom` preservation under `FullHdr.CfgEq` and `SweepHdrBounds`. -/
theorem sweepHdrGeom_of_frame {h h' : FullHdr} {hp : BitVec 64}
    (_hg : SweepHdrGeom h hp) (hb : SweepHdrBounds h') (_hcfg : h.CfgEq h') :
    SweepHdrGeom h' hp :=
  hb

/-- Project `SweepHdrBounds` from `SweepHdrBase`. -/
theorem sweepHdrBase_toSweepHdrBounds {h : FullHdr} {hp : BitVec 64} {avail : Nat}
    (hb : SweepHdrBase h hp avail) : SweepHdrBounds h :=
  { dense :=
      { max_vars_lt := hb.max_vars_lt
        arena_cap_lt := hb.arena_cap_lt
        wcap_lt := hb.wcap_lt
        cur_vars_le := hb.cur_vars_le
        arena_len_le := hb.arena_len_le
        wlen_le := hb.wlen_le
        trail_end_le := hb.trail_end_le
        propagated_le := hb.propagated_le }
    scratch_cap_lt := hb.scratch_cap_lt
    tmp_len_le := hb.tmp_len_le
    min_clr_len_le := hb.min_clr_len_le }

/-- Project `SweepHdrBounds` from `KittenHdrOk`. -/
theorem kittenHdrOk_toSweepHdrBounds {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) : SweepHdrBounds h :=
  { dense :=
      { max_vars_lt := hk.max_vars_lt
        arena_cap_lt := hk.arena_cap_lt
        wcap_lt := hk.wcap_lt
        cur_vars_le := hk.cur_vars_le
        arena_len_le := hk.arena_len_le
        wlen_le := hk.wlen_le
        trail_end_le := hk.trail_end_le
        propagated_le := hk.propagated_le }
    scratch_cap_lt := hk.scratch_cap_lt
    tmp_len_le := hk.tmp_len_le
    min_clr_len_le := hk.min_clr_len_le }

/-- Project `SweepHdrBounds` from `SweepKittenHdr`. -/
theorem SweepKittenHdr.toBounds {h : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) : SweepHdrBounds h :=
  hk.1

/-- Project `kittenMinScr ≤ h.scratch_cap.toNat` from `SweepKittenHdr`. -/
theorem SweepKittenHdr.scr_ge {h : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) : kittenMinScr ≤ h.scratch_cap.toNat :=
  hk.2

end LeanQbe.T.Examples.Kissat.Spec.Sweep
