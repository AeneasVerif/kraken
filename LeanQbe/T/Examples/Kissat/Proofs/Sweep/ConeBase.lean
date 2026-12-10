/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_cone
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_imported_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# V2 Cone Extraction Invariants & Pure Transitions (`Proofs.Sweep.ConeBase`)

Shared state predicates (`ConeHdrState`, `ConeRoEq`, `ConeSwRefsOk`, `ConeGuOk`, `ConeInv`,
`ConeBase`, `ConeSavedBase`, `ConeScanBase`), `ArrSet` helpers for the `12`-array
`sweepConeArrs`, lazy-import init/push/pop/add-clause transitions, arena `PH_GARB`/`PH_SWEPT`
preservation lemmas, and exit shrink lemmas (`n_imp = 0` and `n_imp > 0`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Header State, Read-Only Framing, `ArrLensOk`, & `ArrSet` Helpers -/

/-- Only `arena_garbage` and `num_irred` may change in `FullHdr` during `kissat_sweep_add_cone`. -/
public structure ConeHdrState (h0 h : FullHdr) : Prop where
  eq : h = (h0.set_arena_garbage h.arena_garbage).set_num_irred h.num_irred

public theorem ConeHdrState.refl (h0 : FullHdr) : ConeHdrState h0 h0 := by
  refine ⟨?_⟩
  cases h0; rfl

public theorem ConeHdrState.set_arena_garbage {h0 h : FullHdr} (hh : ConeHdrState h0 h)
    (ag : BitVec 64) : ConeHdrState h0 (h.set_arena_garbage ag) := by
  refine ⟨?_⟩
  have he := hh.eq
  cases h0; cases h
  simp only [FullHdr.set_arena_garbage, FullHdr.set_num_irred, FullHdr.mk.injEq] at he ⊢
  grind

public theorem ConeHdrState.set_num_irred {h0 h : FullHdr} (hh : ConeHdrState h0 h)
    (ni : BitVec 64) : ConeHdrState h0 (h.set_num_irred ni) := by
  refine ⟨?_⟩
  have he := hh.eq
  cases h0; cases h
  simp only [FullHdr.set_arena_garbage, FullHdr.set_num_irred, FullHdr.mk.injEq] at he ⊢
  grind

public theorem ConeHdrState.cfgEq {h0 h : FullHdr} (hh : ConeHdrState h0 h) : h0.CfgEq h := by
  rw [hh.eq]; rfl

public theorem ConeHdrState.denseFrame {h0 h : FullHdr} (hh : ConeHdrState h0 h)
    (hl0 : h0.cur_level = 0#64) : SweepDenseFrame h0 h := by
  rw [hh.eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hl0⟩

public theorem ConeHdrState.hdrBounds {h0 h : FullHdr} (hh : ConeHdrState h0 h)
    (hb : SweepHdrBounds h0) : SweepHdrBounds h := by
  rw [hh.eq]
  exact { dense := ⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
            hb.dense.cur_vars_le, hb.dense.arena_len_le, hb.dense.wlen_le,
            hb.dense.trail_end_le, hb.dense.propagated_le⟩,
          scratch_cap_lt := hb.scratch_cap_lt,
          tmp_len_le := hb.tmp_len_le, min_clr_len_le := hb.min_clr_len_le }

public theorem ConeHdrState.arrSet_eq {h0 h : FullHdr} (hh : ConeHdrState h0 h)
    (as : List ArrayFieldTag) (vs : ArrVals) : ArrSet h as vs = ArrSet h0 as vs :=
  ArrSet.congr_hdr hh.cfgEq.symm

public theorem ConeHdrState.arrLens_iff {h0 h : FullHdr} (hh : ConeHdrState h0 h)
    (as : List ArrayFieldTag) (vs : ArrVals) : ArrLensOk h as vs ↔ ArrLensOk h0 as vs :=
  ⟨arrLensOk_congr_hdr hh.cfgEq.symm, arrLensOk_congr_hdr hh.cfgEq⟩

public theorem ConeHdrState.cur_vars {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.cur_vars = h0.cur_vars := by rw [hh.eq]; rfl

public theorem ConeHdrState.arena_len {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.arena_len = h0.arena_len := by rw [hh.eq]; rfl

public theorem ConeHdrState.wlen {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.wlen = h0.wlen := by rw [hh.eq]; rfl

public theorem ConeHdrState.fuel {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.fuel = h0.fuel := by rw [hh.eq]; rfl

public theorem ConeHdrState.trail_end {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.trail_end = h0.trail_end := by rw [hh.eq]; rfl

public theorem ConeHdrState.propagated {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.propagated = h0.propagated := by rw [hh.eq]; rfl

public theorem ConeHdrState.inconsistent {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.inconsistent = h0.inconsistent := by rw [hh.eq]; rfl

public theorem ConeHdrState.oom {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.oom = h0.oom := by rw [hh.eq]; rfl

public theorem ConeHdrState.scratch_cap {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.scratch_cap = h0.scratch_cap := by rw [hh.eq]; rfl

public theorem ConeHdrState.max_vars {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.max_vars = h0.max_vars := by rw [hh.eq]; rfl

public theorem ConeHdrState.arena_cap {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.arena_cap = h0.arena_cap := by rw [hh.eq]; rfl

public theorem ConeHdrState.wcap {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.wcap = h0.wcap := by rw [hh.eq]; rfl

public theorem ConeHdrState.cur_level {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.cur_level = h0.cur_level := by rw [hh.eq]; rfl

public theorem ConeHdrState.dense_mode {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.dense_mode = h0.dense_mode := by rw [hh.eq]; rfl

public theorem ConeHdrState.ptrs {h0 h : FullHdr} (hh : ConeHdrState h0 h) :
    h.values = h0.values ∧ h.flags = h0.flags ∧ h.tmp_lits = h0.tmp_lits ∧
    h.watch_vec = h0.watch_vec ∧ h.repr = h0.repr ∧ h.arena = h0.arena ∧
    h.watch_stk = h0.watch_stk ∧ h.shrink_stk = h0.shrink_stk ∧
    h.work_stk1 = h0.work_stk1 ∧ h.tarjan_mark = h0.tarjan_mark ∧
    h.glue_used = h0.glue_used ∧ h.scratch_buf = h0.scratch_buf := by
  rw [hh.eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Read-only arrays preserved throughout `kissat_sweep_add_cone`. -/
@[expose] public def ConeRoEq (vs0 vs : ArrVals) : Prop :=
  vs.values = vs0.values ∧ vs.watch_vec = vs0.watch_vec ∧
  vs.watch_stk = vs0.watch_stk ∧ vs.repr = vs0.repr ∧
  ∀ a : ArrayFieldTag, a ∉ sweepConeArrs → vs a = vs0 a

public theorem coneRoEq_refl (vs0 : ArrVals) : ConeRoEq vs0 vs0 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

public theorem coneRoEq_set {vs0 vs : ArrVals} (h : ConeRoEq vs0 vs)
    (t : ArrayFieldTag) (ht : t ∈ sweepConeArrs)
    (hne : t ≠ .values ∧ t ≠ .watch_vec ∧ t ≠ .watch_stk ∧ t ≠ .repr)
    (xs : List (Val t.elemTy)) : ConeRoEq vs0 (vs.set t xs) := by
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · change (vs.set t xs).get .values = vs0.values
    rw [ArrVals.get_set_ne vs (Ne.symm hne.1)]; exact h.1
  · change (vs.set t xs).get .watch_vec = vs0.watch_vec
    rw [ArrVals.get_set_ne vs (Ne.symm hne.2.1)]; exact h.2.1
  · change (vs.set t xs).get .watch_stk = vs0.watch_stk
    rw [ArrVals.get_set_ne vs (Ne.symm hne.2.2.1)]; exact h.2.2.1
  · change (vs.set t xs).get .repr = vs0.repr
    rw [ArrVals.get_set_ne vs (Ne.symm hne.2.2.2)]; exact h.2.2.2.1
  · have hta : a ≠ t := fun heq => ha (heq ▸ ht)
    rw [ArrVals.get_set_ne vs hta]; exact h.2.2.2.2 a ha

public theorem cone_len_ws1 {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)

public theorem cone_len_tmk {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)

public theorem cone_len_tmp {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)

public theorem cone_len_gu {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.glue_used.length = 64 := hlen .glue_used (by decide)

public theorem cone_len_scr {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)

public theorem cone_len_wstk {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)

public theorem cone_len_ar {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)

public theorem cone_len_fl {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)

public theorem cone_len_vals {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)

public theorem cone_len_repr {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)

public theorem cone_len_shrk {h : FullHdr} {vs : ArrVals} (hlen : ArrLensOk h sweepConeArrs vs) :
    vs.shrink_stk.length = h.max_vars.toNat := hlen .shrink_stk (by decide)

public theorem cone_arrSet_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepConeArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.shrink_stk vs.shrink_stk ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [sweepConeArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem cone_arrSet_carve_addImp (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepConeArrs vs =
      (ArrSet h sweepAddImportedArrs vs ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       ArrSet h [.values, .flags, .watch_vec, .repr, .arena, .watch_stk,
         .shrink_stk, .tarjan_mark] vs) := by
  have h1 := ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs)
    [.work_stk1, .glue_used, .scratch_buf, .tmp_lits] (by decide) sweepConeArrs_nodup (by decide)
  have hf : sweepConeArrs.filter (· ∉ [.work_stk1, .glue_used, .scratch_buf, .tmp_lits]) =
      [.values, .flags, .watch_vec, .repr, .arena, .watch_stk, .shrink_stk, .tarjan_mark] := by
    decide
  rw [hf] at h1
  simpa only [sweepAddImportedArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    sep_assoc] using h1

public theorem cone_arrSet_carve_init (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepConeArrs vs =
      (array (t := i32) h.glue_used vs.glue_used ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
       ArrSet h [.values, .flags, .tmp_lits, .watch_vec, .repr, .arena, .watch_stk,
         .shrink_stk, .work_stk1, .tarjan_mark] vs) := by
  have h1 := ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs)
    [.glue_used, .scratch_buf] (by decide) sweepConeArrs_nodup (by decide)
  have hf : sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf]) =
      [.values, .flags, .tmp_lits, .watch_vec, .repr, .arena, .watch_stk,
       .shrink_stk, .work_stk1, .tarjan_mark] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem cone_arrSet_carve_fwdMark (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepConeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i32) h.flags vs.flags ⋆
       ArrSet h [.tmp_lits, .watch_vec, .repr, .watch_stk, .shrink_stk,
         .work_stk1, .tarjan_mark, .glue_used, .scratch_buf] vs) := by
  have h1 := ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs)
    [.arena, .values, .flags] (by decide) sweepConeArrs_nodup (by decide)
  have hf : sweepConeArrs.filter (· ∉ [.arena, .values, .flags]) =
      [.tmp_lits, .watch_vec, .repr, .watch_stk, .shrink_stk,
       .work_stk1, .tarjan_mark, .glue_used, .scratch_buf] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

/-! ## 2. V2 Cone Invariants (`ConeSwRefsOk`, `ConeGuOk`, `ConeInv`, `ConeBase`, `ConeSavedBase`) -/

/-- Every recorded `PH_SWEPT` clause ref in `shrink_stk[0 ..< sw_n)` is a valid arena ref. -/
public structure ConeSwRefsOk (h0 : FullHdr) (vs0 vs : ArrVals) (sw_n : BitVec 64) : Prop where
  le_max : sw_n.toNat ≤ h0.max_vars.toNat
  mem_refs : ∀ i < sw_n.toNat,
    (vs.shrink_stk[i]?.getD 0#32).toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat

public theorem coneSwRefsOk_zero (h0 : FullHdr) (vs0 vs : ArrVals) :
    ConeSwRefsOk h0 vs0 vs 0#64 :=
  ⟨Nat.zero_le _, fun _ hi => by simp at hi⟩

public theorem coneSwRefsOk_push {h0 : FullHdr} {vs0 vs : ArrVals} {sw_n : BitVec 64}
    {cr : BitVec 32} (hb : SweepHdrBounds h0) (hlen : ArrLensOk h0 sweepConeArrs vs)
    (hsw : ConeSwRefsOk h0 vs0 vs sw_n) (hlt : sw_n.toNat < h0.max_vars.toNat)
    (hcr : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) :
    (sw_n + 1#64).toNat = sw_n.toNat + 1 ∧
    ConeSwRefsOk h0 vs0 (vs.set .shrink_stk (vs.shrink_stk.set sw_n.toNat cr)) (sw_n + 1#64) := by
  have hmv := hb.dense.max_vars_lt; unfold dimacsBound at hmv
  have h1 : (sw_n + 1#64).toNat = sw_n.toNat + 1 := by bv_omega
  have hsl := cone_len_shrk hlen
  refine ⟨h1, by omega, fun i hi => ?_⟩
  rw [h1] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_i | rfl
  · dsimp only [ArrVals.set]; rw [List.getElem?_set_ne (by omega)]
    exact hsw.mem_refs i hlt_i
  · dsimp only [ArrVals.set]; rw [List.getElem?_set_self (by omega), Option.getD_some]
    exact hcr

/-- `glue_used` framing and Kitten high-water mark invariant across `kissat_sweep_add_cone`. -/
public structure ConeGuOk (h0 : FullHdr) (vs0 vs : ArrVals) : Prop where
  gu_len : vs.glue_used.length = 64
  gu_other : ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
    i ≠ swpGuHwm → i ≠ swpGuImported → vs.glue_used[i]? = vs0.glue_used[i]?
  hwm_clean : KittenHwmClean (kittenLayoutOfCap h0.scratch_cap.toNat)
    (vs.glue_used[swpGuHwm]?.getD 0#32)
    (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf)
  hwm_ge : vs.glue_used[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
    (vs.glue_used[swpGuImported]?.getD 0#32).toNat ≤ (vs.glue_used[swpGuHwm]?.getD 0#32).toNat

/-- Pure power-of-2 doubling cap helper matching `kissat_sweep_add_cone`'s `mv_alloc` loop. -/
@[expose] public def sweepConeNextPow2 (cap lim cur : Nat) : Nat :=
  if h : 0 < cur ∧ cur < cap ∧ cur < lim then
    sweepConeNextPow2 cap lim (cur * 2)
  else if lim < cur then lim else cur
termination_by lim - cur
decreasing_by omega

public theorem sweepConeNextPow2_step (cap lim cur : Nat)
    (h : 0 < cur ∧ cur < cap ∧ cur < lim) :
    sweepConeNextPow2 cap lim cur = sweepConeNextPow2 cap lim (cur * 2) := by
  conv => lhs; unfold sweepConeNextPow2
  exact dite_eq_left h

public theorem sweepConeNextPow2_stop (cap lim cur : Nat)
    (h : ¬ (0 < cur ∧ cur < cap ∧ cur < lim)) :
    sweepConeNextPow2 cap lim cur = if lim < cur then lim else cur := by
  unfold sweepConeNextPow2
  exact dite_eq_right h

public theorem sweepConeNextPow2_bounds (cap lim cur : Nat) (hpos : 0 < cur) (hle : cur ≤ lim) :
    cur ≤ sweepConeNextPow2 cap lim cur ∧ sweepConeNextPow2 cap lim cur ≤ lim := by
  fun_induction sweepConeNextPow2 cap lim cur with
  | case1 cur h ih =>
    by_cases h2 : cur * 2 ≤ lim
    · have ⟨h1, h2'⟩ := ih (by omega) h2
      exact ⟨by omega, h2'⟩
    · unfold sweepConeNextPow2
      have hnot : ¬ (0 < cur * 2 ∧ cur * 2 < cap ∧ cur * 2 < lim) := by omega
      simp only [hnot, ↓reduceDIte, show lim < cur * 2 by omega, ↓reduceIte]
      exact ⟨hle, Nat.le_refl _⟩
  | case2 cur _ _ => exact ⟨hle, Nat.le_refl _⟩
  | case3 cur _ _ => exact ⟨Nat.le_refl _, hle⟩

/-- Pure right-sized Kitten variable allocation `mv_alloc` computed by `kissat_sweep_add_cone`. -/
@[expose] public def sweepConeMvAlloc (h0 : FullHdr) (vs0 : ArrVals) : Nat :=
  let mv := kittenMaxVars h0.scratch_cap.toNat
  let comp := min (vs0.glue_used[swpGuCompleted]?.getD 0#32).toNat 5
  let vlim := 256 * 2 ^ comp
  let cv_cap := min h0.cur_vars.toNat mv
  let cone_cap := min (vlim + 64) cv_cap
  sweepConeNextPow2 cone_cap mv 256

public theorem sweepConeMvAlloc_bounds {h0 : FullHdr} {vs0 : ArrVals}
    (hmin : kittenMinScr ≤ h0.scratch_cap.toNat) :
    256 ≤ sweepConeMvAlloc h0 vs0 ∧
      sweepConeMvAlloc h0 vs0 ≤ kittenMaxVars h0.scratch_cap.toNat := by
  have h512 := (kittenMaxVars_bounds hmin).1
  exact sweepConeNextPow2_bounds _ _ 256 (by decide) (by omega)

/-- Core V2 cone-extraction invariant with lazy variable import (`k_imp`/`k_ext`/`gu[35]`) and
live `SweepDenseInvW` / `arenaClauseRefs` tracking. -/
public structure ConeInv (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (h : FullHdr) (vs : ArrVals) (nv : Nat) (lim : Bool) : Prop where
  hhdr : ConeHdrState h0 h
  hdense : SweepDenseInvW F0 F_cur h vs
  hrefs : arenaClauseRefs vs.arena h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat
  nv_ge1 : 1 ≤ nv
  nv_le_maxV : nv ≤ kittenMaxVars h0.scratch_cap.toNat
  nv_le_mvA : nv ≤ sweepConeMvAlloc h0 vs0
  nv_le_cv : nv ≤ h0.cur_vars.toNat
  nimp_le_maxV : (vs.glue_used[swpGuImported]?.getD 0#32).toNat ≤
    kittenMaxVars h0.scratch_cap.toNat
  nimp_le_mvA : (vs.glue_used[swpGuImported]?.getD 0#32).toNat ≤ sweepConeMvAlloc h0 vs0
  nimp_le_cv : (vs.glue_used[swpGuImported]?.getD 0#32).toNat ≤ h0.cur_vars.toNat
  scr_len : vs.scratch_buf.length = h0.scratch_cap.toNat
  k_inv : KittenInv (kittenLayoutOfCap h0.scratch_cap.toNat)
    (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf)
      (vs.glue_used[swpGuImported]?.getD 0#32).toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf)
  k_sync : KittenTrailSynced
    (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf)
  k_nv : (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf).nv =
    BitVec.ofNat 32 (sweepConeMvAlloc h0 vs0)
  k_lvl : (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf).lvl = 0#32
  k_na : (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf).nassump =
    0#32
  k_bdd : KittenLitsBounded (vs.glue_used[swpGuImported]?.getD 0#32).toNat
    (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf)
  k_trl_bdd : ∀ l ∈ kittenTrailLits
    (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf),
    l < 2 * (vs.glue_used[swpGuImported]?.getD 0#32).toNat
  kimp_ok : ∀ i < nv,
    let ki := vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32
    ki = 0xFFFFFFFF#32 ∨
      (ki.toNat < (vs.glue_used[swpGuImported]?.getD 0#32).toNat ∧
       vs.scratch_buf[1280 + kittenMaxVars h0.scratch_cap.toNat + ki.toNat]? = vs.work_stk1[i]?)
  kext_lt : ∀ ki < (vs.glue_used[swpGuImported]?.getD 0#32).toNat,
    (vs.scratch_buf[1280 + kittenMaxVars h0.scratch_cap.toNat + ki]?.getD 0#32).toNat <
      h0.cur_vars.toNat
  kext_nodup : ∀ a < (vs.glue_used[swpGuImported]?.getD 0#32).toNat,
    ∀ b < (vs.glue_used[swpGuImported]?.getD 0#32).toNat, a ≠ b →
    vs.scratch_buf[1280 + kittenMaxVars h0.scratch_cap.toNat + a]? ≠
      vs.scratch_buf[1280 + kittenMaxVars h0.scratch_cap.toNat + b]?
  kimp_live : lim = false →
    (vs.glue_used[swpGuImported]?.getD 0#32).toNat =
      (List.range nv).countP
        (fun i => vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) ∧
    (∀ ki < (vs.glue_used[swpGuImported]?.getD 0#32).toNat,
      ∃ i < nv, vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 ki)
  fwd : ∀ i < nv,
    (vs.work_stk1[i]?.getD 0#32).toNat < h0.cur_vars.toNat ∧
    vs.tarjan_mark[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#32 = BitVec.ofNat 32 (i + 1)
  rev : ∀ v < h0.cur_vars.toNat,
    vs.tarjan_mark[v]?.getD 0#32 = 0#32 ∨
    ∃ i < nv, (vs.work_stk1[i]?.getD 0#32).toNat = v ∧
      vs.tarjan_mark[v]?.getD 0#32 = BitVec.ofNat 32 (i + 1)

public theorem ConeInv.cone_nodup {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {nv : Nat} {lim : Bool} (hb : SweepHdrBounds h0)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hc : ConeInv F0 F_cur h0 vs0 h vs nv lim) :
    ∀ i < nv, ∀ j < nv, i ≠ j → vs.work_stk1[i]? ≠ vs.work_stk1[j]? := by
  intro i hi j hj hij heq
  have hcv := hb.dense.cur_vars_le; have hmv := hb.dense.max_vars_lt
  unfold dimacsBound at hmv
  have hws := cone_len_ws1 hlen
  have h1 := (hc.fwd i hi).2; have h2 := (hc.fwd j hj).2
  have hget : vs.work_stk1[i]?.getD 0#32 = vs.work_stk1[j]?.getD 0#32 := by rw [heq]
  rw [hget] at h1
  have htn := congrArg BitVec.toNat (h1.symm.trans h2)
  have hnv := hc.nv_le_cv
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)] at htn
  omega

public theorem ConeInv.toLimTrue {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {nv : Nat} {lim : Bool} (hc : ConeInv F0 F_cur h0 vs0 h vs nv lim) :
    ConeInv F0 F_cur h0 vs0 h vs nv true :=
  { hc with kimp_live := fun h => absurd h (by decide) }

/-- Base invariant when processing active cone variable `cv = work_stk1[qi_l]`. -/
public structure ConeBase (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (h : FullHdr) (vs : ArrVals) (cv qi_l : BitVec 32) (nv : Nat) (sw_n : BitVec 64)
    (lim : Bool) : Prop where
  hlen : ArrLensOk h0 sweepConeArrs vs
  hro : ConeRoEq vs0 vs
  hgu : ConeGuOk h0 vs0 vs
  hsw : ConeSwRefsOk h0 vs0 vs sw_n
  hcone : ConeInv F0 F_cur h0 vs0 h vs nv lim
  htmk : vs.tarjan_mark[cv.toNat]?.getD 0#32 = BitVec.ofNat 32 (qi_l.toNat + 1)
  hwk : (vs.work_stk1[qi_l.toNat]?.getD 0#32).toNat = cv.toNat

/-- Rollback-aware base invariant extending from checkpoint `(savedNv, ws0)`. -/
public structure ConeSavedBase (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) (cv qi_l savedNv : BitVec 32)
    (ws0 : List (BitVec 32)) (nv : Nat) (sw_n : BitVec 64) (lim : Bool) : Prop where
  hlen : ArrLensOk h0 sweepConeArrs vs
  hro : ConeRoEq vs0 vs
  hgu : ConeGuOk h0 vs0 vs
  hsw : ConeSwRefsOk h0 vs0 vs sw_n
  hcone : ConeInv F0 F_cur h0 vs0 h vs nv lim
  htmk : vs.tarjan_mark[cv.toNat]?.getD 0#32 = BitVec.ofNat 32 (qi_l.toNat + 1)
  hwk : (vs.work_stk1[qi_l.toNat]?.getD 0#32).toNat = cv.toNat
  hsav_le : savedNv.toNat ≤ nv
  hws : ∀ j < savedNv.toNat, vs.work_stk1[j]? = ws0[j]?
  hkimp_new : lim = false → ∀ j, savedNv.toNat ≤ j → j < nv →
    vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32

public theorem ConeSavedBase.ofBase {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l savedNv : BitVec 32} {sw_n : BitVec 64} {lim : Bool}
    (hb : ConeBase F0 F_cur h0 vs0 h vs cv qi_l savedNv.toNat sw_n lim) :
    ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv vs.work_stk1 savedNv.toNat sw_n lim :=
  ⟨hb.hlen, hb.hro, hb.hgu, hb.hsw, hb.hcone, hb.htmk, hb.hwk, Nat.le_refl _,
   fun _ _ => rfl, fun _ _ h1 h2 => by omega⟩

public theorem ConeSavedBase.toConeBase {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l savedNv : BitVec 32} {ws0 : List (BitVec 32)}
    {sw_n : BitVec 64} {lim : Bool}
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 savedNv.toNat sw_n lim) :
    ConeBase F0 F_cur h0 vs0 h vs cv qi_l savedNv.toNat sw_n lim :=
  ⟨hsb.hlen, hsb.hro, hsb.hgu, hsb.hsw, hsb.hcone, hsb.htmk, hsb.hwk⟩

public theorem ConeSavedBase.toLimTrue {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l savedNv : BitVec 32} {ws0 : List (BitVec 32)}
    {nv : Nat} {sw_n : BitVec 64} {lim : Bool}
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv sw_n lim) :
    ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv sw_n true :=
  { hsb with hcone := hsb.hcone.toLimTrue, hkimp_new := fun h => absurd h (by decide) }

/-- Occurrence-clause literal scan invariant tracking `tmp_lits[0 ..< cnt]` at `lim = false`. -/
public structure ConeScanBase (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) (cv qi_l savedNv : BitVec 32)
    (ws0 ar0 : List (BitVec 32)) (cr : BitVec 32) (nv : Nat) (sw_n : BitVec 64)
    (cnt idx : Nat) : Prop where
  toSaved : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv sw_n false
  har : vs.arena = ar0
  hlts : ∀ j < cnt, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * nv
  hcov : ∀ i < idx,
    vs0.values[(ar0[cr.toNat + 3 + i]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∨
    (ar0[cr.toNat + 3 + i]?.getD 0#32).toNat ∈
      (vs.tmp_lits.take cnt).map (fun x => coneLift vs.work_stk1 x.toNat)
  hvars : ∀ j < cnt, ∃ p < idx,
    (vs.work_stk1[(vs.tmp_lits[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (ar0[cr.toNat + 3 + p]?.getD 0#32).toNat / 2
  hnd : ∀ j1 j2, j1 < cnt → j2 < cnt → j1 ≠ j2 →
    (vs.tmp_lits[j1]?.getD 0#32).toNat / 2 ≠ (vs.tmp_lits[j2]?.getD 0#32).toNat / 2

/-! ## 3. Pure Field-Set Preservation & Scratchpad Prefix Lemmas -/

public theorem cone_scr_set_kimp {L : KittenLayout} {scr : List (BitVec 32)}
    (_hL : L.Valid) (hsl : scr.length = L.scrLen) {idx : Nat} (hi : idx < L.maxV) (v : BitVec 32) :
    let scr' := scr.set (1280 + idx) v
    1280 + idx < scr.length ∧
    scr'.length = scr.length ∧
    kittenStateOfScratch L scr' = kittenStateOfScratch L scr ∧
    sweepKExt L scr' = sweepKExt L scr ∧
    (∀ ki < L.maxV, scr'[1280 + L.maxV + ki]? = scr[1280 + L.maxV + ki]?) := by
  intro scr'
  have hlt : 1280 + idx < scr.length := by
    rw [hsl]; unfold KittenLayout.scrLen KittenLayout.k6Base; omega
  have hlt_base : 1280 + idx < L.k6Base := by unfold KittenLayout.k6Base; omega
  have hdrop : scr'.drop L.k6Base = scr.drop L.k6Base := by
    refine List.ext_getElem (by simp [scr']) fun j _ h2 => ?_
    simp only [List.length_drop] at h2
    dsimp only [scr']
    rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]
  have hkext : ∀ ki < L.maxV, scr'[1280 + L.maxV + ki]? = scr[1280 + L.maxV + ki]? :=
    fun ki _ => List.getElem?_set_ne (by omega)
  have hsw_ext : sweepKExt L scr' = sweepKExt L scr := by
    apply List.ext_getElem?; intro ki; unfold sweepKExt
    by_cases hki : ki < L.maxV
    · rw [List.getElem?_take_of_lt hki, List.getElem?_take_of_lt hki,
        List.getElem?_drop, List.getElem?_drop, hkext ki hki]
    · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
        List.getElem?_eq_none (by simp [List.length_take]; omega)]
  exact ⟨hlt, List.length_set, by unfold kittenStateOfScratch; rw [hdrop], hsw_ext, hkext⟩

public theorem cone_set_tmp_saved {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l savedNv : BitVec 32} {ws0 : List (BitVec 32)}
    {nv : Nat} {sw_n : BitVec 64} {lim : Bool} {tmp' : List (BitVec 32)}
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv sw_n lim)
    (htlen : tmp'.length = vs.tmp_lits.length) :
    ConeSavedBase F0 F_cur h0 vs0 h (vs.set .tmp_lits tmp') cv qi_l savedNv ws0 nv sw_n lim := by
  have hlen' : ArrLensOk h0 sweepConeArrs (vs.set .tmp_lits tmp') :=
    arrLensOk_set hsb.hlen .tmp_lits tmp' (by
      dsimp only [expectedArrLen]; exact htlen.trans (cone_len_tmp hsb.hlen))
  have hro' := coneRoEq_set hsb.hro .tmp_lits (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ tmp'
  have hdense' : SweepDenseInvW F0 F_cur h (vs.set .tmp_lits tmp') :=
    sweepDenseInvW_congr hsb.hcone.hdense rfl rfl rfl rfl hsb.hcone.hdense.cur_level_zero rfl
      hsb.hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsb.hcone.hdense.lit_marks_clear
  exact ⟨hlen', hro', ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, hsb.hgu.hwm_clean, hsb.hgu.hwm_ge⟩,
    ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩,
    { hsb.hcone with hdense := hdense' }, hsb.htmk, hsb.hwk, hsb.hsav_le, hsb.hws, hsb.hkimp_new⟩

public theorem cone_set_tmp_base {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l : BitVec 32} {nv : Nat} {sw_n : BitVec 64} {lim : Bool}
    {tmp' : List (BitVec 32)}
    (hb : ConeBase F0 F_cur h0 vs0 h vs cv qi_l nv sw_n lim)
    (htlen : tmp'.length = vs.tmp_lits.length) :
    ConeBase F0 F_cur h0 vs0 h (vs.set .tmp_lits tmp') cv qi_l nv sw_n lim := by
  have hlen' : ArrLensOk h0 sweepConeArrs (vs.set .tmp_lits tmp') :=
    arrLensOk_set hb.hlen .tmp_lits tmp' (by
      dsimp only [expectedArrLen]; exact htlen.trans (cone_len_tmp hb.hlen))
  have hro' := coneRoEq_set hb.hro .tmp_lits (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ tmp'
  have hdense' : SweepDenseInvW F0 F_cur h (vs.set .tmp_lits tmp') :=
    sweepDenseInvW_congr hb.hcone.hdense rfl rfl rfl rfl hb.hcone.hdense.cur_level_zero rfl
      hb.hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hb.hcone.hdense.lit_marks_clear
  exact ⟨hlen', hro', ⟨hb.hgu.gu_len, hb.hgu.gu_other, hb.hgu.hwm_clean, hb.hgu.hwm_ge⟩,
    ⟨hb.hsw.le_max, hb.hsw.mem_refs⟩, { hb.hcone with hdense := hdense' }, hb.htmk, hb.hwk⟩

public theorem cone_set_flags_saved {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l savedNv : BitVec 32} {ws0 : List (BitVec 32)}
    {nv : Nat} {sw_n : BitVec 64} {lim : Bool} {fl' : List (BitVec 32)}
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv sw_n lim)
    (hfl : fl'.length = vs.flags.length) :
    ConeSavedBase F0 F_cur h0 vs0 h (vs.set .flags fl') cv qi_l savedNv ws0 nv sw_n lim := by
  have hlen' : ArrLensOk h0 sweepConeArrs (vs.set .flags fl') :=
    arrLensOk_set hsb.hlen .flags fl' (by
      dsimp only [expectedArrLen]; exact hfl.trans (cone_len_fl hsb.hlen))
  have hro' := coneRoEq_set hsb.hro .flags (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ fl'
  have hdense' : SweepDenseInvW F0 F_cur h (vs.set .flags fl') :=
    sweepDenseInvW_congr hsb.hcone.hdense rfl rfl rfl rfl hsb.hcone.hdense.cur_level_zero rfl
      hsb.hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsb.hcone.hdense.lit_marks_clear
  exact ⟨hlen', hro', ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, hsb.hgu.hwm_clean, hsb.hgu.hwm_ge⟩,
    ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩,
    { hsb.hcone with hdense := hdense' }, hsb.htmk, hsb.hwk, hsb.hsav_le, hsb.hws, hsb.hkimp_new⟩

/-! ## 4. Arena `PH_GARB` & `PH_SWEPT` Transitions -/

private theorem cone_srchOk_of_markGarb {F_cur : List (List Nat)} {cv al cr : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hcr : cr ∈ arenaClauseRefs ar al) :
    let ar' := ar.set cr (arenaHdr ar cr ||| 0x00080000#32)
    arenaLargeSrchOk (arenaClauseRefs ar' al) ar' := by
  intro ar'
  obtain ⟨hrefs, _, _, _, _⟩ := arenaClausesInv_markGarb hal ha hcr
  intro r hr hng
  rw [hrefs] at hr
  have hcr_lt : cr < ar.length := by have := (ha.refs_wf cr hcr).1; omega
  have hne : r ≠ cr := fun heq => by
    subst heq
    have hbit := (bv32_or_garb_bits (arenaHdr ar r)).1
    have hne_t : ((arenaHdr ar r ||| 0x00080000#32) &&& 0x00080000#32 != 0#32) = true :=
      bne_iff_ne.mpr hbit
    rw [List.getElem?_set_self hcr_lt, Option.getD_some, hne_t] at hng
    cases hng
  have hdisj := arenaRefs_disjoint hr hcr hne
  have hwf_r := ha.refs_wf r hr; have hwf_c := ha.refs_wf cr hcr
  have h0 : ar'[r]? = ar[r]? := List.getElem?_set_ne (Ne.symm hne)
  have h1 : ar'[r + 1]? = ar[r + 1]? := List.getElem?_set_ne (by omega)
  have h2 : ar'[r + 2]? = ar[r + 2]? := List.getElem?_set_ne (by omega)
  rw [h0] at hng; rw [h1, h2]; exact hsrch r hr hng

public theorem cone_mark_garb_dense {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h h' : FullHdr}
    {vs0 vs : ArrVals} {cr : BitVec 32}
    (hb : SweepHdrBounds h0) (hh : ConeHdrState h0 h) (hh' : ConeHdrState h0 h')
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hdense : SweepDenseInvW F0 F_cur h vs)
    (hrefs : arenaClauseRefs vs.arena h0.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hcr : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) :
    let ar' := vs.arena.set cr.toNat (arenaHdr vs.arena cr.toNat ||| 0x00080000#32)
    let vs' := vs.set .arena ar'
    cr.toNat < vs.arena.length ∧
    ArrLensOk h0 sweepConeArrs vs' ∧
    arenaClauseRefs vs'.arena h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
    SweepDenseInvW F0 F_cur h' vs' := by
  intro ar' vs'
  have hal_eq : h.arena_len = h0.arena_len := hh.arena_len
  have hal_eq' : h'.arena_len = h0.arena_len := hh'.arena_len
  have hcv_eq : h.cur_vars = h0.cur_vars := hh.cur_vars
  have hcv_eq' : h'.cur_vars = h0.cur_vars := hh'.cur_vars
  have har_len : vs.arena.length = h0.arena_cap.toNat := cone_len_ar hlen
  have hal_le : h0.arena_len.toNat ≤ vs.arena.length := by rw [har_len]; exact hb.dense.arena_len_le
  have hcr_cur : cr.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat := hrefs ▸ hcr
  have ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs.arena := by
    rw [← hcv_eq, ← hal_eq]; exact hdense.witness.arena
  have hcr_lt : cr.toNat < vs.arena.length := by have := (ha0.refs_wf _ hcr_cur).1; omega
  obtain ⟨hrefs1, ha1, hnd1, _, _⟩ := arenaClausesInv_markGarb hal_le ha0 hcr_cur
  have hsrch1 : arenaLargeSrchOk (arenaClauseRefs ar' h0.arena_len.toNat) ar' :=
    cone_srchOk_of_markGarb hal_le ha0 (hal_eq ▸ hdense.witness.srch_ok) hcr_cur
  have hdm : h.dense_mode ≠ 0#64 := hdense.dense_nz
  have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    simpa only [ModeWatchesInv, hdm, ite_false] using hdense.witness.watches
  have hdw1 : DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      ar' vs.watch_vec vs.watch_stk := by
    refine ⟨by rw [hcv_eq', hh'.wlen, ← hcv_eq, ← hh.wlen]; exact hdw0.layout, fun l hl => ?_⟩
    rw [hcv_eq', ← hcv_eq] at hl
    have hslice := hdw0.slices l hl
    rw [hcv_eq', hal_eq']
    rw [hcv_eq, hal_eq] at hslice
    exact denseWatchSliceOk_mono (CNF.entails_refl _) (Nat.le_refl _)
      (fun r hr => hrefs1.symm ▸ hr) (fun _ _ => rfl) hslice
  have hdm' : h'.dense_mode ≠ 0#64 := by rw [hh'.dense_mode, ← hh.dense_mode]; exact hdm
  have hcl0 : h'.cur_level = 0#64 := by
    rw [hh'.cur_level, ← hh.cur_level]; exact hdense.cur_level_zero
  have hcore0 := coreWitnessInv_congr hdense.witness (hcv_eq'.trans hcv_eq.symm)
    (hal_eq'.trans hal_eq.symm) (hh'.wlen.trans hh.wlen.symm)
    (hh'.dense_mode.trans hh.dense_mode.symm) (hh'.cur_level.trans hh.cur_level.symm)
    (hh'.trail_end.trans hh.trail_end.symm)
    (by rw [hh'.inconsistent, ← hh.inconsistent]; exact hdense.witness.inconsistent_sound)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hrsn_none : ∀ idx < h'.trail_end.toNat,
      vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hidx => by
      have hidx0 : idx < h.trail_end.toNat := by rwa [hh'.trail_end, ← hh.trail_end] at hidx
      have hl0 : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
        have hle := hdense.witness.lvl_le idx hidx0
        rw [hdense.cur_level_zero] at hle; exact Nat.eq_zero_of_le_zero hle
      exact hdense.witness.level0_rsn_none idx hidx0 hl0
  refine ⟨hcr_lt,
    arrLensOk_set hlen .arena ar' ((List.length_set).trans har_len),
    hrefs1.trans hrefs, ?_⟩
  refine
    { witness :=
        { hcore0 with
          arena := by dsimp only [vs', ArrVals.set]; rw [hcv_eq', hal_eq']; exact ha1
          watches := by
            dsimp only [vs', ArrVals.set]
            simpa only [ModeWatchesInv, hdm', ite_false] using hdw1
          reason_inv := fun idx hidx hne => absurd (hrsn_none idx hidx) hne
          reason_lit_mem := fun idx hidx hne => absurd (hrsn_none idx hidx) hne
          srch_ok := by dsimp only [vs', ArrVals.set]; rw [hal_eq']; exact hsrch1 }
      cur_level_zero := hcl0
      lit_marks_clear := by
        rw [hh'.max_vars, ← hh.max_vars]; exact hdense.lit_marks_clear
      arena_nodup := by
        dsimp only [vs', ArrVals.set]; rw [hal_eq']; exact hnd1 (hal_eq ▸ hdense.arena_nodup)
      dense_nz := hdm' }

public theorem cone_mark_garb_saved {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h h' : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l savedNv cr : BitVec 32} {ws0 : List (BitVec 32)}
    {nv : Nat} {sw_n : BitVec 64} {lim : Bool}
    (hb : SweepHdrBounds h0) (hh' : ConeHdrState h0 h')
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv sw_n lim)
    (hcr : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) :
    let ar' := vs.arena.set cr.toNat (arenaHdr vs.arena cr.toNat ||| 0x00080000#32)
    let vs' := vs.set .arena ar'
    cr.toNat < vs.arena.length ∧
    ConeSavedBase F0 F_cur h0 vs0 h' vs' cv qi_l savedNv ws0 nv sw_n lim := by
  intro ar' vs'
  obtain ⟨hlt, hlen', hrefs', hdense'⟩ := cone_mark_garb_dense hb hsb.hcone.hhdr hh' hsb.hlen
    hsb.hcone.hdense hsb.hcone.hrefs hcr
  have hro' := coneRoEq_set hsb.hro .arena (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ ar'
  exact ⟨hlt, hlen', hro', ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, hsb.hgu.hwm_clean, hsb.hgu.hwm_ge⟩,
    ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩,
    { hsb.hcone with hhdr := hh', hdense := hdense', hrefs := hrefs' },
    hsb.htmk, hsb.hwk, hsb.hsav_le, hsb.hws, hsb.hkimp_new⟩

private theorem cone_bv32_swept_bits (hdr : BitVec 32) :
    (((hdr ||| 0x04000000#32) &&& 0x00080000#32) = (hdr &&& 0x00080000#32)) ∧
    (((hdr ||| 0x04000000#32) &&& 0x00800000#32) = (hdr &&& 0x00800000#32)) ∧
    (((hdr &&& ~~~0x04000000#32) &&& 0x00080000#32) = (hdr &&& 0x00080000#32)) ∧
    (((hdr &&& ~~~0x04000000#32) &&& 0x00800000#32) = (hdr &&& 0x00800000#32)) :=
  ⟨by rw [BitVec.and_or_distrib_right]; exact BitVec.or_zero,
   by rw [BitVec.and_or_distrib_right]; exact BitVec.or_zero,
   by rw [BitVec.and_assoc]; rfl,
   by rw [BitVec.and_assoc]; rfl⟩

public theorem cone_update_swept_dense {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cr : BitVec 32} (setBit : Bool)
    (hb : SweepHdrBounds h0) (hh : ConeHdrState h0 h) (hlen : ArrLensOk h0 sweepConeArrs vs)
    (hdense : SweepDenseInvW F0 F_cur h vs)
    (hrefs : arenaClauseRefs vs.arena h0.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hcr : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) :
    let nhdr := if setBit then arenaHdr vs.arena cr.toNat ||| 0x04000000#32
      else arenaHdr vs.arena cr.toNat &&& ~~~0x04000000#32
    let ar' := vs.arena.set cr.toNat nhdr
    let vs' := vs.set .arena ar'
    cr.toNat < vs.arena.length ∧
    ArrLensOk h0 sweepConeArrs vs' ∧
    arenaClauseRefs vs'.arena h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
    SweepDenseInvW F0 F_cur h vs' := by
  intro nhdr ar' vs'
  have hal_eq := hh.arena_len; have hcv_eq := hh.cur_vars
  have har_len := cone_len_ar hlen
  have hal_le : h0.arena_len.toNat ≤ vs.arena.length := by rw [har_len]; exact hb.dense.arena_len_le
  have hcr_cur : cr.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat := hrefs ▸ hcr
  have ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs.arena := by
    rw [← hcv_eq, ← hal_eq]; exact hdense.witness.arena
  have hcr_lt : cr.toNat < vs.arena.length := by have := (ha0.refs_wf _ hcr_cur).1; omega
  have hbits := cone_bv32_swept_bits (arenaHdr vs.arena cr.toNat)
  have hgb : (nhdr &&& 0x00080000#32) = (arenaHdr vs.arena cr.toNat &&& 0x00080000#32) := by
    cases setBit <;> dsimp only [nhdr]
    · exact hbits.2.2.1
    · exact hbits.1
  have hsh : (nhdr &&& 0x00800000#32) = (arenaHdr vs.arena cr.toNat &&& 0x00800000#32) := by
    cases setBit <;> dsimp only [nhdr]
    · exact hbits.2.2.2
    · exact hbits.2.1
  obtain ⟨ha1, hrefs1, hper⟩ := arenaClausesInv_update_hdr_pres hal_le ha0 hcr_cur hgb hsh
  have hnd1 := arenaVarsNodup_update_hdr_pres hal_le ha0 (hal_eq ▸ hdense.arena_nodup)
    hcr_cur hgb hsh
  have hsrch1 : arenaLargeSrchOk (arenaClauseRefs ar' h0.arena_len.toNat) ar' := by
    intro r hr hng
    rw [hrefs1] at hr
    have hng0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      have hg := (hper r hr).1; unfold arenaClauseGarb arenaHdr at hg; rwa [← hg]
    have hsr0 := (hal_eq ▸ hdense.witness.srch_ok) r hr hng0
    have hwf_r := ha0.refs_wf r hr; have hwf_c := ha0.refs_wf _ hcr_cur
    by_cases hrc : r = cr.toNat
    · subst hrc
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hsr0
    · have hdisj := arenaRefs_disjoint hr hcr_cur hrc
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hsr0
  have hdm : h.dense_mode ≠ 0#64 := hdense.dense_nz
  have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    simpa only [ModeWatchesInv, hdm, ite_false] using hdense.witness.watches
  have hdw1 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      ar' vs.watch_vec vs.watch_stk := by
    refine ⟨hdw0.layout, fun l hl => ?_⟩
    have hslice := hdw0.slices l hl
    rw [hcv_eq, hal_eq] at hslice ⊢
    exact denseWatchSliceOk_mono (CNF.entails_refl _) (Nat.le_refl _)
      (fun r hr => hrefs1.symm ▸ hr) (fun _ _ => rfl) hslice
  have hrsn_none : ∀ idx < h.trail_end.toNat,
      vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hidx => by
      have hl0 : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
        have hle := hdense.witness.lvl_le idx hidx
        rw [hdense.cur_level_zero] at hle; exact Nat.eq_zero_of_le_zero hle
      exact hdense.witness.level0_rsn_none idx hidx hl0
  refine ⟨hcr_lt,
    arrLensOk_set hlen .arena ar' ((List.length_set).trans har_len),
    hrefs1.trans hrefs, ?_⟩
  exact
    { witness :=
        { hdense.witness with
          arena := by dsimp only [vs', ArrVals.set]; rw [hcv_eq, hal_eq]; exact ha1
          watches := by
            dsimp only [vs', ArrVals.set]
            simpa only [ModeWatchesInv, hdm, ite_false] using hdw1
          reason_inv := fun idx hidx hne => absurd (hrsn_none idx hidx) hne
          reason_lit_mem := fun idx hidx hne => absurd (hrsn_none idx hidx) hne
          srch_ok := by dsimp only [vs', ArrVals.set]; rw [hal_eq]; exact hsrch1 }
      cur_level_zero := hdense.cur_level_zero
      lit_marks_clear := hdense.lit_marks_clear
      arena_nodup := by dsimp only [vs', ArrVals.set]; rw [hal_eq]; exact hnd1
      dense_nz := hdm }

/-! ## 5. Init, Push, Pop, Add-Imported-Clause, & Exit Transitions -/

public theorem cone_init_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {gu0 gu1 scr1 : List (BitVec 32)} {root_v : BitVec 32}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hdense : SweepDenseInvW F0 F_cur h0 vs0)
    (hlen0 : ArrLensOk h0 sweepConeArrs vs0)
    (hrv : root_v.toNat < h0.cur_vars.toNat)
    (htmk0 : SweepTmkZero h0.cur_vars.toNat vs0.tarjan_mark)
    (_hgu0_len : gu0.length = 64)
    (hgu0_oth : ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → gu0[i]? = vs0.glue_used[i]?)
    (hinit : KittenInitFullPost h0 (BitVec.ofNat 32 (sweepConeMvAlloc h0 vs0))
      gu0 vs0.scratch_buf gu1 scr1) :
    let L := kittenLayoutOfCap h0.scratch_cap.toNat
    let scr2 := (scr1.set (L.k6Base + 25) 0#32).set 1280 0xFFFFFFFF#32
    let gu2 := gu1.set 35 0#32
    let vs1 : ArrVals :=
      { vs0 with
        work_stk1 := vs0.work_stk1.set 0 root_v
        tarjan_mark := vs0.tarjan_mark.set root_v.toNat 1#32
        glue_used := gu2
        scratch_buf := scr2 }
    L.k6Base + 25 < scr1.length ∧ 1280 < scr1.length ∧
    ArrLensOk h0 sweepConeArrs vs1 ∧ ConeRoEq vs0 vs1 ∧ ConeGuOk h0 vs0 vs1 ∧
    ConeSwRefsOk h0 vs0 vs1 0#64 ∧ ConeInv F0 F_cur h0 vs0 h0 vs1 1 false := by
  intro L scr2 gu2 vs1
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h0.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hmv_b := kittenMaxVars_bounds hmin
  have hscr1_L : scr1.length = L.scrLen := hinit.scr_len.trans hL_scr.symm
  obtain ⟨h25, hscr2a_len, hks2a⟩ := cone_scr_set_25 hL hscr1_L 0#32
  have hscr2a_L : (scr1.set (L.k6Base + 25) 0#32).length = L.scrLen := hscr2a_len.trans hscr1_L
  obtain ⟨h1280, hscr2_len, hks2b, _, _⟩ := cone_scr_set_kimp hL hscr2a_L (idx := 0) (by
    change 0 < kittenMaxVars h0.scratch_cap.toNat; omega) 0xFFFFFFFF#32
  have hks2 : kittenStateOfScratch L scr2 =
      { kittenStateOfScratch L scr1 with
        hdrTail := (kittenStateOfScratch L scr1).hdrTail.set 0 0#32 } := by
    rw [hks2b, hks2a]
  have hgu2_35 : (gu2[swpGuImported]?.getD 0#32).toNat = 0 := by
    unfold swpGuImported gu2
    rw [List.getElem?_set_self (by rw [hinit.gu_len]; decide)]; rfl
  have hinv1 := hinit.inv (ConeModelSet F_cur (sweepKExt L scr2) 0)
  have hinv2 : KittenInv L (ConeModelSet F_cur (sweepKExt L scr2)
      (gu2[swpGuImported]?.getD 0#32).toNat) (kittenStateOfScratch L scr2) := by
    rw [hgu2_35, hks2]; exact kittenInv_set_hdrTail0 0#32 hinv1
  have hsync2 : KittenTrailSynced (kittenStateOfScratch L scr2) := by
    rw [hks2]; exact kittenTrailSynced_cast hinit.sync
  have hcl_wf0 : ∀ cid < (kittenStateOfScratch L scr2).nc.toNat, False := fun cid hcid => by
    rw [hks2, hinit.nc_eq] at hcid; simp at hcid
  have htrl_emp : ∀ l ∈ kittenTrailLits (kittenStateOfScratch L scr2), l < 2 * 0 := fun l hl => by
    unfold kittenTrailLits at hl; rw [hks2, hinit.te_eq] at hl; simp at hl
  have hgu2_33 : gu2[swpGuHwm]? = gu1[swpGuHwm]? := by
    unfold swpGuHwm gu2; exact List.getElem?_set_ne (by decide)
  have hhwm2 : KittenHwmClean L (gu2[swpGuHwm]?.getD 0#32) (kittenStateOfScratch L scr2) := by
    rw [hgu2_33, hks2]
    rcases hinit.hwmClean with hff | ⟨h1, h2, h3, h4, hcl⟩
    · exact Or.inl hff
    · exact Or.inr ⟨h1, h2, h3, h4, hcl⟩
  have hgu_ok : ConeGuOk h0 vs0 vs1 :=
    ⟨by simp [vs1, gu2, hinit.gu_len],
     fun i hi h0' h1 h2 h3 _ h5 h33 h35 => by
       dsimp only [vs1, gu2]
       unfold swpGuImported at h35
       rw [List.getElem?_set_ne (Ne.symm h35), hinit.gu_other i hi h5 h33,
         hgu0_oth i hi h0' h1 h2 h3],
     hhwm2, Or.inr (by rw [hgu2_35]; exact Nat.zero_le _)⟩
  have hcv_le := hb.dense.cur_vars_le
  have hws0 := cone_len_ws1 hlen0; have htm0 := cone_len_tmk hlen0
  have hlen1 : ArrLensOk h0 sweepConeArrs vs1 := by
    have heq : vs1 = (((vs0.set .work_stk1 (vs0.work_stk1.set 0 root_v)).set
        .tarjan_mark (vs0.tarjan_mark.set root_v.toNat 1#32)).set .glue_used gu2).set
        .scratch_buf scr2 := rfl
    rw [heq]
    exact arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set hlen0
      .work_stk1 _ ((List.length_set).trans hws0))
      .tarjan_mark _ ((List.length_set).trans htm0))
      .glue_used gu2 ((List.length_set).trans hinit.gu_len))
      .scratch_buf scr2 (hscr2_len.trans (hscr2a_len.trans hinit.scr_len))
  have hro1 : ConeRoEq vs0 vs1 :=
    ⟨rfl, rfl, rfl, rfl, fun a ha => by
      cases a <;> first | exact absurd (by decide : _ ∈ sweepConeArrs) ha | rfl⟩
  have hdense1 : SweepDenseInvW F0 F_cur h0 vs1 :=
    sweepDenseInvW_congr hdense rfl rfl rfl rfl hdense.cur_level_zero rfl
      hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hdense.lit_marks_clear
  have h1280_orig : 1280 < scr1.length := by rw [← hscr2a_len]; exact h1280
  refine ⟨h25, h1280_orig, hlen1, hro1, hgu_ok, coneSwRefsOk_zero h0 vs0 vs1, ?_⟩
  exact
    { hhdr := ConeHdrState.refl h0
      hdense := hdense1
      hrefs := rfl
      nv_ge1 := Nat.le_refl 1
      nv_le_maxV := by omega
      nv_le_mvA := by have := (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).1; omega
      nv_le_cv := by omega
      nimp_le_maxV := by rw [hgu2_35]; exact Nat.zero_le _
      nimp_le_mvA := by rw [hgu2_35]; exact Nat.zero_le _
      nimp_le_cv := by rw [hgu2_35]; exact Nat.zero_le _
      scr_len := by rw [show vs1.scratch_buf = scr2 from rfl, hscr2_len, hscr2a_len, hinit.scr_len]
      k_inv := hinv2
      k_sync := hsync2
      k_nv := by rw [hks2]; exact hinit.nv_eq
      k_lvl := by rw [hks2]; exact hinit.lvl_eq
      k_na := by rw [hks2]; exact hinit.nassump_eq
      k_bdd := by
        rw [hgu2_35]
        exact ⟨fun cid hc => absurd hc (hcl_wf0 cid), fun w hw _ => by
          have hnc0 : (kittenStateOfScratch L scr2).nc = 0#32 := by rw [hks2]; exact hinit.nc_eq
          rw [hnc0] at hw; simp at hw⟩
      k_trl_bdd := by rw [hgu2_35]; exact htrl_emp
      kimp_ok := fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; left; dsimp only [vs1, scr2]
        rw [Nat.add_zero, List.getElem?_set_self h1280, Option.getD_some]
      kext_lt := fun ki hki => by rw [hgu2_35] at hki; omega
      kext_nodup := fun a ha => by rw [hgu2_35] at ha; omega
      kimp_live := fun _ => by
        rw [hgu2_35]
        refine ⟨?_, fun ki hki => by omega⟩
        simp only [List.range_succ, List.range_zero, List.nil_append, List.countP_singleton]
        dsimp only [vs1, scr2]
        have h1280' : 1280 < (scr1.set (L.k6Base + 25) 0#32).length := h1280
        rw [show (1280 + 0 : Nat) = 1280 from rfl, List.getElem?_set_self h1280', Option.getD_some]
        rfl
      fwd := fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; dsimp only [vs1]
        rw [List.getElem?_set_self (by omega), Option.getD_some,
          List.getElem?_set_self (by omega), Option.getD_some]
        exact ⟨hrv, rfl⟩
      rev := fun v hv => by
        dsimp only [vs1]
        by_cases hvr : v = root_v.toNat
        · subst hvr; right; refine ⟨0, Nat.zero_lt_one, ?_, ?_⟩
          · rw [List.getElem?_set_self (by omega), Option.getD_some]
          · rw [List.getElem?_set_self (by omega), Option.getD_some]
        · left; rw [List.getElem?_set_ne (Ne.symm hvr)]; exact htmk0 v hv }

public theorem cone_push_var_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ws0 : List (BitVec 32)}
    {cv qi_l savedNv nv ov : BitVec 32} {sw_n : BitVec 64}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv.toNat sw_n false)
    (hnv_lt : nv.toNat < sweepConeMvAlloc h0 vs0)
    (hov : ov.toNat < h0.cur_vars.toNat)
    (hmiss : vs.tarjan_mark[ov.toNat]?.getD 0#32 = 0#32)
    (hqi_lt : qi_l.toNat < nv.toNat) :
    let vs' : ArrVals :=
      { vs with
        work_stk1 := vs.work_stk1.set nv.toNat ov
        scratch_buf := vs.scratch_buf.set (1280 + nv.toNat) 0xFFFFFFFF#32
        tarjan_mark := vs.tarjan_mark.set ov.toNat (nv + 1#32) }
    1280 + nv.toNat < vs.scratch_buf.length ∧
    nv.toNat < h0.cur_vars.toNat ∧ (nv + 1#32).toNat = nv.toNat + 1 ∧
    ConeSavedBase F0 F_cur h0 vs0 h vs' cv qi_l savedNv ws0 (nv + 1#32).toNat sw_n false ∧
    (vs'.work_stk1[nv.toNat]?.getD 0#32).toNat = ov.toNat := by
  intro vs'
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h0.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hmv_ub := (kittenMaxVars_bounds hmin).2.1
  have hmvA_le := (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).2
  have hnv_lt_maxV : nv.toNat < kittenMaxVars h0.scratch_cap.toNat := by omega
  have hcv_le := hb.dense.cur_vars_le
  have hwk_len := cone_len_ws1 hsb.hlen; have htm_len := cone_len_tmk hsb.hlen
  have hscr_L : vs.scratch_buf.length = L.scrLen := hsb.hcone.scr_len.trans hL_scr.symm
  obtain ⟨h1280_lt, hscr'_len, hks_eq, hkext_eq, hkext_at⟩ :=
    cone_scr_set_kimp hL hscr_L hnv_lt_maxV 0xFFFFFFFF#32
  have hnv1 : (nv + 1#32).toNat = nv.toNat + 1 := by bv_omega
  have hne_ov : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat ≠ ov.toNat :=
    fun i hi heq => by
      have hti := (hsb.hcone.fwd i hi).2; rw [heq, hmiss] at hti
      have htn := congrArg BitVec.toNat hti
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32)] at htn; omega
  have hnv_cv : nv.toNat < h0.cur_vars.toNat :=
    cone_inj_lt_of_missing (fun i => (vs.work_stk1[i]?.getD 0#32).toNat)
      (fun i j hi hj heq => by
        have hti := (hsb.hcone.fwd i hi).2; have htj := (hsb.hcone.fwd j hj).2
        rw [heq] at hti
        have htn := congrArg BitVec.toNat (hti.symm.trans htj)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)] at htn; omega)
      (fun i hi => (hsb.hcone.fwd i hi).1) hov hne_ov
  have hbv : nv + 1#32 = BitVec.ofNat 32 (nv.toNat + 1) := by bv_omega
  have hcv_ne_ov : cv.toNat ≠ ov.toNat := fun heq => by
    have ht := hsb.htmk; rw [heq, hmiss] at ht
    have htn := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : qi_l.toNat + 1 < 2 ^ 32)] at htn
    omega
  have hlen' : ArrLensOk h0 sweepConeArrs vs' := by
    have heq : vs' = ((vs.set .work_stk1 (vs.work_stk1.set nv.toNat ov)).set
        .tarjan_mark (vs.tarjan_mark.set ov.toNat (nv + 1#32))).set .scratch_buf
        (vs.scratch_buf.set (1280 + nv.toNat) 0xFFFFFFFF#32) := rfl
    rw [heq]
    exact arrLensOk_set (arrLensOk_set (arrLensOk_set hsb.hlen
      .work_stk1 _ ((List.length_set).trans hwk_len))
      .tarjan_mark _ ((List.length_set).trans htm_len))
      .scratch_buf _ ((List.length_set).trans (cone_len_scr hsb.hlen))
  have hro' : ConeRoEq vs0 vs' :=
    ⟨hsb.hro.1, hsb.hro.2.1, hsb.hro.2.2.1, hsb.hro.2.2.2.1, fun a ha => by
      have h1 : vs' a = vs a := by
        cases a <;> first | exact absurd (by decide : _ ∈ sweepConeArrs) ha | rfl
      rw [h1]; exact hsb.hro.2.2.2.2 a ha⟩
  have hgu' : ConeGuOk h0 vs0 vs' :=
    ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, by dsimp only [vs']; rw [hks_eq]; exact hsb.hgu.hwm_clean,
     hsb.hgu.hwm_ge⟩
  have hdense' : SweepDenseInvW F0 F_cur h vs' :=
    sweepDenseInvW_congr hsb.hcone.hdense rfl rfl rfl rfl hsb.hcone.hdense.cur_level_zero rfl
      hsb.hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsb.hcone.hdense.lit_marks_clear
  have hL_mv : L.maxV = kittenMaxVars h0.scratch_cap.toNat := rfl
  rw [hL_mv] at hkext_at
  obtain ⟨hcnt0, hsurj0⟩ := hsb.hcone.kimp_live rfl
  have hcone' : ConeInv F0 F_cur h0 vs0 h vs' (nv + 1#32).toNat false :=
    { hhdr := hsb.hcone.hhdr
      hdense := hdense'
      hrefs := hsb.hcone.hrefs
      nv_ge1 := by omega
      nv_le_maxV := by omega
      nv_le_mvA := by omega
      nv_le_cv := by omega
      nimp_le_maxV := hsb.hcone.nimp_le_maxV
      nimp_le_mvA := hsb.hcone.nimp_le_mvA
      nimp_le_cv := hsb.hcone.nimp_le_cv
      scr_len := hscr'_len.trans hsb.hcone.scr_len
      k_inv := by dsimp only [vs']; rw [hkext_eq, hks_eq]; exact hsb.hcone.k_inv
      k_sync := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_sync
      k_nv := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_nv
      k_lvl := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_lvl
      k_na := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_na
      k_bdd := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_bdd
      k_trl_bdd := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_trl_bdd
      kimp_ok := fun i hi => by
        rw [hnv1] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · dsimp only [vs']
          rw [List.getElem?_set_ne (by omega : 1280 + nv.toNat ≠ 1280 + i),
            List.getElem?_set_ne (by omega : nv.toNat ≠ i)]
          rcases hsb.hcone.kimp_ok i hi' with hff | ⟨hlt, heq⟩
          · exact Or.inl hff
          · exact Or.inr ⟨hlt, by
              rw [hkext_at _ (by have := hsb.hcone.nimp_le_maxV; omega)]; exact heq⟩
        · left; dsimp only [vs']; rw [List.getElem?_set_self h1280_lt, Option.getD_some]
      kext_lt := fun ki hki => by
        dsimp only [vs'] at hki ⊢
        rw [hkext_at ki (by have := hsb.hcone.nimp_le_maxV; omega)]
        exact hsb.hcone.kext_lt ki hki
      kext_nodup := fun a ha b hb hab => by
        dsimp only [vs'] at ha hb ⊢
        rw [hkext_at a (by have := hsb.hcone.nimp_le_maxV; omega),
          hkext_at b (by have := hsb.hcone.nimp_le_maxV; omega)]
        exact hsb.hcone.kext_nodup a ha b hb hab
      kimp_live := fun _ => by
        rw [hnv1]; refine ⟨?_, fun ki hki => ?_⟩
        · rw [List.range_succ, List.countP_append, List.countP_singleton]
          have hlast : (vs'.scratch_buf[1280 + nv.toNat]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) =
              false := by
            dsimp only [vs']; rw [List.getElem?_set_self h1280_lt, Option.getD_some]; rfl
          rw [hlast]; dsimp only [vs']
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hcnt0]
          apply List.countP_congr; intro j hj; rw [List.mem_range] at hj
          rw [List.getElem?_set_ne (by omega)]
        · obtain ⟨i, hi, heq⟩ := hsurj0 ki hki
          refine ⟨i, by omega, ?_⟩
          dsimp only [vs']; rw [List.getElem?_set_ne (by omega)]; exact heq
      fwd := fun i hi => by
        rw [hnv1] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · dsimp only [vs']
          rw [List.getElem?_set_ne (by omega : nv.toNat ≠ i),
            List.getElem?_set_ne (Ne.symm (hne_ov i hi'))]
          exact hsb.hcone.fwd i hi'
        · dsimp only [vs']
          rw [List.getElem?_set_self (by rw [hwk_len]; omega), Option.getD_some,
            List.getElem?_set_self (by rw [htm_len]; omega), Option.getD_some, hbv]
          exact ⟨hov, rfl⟩
      rev := fun v hv => by
        rw [hnv1]; dsimp only [vs']
        by_cases hvo : v = ov.toNat
        · subst hvo; right; refine ⟨nv.toNat, by omega, ?_, ?_⟩
          · rw [List.getElem?_set_self (by rw [hwk_len]; omega), Option.getD_some]
          · rw [List.getElem?_set_self (by rw [htm_len]; omega), Option.getD_some, hbv]
        · rw [List.getElem?_set_ne (Ne.symm hvo)]
          rcases hsb.hcone.rev v hv with hz | ⟨i, hi, hwi, hti⟩
          · exact Or.inl hz
          · exact Or.inr ⟨i, by omega, by rw [List.getElem?_set_ne (by omega)]; exact hwi, hti⟩ }
  refine ⟨h1280_lt, hnv_cv, hnv1, ⟨hlen', hro', hgu', ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩, hcone',
    ?_, ?_, by rw [hnv1]; have := hsb.hsav_le; omega, fun j hj => by
      dsimp only [vs']; rw [List.getElem?_set_ne (by have := hsb.hsav_le; omega)]
      exact hsb.hws j hj, fun _ j hj1 hj2 => by
        rw [hnv1] at hj2; dsimp only [vs']
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt_j | rfl
        · rw [List.getElem?_set_ne (by omega)]; exact hsb.hkimp_new rfl j hj1 hlt_j
        · rw [List.getElem?_set_self h1280_lt, Option.getD_some]⟩, ?_⟩
  · dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hcv_ne_ov)]; exact hsb.htmk
  · dsimp only [vs']; rw [List.getElem?_set_ne (by omega)]; exact hsb.hwk
  · dsimp only [vs']; rw [List.getElem?_set_self (by rw [hwk_len]; omega), Option.getD_some]

public theorem cone_pop_var_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ws0 : List (BitVec 32)}
    {cv qi_l savedNv nv : BitVec 32} {sw_n : BitVec 64} {lim : Bool}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv.toNat sw_n lim)
    (_hsav_ge1 : 1 ≤ savedNv.toNat) (hsav_lt : savedNv.toNat < nv.toNat)
    (hqi_sav : qi_l.toNat < savedNv.toNat) :
    let nv' := nv - 1#32
    let vr := vs.work_stk1[nv'.toNat]?.getD 0#32
    let tmk' := vs.tarjan_mark.set vr.toNat 0#32
    let vs' : ArrVals := { vs with tarjan_mark := tmk' }
    nv'.toNat = nv.toNat - 1 ∧ vr.toNat < vs.tarjan_mark.length ∧
    ConeSavedBase F0 F_cur h0 vs0 h vs' cv qi_l savedNv ws0 nv'.toNat sw_n lim := by
  intro nv' vr tmk' vs'
  have hnv1 : nv'.toNat = nv.toNat - 1 := by dsimp only [nv']; bv_omega
  have hcv_le := hb.dense.cur_vars_le
  have hmv_ub := (kittenMaxVars_bounds hmin).2.1
  have htm_len := cone_len_tmk hsb.hlen
  have hfwd_last := hsb.hcone.fwd nv'.toNat (by omega)
  have hvr_bd : vr.toNat < vs.tarjan_mark.length := by
    rw [htm_len]; exact Nat.lt_of_lt_of_le hfwd_last.1 (by omega)
  have hne_vr : ∀ i < nv'.toNat, (vs.work_stk1[i]?.getD 0#32).toNat ≠ vr.toNat :=
    fun i hi heq => by
      have hti := (hsb.hcone.fwd i (by omega)).2; rw [heq, hfwd_last.2] at hti
      have htn := congrArg BitVec.toNat hti
      have hnv_le := hsb.hcone.nv_le_maxV
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : nv'.toNat + 1 < 2 ^ 32)] at htn; omega
  have hvr_ne_cv : vr.toNat ≠ cv.toNat := fun heq =>
    hne_vr qi_l.toNat (by omega) (hsb.hwk.trans heq.symm)
  have hlen' : ArrLensOk h0 sweepConeArrs vs' := by
    have heq : vs' = vs.set .tarjan_mark tmk' := rfl
    rw [heq]
    exact arrLensOk_set hsb.hlen .tarjan_mark tmk' ((List.length_set).trans htm_len)
  have hro' : ConeRoEq vs0 vs' :=
    ⟨hsb.hro.1, hsb.hro.2.1, hsb.hro.2.2.1, hsb.hro.2.2.2.1, fun a ha => by
      have h1 : vs' a = vs a := by
        cases a <;> first | exact absurd (by decide : _ ∈ sweepConeArrs) ha | rfl
      rw [h1]; exact hsb.hro.2.2.2.2 a ha⟩
  have hdense' : SweepDenseInvW F0 F_cur h vs' :=
    sweepDenseInvW_congr hsb.hcone.hdense rfl rfl rfl rfl hsb.hcone.hdense.cur_level_zero rfl
      hsb.hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsb.hcone.hdense.lit_marks_clear
  have hcone' : ConeInv F0 F_cur h0 vs0 h vs' nv'.toNat lim :=
    { hsb.hcone with
      hdense := hdense'
      nv_ge1 := by rw [hnv1]; omega
      nv_le_maxV := by rw [hnv1]; have := hsb.hcone.nv_le_maxV; omega
      nv_le_mvA := by rw [hnv1]; have := hsb.hcone.nv_le_mvA; omega
      nv_le_cv := by rw [hnv1]; have := hsb.hcone.nv_le_cv; omega
      kimp_ok := fun i hi => hsb.hcone.kimp_ok i (by omega)
      kimp_live := fun hlf => by
        obtain ⟨hcnt, hsurj⟩ := hsb.hcone.kimp_live hlf
        have hlast_ff := hsb.hkimp_new hlf nv'.toNat (by omega) (by omega)
        have hnv_eq : nv.toNat = nv'.toNat + 1 := by omega
        refine ⟨?_, fun ki hki => ?_⟩
        · rw [hcnt, hnv_eq, List.range_succ, List.countP_append, List.countP_singleton]
          dsimp only [vs']
          have hbf : (vs.scratch_buf[1280 + nv'.toNat]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) =
              false := by rw [hlast_ff]; rfl
          rw [hbf]; simp
        · obtain ⟨i, hi, heq⟩ := hsurj ki hki
          have hne_last : i ≠ nv'.toNat := fun he => by
            subst he; rw [hlast_ff] at heq
            have htn := congrArg BitVec.toNat heq
            have hnimp_le := hsb.hcone.nimp_le_maxV
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ki < 2 ^ 32)] at htn
            omega
          exact ⟨i, by omega, heq⟩
      fwd := fun i hi => by
        dsimp only [vs', tmk']
        have hti := hsb.hcone.fwd i (by omega)
        rw [List.getElem?_set_ne (Ne.symm (hne_vr i hi))]; exact hti
      rev := fun v hv => by
        dsimp only [vs', tmk']
        by_cases hvv : v = vr.toNat
        · subst hvv; left; rw [List.getElem?_set_self hvr_bd, Option.getD_some]
        · rw [List.getElem?_set_ne (Ne.symm hvv)]
          rcases hsb.hcone.rev v hv with hz | ⟨i, hi, hwi, hti⟩
          · exact Or.inl hz
          · right
            have hne_i : i ≠ nv'.toNat := fun heq => by subst heq; exact hvv hwi.symm
            exact ⟨i, by omega, hwi, hti⟩ }
  refine ⟨hnv1, hvr_bd, hlen', hro',
    ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, hsb.hgu.hwm_clean, hsb.hgu.hwm_ge⟩,
    ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩, hcone', ?_, hsb.hwk, by omega, hsb.hws,
    fun hlf j hj1 hj2 => hsb.hkimp_new hlf j hj1 (by omega)⟩
  dsimp only [vs', tmk']; rw [List.getElem?_set_ne hvr_ne_cv]; exact hsb.htmk

public theorem cone_addImp_post_step {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {nv : Nat} {gu' scr' xs' : List (BitVec 32)}
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs) (hgu : ConeGuOk h0 vs0 vs)
    (hcone : ConeInv F0 F_cur h0 vs0 h vs nv false)
    (hgu_len' : gu'.length = 64) (hscr_len' : scr'.length = h0.scratch_cap.toNat)
    (hxs_len' : xs'.length = vs.tmp_lits.length)
    (hgu_oth' : ∀ i < 64, i ≠ 5 → i ≠ swpGuHwm → i ≠ swpGuImported → gu'[i]? = vs.glue_used[i]?)
    (hcnt' : (gu'[swpGuImported]?.getD 0#32).toNat =
      (List.range nv).countP (fun i => scr'[1280 + i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32))
    (hsurj' : ∀ ki < (gu'[swpGuImported]?.getD 0#32).toNat,
      ∃ i < nv, scr'[1280 + i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 ki)
    (hknv' : (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf).nv)
    (hkimp' : ∀ i < nv,
      let ki := scr'[1280 + i]?.getD 0xFFFFFFFF#32
      ki = 0xFFFFFFFF#32 ∨
        (ki.toNat < (gu'[swpGuImported]?.getD 0#32).toNat ∧
         scr'[1280 + kittenMaxVars h0.scratch_cap.toNat + ki.toNat]? = vs.work_stk1[i]?))
    (hkext_lt' : ∀ ki < (gu'[swpGuImported]?.getD 0#32).toNat,
      (scr'[1280 + kittenMaxVars h0.scratch_cap.toNat + ki]?.getD 0#32).toNat < h0.cur_vars.toNat)
    (hkext_nd' : ∀ a < (gu'[swpGuImported]?.getD 0#32).toNat,
      ∀ b < (gu'[swpGuImported]?.getD 0#32).toNat, a ≠ b →
      scr'[1280 + kittenMaxVars h0.scratch_cap.toNat + a]? ≠
        scr'[1280 + kittenMaxVars h0.scratch_cap.toNat + b]?)
    (hkpost :
      let L := kittenLayoutOfCap h0.scratch_cap.toNat
      let ks' := kittenStateOfScratch L scr'
      let n_imp' := (gu'[swpGuImported]?.getD 0#32).toNat
      KittenInv L (ConeModelSet F_cur (sweepKExt L scr') n_imp') ks' ∧
      KittenTrailSynced ks' ∧ ks'.lvl = 0#32 ∧ ks'.nassump = 0#32 ∧
      KittenLitsBounded n_imp' ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * n_imp') ∧
      KittenHwmClean L (gu'[swpGuHwm]?.getD 0#32) ks' ∧
      (gu'[swpGuHwm]? = some 0xFFFFFFFF#32 ∨ n_imp' ≤ (gu'[swpGuHwm]?.getD 0#32).toNat)) :
    let vs' : ArrVals := ((vs.set .glue_used gu').set .scratch_buf scr').set .tmp_lits xs'
    ArrLensOk h0 sweepConeArrs vs' ∧ ConeRoEq vs0 vs' ∧ ConeGuOk h0 vs0 vs' ∧
    ConeInv F0 F_cur h0 vs0 h vs' nv false := by
  intro vs'
  have hnimp_le_nv : (gu'[swpGuImported]?.getD 0#32).toNat ≤ nv := by
    rw [hcnt']
    have := List.countP_le_length
      (p := fun i => scr'[1280 + i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) (l := List.range nv)
    rwa [List.length_range] at this
  have hlen' : ArrLensOk h0 sweepConeArrs vs' :=
    arrLensOk_set (arrLensOk_set (arrLensOk_set hlen .glue_used gu' hgu_len')
      .scratch_buf scr' hscr_len')
      .tmp_lits xs' (hxs_len'.trans (cone_len_tmp hlen))
  have hro' : ConeRoEq vs0 vs' :=
    coneRoEq_set (coneRoEq_set (coneRoEq_set hro .glue_used (by decide)
      ⟨by decide, by decide, by decide, by decide⟩ gu') .scratch_buf (by decide)
      ⟨by decide, by decide, by decide, by decide⟩ scr') .tmp_lits (by decide)
      ⟨by decide, by decide, by decide, by decide⟩ xs'
  have hgu' : ConeGuOk h0 vs0 vs' :=
    ⟨hgu_len', fun i hi h0' h1 h2 h3 h4 h5 h33 h35 =>
      (hgu_oth' i hi h5 h33 h35).trans (hgu.gu_other i hi h0' h1 h2 h3 h4 h5 h33 h35),
     hkpost.2.2.2.2.2.2.1, hkpost.2.2.2.2.2.2.2⟩
  have hdense' : SweepDenseInvW F0 F_cur h vs' :=
    sweepDenseInvW_congr hcone.hdense rfl rfl rfl rfl hcone.hdense.cur_level_zero rfl
      hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hcone.hdense.lit_marks_clear
  refine ⟨hlen', hro', hgu', ?_⟩
  exact
    { hhdr := hcone.hhdr, hdense := hdense', hrefs := hcone.hrefs,
      nv_ge1 := hcone.nv_ge1, nv_le_maxV := hcone.nv_le_maxV, nv_le_mvA := hcone.nv_le_mvA,
      nv_le_cv := hcone.nv_le_cv,
      nimp_le_maxV := Nat.le_trans hnimp_le_nv hcone.nv_le_maxV,
      nimp_le_mvA := Nat.le_trans hnimp_le_nv hcone.nv_le_mvA,
      nimp_le_cv := Nat.le_trans hnimp_le_nv hcone.nv_le_cv,
      scr_len := hscr_len', k_inv := hkpost.1, k_sync := hkpost.2.1,
      k_nv := hknv'.trans hcone.k_nv,
      k_lvl := hkpost.2.2.1, k_na := hkpost.2.2.2.1, k_bdd := hkpost.2.2.2.2.1,
      k_trl_bdd := hkpost.2.2.2.2.2.1, kimp_ok := hkimp', kext_lt := hkext_lt',
      kext_nodup := hkext_nd', kimp_live := fun _ => ⟨hcnt', hsurj'⟩,
      fwd := hcone.fwd, rev := hcone.rev }

/-! ## 6. Exit Shrink Lemmas (`n_imp = 0` and `n_imp > 0`) & `SweepConeOk` / `SweepHwmOk` -/

public theorem cone_trl_end_le_nimp {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {nv : Nat} {lim : Bool}
    (hc : ConeInv F0 F_cur h0 vs0 h vs nv lim) :
    (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf).trl_end.toNat ≤
      (vs.glue_used[swpGuImported]?.getD 0#32).toNat := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hc.k_inv.shapes.trl_len]
    exact Nat.le_trans hc.k_inv.assign.trl_end_le hc.k_inv.clauses.nv_le
  have hlt_map : ∀ v ∈ (kittenTrailLits ks).map (· / 2),
      v < (vs.glue_used[swpGuImported]?.getD 0#32).toNat := fun v hv => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    exact Nat.div_lt_of_lt_mul (hc.k_trl_bdd l hl)
  have hle := cone_nodup_subset_length hc.k_inv.assign.trl_nodup hlt_map
  simp only [kittenTrailLits, List.length_map, List.length_take] at hle
  dsimp only [ks, L] at htrl_len
  omega

public theorem cone_exit_shrink_nv0 {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {nv : Nat} {lim : Bool}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hgu : ConeGuOk h0 vs0 vs)
    (hc : ConeInv F0 F_cur h0 vs0 h vs nv lim)
    (hn0 : vs.glue_used[swpGuImported]?.getD 0#32 = 0#32) :
    let L := kittenLayoutOfCap h0.scratch_cap.toNat
    let scr1 := (((((vs.scratch_buf.set (L.k6Base + 0) 0#32).set (L.k6Base + 5) 0#32).set
      (L.k6Base + 7) 0xFFFFFFFF#32).set (L.k6Base + 8) 0xFFFFFFFF#32).set
      (L.k6Base + 9) 0xFFFFFFFF#32).set (L.k6Base + 10) 0#32
    let vs' := vs.set .scratch_buf scr1
    (kittenStateOfScratch L vs.scratch_buf).trl_end = 0#32 ∧
    ArrLensOk h0 sweepConeArrs vs' ∧
    SweepConeOk F_cur h vs' nv ∧ SweepHwmOk h vs'.glue_used vs'.scratch_buf := by
  intro L scr1 vs'
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h0.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hsl : vs.scratch_buf.length = L.scrLen := hc.scr_len.trans hL_scr.symm
  obtain ⟨hscr1_len, hks1_eq⟩ := cone_scr_shrink_exit0 hL hsl
  have hn0_nat : (vs.glue_used[swpGuImported]?.getD 0#32).toNat = 0 := by rw [hn0]; rfl
  obtain ⟨hte0, hinv', _, hnv'⟩ := cone_shrink_nv0_preserves_inv hc.k_inv hc.k_sync hc.k_na
    (hn0_nat ▸ hc.k_bdd) (fun l hl => by have := hc.k_trl_bdd l hl; rw [hn0_nat] at this; omega)
  have hpre_eq : ∀ i < L.k6Base, scr1[i]? = vs.scratch_buf[i]? := fun i hi => by
    dsimp only [scr1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hkb_le : L.k6Base ≤ vs.scratch_buf.length := by
    rw [hsl]; unfold KittenLayout.scrLen; omega
  have hkext_eq : sweepKExt L scr1 = sweepKExt L vs.scratch_buf :=
    sweepKExt_eq_of_prefix hkb_le (hscr1_len ▸ hkb_le) hpre_eq
  have hhwm_clean' : KittenHwmClean L (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch L scr1) := by
    rw [hks1_eq]
    rcases hgu.hwm_clean with hff | ⟨h1, h2, h3, h4, hcl⟩
    · exact Or.inl hff
    · exact Or.inr ⟨h1, h2, h3, h4, hcl⟩
  have hhwm' : SweepHwmOk h vs'.glue_used vs'.scratch_buf := by
    unfold SweepHwmOk; dsimp only [vs', ArrVals.set]; rw [hc.hhdr.scratch_cap]
    exact ⟨hhwm_clean', by rw [hks1_eq, hnv']; exact Or.inr (Nat.zero_le _)⟩
  have hcone_ok : SweepConeOk F_cur h vs' nv := by
    have hsc := hc.hhdr.scratch_cap; have hcv := hc.hhdr.cur_vars
    refine
      { nv_pos := hc.nv_ge1
        nv_le_maxV := by rw [hsc]; exact hc.nv_le_maxV
        nv_le_cv := by rw [hcv]; exact hc.nv_le_cv
        ks_nv_le_cv := by
          dsimp only [vs', ArrVals.set]; rw [hsc, hcv]
          change (kittenStateOfScratch L scr1).nv.toNat ≤ _
          rw [hks1_eq, hnv']; exact Nat.zero_le _
        cone_lt := fun i hi => by dsimp only [vs', ArrVals.set]; rw [hcv]; exact (hc.fwd i hi).1
        cone_nodup := by dsimp only [vs', ArrVals.set]; exact hc.cone_nodup hb hlen
        kimp_ok := fun i hi => by
          dsimp only [vs', ArrVals.set]; rw [hsc]
          change (let ki := scr1[1280 + i]?.getD 0xFFFFFFFF#32; _)
          have hkb : L.k6Base = 1280 + 2 * kittenMaxVars h0.scratch_cap.toNat := rfl
          rw [hpre_eq (1280 + i) (by have := hc.nv_le_maxV; omega)]
          rcases hc.kimp_ok i hi with hff | ⟨hlt, _⟩
          · exact Or.inl hff
          · rw [hn0_nat] at hlt; omega
        kext_lt := fun ki hki => by
          dsimp only [vs', ArrVals.set] at hki ⊢
          rw [hsc] at hki; change ki < (kittenStateOfScratch L scr1).nv.toNat at hki
          rw [hks1_eq, hnv'] at hki; simp at hki
        kext_nodup := fun a ha => by
          dsimp only [vs', ArrVals.set] at ha ⊢
          rw [hsc] at ha; change a < (kittenStateOfScratch L scr1).nv.toNat at ha
          rw [hks1_eq, hnv'] at ha; simp at ha
        scr_ge := by rw [hsc]; exact hmin
        inv := by
          dsimp only [vs', ArrVals.set]; rw [hsc]
          change KittenInv L (ConeModelSet F_cur (sweepKExt L scr1)
            (kittenStateOfScratch L scr1).nv.toNat) (kittenStateOfScratch L scr1)
          rw [hkext_eq, hks1_eq, hnv', show (0#32 : BitVec 32).toNat = 0 from rfl]
          simpa only [hn0_nat] using hinv' }
  exact ⟨hte0,
    arrLensOk_set hlen .scratch_buf scr1 (by
      dsimp only [expectedArrLen]; exact hscr1_len.trans (cone_len_scr hlen)),
    hcone_ok, hhwm'⟩

public theorem cone_exit_shrink_nv_pos {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {nv : Nat} {lim : Bool}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hgu : ConeGuOk h0 vs0 vs)
    (hc : ConeInv F0 F_cur h0 vs0 h vs nv lim)
    (hn_pos : 1 ≤ (vs.glue_used[swpGuImported]?.getD 0#32).toNat) :
    let L := kittenLayoutOfCap h0.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let n_imp := vs.glue_used[swpGuImported]?.getD 0#32
    let E := kittenSubOf L ks.max_v.toNat
    let scr1 := ((((vs.scratch_buf.set (L.k6Base + 0) n_imp).set
      (L.k6Base + 5) (n_imp - ks.trl_end)).set (L.k6Base + 8) (n_imp - 1#32)).set
      (L.k6Base + 9) (n_imp - 1#32)).set (L.k6Base + 10) n_imp
    let scr2 := scr1.set (L.k6Base + E.oQNext + (n_imp.toNat - 1)) 0xFFFFFFFF#32
    let vs' := vs.set .scratch_buf scr2
    L.k6Base + E.oQNext + (n_imp.toNat - 1) < vs.scratch_buf.length ∧
    ArrLensOk h0 sweepConeArrs vs' ∧
    SweepConeOk F_cur h vs' nv ∧ SweepHwmOk h vs'.glue_used vs'.scratch_buf := by
  intro L ks n_imp E scr1 scr2 vs'
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h0.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hsl : vs.scratch_buf.length = L.scrLen := hc.scr_len.trans hL_scr.symm
  have hmvA_le := (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).2
  have hmv_ub := (kittenMaxVars_bounds hmin).2.1
  have hmvA_nat : (BitVec.ofNat 32 (sweepConeMvAlloc h0 vs0)).toNat = sweepConeMvAlloc h0 vs0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_le_knv : n_imp.toNat ≤ ks.nv.toNat := by
    rw [hc.k_nv, hmvA_nat]; exact hc.nimp_le_mvA
  obtain ⟨hqn_lt, hscr2_len, hks2_eq⟩ :=
    cone_scr_shrink_exit hL hsl ⟨_, hc.k_inv⟩ hn_pos hn_le_knv
  obtain ⟨hinv', _, hnv'⟩ := cone_shrink_nv_preserves_inv hc.k_inv hc.k_sync hn_pos
    (hmvA_nat.symm ▸ hc.nimp_le_mvA) (by rw [hmvA_nat]; exact hmvA_le)
    hc.k_nv hc.k_lvl hc.k_na hc.k_bdd hc.k_trl_bdd
  have hqn_ge : L.k6Base ≤ L.k6Base + E.oQNext + (n_imp.toNat - 1) := by omega
  have hpre_eq : ∀ i < L.k6Base, scr2[i]? = vs.scratch_buf[i]? := fun i hi => by
    dsimp only [scr2, scr1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hkb_le : L.k6Base ≤ vs.scratch_buf.length := by
    rw [hsl]; unfold KittenLayout.scrLen; omega
  have hkext_eq : sweepKExt L scr2 = sweepKExt L vs.scratch_buf :=
    sweepKExt_eq_of_prefix hkb_le (hscr2_len ▸ hkb_le) hpre_eq
  have hhwm_clean' : KittenHwmClean L (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch L scr2) := by
    rw [hks2_eq]
    rcases hgu.hwm_ge with hff | hle_hwm
    · left; rw [hff]; rfl
    · rcases hgu.hwm_clean with hff | ⟨h1, h2, h3, h4, hcl⟩
      · exact Or.inl hff
      · refine Or.inr ⟨h1, h2, h3, h4, fun v hv1 hv2 => ?_⟩
        have hne_q : n_imp.toNat - 1 ≠ v := by dsimp only [n_imp] at hn_pos ⊢; omega
        have h0v := hcl v hv1 hv2
        simpa only [List.getElem?_set_ne hne_q] using h0v
  have hhwm' : SweepHwmOk h vs'.glue_used vs'.scratch_buf := by
    unfold SweepHwmOk; dsimp only [vs', ArrVals.set]; rw [hc.hhdr.scratch_cap]
    exact ⟨hhwm_clean', by rw [hks2_eq, hnv']; exact hgu.hwm_ge⟩
  have hcone_ok : SweepConeOk F_cur h vs' nv := by
    have hsc := hc.hhdr.scratch_cap; have hcv := hc.hhdr.cur_vars
    refine
      { nv_pos := hc.nv_ge1
        nv_le_maxV := by rw [hsc]; exact hc.nv_le_maxV
        nv_le_cv := by rw [hcv]; exact hc.nv_le_cv
        ks_nv_le_cv := by
          dsimp only [vs', ArrVals.set]; rw [hsc, hcv]
          change (kittenStateOfScratch L scr2).nv.toNat ≤ _
          rw [hks2_eq, hnv']; exact hc.nimp_le_cv
        cone_lt := fun i hi => by dsimp only [vs', ArrVals.set]; rw [hcv]; exact (hc.fwd i hi).1
        cone_nodup := by dsimp only [vs', ArrVals.set]; exact hc.cone_nodup hb hlen
        kimp_ok := fun i hi => by
          dsimp only [vs', ArrVals.set]; rw [hsc]
          change (let ki := scr2[1280 + i]?.getD 0xFFFFFFFF#32; _)
          have hkb : L.k6Base = 1280 + 2 * kittenMaxVars h0.scratch_cap.toNat := rfl
          rw [hpre_eq (1280 + i) (by have := hc.nv_le_maxV; omega),
            hks2_eq, hnv']
          rcases hc.kimp_ok i hi with hff | ⟨hlt, heq⟩
          · exact Or.inl hff
          · refine Or.inr ⟨hlt, ?_⟩
            rw [hpre_eq _ (by have := hc.nimp_le_maxV; omega)]
            exact heq
        kext_lt := fun ki hki => by
          dsimp only [vs', ArrVals.set] at hki ⊢
          rw [hsc] at hki; change ki < (kittenStateOfScratch L scr2).nv.toNat at hki
          rw [hks2_eq, hnv'] at hki
          rw [hsc, hcv]
          have hkb : L.k6Base = 1280 + 2 * kittenMaxVars h0.scratch_cap.toNat := rfl
          rw [hpre_eq _ (by have := hc.nimp_le_maxV; omega)]
          exact hc.kext_lt ki hki
        kext_nodup := fun a ha b hb' hab => by
          dsimp only [vs', ArrVals.set] at ha hb' ⊢
          rw [hsc] at ha hb'
          change a < (kittenStateOfScratch L scr2).nv.toNat at ha
          change b < (kittenStateOfScratch L scr2).nv.toNat at hb'
          rw [hks2_eq, hnv'] at ha hb'; rw [hsc]
          have hkb : L.k6Base = 1280 + 2 * kittenMaxVars h0.scratch_cap.toNat := rfl
          rw [hpre_eq _ (by have := hc.nimp_le_maxV; omega),
            hpre_eq _ (by have := hc.nimp_le_maxV; omega)]
          exact hc.kext_nodup a ha b hb' hab
        scr_ge := by rw [hsc]; exact hmin
        inv := by
          dsimp only [vs', ArrVals.set]; rw [hsc]
          change KittenInv L (ConeModelSet F_cur (sweepKExt L scr2)
            (kittenStateOfScratch L scr2).nv.toNat) (kittenStateOfScratch L scr2)
          rw [hkext_eq, hks2_eq, hnv']; exact hinv' }
  exact ⟨hqn_lt,
    arrLensOk_set hlen .scratch_buf scr2 (by
      dsimp only [expectedArrLen]; exact hscr2_len.trans (cone_len_scr hlen)),
    hcone_ok, hhwm'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
