/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Logic.FrameCalc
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

open Std Std.Internal.Sat Std.ExtHashMap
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
    (ag : BitVec 64) : ConeHdrState h0 (h.set_arena_garbage ag) :=
  ⟨by rw [hh.eq]; rfl⟩

public theorem ConeHdrState.set_num_irred {h0 h : FullHdr} (hh : ConeHdrState h0 h)
    (ni : BitVec 64) : ConeHdrState h0 (h.set_num_irred ni) :=
  ⟨by rw [hh.eq]; rfl⟩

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
  simp only [sweepConeArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm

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
  rw [h1]; simp only [sweepAddImportedArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm

/-! ## 2. V2 Cone Invariants (`ConeSwRefsOk`, `ConeGuOk`, `ConeInv`, `ConeBase`, `ConeSavedBase`) -/

/-- Every recorded `PH_SWEPT` clause ref in `shrink_stk[0 ..< sw_n)` is a valid arena ref. -/
public structure ConeSwRefsOk (h0 : FullHdr) (vs0 vs : ArrVals) (sw_n : BitVec 64) : Prop where
  le_max : sw_n.toNat ≤ h0.max_vars.toNat
  mem_refs : ∀ i < sw_n.toNat,
    (vs.shrink_stk[i]?.getD 0#32).toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat

private theorem coneSwRefsOk_zero (h0 : FullHdr) (vs0 vs : ArrVals) :
    ConeSwRefsOk h0 vs0 vs 0#64 :=
  ⟨Nat.zero_le _, fun _ hi => by simp at hi⟩

public theorem coneSwRefsOk_push {h0 : FullHdr} {vs0 vs : ArrVals} {sw_n : BitVec 64}
    {cr : BitVec 32} (_hb : SweepHdrBounds h0) (hlen : ArrLensOk h0 sweepConeArrs vs)
    (hsw : ConeSwRefsOk h0 vs0 vs sw_n) (hlt : sw_n.toNat < h0.max_vars.toNat)
    (hcr : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) :
    (sw_n + 1#64).toNat = sw_n.toNat + 1 ∧
    ConeSwRefsOk h0 vs0 (vs.set .shrink_stk (vs.shrink_stk.set sw_n.toNat cr)) (sw_n + 1#64) := by
  have h1 : (sw_n + 1#64).toNat = sw_n.toNat + 1 := sweep_bv64_add1_of_lt hlt
  have hsl := cone_len_shrk hlen
  refine ⟨h1, h1 ▸ hlt, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (h1 ▸ hi) with hlt_i | rfl
  · dsimp only [ArrVals.set]; rw [List.getElem?_set_ne (Nat.ne_of_gt hlt_i)]
    exact hsw.mem_refs i hlt_i
  · dsimp only [ArrVals.set]; rw [List.getElem?_set_self (hsl.symm ▸ hlt), Option.getD_some]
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
@[expose] public noncomputable def sweepConeNextPow2 (cap lim cur : Nat) : Nat :=
  if h : 0 < cur ∧ cur < cap ∧ cur < lim then
    sweepConeNextPow2 cap lim (cur * 2)
  else if lim < cur then lim else cur
termination_by lim - cur
decreasing_by exact Nat.sub_lt_sub_left h.2.2 (Nat.mul_two cur ▸ Nat.lt_add_of_pos_right h.1)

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

private theorem sweepConeNextPow2_bounds (cap lim cur : Nat) (hpos : 0 < cur) (hle : cur ≤ lim) :
    cur ≤ sweepConeNextPow2 cap lim cur ∧ sweepConeNextPow2 cap lim cur ≤ lim := by
  fun_induction sweepConeNextPow2 cap lim cur with
  | case1 cur h ih =>
    by_cases h2 : cur * 2 ≤ lim
    · have ⟨h1, h2'⟩ := ih (Nat.mul_pos h.1 Nat.zero_lt_two) h2
      exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right cur Nat.zero_lt_two) h1, h2'⟩
    · unfold sweepConeNextPow2
      have hnot : ¬ (0 < cur * 2 ∧ cur * 2 < cap ∧ cur * 2 < lim) :=
        fun hc => h2 (Nat.le_of_lt hc.2.2)
      simp only [hnot, ↓reduceDIte, Nat.lt_of_not_le h2, ↓reduceIte]
      exact ⟨hle, Nat.le_refl _⟩
  | case2 cur _ _ => exact ⟨hle, Nat.le_refl _⟩
  | case3 cur _ _ => exact ⟨Nat.le_refl _, hle⟩

/-- Pure right-sized Kitten variable allocation `mv_alloc` computed by `kissat_sweep_add_cone`. -/
@[expose] public noncomputable def sweepConeMvAlloc (h0 : FullHdr) (vs0 : ArrVals) : Nat :=
  let mv := kittenMaxVars h0.scratch_cap.toNat
  let comp := min (vs0.glue_used[swpGuCompleted]?.getD 0#32).toNat 5
  let vlim := 256 * 2 ^ comp
  let cv_cap := min h0.cur_vars.toNat mv
  let cone_cap := min (vlim + 64) cv_cap
  sweepConeNextPow2 cone_cap mv 256

public theorem sweepConeMvAlloc_bounds {h0 : FullHdr} {vs0 : ArrVals}
    (hmin : kittenMinScr ≤ h0.scratch_cap.toNat) :
    256 ≤ sweepConeMvAlloc h0 vs0 ∧
      sweepConeMvAlloc h0 vs0 ≤ kittenMaxVars h0.scratch_cap.toNat :=
  sweepConeNextPow2_bounds _ _ 256 (by decide)
    (Nat.le_trans (by decide) (kittenMaxVars_bounds hmin).1)

private theorem cb_ofNat32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have h1 := congrArg BitVec.toNat h
  rwa [bv32_ofNat_toNat ha, bv32_ofNat_toNat hb] at h1

private theorem cb_ofNat32_succ_inj {i j : Nat} (hi : i < 2 ^ 31) (hj : j < 2 ^ 31)
    (h : BitVec.ofNat 32 (i + 1) = BitVec.ofNat 32 (j + 1)) : i = j :=
  Nat.succ.inj (cb_ofNat32_inj (Nat.lt_trans (Nat.succ_lt_succ hi) (by decide))
    (Nat.lt_trans (Nat.succ_lt_succ hj) (by decide)) h)

private theorem cb_ofNat32_succ_ne_zero {i : Nat} (hi : i < 2 ^ 31) :
    BitVec.ofNat 32 (i + 1) ≠ 0#32 := fun h =>
  Nat.succ_ne_zero i (cb_ofNat32_inj (Nat.lt_trans (Nat.succ_lt_succ hi) (by decide))
    (by decide) h)

private theorem cb_ofNat32_ne_ff {x : Nat} (hx : x < 2 ^ 31) :
    BitVec.ofNat 32 x ≠ 0xFFFFFFFF#32 := fun h =>
  Nat.ne_of_lt (Nat.lt_trans hx (by decide))
    (bv32_ofNat_toNat (Nat.lt_trans hx (by decide)) ▸ congrArg BitVec.toNat h)

private theorem cb_lt31_cv {x : Nat} {h0 : FullHdr} (hb : SweepHdrBounds h0)
    (hx : x < h0.cur_vars.toNat) : x < 2 ^ 31 :=
  sweep_lt31_of_db (Nat.lt_of_lt_of_le hx hb.dense.cur_vars_le) hb.dense.max_vars_lt

private theorem cb_maxV_lt31 {cap : Nat} (hmin : kittenMinScr ≤ cap) :
    kittenMaxVars cap < 2 ^ 31 :=
  Nat.lt_of_le_of_lt (kittenMaxVars_bounds hmin).2.1 (by decide)

private theorem cb_bv32_add1 {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x + 1#32).toNat = x.toNat + 1 ∧ x + 1#32 = BitVec.ofNat 32 (x.toNat + 1) := by
  have hlt : x.toNat + 1 < 2 ^ 32 := Nat.lt_trans (Nat.succ_lt_succ hx) (by decide)
  have h1 := Common.bv32_add1_toNat hlt
  exact ⟨h1, BitVec.eq_of_toNat_eq (h1.trans (bv32_ofNat_toNat hlt).symm)⟩

private theorem cb_k6_ne_lt {b c i : Nat} (hi : i < b) : b + c ≠ i :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right b c))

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
    (_hlen : ArrLensOk h0 sweepConeArrs vs) (hc : ConeInv F0 F_cur h0 vs0 h vs nv lim) :
    ∀ i < nv, ∀ j < nv, i ≠ j → vs.work_stk1[i]? ≠ vs.work_stk1[j]? := by
  intro i hi j hj hij heq
  have h1 := (hc.fwd i hi).2
  rw [show vs.work_stk1[i]?.getD 0#32 = vs.work_stk1[j]?.getD 0#32 by rw [heq]] at h1
  exact hij (cb_ofNat32_succ_inj (cb_lt31_cv hb (Nat.lt_of_lt_of_le hi hc.nv_le_cv))
    (cb_lt31_cv hb (Nat.lt_of_lt_of_le hj hc.nv_le_cv)) (h1.symm.trans (hc.fwd j hj).2))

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
   fun _ _ => rfl, fun _ _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩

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

private theorem cone_scr_set_kimp {L : KittenLayout} {scr : List (BitVec 32)}
    (_hL : L.Valid) (hsl : scr.length = L.scrLen) {idx : Nat} (hi : idx < L.maxV) (v : BitVec 32) :
    let scr' := scr.set (1280 + idx) v
    1280 + idx < scr.length ∧
    scr'.length = scr.length ∧
    kittenStateOfScratch L scr' = kittenStateOfScratch L scr ∧
    sweepKExt L scr' = sweepKExt L scr ∧
    (∀ ki < L.maxV, scr'[1280 + L.maxV + ki]? = scr[1280 + L.maxV + ki]?) := by
  intro scr'
  have hlt_base : 1280 + idx < L.k6Base := Nat.add_lt_add_left (sweep_lt_2mul hi) 1280
  have hlt : 1280 + idx < scr.length :=
    hsl.symm ▸ Nat.lt_of_lt_of_le hlt_base
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hdrop : scr'.drop L.k6Base = scr.drop L.k6Base :=
    List.ext_getElem (by simp [scr']) fun j _ _ => by
      dsimp only [scr']
      rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne (cb_k6_ne_lt hlt_base).symm]
  have hkext : ∀ ki < L.maxV, scr'[1280 + L.maxV + ki]? = scr[1280 + L.maxV + ki]? :=
    fun ki _ => List.getElem?_set_ne (cb_k6_ne_lt (Nat.add_lt_add_left hi 1280)).symm
  have hsw_ext : sweepKExt L scr' = sweepKExt L scr :=
    List.ext_getElem? fun ki => by
      unfold sweepKExt
      by_cases hki : ki < L.maxV
      · rw [List.getElem?_take_of_lt hki, List.getElem?_take_of_lt hki,
          List.getElem?_drop, List.getElem?_drop, hkext ki hki]
      · rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
          exact Nat.le_trans (List.length_take_le _ _) (Nat.le_of_not_lt hki)
  exact ⟨hlt, List.length_set, by unfold kittenStateOfScratch; rw [hdrop], hsw_ext, hkext⟩

private theorem cb_dense_congr {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs vs' : ArrVals} (hd : SweepDenseInvW F0 F_cur h vs)
    (heq : vs'.values = vs.values ∧ vs'.level = vs.level ∧ vs'.reason = vs.reason ∧
      vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧ vs'.frame_trail = vs.frame_trail ∧
      vs'.arena = vs.arena ∧ vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk ∧
      vs'.lit_mark = vs.lit_mark) : SweepDenseInvW F0 F_cur h vs' :=
  sweepDenseInvW_congr hd rfl rfl rfl rfl hd.cur_level_zero rfl hd.witness.inconsistent_sound
    heq.1 heq.2.1 heq.2.2.1 heq.2.2.2.1 heq.2.2.2.2.1 heq.2.2.2.2.2.1 heq.2.2.2.2.2.2.1
    heq.2.2.2.2.2.2.2.1 heq.2.2.2.2.2.2.2.2.1 (heq.2.2.2.2.2.2.2.2.2 ▸ hd.lit_marks_clear)

public theorem cone_set_tmp_saved {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l savedNv : BitVec 32} {ws0 : List (BitVec 32)}
    {nv : Nat} {sw_n : BitVec 64} {lim : Bool} {tmp' : List (BitVec 32)}
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv sw_n lim)
    (htlen : tmp'.length = vs.tmp_lits.length) :
    ConeSavedBase F0 F_cur h0 vs0 h (vs.set .tmp_lits tmp') cv qi_l savedNv ws0 nv sw_n lim :=
  ⟨arrLensOk_set hsb.hlen .tmp_lits tmp' (htlen.trans (cone_len_tmp hsb.hlen)),
   coneRoEq_set hsb.hro .tmp_lits (by decide) ⟨by decide, by decide, by decide, by decide⟩ tmp',
   ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, hsb.hgu.hwm_clean, hsb.hgu.hwm_ge⟩,
   ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩,
   { hsb.hcone with
     hdense := cb_dense_congr hsb.hcone.hdense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
   hsb.htmk, hsb.hwk, hsb.hsav_le, hsb.hws, hsb.hkimp_new⟩

public theorem cone_set_tmp_base {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l : BitVec 32} {nv : Nat} {sw_n : BitVec 64} {lim : Bool}
    {tmp' : List (BitVec 32)}
    (hb : ConeBase F0 F_cur h0 vs0 h vs cv qi_l nv sw_n lim)
    (htlen : tmp'.length = vs.tmp_lits.length) :
    ConeBase F0 F_cur h0 vs0 h (vs.set .tmp_lits tmp') cv qi_l nv sw_n lim :=
  ⟨arrLensOk_set hb.hlen .tmp_lits tmp' (htlen.trans (cone_len_tmp hb.hlen)),
   coneRoEq_set hb.hro .tmp_lits (by decide) ⟨by decide, by decide, by decide, by decide⟩ tmp',
   ⟨hb.hgu.gu_len, hb.hgu.gu_other, hb.hgu.hwm_clean, hb.hgu.hwm_ge⟩,
   ⟨hb.hsw.le_max, hb.hsw.mem_refs⟩,
   { hb.hcone with
     hdense := cb_dense_congr hb.hcone.hdense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
   hb.htmk, hb.hwk⟩

public theorem cone_set_flags_saved {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l savedNv : BitVec 32} {ws0 : List (BitVec 32)}
    {nv : Nat} {sw_n : BitVec 64} {lim : Bool} {fl' : List (BitVec 32)}
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv sw_n lim)
    (hfl : fl'.length = vs.flags.length) :
    ConeSavedBase F0 F_cur h0 vs0 h (vs.set .flags fl') cv qi_l savedNv ws0 nv sw_n lim :=
  ⟨arrLensOk_set hsb.hlen .flags fl' (hfl.trans (cone_len_fl hsb.hlen)),
   coneRoEq_set hsb.hro .flags (by decide) ⟨by decide, by decide, by decide, by decide⟩ fl',
   ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, hsb.hgu.hwm_clean, hsb.hgu.hwm_ge⟩,
   ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩,
   { hsb.hcone with
     hdense := cb_dense_congr hsb.hcone.hdense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
   hsb.htmk, hsb.hwk, hsb.hsav_le, hsb.hws, hsb.hkimp_new⟩

/-! ## 4. Arena `PH_GARB` & `PH_SWEPT` Transitions -/

private theorem cb_ref_lt_ar {ar : List (BitVec 32)} {al r : Nat}
    (hal : al ≤ ar.length) (hr3 : r + 3 ≤ al) : r < ar.length :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hr3) hal

private theorem cb_ref_ne_add {ar : List (BitVec 32)} {al r cr k : Nat}
    (hr : r ∈ arenaClauseRefs ar al) (hcr : cr ∈ arenaClauseRefs ar al)
    (hr3 : r + 3 ≤ al) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) : cr ≠ r + k := by
  intro heq
  rcases Nat.lt_trichotomy r cr with hlt | rfl | hgt
  · have h3 := Nat.le_trans (arenaNextOff_bounds hr3).1 (arenaScanRefs_disjoint hr hcr hlt)
    exact Nat.not_le_of_gt (Nat.add_lt_add_left (Nat.lt_succ_of_le hk2) r) (heq ▸ h3)
  · exact Nat.ne_of_lt (Nat.lt_add_of_pos_right hk1) heq
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hgt (Nat.le_add_right r k)) heq

private theorem cone_srchOk_of_markGarb {F_cur : List (List Nat)} {cv al cr : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hcr : cr ∈ arenaClauseRefs ar al) :
    let ar' := ar.set cr (arenaHdr ar cr ||| 0x00080000#32)
    arenaLargeSrchOk (arenaClauseRefs ar' al) ar' := by
  intro ar'
  obtain ⟨hrefs, _, _, _, _⟩ := arenaClausesInv_markGarb hal ha hcr
  intro r hr hng; rw [hrefs] at hr
  have hcr_lt := cb_ref_lt_ar hal (ha.refs_wf cr hcr).1
  have hne : r ≠ cr := fun heq => by
    subst heq
    rw [List.getElem?_set_self hcr_lt, Option.getD_some,
      bne_iff_ne.mpr (bv32_or_garb_bits (arenaHdr ar r)).1] at hng
    cases hng
  rw [List.getElem?_set_ne (Ne.symm hne)] at hng
  rw [List.getElem?_set_ne (cb_ref_ne_add hr hcr (ha.refs_wf r hr).1 (by decide) (by decide)),
    List.getElem?_set_ne (cb_ref_ne_add hr hcr (ha.refs_wf r hr).1 (by decide) (by decide))]
  exact hsrch r hr hng

private theorem cb_arena_upd_dense {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h h' : FullHdr}
    {vs0 vs : ArrVals} {cr : BitVec 32} {ar' : List (BitVec 32)}
    (hh : ConeHdrState h0 h) (hh' : ConeHdrState h0 h')
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hdense : SweepDenseInvW F0 F_cur h vs)
    (hrefs : arenaClauseRefs vs.arena h0.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (har'_len : ar'.length = vs.arena.length) (hcr_lt : cr.toNat < vs.arena.length)
    (hrefs1 : arenaClauseRefs ar' h0.arena_len.toNat =
      arenaClauseRefs vs.arena h0.arena_len.toNat)
    (ha1 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat ar')
    (hnd1 : ArenaVarsNodup h0.arena_len.toNat ar')
    (hsrch1 : arenaLargeSrchOk (arenaClauseRefs ar' h0.arena_len.toNat) ar') :
    let vs' := vs.set .arena ar'
    cr.toNat < vs.arena.length ∧ ArrLensOk h0 sweepConeArrs vs' ∧
    arenaClauseRefs vs'.arena h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
    SweepDenseInvW F0 F_cur h' vs' := by
  intro vs'
  have hdm : h.dense_mode ≠ 0#64 := hdense.dense_nz
  have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    simpa only [ModeWatchesInv, hdm, ite_false] using hdense.witness.watches
  have hdw1 : DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      ar' vs.watch_vec vs.watch_stk := by
    refine ⟨by rw [hh'.cur_vars, hh'.wlen, ← hh.cur_vars, ← hh.wlen]; exact hdw0.layout,
      fun l hl => ?_⟩
    rw [hh'.cur_vars, ← hh.cur_vars] at hl
    have hslice := hdw0.slices l hl
    rw [hh'.cur_vars, hh'.arena_len]; rw [hh.cur_vars, hh.arena_len] at hslice
    exact denseWatchSliceOk_mono (CNF.entails_refl _) (Nat.le_refl _)
      (fun r hr => hrefs1.symm ▸ hr) (fun _ _ => rfl) hslice
  have hdm' : h'.dense_mode ≠ 0#64 := by rw [hh'.dense_mode, ← hh.dense_mode]; exact hdm
  have hcore0 := coreWitnessInv_congr hdense.witness (hh'.cur_vars.trans hh.cur_vars.symm)
    (hh'.arena_len.trans hh.arena_len.symm) (hh'.wlen.trans hh.wlen.symm)
    (hh'.dense_mode.trans hh.dense_mode.symm) (hh'.cur_level.trans hh.cur_level.symm)
    (hh'.trail_end.trans hh.trail_end.symm)
    (by rw [hh'.inconsistent, ← hh.inconsistent]; exact hdense.witness.inconsistent_sound)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hrsn_none : ∀ idx < h'.trail_end.toNat,
      vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hidx => by
      have hidx0 : idx < h.trail_end.toNat := by rwa [hh'.trail_end, ← hh.trail_end] at hidx
      have hle := hdense.witness.lvl_le idx hidx0; rw [hdense.cur_level_zero] at hle
      exact hdense.witness.level0_rsn_none idx hidx0 (Nat.eq_zero_of_le_zero hle)
  exact ⟨hcr_lt, arrLensOk_set hlen .arena ar' (har'_len.trans (cone_len_ar hlen)),
    hrefs1.trans hrefs,
    { witness :=
        { hcore0 with
          arena := by dsimp only [vs', ArrVals.set]; rw [hh'.cur_vars, hh'.arena_len]; exact ha1
          watches := by
            dsimp only [vs', ArrVals.set]
            simpa only [ModeWatchesInv, hdm', ite_false] using hdw1
          reason_inv := fun idx hidx hne => absurd (hrsn_none idx hidx) hne
          reason_lit_mem := fun idx hidx hne => absurd (hrsn_none idx hidx) hne
          srch_ok := by dsimp only [vs', ArrVals.set]; rw [hh'.arena_len]; exact hsrch1 }
      cur_level_zero := by rw [hh'.cur_level, ← hh.cur_level]; exact hdense.cur_level_zero
      lit_marks_clear := by rw [hh'.max_vars, ← hh.max_vars]; exact hdense.lit_marks_clear
      arena_nodup := by dsimp only [vs', ArrVals.set]; rw [hh'.arena_len]; exact hnd1
      dense_nz := hdm' }⟩

private theorem cone_mark_garb_dense {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h h' : FullHdr}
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
  have hal_le : h0.arena_len.toNat ≤ vs.arena.length :=
    (cone_len_ar hlen).symm ▸ hb.dense.arena_len_le
  have hcr_cur : cr.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat := hrefs ▸ hcr
  have ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs.arena := by
    rw [← hh.cur_vars, ← hh.arena_len]; exact hdense.witness.arena
  obtain ⟨hrefs1, ha1, hnd1, _, _⟩ := arenaClausesInv_markGarb hal_le ha0 hcr_cur
  exact cb_arena_upd_dense hh hh' hlen hdense hrefs List.length_set
    (cb_ref_lt_ar hal_le (ha0.refs_wf _ hcr_cur).1) hrefs1 ha1
    (hnd1 (hh.arena_len ▸ hdense.arena_nodup))
    (cone_srchOk_of_markGarb hal_le ha0 (hh.arena_len ▸ hdense.witness.srch_ok) hcr_cur)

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
  have hal_le : h0.arena_len.toNat ≤ vs.arena.length :=
    (cone_len_ar hlen).symm ▸ hb.dense.arena_len_le
  have hcr_cur : cr.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat := hrefs ▸ hcr
  have ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs.arena := by
    rw [← hh.cur_vars, ← hh.arena_len]; exact hdense.witness.arena
  have hbits := cone_bv32_swept_bits (arenaHdr vs.arena cr.toNat)
  have hgb : (nhdr &&& 0x00080000#32) = (arenaHdr vs.arena cr.toNat &&& 0x00080000#32) := by
    cases setBit <;> first | exact hbits.2.2.1 | exact hbits.1
  have hsh : (nhdr &&& 0x00800000#32) = (arenaHdr vs.arena cr.toNat &&& 0x00800000#32) := by
    cases setBit <;> first | exact hbits.2.2.2 | exact hbits.2.1
  obtain ⟨ha1, hrefs1, hper⟩ := arenaClausesInv_update_hdr_pres hal_le ha0 hcr_cur hgb hsh
  have hnd1 := arenaVarsNodup_update_hdr_pres hal_le ha0 (hh.arena_len ▸ hdense.arena_nodup)
    hcr_cur hgb hsh
  have hsrch1 : arenaLargeSrchOk (arenaClauseRefs ar' h0.arena_len.toNat) ar' := fun r hr hng => by
    rw [hrefs1] at hr
    have hng0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      have hg := (hper r hr).1; unfold arenaClauseGarb arenaHdr at hg; rwa [← hg]
    rw [List.getElem?_set_ne (cb_ref_ne_add hr hcr_cur (ha0.refs_wf r hr).1
      (by decide) (by decide)),
      List.getElem?_set_ne (cb_ref_ne_add hr hcr_cur (ha0.refs_wf r hr).1 (by decide) (by decide))]
    exact (hh.arena_len ▸ hdense.witness.srch_ok) r hr hng0
  exact cb_arena_upd_dense hh hh hlen hdense hrefs List.length_set
    (cb_ref_lt_ar hal_le (ha0.refs_wf _ hcr_cur).1) hrefs1 ha1 hnd1 hsrch1

/-! ## 5. Init, Push, Pop, Add-Imported-Clause, & Exit Transitions -/

private theorem cb_1280_ne {a b : Nat} (h : b < a) : 1280 + a ≠ 1280 + b := fun he =>
  Nat.ne_of_lt h (Nat.add_left_cancel he).symm

private theorem cb_ro_set {vs0 vs : ArrVals} (h : ConeRoEq vs0 vs) (t : ArrayFieldTag)
    (xs : List (Val t.elemTy))
    (ht : t ∈ sweepConeArrs ∧ t ≠ .values ∧ t ≠ .watch_vec ∧ t ≠ .watch_stk ∧ t ≠ .repr) :
    ConeRoEq vs0 (vs.set t xs) :=
  coneRoEq_set h t ht.1 ht.2 xs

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
  have hmv_pos : 0 < kittenMaxVars h0.scratch_cap.toNat :=
    Nat.lt_of_lt_of_le (by decide) (kittenMaxVars_bounds hmin).1
  have hscr1_L : scr1.length = L.scrLen := hinit.scr_len.trans hL_scr.symm
  obtain ⟨h25, hscr2a_len, hks2a⟩ := cone_scr_set_25 hL hscr1_L 0#32
  obtain ⟨h1280, hscr2_len, hks2b, _, _⟩ :=
    cone_scr_set_kimp hL (hscr2a_len.trans hscr1_L) (idx := 0) hmv_pos 0xFFFFFFFF#32
  have hks2 : kittenStateOfScratch L scr2 =
      { kittenStateOfScratch L scr1 with
        hdrTail := (kittenStateOfScratch L scr1).hdrTail.set 0 0#32 } := hks2b.trans hks2a
  have hgu2_35 : (gu2[swpGuImported]?.getD 0#32).toNat = 0 := by
    unfold swpGuImported gu2; rw [List.getElem?_set_self (by rw [hinit.gu_len]; decide)]; rfl
  have hinv2 : KittenInv L (ConeModelSet F_cur (sweepKExt L scr2)
      (gu2[swpGuImported]?.getD 0#32).toNat) (kittenStateOfScratch L scr2) := by
    rw [hgu2_35, hks2]; exact kittenInv_set_hdrTail0 0#32 (hinit.inv _)
  have hcl_wf0 : ∀ cid < (kittenStateOfScratch L scr2).nc.toNat, False := fun _ hcid => by
    rw [hks2, hinit.nc_eq] at hcid; exact Nat.not_lt_zero _ hcid
  have htrl_emp : ∀ l ∈ kittenTrailLits (kittenStateOfScratch L scr2), l < 2 * 0 := fun _ hl => by
    unfold kittenTrailLits at hl; rw [hks2, hinit.te_eq] at hl; simp at hl
  have hhwm2 : KittenHwmClean L (gu2[swpGuHwm]?.getD 0#32) (kittenStateOfScratch L scr2) := by
    rw [show gu2[swpGuHwm]? = gu1[swpGuHwm]? from List.getElem?_set_ne (by decide), hks2]
    exact hinit.hwmClean.elim Or.inl fun ⟨h1, h2, h3, h4, hcl⟩ => Or.inr ⟨h1, h2, h3, h4, hcl⟩
  have hgu_ok : ConeGuOk h0 vs0 vs1 :=
    ⟨(List.length_set).trans hinit.gu_len,
     fun i hi h0' h1 h2 h3 _ h5 h33 h35 => by
       dsimp only [vs1, gu2]; unfold swpGuImported at h35
       rw [List.getElem?_set_ne (Ne.symm h35), hinit.gu_other i hi h5 h33,
         hgu0_oth i hi h0' h1 h2 h3],
     hhwm2, Or.inr (by dsimp only [vs1]; rw [hgu2_35]; exact Nat.zero_le _)⟩
  have hrv_mv := Nat.lt_of_lt_of_le hrv hb.dense.cur_vars_le
  have hws0 := cone_len_ws1 hlen0; have htm0 := cone_len_tmk hlen0
  have h0_ws : 0 < vs0.work_stk1.length :=
    hws0.symm ▸ sweep_lt_2mul (Nat.lt_of_le_of_lt (Nat.zero_le _) hrv_mv)
  have hrv_tm : root_v.toNat < vs0.tarjan_mark.length := htm0.symm ▸ sweep_lt_2mul hrv_mv
  have hvs1_eq : vs1 = (((vs0.set .work_stk1 (vs0.work_stk1.set 0 root_v)).set
      .tarjan_mark (vs0.tarjan_mark.set root_v.toNat 1#32)).set .glue_used gu2).set
      .scratch_buf scr2 := rfl
  have hlen1 : ArrLensOk h0 sweepConeArrs vs1 := by
    rw [hvs1_eq]
    exact arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set hlen0
      .work_stk1 _ ((List.length_set).trans hws0))
      .tarjan_mark _ ((List.length_set).trans htm0))
      .glue_used gu2 ((List.length_set).trans hinit.gu_len))
      .scratch_buf scr2 (hscr2_len.trans (hscr2a_len.trans hinit.scr_len))
  have hro1 : ConeRoEq vs0 vs1 := by
    rw [hvs1_eq]
    exact cb_ro_set (cb_ro_set (cb_ro_set (cb_ro_set ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      .work_stk1 _ (by decide)) .tarjan_mark _ (by decide)) .glue_used _ (by decide))
      .scratch_buf _ (by decide)
  refine ⟨h25, hscr2a_len ▸ h1280, hlen1, hro1, hgu_ok, coneSwRefsOk_zero h0 vs0 vs1, ?_⟩
  exact
    { hhdr := ConeHdrState.refl h0
      hdense := cb_dense_congr hdense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hrefs := rfl
      nv_ge1 := Nat.le_refl 1, nv_le_maxV := hmv_pos
      nv_le_mvA := Nat.le_trans (by decide) (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).1
      nv_le_cv := Nat.lt_of_le_of_lt (Nat.zero_le _) hrv
      nimp_le_maxV := by rw [show vs1.glue_used = gu2 from rfl, hgu2_35]; exact Nat.zero_le _
      nimp_le_mvA := by rw [show vs1.glue_used = gu2 from rfl, hgu2_35]; exact Nat.zero_le _
      nimp_le_cv := by rw [show vs1.glue_used = gu2 from rfl, hgu2_35]; exact Nat.zero_le _
      scr_len := hscr2_len.trans (hscr2a_len.trans hinit.scr_len)
      k_inv := hinv2, k_sync := hks2 ▸ kittenTrailSynced_cast hinit.sync
      k_nv := hks2 ▸ hinit.nv_eq, k_lvl := hks2 ▸ hinit.lvl_eq, k_na := hks2 ▸ hinit.nassump_eq
      k_bdd := by
        rw [show vs1.glue_used = gu2 from rfl, hgu2_35]
        refine ⟨fun cid hc => absurd hc (hcl_wf0 cid), fun _ hw _ => ?_⟩
        rw [show (kittenStateOfScratch L scr2).nc = 0#32 by rw [hks2]; exact hinit.nc_eq] at hw
        exact absurd hw (Nat.not_lt_zero _)
      k_trl_bdd := by rw [show vs1.glue_used = gu2 from rfl, hgu2_35]; exact htrl_emp
      kimp_ok := fun i hi => by
        obtain rfl := Nat.lt_one_iff.mp hi; left; dsimp only [vs1, scr2]
        rw [Nat.add_zero, List.getElem?_set_self h1280, Option.getD_some]
      kext_lt := fun _ hki =>
        absurd (by rwa [show vs1.glue_used = gu2 from rfl, hgu2_35] at hki) (Nat.not_lt_zero _)
      kext_nodup := fun _ ha =>
        absurd (by rwa [show vs1.glue_used = gu2 from rfl, hgu2_35] at ha) (Nat.not_lt_zero _)
      kimp_live := fun _ => by
        rw [show vs1.glue_used = gu2 from rfl, hgu2_35]
        refine ⟨?_, fun _ hki => absurd hki (Nat.not_lt_zero _)⟩
        simp only [List.range_succ, List.range_zero, List.nil_append, List.countP_singleton]
        dsimp only [vs1, scr2]
        have h1280' : 1280 < (scr1.set (L.k6Base + 25) 0#32).length := h1280
        rw [show (1280 + 0 : Nat) = 1280 from rfl, List.getElem?_set_self h1280', Option.getD_some]
        rfl
      fwd := fun i hi => by
        obtain rfl := Nat.lt_one_iff.mp hi; dsimp only [vs1]
        rw [List.getElem?_set_self h0_ws, Option.getD_some,
          List.getElem?_set_self hrv_tm, Option.getD_some]
        exact ⟨hrv, rfl⟩
      rev := fun v hv => by
        dsimp only [vs1]
        by_cases hvr : v = root_v.toNat
        · subst hvr; right; refine ⟨0, Nat.zero_lt_one, ?_, ?_⟩
          · rw [List.getElem?_set_self h0_ws, Option.getD_some]
          · rw [List.getElem?_set_self hrv_tm, Option.getD_some]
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
  have hnv_lt_maxV : nv.toNat < kittenMaxVars h0.scratch_cap.toNat :=
    Nat.lt_of_lt_of_le hnv_lt (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).2
  have hnv31 : nv.toNat < 2 ^ 31 := Nat.lt_trans hnv_lt_maxV (cb_maxV_lt31 hmin)
  have hwk_len := cone_len_ws1 hsb.hlen; have htm_len := cone_len_tmk hsb.hlen
  obtain ⟨h1280_lt, hscr'_len, hks_eq, hkext_eq, hkext_at⟩ := cone_scr_set_kimp hL
    (hsb.hcone.scr_len.trans (kittenLayoutOfCap_scrLen hmin).symm) hnv_lt_maxV 0xFFFFFFFF#32
  obtain ⟨hnv1, hbv⟩ := cb_bv32_add1 hnv31
  have hne_ov : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat ≠ ov.toNat :=
    fun i hi heq => by
      have hti := (hsb.hcone.fwd i hi).2; rw [heq, hmiss] at hti
      exact cb_ofNat32_succ_ne_zero (Nat.lt_trans hi hnv31) hti.symm
  have hnv_cv : nv.toNat < h0.cur_vars.toNat :=
    cone_inj_lt_of_missing (fun i => (vs.work_stk1[i]?.getD 0#32).toNat)
      (fun i j hi hj heq => by
        have hti := (hsb.hcone.fwd i hi).2; rw [heq] at hti
        exact cb_ofNat32_succ_inj (Nat.lt_trans hi hnv31) (Nat.lt_trans hj hnv31)
          (hti.symm.trans (hsb.hcone.fwd j hj).2))
      (fun i hi => (hsb.hcone.fwd i hi).1) hov hne_ov
  have hcv_ne_ov : cv.toNat ≠ ov.toNat := fun heq => by
    have ht := hsb.htmk; rw [heq, hmiss] at ht
    exact cb_ofNat32_succ_ne_zero (Nat.lt_trans hqi_lt hnv31) ht.symm
  have hnv_wk : nv.toNat < vs.work_stk1.length :=
    hwk_len.symm ▸ sweep_lt_2mul (Nat.lt_of_lt_of_le hnv_cv hb.dense.cur_vars_le)
  have hov_tm : ov.toNat < vs.tarjan_mark.length :=
    htm_len.symm ▸ sweep_lt_2mul (Nat.lt_of_lt_of_le hov hb.dense.cur_vars_le)
  have hvs'_eq : vs' = ((vs.set .work_stk1 (vs.work_stk1.set nv.toNat ov)).set
      .tarjan_mark (vs.tarjan_mark.set ov.toNat (nv + 1#32))).set .scratch_buf
      (vs.scratch_buf.set (1280 + nv.toNat) 0xFFFFFFFF#32) := rfl
  have hlen' : ArrLensOk h0 sweepConeArrs vs' := by
    rw [hvs'_eq]
    exact arrLensOk_set (arrLensOk_set (arrLensOk_set hsb.hlen
      .work_stk1 _ ((List.length_set).trans hwk_len))
      .tarjan_mark _ ((List.length_set).trans htm_len))
      .scratch_buf _ ((List.length_set).trans (cone_len_scr hsb.hlen))
  have hro' : ConeRoEq vs0 vs' := by
    rw [hvs'_eq]; exact cb_ro_set (cb_ro_set (cb_ro_set hsb.hro .work_stk1 _ (by decide))
      .tarjan_mark _ (by decide)) .scratch_buf _ (by decide)
  have hgu' : ConeGuOk h0 vs0 vs' :=
    ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, by dsimp only [vs']; rw [hks_eq]; exact hsb.hgu.hwm_clean,
     hsb.hgu.hwm_ge⟩
  have hL_mv : L.maxV = kittenMaxVars h0.scratch_cap.toNat := rfl
  rw [hL_mv] at hkext_at
  obtain ⟨hcnt0, hsurj0⟩ := hsb.hcone.kimp_live rfl
  have hcone' : ConeInv F0 F_cur h0 vs0 h vs' (nv + 1#32).toNat false :=
    { hhdr := hsb.hcone.hhdr
      hdense := cb_dense_congr hsb.hcone.hdense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hrefs := hsb.hcone.hrefs
      nv_ge1 := hnv1 ▸ Nat.succ_pos _, nv_le_maxV := hnv1 ▸ hnv_lt_maxV
      nv_le_mvA := hnv1 ▸ hnv_lt, nv_le_cv := hnv1 ▸ hnv_cv
      nimp_le_maxV := hsb.hcone.nimp_le_maxV, nimp_le_mvA := hsb.hcone.nimp_le_mvA
      nimp_le_cv := hsb.hcone.nimp_le_cv, scr_len := hscr'_len.trans hsb.hcone.scr_len
      k_inv := by dsimp only [vs']; rw [hkext_eq, hks_eq]; exact hsb.hcone.k_inv
      k_sync := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_sync
      k_nv := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_nv
      k_lvl := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_lvl
      k_na := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_na
      k_bdd := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_bdd
      k_trl_bdd := by dsimp only [vs']; rw [hks_eq]; exact hsb.hcone.k_trl_bdd
      kimp_ok := fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hnv1 ▸ hi) with hi' | rfl
        · dsimp only [vs']
          rw [List.getElem?_set_ne (cb_1280_ne hi'), List.getElem?_set_ne (Nat.ne_of_gt hi')]
          exact (hsb.hcone.kimp_ok i hi').elim Or.inl fun ⟨hlt, heq⟩ =>
            Or.inr ⟨hlt, (hkext_at _ (Nat.lt_of_lt_of_le hlt hsb.hcone.nimp_le_maxV)).trans heq⟩
        · left; dsimp only [vs']; rw [List.getElem?_set_self h1280_lt, Option.getD_some]
      kext_lt := fun ki hki => by
        dsimp only [vs'] at hki ⊢
        rw [hkext_at ki (Nat.lt_of_lt_of_le hki hsb.hcone.nimp_le_maxV)]
        exact hsb.hcone.kext_lt ki hki
      kext_nodup := fun a ha b hb' hab => by
        dsimp only [vs'] at ha hb' ⊢
        rw [hkext_at a (Nat.lt_of_lt_of_le ha hsb.hcone.nimp_le_maxV),
          hkext_at b (Nat.lt_of_lt_of_le hb' hsb.hcone.nimp_le_maxV)]
        exact hsb.hcone.kext_nodup a ha b hb' hab
      kimp_live := fun _ => by
        rw [hnv1]; refine ⟨?_, fun ki hki => ?_⟩
        · rw [List.range_succ, List.countP_append, List.countP_singleton]
          have hlast : (vs'.scratch_buf[1280 + nv.toNat]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) =
              false := by
            dsimp only [vs']; rw [List.getElem?_set_self h1280_lt, Option.getD_some]; rfl
          rw [hlast]; dsimp only [vs']
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hcnt0]
          exact List.countP_congr fun j hj => by
            rw [List.getElem?_set_ne (cb_1280_ne (List.mem_range.mp hj))]
        · obtain ⟨i, hi, heq⟩ := hsurj0 ki hki
          refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
          dsimp only [vs']; rw [List.getElem?_set_ne (cb_1280_ne hi)]; exact heq
      fwd := fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hnv1 ▸ hi) with hi' | rfl
        · dsimp only [vs']
          rw [List.getElem?_set_ne (Nat.ne_of_gt hi'), List.getElem?_set_ne (hne_ov i hi').symm]
          exact hsb.hcone.fwd i hi'
        · dsimp only [vs']
          rw [List.getElem?_set_self hnv_wk, Option.getD_some,
            List.getElem?_set_self hov_tm, Option.getD_some, hbv]
          exact ⟨hov, rfl⟩
      rev := fun v hv => by
        rw [hnv1]; dsimp only [vs']
        by_cases hvo : v = ov.toNat
        · subst hvo; right; refine ⟨nv.toNat, Nat.lt_succ_self _, ?_, ?_⟩
          · rw [List.getElem?_set_self hnv_wk, Option.getD_some]
          · rw [List.getElem?_set_self hov_tm, Option.getD_some, hbv]
        · rw [List.getElem?_set_ne (Ne.symm hvo)]
          exact (hsb.hcone.rev v hv).elim Or.inl fun ⟨i, hi, hwi, hti⟩ =>
            Or.inr ⟨i, Nat.lt_succ_of_lt hi,
              by rw [List.getElem?_set_ne (Nat.ne_of_gt hi)]; exact hwi, hti⟩ }
  refine ⟨h1280_lt, hnv_cv, hnv1, ⟨hlen', hro', hgu', ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩, hcone',
    ?_, ?_, hnv1 ▸ Nat.le_succ_of_le hsb.hsav_le, fun j hj => by
      dsimp only [vs']
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj hsb.hsav_le))]
      exact hsb.hws j hj, fun _ j hj1 hj2 => by
        dsimp only [vs']
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hnv1 ▸ hj2) with hlt_j | rfl
        · rw [List.getElem?_set_ne (cb_1280_ne hlt_j)]; exact hsb.hkimp_new rfl j hj1 hlt_j
        · rw [List.getElem?_set_self h1280_lt, Option.getD_some]⟩, ?_⟩
  · dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hcv_ne_ov)]; exact hsb.htmk
  · dsimp only [vs']; rw [List.getElem?_set_ne (Nat.ne_of_gt hqi_lt)]; exact hsb.hwk
  · dsimp only [vs']; rw [List.getElem?_set_self hnv_wk, Option.getD_some]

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
  have hnv_pos : 0 < nv.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hsav_lt
  have hnv1 : nv'.toNat = nv.toNat - 1 := Common.bv32_sub1_toNat hnv_pos
  have hnv_eq : nv.toNat = nv'.toNat + 1 := by rw [hnv1]; exact (Nat.sub_add_cancel hnv_pos).symm
  have hnv'_lt : nv'.toNat < nv.toNat := hnv_eq ▸ Nat.lt_succ_self _
  have hsav_le' : savedNv.toNat ≤ nv'.toNat := by
    rw [hnv_eq] at hsav_lt; exact Nat.le_of_lt_succ hsav_lt
  have htm_len := cone_len_tmk hsb.hlen
  have hfwd_last := hsb.hcone.fwd nv'.toNat hnv'_lt
  have hvr_bd : vr.toNat < vs.tarjan_mark.length :=
    htm_len.symm ▸ sweep_lt_2mul (Nat.lt_of_lt_of_le hfwd_last.1 hb.dense.cur_vars_le)
  have hmv31 := cb_maxV_lt31 hmin
  have hne_vr : ∀ i < nv'.toNat, (vs.work_stk1[i]?.getD 0#32).toNat ≠ vr.toNat :=
    fun i hi heq => by
      have hi_nv := Nat.lt_trans hi hnv'_lt
      have hti := (hsb.hcone.fwd i hi_nv).2; rw [heq, hfwd_last.2] at hti
      exact Nat.ne_of_lt hi (cb_ofNat32_succ_inj
        (Nat.lt_of_lt_of_le hi_nv (Nat.le_trans hsb.hcone.nv_le_maxV (Nat.le_of_lt hmv31)))
        (Nat.lt_of_lt_of_le hnv'_lt (Nat.le_trans hsb.hcone.nv_le_maxV (Nat.le_of_lt hmv31)))
        hti.symm)
  have hvr_ne_cv : vr.toNat ≠ cv.toNat := fun heq =>
    hne_vr qi_l.toNat (Nat.lt_of_lt_of_le hqi_sav hsav_le') (hsb.hwk.trans heq.symm)
  have hvs'_eq : vs' = vs.set .tarjan_mark tmk' := rfl
  have hlen' : ArrLensOk h0 sweepConeArrs vs' :=
    hvs'_eq ▸ arrLensOk_set hsb.hlen .tarjan_mark tmk' ((List.length_set).trans htm_len)
  have hro' : ConeRoEq vs0 vs' := hvs'_eq ▸ cb_ro_set hsb.hro .tarjan_mark tmk' (by decide)
  have hnv'_le := Nat.le_of_lt hnv'_lt
  have hcone' : ConeInv F0 F_cur h0 vs0 h vs' nv'.toNat lim :=
    { hsb.hcone with
      hdense := cb_dense_congr hsb.hcone.hdense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      nv_ge1 := Nat.le_trans _hsav_ge1 hsav_le'
      nv_le_maxV := Nat.le_trans hnv'_le hsb.hcone.nv_le_maxV
      nv_le_mvA := Nat.le_trans hnv'_le hsb.hcone.nv_le_mvA
      nv_le_cv := Nat.le_trans hnv'_le hsb.hcone.nv_le_cv
      kimp_ok := fun i hi => hsb.hcone.kimp_ok i (Nat.lt_trans hi hnv'_lt)
      kimp_live := fun hlf => by
        obtain ⟨hcnt, hsurj⟩ := hsb.hcone.kimp_live hlf
        have hlast_ff := hsb.hkimp_new hlf nv'.toNat hsav_le' hnv'_lt
        refine ⟨?_, fun ki hki => ?_⟩
        · rw [hcnt, hnv_eq, List.range_succ, List.countP_append, List.countP_singleton]
          dsimp only [vs']
          have hbf : (vs.scratch_buf[1280 + nv'.toNat]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) =
              false := by rw [hlast_ff]; rfl
          rw [hbf]; simp
        · obtain ⟨i, hi, heq⟩ := hsurj ki hki
          have hne_last : i ≠ nv'.toNat := fun he => by
            subst he; rw [hlast_ff] at heq
            exact cb_ofNat32_ne_ff
              (Nat.lt_trans (Nat.lt_of_lt_of_le hki hsb.hcone.nimp_le_maxV) hmv31) heq.symm
          exact ⟨i, sweep_lt_of_lt_succ_ne (hnv_eq ▸ hi) hne_last, heq⟩
      fwd := fun i hi => by
        dsimp only [vs', tmk']; rw [List.getElem?_set_ne (hne_vr i hi).symm]
        exact hsb.hcone.fwd i (Nat.lt_trans hi hnv'_lt)
      rev := fun v hv => by
        dsimp only [vs', tmk']
        by_cases hvv : v = vr.toNat
        · subst hvv; left; rw [List.getElem?_set_self hvr_bd, Option.getD_some]
        · rw [List.getElem?_set_ne (Ne.symm hvv)]
          exact (hsb.hcone.rev v hv).elim Or.inl fun ⟨i, hi, hwi, hti⟩ =>
            Or.inr ⟨i, sweep_lt_of_lt_succ_ne (hnv_eq ▸ hi) (fun heq => hvv (heq ▸ hwi).symm),
              hwi, hti⟩ }
  refine ⟨hnv1, hvr_bd, hlen', hro',
    ⟨hsb.hgu.gu_len, hsb.hgu.gu_other, hsb.hgu.hwm_clean, hsb.hgu.hwm_ge⟩,
    ⟨hsb.hsw.le_max, hsb.hsw.mem_refs⟩, hcone', ?_, hsb.hwk, hsav_le', hsb.hws,
    fun hlf j hj1 hj2 => hsb.hkimp_new hlf j hj1 (Nat.lt_trans hj2 hnv'_lt)⟩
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
  exact ⟨arrLensOk_set (arrLensOk_set (arrLensOk_set hlen .glue_used gu' hgu_len')
      .scratch_buf scr' hscr_len') .tmp_lits xs' (hxs_len'.trans (cone_len_tmp hlen)),
    cb_ro_set (cb_ro_set (cb_ro_set hro .glue_used gu' (by decide))
      .scratch_buf scr' (by decide)) .tmp_lits xs' (by decide),
    ⟨hgu_len', fun i hi h0' h1 h2 h3 h4 h5 h33 h35 =>
      (hgu_oth' i hi h5 h33 h35).trans (hgu.gu_other i hi h0' h1 h2 h3 h4 h5 h33 h35),
     hkpost.2.2.2.2.2.2.1, hkpost.2.2.2.2.2.2.2⟩,
    { hhdr := hcone.hhdr
      hdense := cb_dense_congr hcone.hdense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hrefs := hcone.hrefs
      nv_ge1 := hcone.nv_ge1, nv_le_maxV := hcone.nv_le_maxV, nv_le_mvA := hcone.nv_le_mvA
      nv_le_cv := hcone.nv_le_cv
      nimp_le_maxV := Nat.le_trans hnimp_le_nv hcone.nv_le_maxV
      nimp_le_mvA := Nat.le_trans hnimp_le_nv hcone.nv_le_mvA
      nimp_le_cv := Nat.le_trans hnimp_le_nv hcone.nv_le_cv
      scr_len := hscr_len', k_inv := hkpost.1, k_sync := hkpost.2.1
      k_nv := hknv'.trans hcone.k_nv
      k_lvl := hkpost.2.2.1, k_na := hkpost.2.2.2.1, k_bdd := hkpost.2.2.2.2.1
      k_trl_bdd := hkpost.2.2.2.2.2.1, kimp_ok := hkimp', kext_lt := hkext_lt'
      kext_nodup := hkext_nd', kimp_live := fun _ => ⟨hcnt', hsurj'⟩
      fwd := hcone.fwd, rev := hcone.rev }⟩

/-! ## 6. Exit Shrink Lemmas (`n_imp = 0` and `n_imp > 0`) & `SweepConeOk` / `SweepHwmOk` -/

public theorem cone_trl_end_le_nimp {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {nv : Nat} {lim : Bool}
    (hc : ConeInv F0 F_cur h0 vs0 h vs nv lim) :
    (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf).trl_end.toNat ≤
      (vs.glue_used[swpGuImported]?.getD 0#32).toNat := by
  let ks := kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length :=
    hc.k_inv.shapes.trl_len.symm ▸ Nat.le_trans hc.k_inv.assign.trl_end_le hc.k_inv.clauses.nv_le
  have hle := cone_nodup_subset_length hc.k_inv.assign.trl_nodup
    (n := (vs.glue_used[swpGuImported]?.getD 0#32).toNat) fun v hv => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      exact Nat.div_lt_of_lt_mul (hc.k_trl_bdd l hl)
  simp only [kittenTrailLits, List.length_map] at hle
  rwa [List.length_take_of_le htrl_len] at hle

private theorem cb_exit_cone_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {nv : Nat} {lim : Bool} {scr' : List (BitVec 32)}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hgu : ConeGuOk h0 vs0 vs)
    (hc : ConeInv F0 F_cur h0 vs0 h vs nv lim)
    (hscr'_len : scr'.length = vs.scratch_buf.length)
    (hpre_eq : ∀ i < (kittenLayoutOfCap h0.scratch_cap.toNat).k6Base,
      scr'[i]? = vs.scratch_buf[i]?)
    (hnv_eq : (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) scr').nv =
      vs.glue_used[swpGuImported]?.getD 0#32)
    (hinv' : KittenInv (kittenLayoutOfCap h0.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h0.scratch_cap.toNat) vs.scratch_buf)
        (vs.glue_used[swpGuImported]?.getD 0#32).toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) scr'))
    (hhwm_clean' : KittenHwmClean (kittenLayoutOfCap h0.scratch_cap.toNat)
      (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) scr')) :
    let vs' := vs.set .scratch_buf scr'
    ArrLensOk h0 sweepConeArrs vs' ∧ SweepConeOk F_cur h vs' nv ∧
    SweepHwmOk h vs'.glue_used vs'.scratch_buf := by
  intro vs'
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hsl : vs.scratch_buf.length = L.scrLen :=
    hc.scr_len.trans (kittenLayoutOfCap_scrLen hmin).symm
  have hkb_le : L.k6Base ≤ vs.scratch_buf.length :=
    hsl.symm ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hkext_eq := sweepKExt_eq_of_prefix hkb_le (hscr'_len ▸ hkb_le) hpre_eq
  have hsc := hc.hhdr.scratch_cap; have hcv := hc.hhdr.cur_vars
  have hk_idx : ∀ ki < (vs.glue_used[swpGuImported]?.getD 0#32).toNat,
      1280 + kittenMaxVars h0.scratch_cap.toNat + ki < L.k6Base := fun _ hki =>
    sweep_k6_sub_add_lt (Nat.lt_of_lt_of_le hki hc.nimp_le_maxV) (Nat.le_refl _)
  refine ⟨arrLensOk_set hlen .scratch_buf scr' (hscr'_len.trans (cone_len_scr hlen)), ?_, ?_⟩
  · exact
      { nv_pos := hc.nv_ge1
        nv_le_maxV := hsc ▸ hc.nv_le_maxV
        nv_le_cv := hcv ▸ hc.nv_le_cv
        ks_nv_le_cv := by
          dsimp only [vs', ArrVals.set]; rw [hsc, hcv]
          change (kittenStateOfScratch L scr').nv.toNat ≤ _; rw [hnv_eq]; exact hc.nimp_le_cv
        cone_lt := fun i hi => by dsimp only [vs', ArrVals.set]; rw [hcv]; exact (hc.fwd i hi).1
        cone_nodup := by dsimp only [vs', ArrVals.set]; exact hc.cone_nodup hb hlen
        kimp_ok := fun i hi => by
          dsimp only [vs', ArrVals.set]; rw [hsc]
          change (let ki := scr'[1280 + i]?.getD 0xFFFFFFFF#32; _)
          rw [hpre_eq (1280 + i)
              (Nat.add_lt_add_left (sweep_lt_2mul (Nat.lt_of_lt_of_le hi hc.nv_le_maxV)) 1280),
            hnv_eq]
          exact (hc.kimp_ok i hi).elim Or.inl fun ⟨hlt, heq⟩ =>
            Or.inr ⟨hlt, (hpre_eq _ (hk_idx _ hlt)).trans heq⟩
        kext_lt := fun ki hki => by
          dsimp only [vs', ArrVals.set] at hki ⊢
          rw [hsc] at hki; change ki < (kittenStateOfScratch L scr').nv.toNat at hki
          rw [hnv_eq] at hki; rw [hsc, hcv, hpre_eq _ (hk_idx ki hki)]
          exact hc.kext_lt ki hki
        kext_nodup := fun a ha b hb' hab => by
          dsimp only [vs', ArrVals.set] at ha hb' ⊢
          rw [hsc] at ha hb'
          change a < (kittenStateOfScratch L scr').nv.toNat at ha
          change b < (kittenStateOfScratch L scr').nv.toNat at hb'
          rw [hnv_eq] at ha hb'; rw [hsc, hpre_eq _ (hk_idx a ha), hpre_eq _ (hk_idx b hb')]
          exact hc.kext_nodup a ha b hb' hab
        scr_ge := hsc ▸ hmin
        inv := by
          dsimp only [vs', ArrVals.set]; rw [hsc]
          change KittenInv L (ConeModelSet F_cur (sweepKExt L scr')
            (kittenStateOfScratch L scr').nv.toNat) (kittenStateOfScratch L scr')
          rw [hkext_eq, hnv_eq]; exact hinv' }
  · unfold SweepHwmOk; dsimp only [vs', ArrVals.set]; rw [hsc]
    refine ⟨hhwm_clean', ?_⟩
    change _ ∨ (kittenStateOfScratch L scr').nv.toNat ≤ _
    rw [hnv_eq]; exact hgu.hwm_ge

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
  obtain ⟨hscr1_len, hks1_eq⟩ := cone_scr_shrink_exit0 hL
    (hc.scr_len.trans (kittenLayoutOfCap_scrLen hmin).symm)
  have hn0_nat : (vs.glue_used[swpGuImported]?.getD 0#32).toNat = 0 := congrArg BitVec.toNat hn0
  obtain ⟨hte0, hinv', _, hnv'⟩ := cone_shrink_nv0_preserves_inv hc.k_inv hc.k_sync hc.k_na
    (hn0_nat ▸ hc.k_bdd) (fun l hl => by
      have h := hc.k_trl_bdd l hl; rwa [hn0_nat, Nat.mul_zero] at h)
  have hpre_eq : ∀ i < L.k6Base, scr1[i]? = vs.scratch_buf[i]? := fun i hi => by
    dsimp only [scr1]; repeat rw [List.getElem?_set_ne (cb_k6_ne_lt hi)]
  have hhwm_clean' : KittenHwmClean L (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch L scr1) := by
    rw [hks1_eq]
    exact hgu.hwm_clean.elim Or.inl fun ⟨h1, h2, h3, h4, hcl⟩ => Or.inr ⟨h1, h2, h3, h4, hcl⟩
  exact ⟨hte0, cb_exit_cone_ok hb hmin hlen hgu hc hscr1_len hpre_eq
    ((congrArg KittenState.nv hks1_eq).trans (hnv'.trans hn0.symm))
    (hks1_eq.symm ▸ (hn0_nat.symm ▸ hinv')) hhwm_clean'⟩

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
  have hsl : vs.scratch_buf.length = L.scrLen :=
    hc.scr_len.trans (kittenLayoutOfCap_scrLen hmin).symm
  have hmvA_le := (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).2
  have hmvA_nat : (BitVec.ofNat 32 (sweepConeMvAlloc h0 vs0)).toNat = sweepConeMvAlloc h0 vs0 :=
    bv32_ofNat_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt hmvA_le (cb_maxV_lt31 hmin)) (by decide))
  obtain ⟨hqn_lt, hscr2_len, hks2_eq⟩ :=
    cone_scr_shrink_exit hL hsl ⟨_, hc.k_inv⟩ hn_pos
      (by rw [hc.k_nv, hmvA_nat]; exact hc.nimp_le_mvA)
  obtain ⟨hinv', _, hnv'⟩ := cone_shrink_nv_preserves_inv hc.k_inv hc.k_sync hn_pos
    (hmvA_nat.symm ▸ hc.nimp_le_mvA) (by rw [hmvA_nat]; exact hmvA_le)
    hc.k_nv hc.k_lvl hc.k_na hc.k_bdd hc.k_trl_bdd
  have hpre_eq : ∀ i < L.k6Base, scr2[i]? = vs.scratch_buf[i]? := fun i hi => by
    dsimp only [scr2, scr1]; rw [Nat.add_assoc L.k6Base]
    repeat rw [List.getElem?_set_ne (cb_k6_ne_lt hi)]
  have hhwm_clean' : KittenHwmClean L (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch L scr2) := by
    rw [hks2_eq]
    rcases hgu.hwm_ge with hff | hle_hwm
    · left; rw [hff]; rfl
    · exact hgu.hwm_clean.elim Or.inl fun ⟨h1, h2, h3, h4, hcl⟩ =>
        Or.inr ⟨h1, h2, h3, h4, fun v hv1 hv2 => by
          have hne_q := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hn_pos Nat.zero_lt_one)
            (Nat.le_trans hle_hwm hv1))
          simpa only [List.getElem?_set_ne hne_q] using hcl v hv1 hv2⟩
  exact ⟨hqn_lt, cb_exit_cone_ok hb hmin hlen hgu hc hscr2_len hpre_eq
    ((congrArg KittenState.nv hks2_eq).trans hnv') (hks2_eq.symm ▸ hinv') hhwm_clean'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
