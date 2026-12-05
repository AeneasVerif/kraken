/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_connected
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_watches_dedup
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_elim_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_flush_units
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate_literal
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate_unit
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_opts
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_extended
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_cong
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_mode
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_nosort
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Small-Footprint & Framed Callee Contracts for `Proofs.Dense` (`Proofs.Dense.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Defines:
1. `denseEmpFrame` and `watchLargeArrs` (`6` arrays) / `sparseCollectArrs` (`13` arrays) /
   `propSearchArrs` (`12` arrays).
2. Canonical small-footprint upstream callee specs (`litRankSpec`, `pushWatchSpec`,
   `assignAtLevelSpec`, `assignUnitSpec`, `sparseCollectSpec`, `searchPropagateSpec`,
   `sortBinaryWatchesSpec`, `backtrackSpec`, `flushTrailSpec`, `flushBinaryWatchesSpec`).
3. Frame-parameterized (`F : BitVec 64 → FullHdr → Mem 64 → Prop`) specs for both external and
   internal `Dense` callees plus specialization bridges at `F = denseEmpFrame`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Extra-Frame Predicate & Sub-Footprint Tag Lists -/

/-- Empty extra-frame predicate used to specialize `*_wp_framed` proofs to pure `Spec.Dense`. -/
@[expose] public def denseEmpFrame : BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun _ _ => emp

public theorem denseEmpFrame_cfgEq :
    ∀ hp h h', h.CfgEq h' → denseEmpFrame hp h = denseEmpFrame hp h' :=
  fun _ _ _ _ => rfl

/-- Operations required on a parametric header frame `HFr` for `resume_sparse_*` and
`enter_dense_mode*` framed proofs. -/
public structure HdrFrameOps (HFr : FullHdr → FullHdr → Prop) : Prop where
  refl : ∀ h, HFr h h
  trans : ∀ {h1 h2 h3}, HFr h1 h2 → HFr h2 h3 → HFr h1 h3
  cfg : ∀ {h1 h2}, HFr h1 h2 → h1.CfgEq h2
  of_dense : ∀ {h1 h2}, DenseHdrFrame h1 h2 → HFr h1 h2

public theorem denseHdrFrame_ops : HdrFrameOps DenseHdrFrame :=
  ⟨DenseHdrFrame.refl, DenseHdrFrame.trans, fun h => h.cfg, id⟩

/-- Operations required on a parametric propagation frame `PFr` and preserved state predicate `Pre`
for `dense_propagate` and `dense_flush_units` framed proofs. -/
public structure PropFrameOps (Pre : FullHdr → ArrVals → Prop)
    (PFr : FullHdr → FullHdr → ArrVals → ArrVals → Prop) : Prop where
  refl : ∀ h vs, PFr h h vs vs
  trans : ∀ {h1 h2 h3 vs1 vs2 vs3}, PFr h1 h2 vs1 vs2 → PFr h2 h3 vs2 vs3 → PFr h1 h3 vs1 vs3
  set_prop : ∀ {h h1 vs vs1 p}, PFr h h1 vs vs1 → PFr h (h1.set_propagated p) vs vs1
  cfg : ∀ {h h' vs vs'}, PFr h h' vs vs' → h.CfgEq h'
  cur_vars : ∀ {h h' vs vs'}, PFr h h' vs vs' → h'.cur_vars = h.cur_vars
  dense_mode : ∀ {h h' vs vs'}, h.dense_mode ≠ 0#64 → PFr h h' vs vs' → h'.dense_mode ≠ 0#64
  pres_pre : ∀ {h h' vs vs'}, Pre h vs → PFr h h' vs vs' → Pre h' vs'

public theorem densePropFrame_ops : PropFrameOps (fun _ _ => True) DensePropFrame :=
  ⟨DensePropFrame.refl, DensePropFrame.trans,
   fun hf => { hf with hdr := { hf.hdr with cfg := hf.hdr.cfg } },
   fun hf => hf.hdr.cfg, fun hf => hf.hdr.cur_vars,
   fun hdm hf => by rw [hf.dense_mode]; exact hdm, fun _ _ => trivial⟩

/-- Exact `6`-array footprint of `kissat_watch_large_clauses`. -/
@[expose] public def watchLargeArrs : List ArrayFieldTag :=
  [.arena, .values, .level, .watch_vec, .watch_stk, .wsort]

/-- Exact `22`-array footprint of `kissat_sparse_collect`. -/
@[expose] public def sparseCollectArrs : List ArrayFieldTag :=
  [.arena, .flags, .level, .values, .reason, .trail, .trail_pos, .phases,
   .phases_target, .phases_best, .q_prev, .q_next, .q_stamp, .frame_trail,
   .heap, .pos, .score, .watch_vec, .watch_stk, .wsort, .last_learned, .scratch_buf]

/-- Exact `13`-array footprint of `kissat_search_propagate`. -/
@[expose] public def propSearchArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec, .arena, .watch_stk,
   .phases, .wsort, .delayed, .glue_used]

public theorem watchLargeArrs_nodup : watchLargeArrs.Nodup := by decide
public theorem sparseCollectArrs_nodup : sparseCollectArrs.Nodup := by decide
public theorem propSearchArrs_nodup : propSearchArrs.Nodup := by decide

public theorem sparseCollectArrs_sub_resume : sparseCollectArrs ⊆ resumeSparseArrs := by decide
public theorem sparseCollectArrs_sub_enter : sparseCollectArrs ⊆ enterDenseArrs := by decide
public theorem propSearchArrs_sub_resume : propSearchArrs ⊆ resumeSparseArrs := by decide
public theorem propSearchArrs_sub_enter : propSearchArrs ⊆ enterDenseArrs := by decide

/-! ## 2. Pure & Watch-Push Callee Contracts (`litRank`, `pushWatch`) -/

/-- Pure `2`-array contract for `kissat_collect_lit_rank(vals, lvl, l)`. -/
@[expose] public def litRankSpec : Spec [i64, i64, i32] [i64] :=
  fun (vals_ptr, lvl_ptr, l, ()) m Q _ =>
    ∃ (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (R : Mem 64 → Prop),
      l.toNat < vals.length ∧ l.toNat / 2 < lvl.length ∧
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) lvl_ptr lvl ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

public theorem litRankSpec_xfree : Spec.XFree litRankSpec := by xfree

/-- Shared watch-push postcondition predicate for `kissat_push_watch*`. -/
@[expose] public def PushWatchPost (h : FullHdr) (wvec wstk : List (BitVec 32))
    (lit w0 w1 cnt : BitVec 32) (ok : Bool) (wlen' : BitVec 64)
    (wvec' wstk' wsort' : List (BitVec 32)) : Prop :=
  wlen'.toNat ≤ h.wcap.toNat ∧
  wvec'.length = 4 * h.max_vars.toNat ∧
  wstk'.length = h.wcap.toNat ∧
  wsort'.length = 2 * h.max_vars.toNat ∧
  WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' ∧
  (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
    watchSize wvec' l = watchSize wvec l ∧
    ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) ∧
  (ok = true →
    lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
    watchSize wvec' lit.toNat = watchSize wvec lit.toNat + cnt.toNat ∧
    (∀ k < watchSize wvec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
    wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧
    (cnt.toNat = 2 →
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some w1)) ∧
  (ok = false →
    lit.toNat < 2 * h.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)

/-- Canonical `3`-array small-footprint contract for `kissat_push_watch*`. -/
@[expose] public def pushWatchSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
      wsort.length = 2 * h.max_vars.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wusable'
        PushWatchPost h wvec wstk lit w0 w1 cnt ok wlen' wvec' wstk' wsort' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree

/-- Framed `ArrSet`-indexed contract for `kissat_push_watch*` (for `watchLargeArrs` and
`enterDenseArrs`). -/
@[expose] public def pushWatchSpecWith (as : List ArrayFieldTag)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.arena_cap.toNat < 2 * dimacsBound ∧
      h.wcap.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      ArrLensOk h as vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wusable'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        PushWatchPost h vs.watch_vec vs.watch_stk lit w0 w1 cnt ok wlen' wvec' wstk' wsort' →
        (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : [.watch_vec, .watch_stk, .wsort] ⊆ as) :
    (pushWatchSpecWith as denseEmpFrame).Le pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, _, hwc, hcv, _, hwl, hlen, hlay, hc1, hc2, hm, hQ⟩
  have hcarve := ArrSet.carve (h := h) (as := as) (vs := vs)
    [.watch_vec, .watch_stk, .wsort] hsub hnd (by decide)
  rw [hcarve] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, denseEmpFrame, sep_emp, sep_assoc] at hm
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (as.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs ⋆ R,
    hmv, hwc, hcv, hwl,
    hlen .watch_vec (hsub (by decide)), hlen .watch_stk (hsub (by decide)),
    hlen .wsort (hsub (by decide)), hlay, hc1, hc2,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok wlen' wusable' wvec' wstk' wsort' m' _ hpost hm'
  let h' := (h.set_wlen wlen').set_wusable wusable'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hcfg : h.CfgEq h' := rfl
  have hrest_v :
      ArrSet h (as.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs' =
      ArrSet h (as.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs :=
    ArrSet.congr_vals fun a ha => by
      have hnot : a ∉ ([.watch_vec, .watch_stk, .wsort] : List ArrayFieldTag) := by
        simpa [List.mem_filter] using (List.mem_filter.mp ha).2
      cases a <;> first | rfl | exact absurd (by decide) hnot
  refine hQ ok wlen' wusable' wvec' wstk' wsort' m' hpost ?_
  rw [ArrSet.carve (h := h') (as := as) (vs := vs') [.watch_vec, .watch_stk, .wsort]
    hsub hnd (by decide)]
  rw [← ArrSet.congr_hdr hcfg, ← ArrSet.congr_hdr hcfg, hrest_v]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, denseEmpFrame, sep_emp, sep_assoc]
  simpa only [h', vs', sep_assoc] using hm'

/-! ## 3. Framed External Callee Contracts (`assign`, `collect`, `propagate`, `bt`, `flush`) -/

/-- Framed `densePropArrs` contract for level-0 `kissat_assign_at_level(h, lit, rsn, 0)`. -/
@[expose] public def assignAtLevelSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, _rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h densePropArrs vs ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧ h.trail_end.toNat < h.cur_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧ alvl = 0#32 ∧
      (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (flags' : List (BitVec 32)) (phases' : List (BitVec 8))
        (unass' unfl' : BitVec 64) (m' : Mem 64),
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        let v := lit.toNat / 2
        let h' := ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed unfl'
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', level := vs.level.set v 0#32
            reason := vs.reason.set v 0xFFFFFFFF#32
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
            phases := phases' }
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev assignAtLevelSpec : Spec [i64, i32, i32, i32] [] :=
  assignAtLevelSpecWith denseEmpFrame

public theorem assignAtLevelSpec_xfree : Spec.XFree assignAtLevelSpec := by xfree

/-- Framed `denseUnitArrs` contract for `kissat_assign_unit(h, lit)` in dense level-0 mode. -/
@[expose] public def assignUnitSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) ∧
      (Eq (h.At hp) ⋆ ArrSet h denseUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DensePropFrame h h' vs vs' → DenseHdrBounds h' →
        ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        h'.cur_level = 0#64 → vs'.arena = vs.arena →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public abbrev assignUnitSpec : Spec [i64, i32] [.bool] :=
  assignUnitSpecWith denseEmpFrame

public theorem assignUnitSpec_xfree : Spec.XFree assignUnitSpec := by xfree

/-- Canonical `13`-array small-footprint level-0 sparse contract for `kissat_sparse_collect(h)`. -/
@[expose] public def sparseCollectSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h sparseCollectArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      (DenseWatchLargeOk (h.set_oom 1#64) vs ∨
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
          vs.arena vs.watch_vec vs.watch_stk) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.dense_mode = 0#64 → h'.fuel = h.fuel →
        (vs'.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        (r = 1#64 → h.trail_end.toNat < h'.trail_end.toNat) →
        (r = 2#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem sparseCollectSpec_xfree : Spec.XFree sparseCollectSpec := by xfree

/-- Framed `resumeSparseArrs` contract for level-0 `kissat_sparse_collect(h)`. -/
@[expose] public def sparseCollectL0SpecWith (trackTrail : Bool)
    (HFr : FullHdr → FullHdr → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h resumeSparseArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      (DenseWatchLargeOk h vs ∨
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
          vs.arena vs.watch_vec vs.watch_stk) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h resumeSparseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' resumeSparseArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.dense_mode = 0#64 → h'.fuel = h.fuel →
        (trackTrail = true → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        (r = 1#64 → h.trail_end.toNat < h'.trail_end.toNat) →
        (r = 2#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' resumeSparseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `enterDenseArrs` contract for level-0 `kissat_sparse_collect(h)`. -/
@[expose] public def sparseCollectCoreSpecWith
    (HFr : FullHdr → FullHdr → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      (DenseWatchLargeOk h vs ∨
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
          vs.arena vs.watch_vec vs.watch_stk) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.fuel = h.fuel →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        (r = 2#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.lit_mark = vs.lit_mark →
        (Eq (h'.At hp) ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `12`-array + `M6HdrExt` level-0 sparse contract for `kissat_search_propagate(h)`. -/
@[expose] public def searchPropagateSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h propSearchArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h propSearchArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' propSearchArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        h'.dense_mode = 0#64 → h'.arena_len = h.arena_len →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        h.trail_end.toNat ≤ h'.trail_end.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 1#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem searchPropagateSpec_xfree : Spec.XFree searchPropagateSpec := by xfree

/-- Framed `resumeSparseArrs` + `M6HdrExt` level-0 contract for `kissat_search_propagate(h)`. -/
@[expose] public def searchPropagateL0SpecWith
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h resumeSparseArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' resumeSparseArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.dense_mode = 0#64 →
        h.trail_end.toNat ≤ h'.trail_end.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 1#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.frame_trail = vs.frame_trail →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' resumeSparseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `enterDenseArrs` + `M6HdrExt` level-0 contract for `kissat_search_propagate(h)`. -/
@[expose] public def searchPropagateCoreSpecWith
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 1#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `resumeSparseArrs` contract for `kissat_sort_binary_watches(h)`. -/
@[expose] public def sortBinaryWatchesSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h resumeSparseArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h resumeSparseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (wstk' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with watch_stk := wstk' }
        wstk'.length = h.wcap.toNat →
        Level0WitnessInv F0 F_cur h vs' → DenseWatchLargeOk h vs' →
        (Eq (h.At hp) ⋆ ArrSet h resumeSparseArrs vs' ⋆ F hp h ⋆ R) m' →
        Q () m'

public abbrev sortBinaryWatchesSpec : Spec [i64] [] :=
  sortBinaryWatchesSpecWith denseEmpFrame

public theorem sortBinaryWatchesSpec_xfree : Spec.XFree sortBinaryWatchesSpec := by xfree

/-- Framed `enterDenseArrs` contract for `kissat_backtrack(h, 0)`. -/
@[expose] public def backtrackSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      target_lvl = 0#64 ∧ h.cur_level ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode → h'.oom = h.oom →
        h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        vs'.arena = vs.arena → vs'.last_learned = vs.last_learned →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.lit_mark = vs.lit_mark →
        (Eq (h'.At hp) ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev backtrackSpec : Spec [i64, i64] [] :=
  backtrackSpecWith denseEmpFrame

public theorem backtrackSpec_xfree : Spec.XFree backtrackSpec := by xfree

/-- Framed `enterDenseArrs` + `M6HdrExt` contract for level-0 `kissat_flush_trail(h)`. -/
@[expose] public def flushTrailSpecWith
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.lit_mark = vs.lit_mark →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public abbrev flushTrailSpec : Spec [i64] [i64] :=
  flushTrailSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame

public theorem flushTrailSpec_xfree : Spec.XFree flushTrailSpec := by xfree

/-- Framed `enterDenseArrs` contract for `kissat_flush_binary_watches(h)`. -/
@[expose] public def flushBinaryWatchesSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧ h.cur_level = 0#64 ∧
        h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          vs'.arena vs'.watch_vec vs'.watch_stk →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.fuel = h.fuel →
        h'.arena_len = h.arena_len → vs'.arena = vs.arena →
        vs'.last_learned = vs.last_learned →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.lit_mark = vs.lit_mark →
        (Eq (h'.At hp) ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev flushBinaryWatchesSpec : Spec [i64] [] :=
  flushBinaryWatchesSpecWith denseEmpFrame

public theorem flushBinaryWatchesSpec_xfree : Spec.XFree flushBinaryWatchesSpec := by xfree

/-! ## 4. Specialization Bridges from Canonical Specs to `*SpecWith denseEmpFrame` -/

private theorem arrSet_congr_filter_not_mem {h : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (heq : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h (as.filter (· ∉ sub)) vs' = ArrSet h (as.filter (· ∉ sub)) vs :=
  ArrSet.congr_vals fun a ha => heq a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)

private theorem patch_arrs_eq_of_mem {sub : List ArrayFieldTag} {vs vs' : ArrVals}
    (a : ArrayFieldTag) (ha : a ∈ sub) :
    (if a ∈ sub then vs' a else vs a) = vs' a := by
  simp [ha]

public theorem arenaPermEq_pres_nodup {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr
  obtain ⟨_, hg, hp⟩ := hperm.2 r hr
  rw [hg] at hng
  exact (hp.map (· / 2)).nodup_iff.mpr (hnd r hr hng)

public theorem arenaPermEq_pres_lastLearned {alen : Nat} {ar ar' ll : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hll : LastLearnedWf alen ar ll) :
    LastLearnedWf alen ar' ll := fun i hi => by
  rw [hperm.1]; exact hll i hi

public theorem sparseCollectL0SpecWith_of_spec :
    (sparseCollectL0SpecWith true DenseHdrFrame denseEmpFrame).Le sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hm6, hlen, hw, hw_src, hnd, hll, hdm, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := resumeSparseArrs) (vs := vs)
    sparseCollectArrs sparseCollectArrs_sub_resume resumeSparseArrs_nodup sparseCollectArrs_nodup]
    at hm
  have hfilt : resumeSparseArrs.filter (· ∉ sparseCollectArrs) = [.delayed, .glue_used] := by
    decide
  rw [hfilt] at hm
  simp only [denseEmpFrame, sep_emp, sep_assoc] at hm
  refine ⟨h, F0, F_cur, vs, ArrSet h [.delayed, .glue_used] vs ⋆ R, hb, hm6,
    arrLensOk_mono sparseCollectArrs_sub_resume hlen, hw,
    hw_src.imp denseWatchLargeOk_set_oom id, hnd, hdm,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hfr hb' hlen' hw' hwat' hnd' hll' hdm' hfl' _ hte' hr hr1 hr2 hm'
  let vs'' : ArrVals := { vs' with delayed := vs.delayed, glue_used := vs.glue_used }
  have hsc_eq : ArrSet h' sparseCollectArrs vs'' = ArrSet h' sparseCollectArrs vs' :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hdel_eq : ArrSet h' [.delayed, .glue_used] vs'' = ArrSet h [.delayed, .glue_used] vs := by
    rw [ArrSet.congr_hdr hfr.cfg.symm]; rfl
  have hlen'' : ArrLensOk h' resumeSparseArrs vs'' := fun a ha => by
    by_cases hs : a ∈ sparseCollectArrs
    · have he : vs'' a = vs' a := by cases a <;> first | rfl | exact absurd hs (by decide)
      rw [he]; exact hlen' a hs
    · have he : vs'' a = vs a := by
        cases a <;> first | rfl | exact absurd (by decide) hs | exact absurd ha (by decide)
      rw [he, expectedArrLen_congr_hdr hfr.cfg]; exact hlen a ha
  have hw'' : Level0WitnessInv F0 F_cur h' vs'' := { hw' with arena := hw'.arena }
  have hwat'' : DenseWatchLargeOk h' vs'' := hwat'
  refine hQ r h' vs'' m' hfr hb' hlen'' hw'' hwat'' hnd' hll' hdm' hfl' (fun _ =>
    hte') hr hr1 hr2 ?_
  rw [ArrSet.carve (h := h') (as := resumeSparseArrs) (vs := vs'')
    sparseCollectArrs sparseCollectArrs_sub_resume resumeSparseArrs_nodup sparseCollectArrs_nodup,
    hfilt, hsc_eq, hdel_eq]
  simp only [denseEmpFrame, sep_emp, sep_assoc]
  simpa only [sep_assoc] using hm'

public theorem sparseCollectCoreSpecWith_of_spec :
    (sparseCollectCoreSpecWith DenseHdrFrame denseEmpFrame).Le sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hm6, hlen, hw, hw_src, hnd, hll, hl0, hdm, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := enterDenseArrs) (vs := vs)
    sparseCollectArrs sparseCollectArrs_sub_enter enterDenseArrs_nodup sparseCollectArrs_nodup]
    at hm
  have hfilt : enterDenseArrs.filter (· ∉ sparseCollectArrs) =
      [.delayed, .lit_mark, .glue_used] := by decide
  rw [hfilt] at hm
  simp only [denseEmpFrame, sep_emp, sep_assoc] at hm
  refine ⟨h, F0, F_cur, vs,
    ArrSet h [.delayed, .lit_mark, .glue_used] vs ⋆ R,
    hb, hm6, arrLensOk_mono sparseCollectArrs_sub_enter hlen, hw.toLevel0 hl0,
    hw_src.imp denseWatchLargeOk_set_oom id, hnd, hdm,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hfr hb' hlen' hw' hwat' hnd' hll' hdm' hfl' hft0' hte' hr _ hr2 hm'
  let vs'' : ArrVals :=
    { vs' with delayed := vs.delayed, lit_mark := vs.lit_mark, glue_used := vs.glue_used }
  have hsc_eq : ArrSet h' sparseCollectArrs vs'' = ArrSet h' sparseCollectArrs vs' :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hrest_eq :
      ArrSet h' [.delayed, .lit_mark, .glue_used] vs'' =
      ArrSet h [.delayed, .lit_mark, .glue_used] vs := by
    rw [ArrSet.congr_hdr hfr.cfg.symm]
    exact ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hlen'' : ArrLensOk h' enterDenseArrs vs'' := fun a ha => by
    by_cases hs : a ∈ sparseCollectArrs
    · have he : vs'' a = vs' a := by cases a <;> first | rfl | exact absurd hs (by decide)
      rw [he]; exact hlen' a hs
    · have he : vs'' a = vs a := by
        cases a <;> first | rfl | exact absurd (by decide) hs | exact absurd ha (by decide)
      rw [he, expectedArrLen_congr_hdr hfr.cfg]; exact hlen a ha
  have hft0 : (vs''.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat := hft0'
  have hw'' : Level0WitnessInv F0 F_cur h' vs'' := { hw' with arena := hw'.arena }
  have hwat'' : DenseWatchLargeOk h' vs'' := hwat'
  refine hQ r h' vs'' m' hfr hb' hlen'' (Level0WitnessInv.toCore hw'' hft0) hwat'' hnd' hll'
    hw'.cur_level_zero hdm' hfl' hr hr2 rfl rfl ?_
  rw [ArrSet.carve (h := h') (as := enterDenseArrs) (vs := vs'')
    sparseCollectArrs sparseCollectArrs_sub_enter enterDenseArrs_nodup sparseCollectArrs_nodup,
    hfilt, hsc_eq, hrest_eq]
  simp only [denseEmpFrame, sep_emp, sep_assoc]
  simpa only [sep_assoc] using hm'

public theorem searchPropagateL0SpecWith_of_spec :
    (searchPropagateL0SpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hdm, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := resumeSparseArrs) (vs := vs)
    propSearchArrs propSearchArrs_sub_resume resumeSparseArrs_nodup propSearchArrs_nodup] at hm
  have hfilt : resumeSparseArrs.filter (· ∉ propSearchArrs) =
      [.frame_trail, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
       .last_learned, .scratch_buf, .q_prev, .q_next] := by decide
  rw [hfilt] at hm
  simp only [denseEmpFrame, sep_emp, sep_assoc] at hm
  refine ⟨h, F0, F_cur, ext, vs,
    ArrSet h [.frame_trail, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
      .last_learned, .scratch_buf, .q_prev, .q_next] vs ⋆ R,
    hm6g, hb, hm6c, arrLensOk_mono propSearchArrs_sub_resume hlen, hw, hwat, hnd, hdm,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hwat' hdm' halen' hperm' hte' hfl' hr hr1
    hgu hm'
  let vs'' : ArrVals :=
    { vs' with
      frame_trail := vs.frame_trail, phases_target := vs.phases_target,
      phases_best := vs.phases_best, heap := vs.heap, pos := vs.pos,
      q_stamp := vs.q_stamp, score := vs.score, last_learned := vs.last_learned,
      scratch_buf := vs.scratch_buf, q_prev := vs.q_prev, q_next := vs.q_next }
  have hps_eq : ArrSet h' propSearchArrs vs'' = ArrSet h' propSearchArrs vs' :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hrest_eq :
      ArrSet h' [.frame_trail, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
        .last_learned, .scratch_buf, .q_prev, .q_next] vs'' =
      ArrSet h [.frame_trail, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
        .last_learned, .scratch_buf, .q_prev, .q_next] vs := by
    rw [ArrSet.congr_hdr hfr.cfg.symm]
    exact ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hlen'' : ArrLensOk h' resumeSparseArrs vs'' := fun a ha => by
    by_cases hs : a ∈ propSearchArrs
    · have he : vs'' a = vs' a := by cases a <;> first | rfl | exact absurd hs (by decide)
      rw [he]; exact hlen' a hs
    · have he : vs'' a = vs a := by
        cases a <;> first | rfl | exact absurd (by decide) hs | exact absurd ha (by decide)
      rw [he, expectedArrLen_congr_hdr hfr.cfg]; exact hlen a ha
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs''.arena := by
    change ArenaVarsNodup h'.arena_len.toNat vs'.arena
    rw [halen']; exact arenaPermEq_pres_nodup hperm' hnd
  have hll' : LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    change LastLearnedWf h'.arena_len.toNat vs'.arena vs.last_learned
    rw [halen']; exact arenaPermEq_pres_lastLearned hperm' hll
  have hw'' : Level0WitnessInv F0 F_cur h' vs'' := { hw' with arena := hw'.arena }
  have hwat'' : DenseWatchLargeOk h' vs'' := hwat'
  refine hQ r h' ext' vs'' m' hm6g' hm6r' hfr hb' hlen'' hw'' hwat'' hnd' hll' hdm' hte' hfl' hr
    hr1 hgu rfl ?_
  rw [ArrSet.carve (h := h') (as := resumeSparseArrs) (vs := vs'')
    propSearchArrs propSearchArrs_sub_resume resumeSparseArrs_nodup propSearchArrs_nodup,
    hfilt, hps_eq, hrest_eq]
  simp only [denseEmpFrame, sep_emp, sep_assoc]
  simpa only [sep_assoc] using hm'

public theorem searchPropagateCoreSpecWith_of_spec :
    (searchPropagateCoreSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le
      searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hl0, hdm, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := enterDenseArrs) (vs := vs)
    propSearchArrs propSearchArrs_sub_enter enterDenseArrs_nodup propSearchArrs_nodup] at hm
  have hfilt : enterDenseArrs.filter (· ∉ propSearchArrs) =
      [.frame_trail, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
       .last_learned, .scratch_buf, .lit_mark, .q_prev, .q_next] := by decide
  rw [hfilt] at hm
  simp only [denseEmpFrame, sep_emp, sep_assoc] at hm
  refine ⟨h, F0, F_cur, ext, vs,
    ArrSet h [.frame_trail, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
      .last_learned, .scratch_buf, .lit_mark, .q_prev, .q_next] vs ⋆ R,
    hm6g, hb, hm6c, arrLensOk_mono propSearchArrs_sub_enter hlen, hw.toLevel0 hl0, hwat, hnd, hdm,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hwat' hdm' halen' hperm' hte' hfl' hr hr1
    hgu hm'
  let vs'' : ArrVals :=
    { vs' with
      frame_trail := vs.frame_trail, phases_target := vs.phases_target
      phases_best := vs.phases_best, heap := vs.heap, pos := vs.pos
      q_stamp := vs.q_stamp, score := vs.score, last_learned := vs.last_learned
      scratch_buf := vs.scratch_buf, lit_mark := vs.lit_mark,
      q_prev := vs.q_prev, q_next := vs.q_next }
  have hps_eq : ArrSet h' propSearchArrs vs'' = ArrSet h' propSearchArrs vs' :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hrest_eq :
      ArrSet h' [.frame_trail, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
        .last_learned, .scratch_buf, .lit_mark, .q_prev, .q_next] vs'' =
      ArrSet h [.frame_trail, .phases_target, .phases_best, .heap, .pos, .q_stamp, .score,
        .last_learned, .scratch_buf, .lit_mark, .q_prev, .q_next] vs := by
    rw [ArrSet.congr_hdr hfr.cfg.symm]
    exact ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hlen'' : ArrLensOk h' enterDenseArrs vs'' := fun a ha => by
    by_cases hs : a ∈ propSearchArrs
    · have he : vs'' a = vs' a := by cases a <;> first | rfl | exact absurd hs (by decide)
      rw [he]; exact hlen' a hs
    · have he : vs'' a = vs a := by
        cases a <;> first | rfl | exact absurd (by decide) hs | exact absurd ha (by decide)
      rw [he, expectedArrLen_congr_hdr hfr.cfg]; exact hlen a ha
  have hft0 : (vs''.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat := by
    have h0 := hw.frame_trail_lt 0 (Nat.zero_le _)
    change (vs.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat; omega
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs''.arena := by
    change ArenaVarsNodup h'.arena_len.toNat vs'.arena
    rw [halen']; exact arenaPermEq_pres_nodup hperm' hnd
  have hll' : LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    change LastLearnedWf h'.arena_len.toNat vs'.arena vs.last_learned
    rw [halen']; exact arenaPermEq_pres_lastLearned hperm' hll
  have hw'' : Level0WitnessInv F0 F_cur h' vs'' := { hw' with arena := hw'.arena }
  have hwat'' : DenseWatchLargeOk h' vs'' := hwat'
  refine hQ r h' ext' vs'' m' hm6g' hm6r' hfr hb' hlen'' (Level0WitnessInv.toCore hw'' hft0)
    hwat'' hnd' hll' hw'.cur_level_zero hdm' hfl' hr hr1 hgu ?_
  rw [ArrSet.carve (h := h') (as := enterDenseArrs) (vs := vs'')
    propSearchArrs propSearchArrs_sub_enter enterDenseArrs_nodup propSearchArrs_nodup,
    hfilt, hps_eq, hrest_eq]
  simp only [denseEmpFrame, sep_emp, sep_assoc]
  simpa only [sep_assoc] using hm'

/-! ## 5. Framed `Dense` Internal & Entry Specifications (`*SpecWith F`) -/

/-- Framed `watchLargeArrs` specification for `kissat_watch_large_clauses`. -/
@[expose] public def watchLargeSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchLargeOk h vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) =
          []) ∧
      (Eq (h.At hp) ⋆ ArrSet h watchLargeArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
        let vs' := { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        WatchLargeOk h' ar' vs.values vs.level wvec' wstk' wsort' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
        (h'.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' oom'
            h.cur_vars.toNat l (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)))
              →
        ArenaPermEq h.arena_len.toNat vs.arena ar' →
        (Eq (h'.At hp) ⋆ ArrSet h' watchLargeArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Parametric-frame callee contract for `kissat_dense_propagate_literal` (used by
`kissat_dense_propagate_wp_framed`). -/
@[expose] public def densePropLitCallSpecWith
    (Pre : FullHdr → ArrVals → Prop)
    (PFr : FullHdr → FullHdr → ArrVals → ArrVals → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i32] [.bool] :=
  fun (hp, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      Pre h vs ∧ DenseHdrBounds h ∧ ArrLensOk h densePropArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        PFr h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.propagated = h.propagated → h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (ok = true → h'.inconsistent = h.inconsistent) →
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed specification for `kissat_dense_propagate_literal`. -/
@[expose] public def densePropLitSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i32] [.bool] :=
  fun (hp, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h densePropArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.propagated = h.propagated → h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (ok = true → h'.inconsistent = h.inconsistent) →
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed specification for `kissat_dense_propagate`. -/
@[expose] public def densePropSpecWith
    (Pre : FullHdr → ArrVals → Prop)
    (PFr : FullHdr → FullHdr → ArrVals → ArrVals → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      Pre h vs ∧ DenseHdrBounds h ∧ ArrLensOk h densePropArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        PFr h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = true ↔ h'.inconsistent = 0#64) →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Parametric-frame callee contract for `kissat_dense_propagate_unit` (used by
`kissat_dense_flush_units_wp_framed`). -/
@[expose] public def densePropUnitCallSpecWith
    (Pre : FullHdr → ArrVals → Prop)
    (PFr : FullHdr → FullHdr → ArrVals → ArrVals → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i32] [.bool] :=
  fun (hp, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      Pre h vs ∧ DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h denseUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        PFr h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed specification for `kissat_dense_propagate_unit`. -/
@[expose] public def densePropUnitSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64, i32] [.bool] :=
  fun (hp, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h denseUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed specification for `kissat_dense_flush_units`. -/
@[expose] public def denseFlushUnitsSpecWith
    (Pre : FullHdr → ArrVals → Prop)
    (PFr : FullHdr → FullHdr → ArrVals → ArrVals → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      Pre h vs ∧ DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h denseUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        PFr h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed specification for `kissat_resume_sparse_nosort` and `kissat_resume_sparse_mode`. -/
@[expose] public def resumeSparseSpecWith (_trackTrail : Bool)
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h resumeSparseArrs vs ∧
      (∃ F_cur, Level0WitnessInv F0 F_cur h vs) ∧
      (vs.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' resumeSparseArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        (r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.dense_mode = 0#64 →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((vs.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat →
          (vs'.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' resumeSparseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed specification for `kissat_enter_dense_mode_extended`. -/
@[expose] public def enterDenseExSpecWith
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool] [.bool] :=
  fun (hp, _connect_large, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
        (ok = false → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed specification for `kissat_enter_dense_mode`. -/
@[expose] public def enterDenseSpecWith
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
        (ok = false → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-! ## 6. Exact Equivalences Between `Spec.Dense.*` and `*SpecWith denseEmpFrame` -/

private def emptyArrVals : ArrVals :=
  { values := [], lit_mark := [], mark := [], flags := [], level := [], reason := [],
    trail := [], trail_pos := [], tmp_lits := [], min_clr := [], frame_trail := [],
    frame_dec := [], watch_vec := [], repr := [], min_stk := [], arena := [], watch_stk := [],
    walk_vals := [], phases := [], phases_target := [], phases_best := [], walk_best := [],
    heap := [], pos := [], shrink_stk := [], q_prev := [], q_next := [], q_stamp := [],
    wsort := [], work_stk1 := [], work_stk2 := [], tarjan_mark := [], tarjan_reach := [],
    score := [], sim_sig := [], glue_used := [], last_learned := [], delayed := [],
    red_refs := [], extend_stk := [], scratch_buf := [] }

public theorem watchLargeClausesSpec_le_framed :
    Spec.Collect.watchLargeClausesSpec.Le (watchLargeSpecWith denseEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F_cur, ar, vals, lvl, wvec, wstk, wsort, R, hok, ha, hnd, hsrch, hw, hpairs, hm, hQ⟩
  let vs : ArrVals :=
    { emptyArrVals with
      arena := ar, values := vals, level := lvl, watch_vec := wvec,
      watch_stk := wstk, wsort := wsort }
  refine ⟨h, F_cur, vs, R, hok, ha, hnd, hsrch, hw, hpairs, ?_, ?_⟩
  · simp only [watchLargeArrs, ArrSet.cons, ArrSet.nil, arrAtom, denseEmpFrame, sep_emp, sep_assoc]
    simpa only [vs, sep_assoc] using hm
  · intro oom' wlen' wusable' ar' wvec' wstk' wsort' m' h' vs' hok' ha' hsrch' hw' hwat' hperm'
      hm'
    refine hQ oom' wlen' wusable' ar' wvec' wstk' wsort' m' hok' ha' hsrch' hw' hwat' hperm' ?_
    rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl] at hm'
    simp only [watchLargeArrs, ArrSet.cons, ArrSet.nil, arrAtom, denseEmpFrame, sep_emp, sep_assoc]
      at hm'
    simpa only [h', vs', vs, sep_assoc] using hm'

public theorem densePropLitSpec_le_framed :
    densePropagateLiteralSpec.Le (densePropLitSpecWith denseEmpFrame) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hnd, hdm, hm, hQ⟩
  exact ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hnd, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' vs' m' hfr hb' hlen' hw' hnd' hpr hte hff htt hm' =>
      hQ ok h' vs' m' hfr hb' hlen' hw' hnd' hpr hte hff htt
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem densePropLitCallSpecWith_le_spec :
    (densePropLitCallSpecWith (fun _ _ => True) DensePropFrame denseEmpFrame).Le
      densePropagateLiteralSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, _, hb, hlen, hw, hnd, hdm, hm, hQ⟩
  exact ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hnd, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' vs' m' hfr hb' hlen' hw' hnd' hpr hte hff htt hm' =>
      hQ ok h' vs' m' hfr hb' hlen' hw' hnd' hpr hte hff htt
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem densePropSpec_le_framed :
    densePropagateSpec.Le (densePropSpecWith (fun _ _ => True) DensePropFrame denseEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hnd, hdm, hm, hQ⟩
  exact ⟨h, F0, F_cur, vs, R, trivial, hb, hlen, hw, hnd, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' vs' m' hfr hb' hlen' hw' hnd' hte hiff hff hm' =>
      hQ ok h' vs' m' hfr hb' hlen' hw' hnd' hte hiff hff
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem densePropUnitSpec_le_framed :
    densePropagateUnitSpec.Le (densePropUnitSpecWith denseEmpFrame) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hnd, hl0, hdm, hm, hQ⟩
  exact ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hnd, hl0, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' hff hm' =>
      hQ ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' hff
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem densePropUnitCallSpecWith_le_spec :
    (densePropUnitCallSpecWith (fun _ _ => True) DensePropFrame denseEmpFrame).Le
      densePropagateUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, _, hb, hlen, hw, hnd, hl0, hdm, hm, hQ⟩
  exact ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hnd, hl0, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' hff hm' =>
      hQ ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' hff
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem denseFlushUnitsSpec_le_framed :
    denseFlushUnitsSpec.Le
      (denseFlushUnitsSpecWith (fun _ _ => True) DenseFlushFrame denseEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hnd, hl0, hdm, hm, hQ⟩
  exact ⟨h, F0, F_cur, vs, R, trivial, hb, hlen, hw, hnd, hl0, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' hff hm' =>
      hQ ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' hff
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem resumeSparseNosortSpec_le_framed :
    resumeSparseNosortSpec.Le
      (resumeSparseSpecWith true DenseHdrFrame M6ExtW2aRel denseEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hft0, hnd, hll, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hft0, hnd, hll, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hwat' hnd' hll' hdm' hfl' hr h20
        hgu hft hm' =>
      hQ r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hnd' hll' hdm' hwat' hfl' hr h20
        hgu hft (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem resumeSparseSpecWith_le_nosort :
    (resumeSparseSpecWith true DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le
      resumeSparseNosortSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hft0, hnd, hll, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hft0, hnd, hll, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hnd' hll' hdm' hwat' hfl' hr h20
        hgu hft hm' =>
      hQ r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hwat' hnd' hll' hdm' hfl'
        hr h20 hgu hft (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem resumeSparseModeSpec_le_framed :
    resumeSparseModeSpec.Le (resumeSparseSpecWith true DenseHdrFrame M6ExtW2aRel denseEmpFrame) :=
  resumeSparseNosortSpec_le_framed

public theorem enterDenseExSpec_le_framed :
    enterDenseModeExtendedSpec.Le
      (enterDenseExSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame) := by
  rintro ⟨hp, cl, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfl' hl0' hw' htt hff
        hwat' hgu hlm hm' =>
      hQ ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfl' hl0' hw' htt hff hwat' hgu hlm
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem enterDenseExSpecWith_le_spec :
    (enterDenseExSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le
      enterDenseModeExtendedSpec := by
  rintro ⟨hp, cl, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfl' hl0' hw' htt hff
        hwat' hgu hlm hm' =>
      hQ ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfl' hl0' hw' htt hff hwat' hgu hlm
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem enterDenseSpec_le_framed :
    enterDenseModeSpec.Le (enterDenseSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfl' hl0' hw' htt hff
        hwat' hgu hlm hm' =>
      hQ ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfl' hl0' hw' htt hff hwat' hgu hlm
        (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem dense_flushTrail_le_propSearch :
    flushTrailSpec.Le Spec.PropSearch.flushTrailSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, ⟨F_cur, hw⟩, hwat, hnd, hll, hcl0, hdm, hm, hQ⟩
  have hsub : Spec.PropSearch.flushTrailArrs ⊆ enterDenseArrs := by decide
  have hfilt : enterDenseArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs) =
      [.last_learned, .scratch_buf, .lit_mark] := by decide
  rw [ArrSet.carve (h := h) (as := enterDenseArrs) (vs := vs)
    Spec.PropSearch.flushTrailArrs hsub enterDenseArrs_nodup (by decide), hfilt] at hm
  simp only [denseEmpFrame, sep_emp, sep_assoc] at hm
  refine ⟨F0, F_cur, h, ext, vs, ArrSet h [.last_learned, .scratch_buf, .lit_mark] vs ⋆ R,
    hm6g, Spec.PropSearch.PropSearchHdrBounds.ofDenseCaps hb hm6c,
    arrLensOk_mono hsub hlen, hw, hwat, hnd, hdm, ?_, ?_⟩
  · unfold Spec.PropSearch.FlushTrailM6Mem
    exact sep_cast hm (by ac_rfl)
  · intro r h' ext' vs' m' hm6g' hm6s' hfp' hb' hlen' _ hgu' hcw_ex _ _ hwat' hnd' hperm'
      hfr_cases _ hfl' _ _ _ h20 h0 h1 hm'
    let vs'' : ArrVals :=
      { vs' with
        last_learned := vs.last_learned
        scratch_buf := vs.scratch_buf
        lit_mark := vs.lit_mark }
    have hft_eq : ArrSet h' Spec.PropSearch.flushTrailArrs vs'' =
        ArrSet h' Spec.PropSearch.flushTrailArrs vs' :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    have hrest_eq : ArrSet h' [.last_learned, .scratch_buf, .lit_mark] vs'' =
        ArrSet h [.last_learned, .scratch_buf, .lit_mark] vs := by
      rw [ArrSet.congr_hdr hfp'.cfg.symm]; rfl
    have hlen'' : ArrLensOk h' enterDenseArrs vs'' := fun a ha => by
      by_cases hf : a ∈ Spec.PropSearch.flushTrailArrs
      · have he : vs'' a = vs' a := by cases a <;> first | rfl | exact absurd hf (by decide)
        rw [he]; exact hlen' a hf
      · have he : vs'' a = vs a := by
          cases a <;> first | rfl | exact absurd (by decide) hf | exact absurd ha (by decide)
        rw [he, expectedArrLen_congr_hdr hfp'.cfg]; exact hlen a ha
    obtain ⟨F_cur', hcw'⟩ := hcw_ex
    have hcw'' : CoreWitnessInv F0 F_cur' h' vs'' := { hcw' with arena := hcw'.arena }
    have hwat'' : DenseWatchLargeOk h' vs'' := hwat'
    have hll' : LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
      change LastLearnedWf h'.arena_len.toNat vs'.arena vs.last_learned
      rw [hfp'.arena_len]; exact arenaPermEq_pres_lastLearned hperm' hll
    have hcl0' : h'.cur_level = 0#64 := by
      rcases hfr_cases with rfl | rfl | rfl
      · exact (h0 rfl).1
      · exact (h1 rfl).1
      · exact (h20 rfl).2.2.2 hcl0
    refine hQ r h' ext' vs'' m' hm6g' hm6s'.toW2aRel hfp'.toDenseHdrFrame hb'.dense hlen''
      ⟨F_cur', hcw''⟩ hwat'' hnd' hll' hcl0' (hfp'.dense_mode.trans hdm) hfl' hgu' rfl ?_
    unfold Spec.PropSearch.FlushTrailM6Mem at hm'
    rw [ArrSet.carve (h := h') (as := enterDenseArrs) (vs := vs'')
      Spec.PropSearch.flushTrailArrs hsub enterDenseArrs_nodup (by decide),
      hfilt, hft_eq, hrest_eq]
    simp only [denseEmpFrame, sep_emp, sep_assoc]
    exact sep_cast hm' (by ac_rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
