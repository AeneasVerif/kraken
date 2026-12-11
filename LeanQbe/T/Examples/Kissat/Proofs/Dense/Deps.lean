/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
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
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_opts
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_extended
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_cong
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_mode
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_nosort
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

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
open LeanQbe.T.Examples.Kissat.Spec.Lib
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

/-- Exact `19`-array footprint of `kissat_search_propagate`. -/
@[expose] public def propSearchArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos,
   .watch_vec, .arena, .watch_stk, .phases, .q_prev, .q_next, .q_stamp,
   .heap, .pos, .score, .glue_used, .wsort, .delayed]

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
  have hm1 := ArrSet.carve_mem hsub hnd (by decide) hp h vs
    (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm :
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm1
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (as.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs ⋆ R,
    hmv, hwc, hcv, hwl,
    hlen .watch_vec (hsub (by decide)), hlen .watch_stk (hsub (by decide)),
    hlen .wsort (hsub (by decide)), hlay, hc1, hc2, sep_cast hm1 (by ac_rfl), ?_⟩
  intro ok wlen' wusable' wvec' wstk' wsort' m' _ hpost hm'
  let h' := (h.set_wlen wlen').set_wusable wusable'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hm_sub : (Eq (h'.At hp) ⋆ ArrSet h' [.watch_vec, .watch_stk, .wsort] vs' ⋆
      (ArrSet h (as.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs ⋆ R)) m' := by
    rw [ArrSet.congr_hdr (h := h') (h' := h) (rfl : h'.CfgEq h)]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, vs', sep_emp]
    exact sep_cast hm' (by ac_rfl)
  have hm_out := ArrSet.merge_eq_mem hsub hnd (by decide) hp (rfl : h.CfgEq h')
    (fun _ hn =>
      (ArrVals.get_set_of_not_mem (a := .wsort) (by decide) hn).trans <|
      (ArrVals.get_set_of_not_mem (a := .watch_stk) (by decide) hn).trans <|
        ArrVals.get_set_of_not_mem (a := .watch_vec) (by decide) hn) hm_sub
  exact hQ ok wlen' wusable' wvec' wstk' wsort' m' hpost
    (by simpa only [denseEmpFrame, arrset_simp, sep_emp, sep_assoc] using hm_out)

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
        (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64)
        (qp' qn' hp' ps' : List (BitVec 32)) (m' : Mem 64),
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        qp'.length = h.max_vars.toNat → qn'.length = h.max_vars.toNat →
        hp'.length = h.max_vars.toNat → ps'.length = h.max_vars.toNat →
        let v := lit.toNat / 2
        let h' := (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
          unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
          ql').set_heap_len hl'
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', level := vs.level.set v 0#32
            reason := vs.reason.set v 0xFFFFFFFF#32
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
            phases := phases', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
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
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.dense_mode = 0#64 → h'.fuel = h.fuel →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        (r = 1#64 → h.trail_end.toNat < h'.trail_end.toNat) →
        (r = 2#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem sparseCollectSpec_xfree : Spec.XFree sparseCollectSpec := by xfree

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
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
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
        h'.first_reducible = h.first_reducible →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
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
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' resumeSparseArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.dense_mode = 0#64 →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 1#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.frame_trail = vs.frame_trail →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' resumeSparseArrs vs' ⋆ F hp h' ⋆ R) m' →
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
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      target_lvl = 0#64 ∧ h.cur_level ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode → h'.oom = h.oom →
        h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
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
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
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
        h'.arena_len = h.arena_len → h'.first_reducible = h.first_reducible →
        vs'.arena = vs.arena →
        vs'.last_learned = vs.last_learned →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        vs'.lit_mark = vs.lit_mark →
        (Eq (h'.At hp) ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev flushBinaryWatchesSpec : Spec [i64] [] :=
  flushBinaryWatchesSpecWith denseEmpFrame

public theorem flushBinaryWatchesSpec_xfree : Spec.XFree flushBinaryWatchesSpec := by xfree

/-! ## 4. Specialization Bridges from Canonical Specs to `*SpecWith denseEmpFrame` -/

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

public theorem arenaPermEq_pres_firstReducible {alen : Nat} {fred : BitVec 64}
    {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hfrok : FirstReducibleOk alen fred ar) :
    FirstReducibleOk alen fred ar' := by
  unfold FirstReducibleOk at hfrok ⊢
  rwa [hperm.1]

public theorem sparseCollectCoreSpecWith_of_spec :
    (sparseCollectCoreSpecWith DenseHdrFrame denseEmpFrame).Le sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hm6, hlen, hw, hw_src, hnd, _hll, hl0, hdm, hm, hQ⟩
  have hm1 := ArrSet.carve_mem sparseCollectArrs_sub_enter enterDenseArrs_nodup
    sparseCollectArrs_nodup hp h vs
    (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm :
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ R) m)
  refine ⟨h, F0, F_cur, vs, ArrSet h (enterDenseArrs.filter (· ∉ sparseCollectArrs)) vs ⋆ R,
    hb, hm6, ArrLensOk.subset sparseCollectArrs_sub_enter hlen, hw.toLevel0 hl0,
    hw_src.imp denseWatchLargeOk_set_oom id, hnd, hdm, hm1, ?_⟩
  intro r h' vs' m' hfr hb' hlen' hw' hwat' hnd' hll' hfrok' hdm' hfl' _ hr _ hr2 hm'
  let vs'' : ArrVals := ArrVals.patch sparseCollectArrs vs vs'
  have hm_out := ArrSet.merge_patch_mem sparseCollectArrs_sub_enter enterDenseArrs_nodup
    sparseCollectArrs_nodup hp hfr.cfg hm'
  have hlen'' : ArrLensOk h' enterDenseArrs vs'' := ArrLensOk.patch hfr.cfg hlen hlen'
  have hw'' : Level0WitnessInv F0 F_cur h' vs'' :=
    have e_va : vs''.values = vs'.values := ArrVals.patch_get_of_mem (a := .values) (by decide)
    have e_lv : vs''.level = vs'.level := ArrVals.patch_get_of_mem (a := .level) (by decide)
    have e_rs : vs''.reason = vs'.reason := ArrVals.patch_get_of_mem (a := .reason) (by decide)
    have e_tr : vs''.trail = vs'.trail := ArrVals.patch_get_of_mem (a := .trail) (by decide)
    have e_tp : vs''.trail_pos = vs'.trail_pos :=
      ArrVals.patch_get_of_mem (a := .trail_pos) (by decide)
    have e_wv : vs''.watch_vec = vs'.watch_vec :=
      ArrVals.patch_get_of_mem (a := .watch_vec) (by decide)
    have e_ar : vs''.arena = vs'.arena := ArrVals.patch_get_of_mem (a := .arena) (by decide)
    have e_ws : vs''.watch_stk = vs'.watch_stk :=
      ArrVals.patch_get_of_mem (a := .watch_stk) (by decide)
    { ext_sound := hw'.ext_sound, inconsistent_sound := hw'.inconsistent_sound
      arena := e_ar ▸ hw'.arena, watches := e_ar ▸ e_wv ▸ e_ws ▸ hw'.watches
      cur_level_zero := hw'.cur_level_zero
      trail_lits_lt := e_tr ▸ hw'.trail_lits_lt, trail_vars_nodup := e_tr ▸ hw'.trail_vars_nodup
      vals_domain := e_va ▸ hw'.vals_domain, vals_neg_iff := e_va ▸ hw'.vals_neg_iff
      trail_vals_true := e_va ▸ e_tr ▸ hw'.trail_vals_true
      vals_lvl_zero := e_va ▸ e_lv ▸ hw'.vals_lvl_zero
      vals_level0_sound := e_va ▸ hw'.vals_level0_sound
      trail_pos_inv := e_tr ▸ e_tp ▸ hw'.trail_pos_inv
      vals_level0_rsn_none := e_va ▸ e_rs ▸ hw'.vals_level0_rsn_none
      srch_ok := e_ar ▸ hw'.srch_ok }
  have e_ar : vs''.arena = vs'.arena := ArrVals.patch_get_of_mem (a := .arena) (by decide)
  have e_ll : vs''.last_learned = vs'.last_learned :=
    ArrVals.patch_get_of_mem (a := .last_learned) (by decide)
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar
      (ArrVals.patch_get_of_mem (a := .watch_vec) (by decide))
      (ArrVals.patch_get_of_mem (a := .watch_stk) (by decide))
  refine hQ r h' vs'' m' hfr hb' hlen'' hw''.toCore0 hwat'' (e_ar ▸ hnd') (e_ar ▸ e_ll ▸ hll')
    (e_ar ▸ hfrok') hw'.cur_level_zero hdm' hfl' hr hr2
    (congrArg (·[23]?) (ArrVals.patch_get_of_not_mem (a := .glue_used) (by decide)))
    (ArrVals.patch_get_of_not_mem (a := .lit_mark) (by decide)) ?_
  simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm_out

public theorem searchPropagateL0SpecWith_of_spec :
    (searchPropagateL0SpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm, hm, hQ⟩
  have hm1 := ArrSet.carve_mem propSearchArrs_sub_resume resumeSparseArrs_nodup
    propSearchArrs_nodup hp h vs
    (by
      dsimp only [denseEmpFrame] at hm
      exact sep_cast hm (by simp only [sep_emp, sep_assoc]; ac_rfl) :
      (Eq (h.At hp) ⋆ ArrSet h resumeSparseArrs vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m)
  refine ⟨h, F0, F_cur, ext, vs, ArrSet h (resumeSparseArrs.filter (· ∉ propSearchArrs)) vs ⋆ R,
    hm6g, hb, hm6c, ArrLensOk.subset propSearchArrs_sub_resume hlen, hw, hwat, hnd, hdm,
    sep_cast hm1 (by ac_rfl), ?_⟩
  intro r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hwat' hdm' halen' hfred' hperm' hfl' hr hr1
    hgu hm'
  let vs'' : ArrVals := ArrVals.patch propSearchArrs vs vs'
  have hm_out := ArrSet.merge_patch_mem propSearchArrs_sub_resume resumeSparseArrs_nodup
    propSearchArrs_nodup hp hfr.cfg
    (sep_cast hm' (by ac_rfl) :
      (Eq (h'.At hp) ⋆ ArrSet h' propSearchArrs vs' ⋆
        (ArrSet h (resumeSparseArrs.filter (· ∉ propSearchArrs)) vs ⋆
          (array64 (hp - 2304#64) ext' ⋆ R))) m')
  have hlen'' : ArrLensOk h' resumeSparseArrs vs'' := ArrLensOk.patch hfr.cfg hlen hlen'
  have e_ar : vs''.arena = vs'.arena := ArrVals.patch_get_of_mem (a := .arena) (by decide)
  have e_ll : vs''.last_learned = vs.last_learned :=
    ArrVals.patch_get_of_not_mem (a := .last_learned) (by decide)
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs''.arena := by
    rw [e_ar, halen']; exact arenaPermEq_pres_nodup hperm' hnd
  have hll' : LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    rw [e_ar, e_ll, halen']; exact arenaPermEq_pres_lastLearned hperm' hll
  have hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs''.arena := by
    rw [e_ar, halen', hfred']; exact arenaPermEq_pres_firstReducible hperm' hfrok
  have hw'' : Level0WitnessInv F0 F_cur h' vs'' :=
    have e_va : vs''.values = vs'.values := ArrVals.patch_get_of_mem (a := .values) (by decide)
    have e_lv : vs''.level = vs'.level := ArrVals.patch_get_of_mem (a := .level) (by decide)
    have e_rs : vs''.reason = vs'.reason := ArrVals.patch_get_of_mem (a := .reason) (by decide)
    have e_tr : vs''.trail = vs'.trail := ArrVals.patch_get_of_mem (a := .trail) (by decide)
    have e_tp : vs''.trail_pos = vs'.trail_pos :=
      ArrVals.patch_get_of_mem (a := .trail_pos) (by decide)
    have e_wv : vs''.watch_vec = vs'.watch_vec :=
      ArrVals.patch_get_of_mem (a := .watch_vec) (by decide)
    have e_ws : vs''.watch_stk = vs'.watch_stk :=
      ArrVals.patch_get_of_mem (a := .watch_stk) (by decide)
    { ext_sound := hw'.ext_sound, inconsistent_sound := hw'.inconsistent_sound
      arena := e_ar ▸ hw'.arena, watches := e_ar ▸ e_wv ▸ e_ws ▸ hw'.watches
      cur_level_zero := hw'.cur_level_zero
      trail_lits_lt := e_tr ▸ hw'.trail_lits_lt, trail_vars_nodup := e_tr ▸ hw'.trail_vars_nodup
      vals_domain := e_va ▸ hw'.vals_domain, vals_neg_iff := e_va ▸ hw'.vals_neg_iff
      trail_vals_true := e_va ▸ e_tr ▸ hw'.trail_vals_true
      vals_lvl_zero := e_va ▸ e_lv ▸ hw'.vals_lvl_zero
      vals_level0_sound := e_va ▸ hw'.vals_level0_sound
      trail_pos_inv := e_tr ▸ e_tp ▸ hw'.trail_pos_inv
      vals_level0_rsn_none := e_va ▸ e_rs ▸ hw'.vals_level0_rsn_none
      srch_ok := e_ar ▸ hw'.srch_ok }
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar
      (ArrVals.patch_get_of_mem (a := .watch_vec) (by decide))
      (ArrVals.patch_get_of_mem (a := .watch_stk) (by decide))
  refine hQ r h' ext' vs'' m' hm6g' hm6r' hfr hb' hlen'' hw'' hwat'' hnd' hll' hfrok' hdm' hfl'
    hr hr1
    (by rw [show vs''.glue_used = vs'.glue_used from
      ArrVals.patch_get_of_mem (a := .glue_used) (by decide)]; exact hgu)
    (ArrVals.patch_get_of_not_mem (a := .frame_trail) (by decide)) ?_
  dsimp only [denseEmpFrame]
  exact sep_cast hm_out (by simp only [sep_emp, sep_assoc]; ac_rfl)

/-! ## 5. Framed `Dense` Internal & Entry Specifications (`*SpecWith F`) -/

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
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' resumeSparseArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        (r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.dense_mode = 0#64 →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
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
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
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
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-! ## 6. Exact Equivalences Between `Spec.Dense.*` and `*SpecWith denseEmpFrame` -/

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
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hnd, hll, hfrok, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hnd, hll, hfrok, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hwat' hnd' hll' hfrok' hdm' hfl' hr h20
        hgu hm' =>
      hQ r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hnd' hll' hfrok' hdm' hwat' hfl' hr h20
        hgu (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem resumeSparseSpecWith_le_nosort :
    (resumeSparseSpecWith true DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le
      resumeSparseNosortSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hnd, hll, hfrok, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hnd, hll, hfrok, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hnd' hll' hfrok' hdm' hwat' hfl' hr h20
        hgu hm' =>
      hQ r h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hw' hwat' hnd' hll' hfrok' hdm' hfl'
        hr h20 hgu (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem resumeSparseModeSpec_le_framed :
    resumeSparseModeSpec.Le (resumeSparseSpecWith true DenseHdrFrame M6ExtW2aRel denseEmpFrame) :=
  resumeSparseNosortSpec_le_framed

public theorem enterDenseExSpec_le_framed :
    enterDenseModeExtendedSpec.Le
      (enterDenseExSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame) := by
  rintro ⟨hp, cl, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff
        hwat' hgu hlm hm' =>
      hQ ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff hwat'
        hgu hlm (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem enterDenseExSpecWith_le_spec :
    (enterDenseExSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le
      enterDenseModeExtendedSpec := by
  rintro ⟨hp, cl, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff
        hwat' hgu hlm hm' =>
      hQ ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff hwat'
        hgu hlm (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem enterDenseSpec_le_framed :
    enterDenseModeSpec.Le (enterDenseSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff
        hwat' hgu hlm hm' =>
      hQ ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff hwat'
        hgu hlm (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem dense_flushTrail_le_propSearch :
    flushTrailSpec.Le Spec.PropSearch.flushTrailSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, ⟨F_cur, hw⟩, hwat, hnd, hll, hfrok, hcl0, hdm,
      hm, hQ⟩
  have hsub : Spec.PropSearch.flushTrailArrs ⊆ enterDenseArrs := by decide
  have hm1 := ArrSet.carve_mem hsub enterDenseArrs_nodup (by decide) hp h vs
    (by
      dsimp only [denseEmpFrame] at hm
      exact sep_cast hm (by simp only [sep_emp, sep_assoc]; ac_rfl) :
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (enterDenseArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆ R,
    hm6g, Spec.PropSearch.PropSearchHdrBounds.ofDenseCaps hb hm6c,
    ArrLensOk.subset hsub hlen, hw, fun _ => hwat, hnd, hdm, ?_, ?_⟩
  · unfold Spec.PropSearch.FlushTrailM6Mem
    exact sep_cast hm1 (by ac_rfl)
  · intro r h' ext' vs' m' hm6g' hm6s' hfp' hb' hlen' _ hgu' hcw_ex _ _ hwat' hnd' hperm'
      hfr_cases _ hfl' _ _ _ h20 h0 h1 hm'
    let vs'' : ArrVals := ArrVals.patch Spec.PropSearch.flushTrailArrs vs vs'
    have hm_out := ArrSet.merge_patch_mem hsub enterDenseArrs_nodup (by decide) hp hfp'.cfg
      (by
        unfold Spec.PropSearch.FlushTrailM6Mem at hm'
        exact sep_cast hm' (by ac_rfl) :
        (Eq (h'.At hp) ⋆ ArrSet h' Spec.PropSearch.flushTrailArrs vs' ⋆
          (ArrSet h (enterDenseArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆
            (array64 (hp - 2304#64) ext' ⋆ R))) m')
    have hlen'' : ArrLensOk h' enterDenseArrs vs'' := ArrLensOk.patch hfp'.cfg hlen hlen'
    obtain ⟨F_cur', hcw'⟩ := hcw_ex
    have e_va : vs''.values = vs'.values := ArrVals.patch_get_of_mem (a := .values) (by decide)
    have e_lv : vs''.level = vs'.level := ArrVals.patch_get_of_mem (a := .level) (by decide)
    have e_rs : vs''.reason = vs'.reason := ArrVals.patch_get_of_mem (a := .reason) (by decide)
    have e_tr : vs''.trail = vs'.trail := ArrVals.patch_get_of_mem (a := .trail) (by decide)
    have e_tp : vs''.trail_pos = vs'.trail_pos :=
      ArrVals.patch_get_of_mem (a := .trail_pos) (by decide)
    have e_ft : vs''.frame_trail = vs'.frame_trail :=
      ArrVals.patch_get_of_mem (a := .frame_trail) (by decide)
    have e_wv : vs''.watch_vec = vs'.watch_vec :=
      ArrVals.patch_get_of_mem (a := .watch_vec) (by decide)
    have e_ar : vs''.arena = vs'.arena := ArrVals.patch_get_of_mem (a := .arena) (by decide)
    have e_ws : vs''.watch_stk = vs'.watch_stk :=
      ArrVals.patch_get_of_mem (a := .watch_stk) (by decide)
    have e_ll : vs''.last_learned = vs.last_learned :=
      ArrVals.patch_get_of_not_mem (a := .last_learned) (by decide)
    have hcw'' : CoreWitnessInv F0 F_cur' h' vs'' :=
      { ext_sound := hcw'.ext_sound, inconsistent_sound := hcw'.inconsistent_sound
        arena := e_ar ▸ hcw'.arena, watches := e_ar ▸ e_wv ▸ e_ws ▸ hcw'.watches
        cur_level_le := hcw'.cur_level_le
        trail_lits_lt := e_tr ▸ hcw'.trail_lits_lt, trail_vars_nodup := e_tr ▸ hcw'.trail_vars_nodup
        vals_domain := e_va ▸ hcw'.vals_domain, vals_neg_iff := e_va ▸ hcw'.vals_neg_iff
        trail_vals_true := e_va ▸ e_tr ▸ hcw'.trail_vals_true
        vals_pos_on_trail := e_va ▸ e_lv ▸ e_tr ▸ hcw'.vals_pos_on_trail
        vals_lvl_le := e_va ▸ e_lv ▸ hcw'.vals_lvl_le
        dec_earliest := e_tr ▸ e_lv ▸ e_rs ▸ hcw'.dec_earliest
        levels_inhabited := e_tr ▸ e_lv ▸ hcw'.levels_inhabited
        vals_level0_sound := e_va ▸ e_lv ▸ hcw'.vals_level0_sound
        trail_pos_inv := e_tr ▸ e_tp ▸ hcw'.trail_pos_inv
        vals_level0_rsn_none := e_va ▸ e_lv ▸ e_rs ▸ hcw'.vals_level0_rsn_none
        frame_trail_lt := e_ft ▸ hcw'.frame_trail_lt
        frame_trail_mono := e_ft ▸ hcw'.frame_trail_mono
        frame_trail_before_lt := e_ft ▸ e_tr ▸ e_lv ▸ hcw'.frame_trail_before_lt
        reason_inv := e_va ▸ e_rs ▸ e_tr ▸ e_lv ▸ e_ar ▸ hcw'.reason_inv
        reason_lit_mem := e_tr ▸ e_rs ▸ e_ar ▸ hcw'.reason_lit_mem
        srch_ok := e_ar ▸ hcw'.srch_ok }
    have hwat'' : DenseWatchLargeOk h' vs'' :=
      denseWatchLargeOk_congr (hwat'.1 hwat) rfl rfl rfl rfl e_ar e_wv e_ws
    have hll' : LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
      rw [e_ar, e_ll, hfp'.arena_len]; exact arenaPermEq_pres_lastLearned hperm' hll
    have hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs''.arena := by
      have hfred : h'.first_reducible = h.first_reducible := by rw [hfp'.exact_eq]; rfl
      rw [e_ar, hfp'.arena_len, hfred]; exact arenaPermEq_pres_firstReducible hperm' hfrok
    have hcl0' : h'.cur_level = 0#64 := by
      rcases hfr_cases with rfl | rfl | rfl
      · exact (h0 rfl).1
      · exact (h1 rfl).1
      · exact (h20 rfl).2.2.2 hcl0
    refine hQ r h' ext' vs'' m' hm6g' hm6s'.toW2aRel hfp'.toDenseHdrFrame hb'.dense hlen''
      ⟨F_cur', hcw''⟩ hwat'' (e_ar ▸ hnd') hll' hfrok' hcl0' (hfp'.dense_mode.trans hdm) hfl'
      (by rw [show vs''.glue_used = vs'.glue_used from
        ArrVals.patch_get_of_mem (a := .glue_used) (by decide)]; exact hgu')
      (ArrVals.patch_get_of_not_mem (a := .lit_mark) (by decide)) ?_
    dsimp only [denseEmpFrame]
    exact sep_cast hm_out (by simp only [sep_emp, sep_assoc]; ac_rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
