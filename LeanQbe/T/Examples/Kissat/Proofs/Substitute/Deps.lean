/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.Base
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_tarjan_pop_scc
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_determine_representatives
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_eliminate_vars
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_weaken_binary
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_set_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_search_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Small-Footprint & Framed Callee Contracts for `Proofs.Substitute` (`Proofs.Substitute.Deps`)

Provides:
1. `SubstExtraFrame`, `SubstExtraFrameOk`, `substEmpFrame`, and `substEmpFrame_ok`.
2. Canonical small-footprint contracts for unported upstream callees (`substAssignUnitSpec`,
   `substAddBinSpec`, `substBacktrackSpec`) alongside existing `Spec.Arena.arenaNextSpec`,
   `Spec.Extend.weakenBinarySpec`, `Spec.Internal.kissatDeactivateVariableSpec`,
   `Proofs.Dense.sparseCollectSpec`, and `Proofs.Dense.searchPropagateSpec`.
3. Framed `*SpecWith` interfaces for all external and internal callees plus `substEmpFrame`
   specialization bridges.

`set_option framecalc.check true`, zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`,
zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. `SubstExtraFrame` & Sub-Footprint Tag Lists -/

/-- Caller-owned extra spatial frame carried outside `SubstMem` / `SubstM6Mem`. -/
public abbrev SubstExtraFrame : Type := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Framing invariance: `F hp h` depends only on `DenseHdrFrame`-preserved header fields. -/
@[expose] public def SubstExtraFrameOk (F : SubstExtraFrame) : Prop :=
  ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h'

/-- Tarjan-specific framing invariance: `F hp h` depends only on header fields outside
`{tmp_cnt, inconsistent, res_sz, ant_sz}`. -/
@[expose] public def TarjanExtraFrameOk (F : SubstExtraFrame) : Prop :=
  ∀ hp h0 h, h = (((h0.set_tmp_cnt h.tmp_cnt).set_inconsistent h.inconsistent).set_res_sz
    h.res_sz).set_ant_sz h.ant_sz → F hp h0 = F hp h

/-- Operations on an abstract header-frame relation for `kissat_substitute_wp_framed`. -/
public structure SubstHFrOps (HFr : FullHdr → FullHdr → Prop) : Prop where
  refl : ∀ h, HFr h h
  trans : ∀ {h₁ h₂ h₃}, HFr h₁ h₂ → HFr h₂ h₃ → HFr h₁ h₃
  cfg : ∀ {h₁ h₂}, HFr h₁ h₂ → h₁.CfgEq h₂
  of_dense : ∀ {h₁ h₂}, DenseHdrFrame h₁ h₂ → HFr h₁ h₂

public theorem substHdrFrame_ops : SubstHFrOps SubstHdrFrame :=
  ⟨substHdrFrame_refl, substHdrFrame_trans, fun h => h.cfg, substHdrFrame_of_dense⟩

/-- Operations on an abstract M6 extension relation for `kissat_substitute_wp_framed`. -/
public structure SubstExtRelOps (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop) : Prop where
  refl : ∀ ext, ExtRel ext ext
  trans : ∀ {e₁ e₂ e₃}, ExtRel e₁ e₂ → ExtRel e₂ e₃ → ExtRel e₁ e₃
  of_w2a : ∀ {e₁ e₂}, M6ExtW2aRel e₁ e₂ → ExtRel e₁ e₂

public theorem m6ExtW2aRel_ops : SubstExtRelOps M6ExtW2aRel :=
  ⟨m6ExtW2aRel_refl, m6ExtW2aRel_trans, fun h => h⟩

/-- Empty frame predicate (`fun _ _ => emp`) for canonical unframed `Proofs.Substitute.cert`. -/
@[expose] public def substEmpFrame : SubstExtraFrame := fun _ _ => emp

public theorem substEmpFrame_ok : SubstExtraFrameOk substEmpFrame := fun _ _ _ _ => rfl

public theorem substEmpFrame_tarjan_ok : TarjanExtraFrameOk substEmpFrame := fun _ _ _ _ => rfl

private theorem subst_m6Geom_wm4Write {hp : BitVec 64} {ext : List (BitVec 64)}
    (hg : M6Geom hp ext) (v : BitVec 64) : M6Geom hp (wm4Write ext v) := by
  unfold wm4Write
  split
  · exact hg.set wm4Word _
  · exact hg

private theorem subst_m6ExtW2aRel_wm4Write (ext : List (BitVec 64)) (v : BitVec 64) :
    M6ExtW2aRel ext (wm4Write ext v) := by
  intro ⟨hlen, h0⟩
  unfold wm4Write
  rw [ite_eq_left h0]
  refine ⟨⟨by rw [List.length_set]; exact hlen, ?_⟩, fun k hk1 _ => ?_⟩
  · rw [List.getElem?_set_ne (by decide : wm4Word ≠ 0)]; exact h0
  · rw [List.getElem?_set_ne (by unfold wm4Word; omega)]

/-- Exact `3`-array footprint of `kissat_weaken_binary`. -/
@[expose] public def weakenBinArrs : List ArrayFieldTag :=
  [.values, .level, .extend_stk]

/-- Exact `8`-array footprint of `kissat_deactivate_variable`. -/
@[expose] public def deactivateArrs : List ArrayFieldTag :=
  [.values, .flags, .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

public theorem assignUnitArrs_nodup : Spec.Clause.assignUnitArrs.Nodup := by decide
public theorem assignUnit_sub_substElim : Spec.Clause.assignUnitArrs ⊆ substElimArrs := by decide
public theorem assignUnit_sub_substBins : Spec.Clause.assignUnitArrs ⊆ substBinsArrs := by decide
public theorem assignUnit_sub_substClauses :
    Spec.Clause.assignUnitArrs ⊆ substClausesArrs := by decide
public theorem assignUnit_sub_subst : Spec.Clause.assignUnitArrs ⊆ substArrs := by decide
public theorem addBinRawArrs_nodup : addBinRawArrs.Nodup := by decide
public theorem watchPushArrs_nodup : Spec.Watch.watchPushArrs.Nodup := by decide
public theorem weakenBinArrs_nodup : weakenBinArrs.Nodup := by decide
public theorem deactivateArrs_nodup : deactivateArrs.Nodup := by decide
public theorem addBinRaw_sub_substClauses : addBinRawArrs ⊆ substClausesArrs := by decide
public theorem watchPush_sub_substBins : Spec.Watch.watchPushArrs ⊆ substBinsArrs := by decide
public theorem weakenBin_sub_substElim : weakenBinArrs ⊆ substElimArrs := by decide
public theorem deactivate_sub_substElim : deactivateArrs ⊆ substElimArrs := by decide
public theorem propSearch_sub_substElim : Spec.PropSearch.propSearchArrs ⊆ substElimArrs := by
  decide
public theorem propSearch_sub_substBins : Spec.PropSearch.propSearchArrs ⊆ substBinsArrs := by
  decide
public theorem propSearch_sub_substClauses :
    Spec.PropSearch.propSearchArrs ⊆ substClausesArrs := by decide
public theorem propSearch_sub_subst : Spec.PropSearch.propSearchArrs ⊆ substArrs := by decide
public theorem watchLarge_sub_subst : watchLargeArrs ⊆ substArrs := by decide
public theorem flushTrailArrs_nodup : Spec.PropSearch.flushTrailArrs.Nodup := by decide
public theorem flushTrail_sub_subst : Spec.PropSearch.flushTrailArrs ⊆ substArrs := by decide

/-! ## 2. Canonical Small-Footprint Specs for Unported External Callees -/

/-- Exact `17`-array (`denseUnitArrs`) level-`0` sparse contract for `kissat_assign_unit(h, lit)`.
-/
@[expose] public def substAssignUnitSpec : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      (SubstMem hp h denseUnitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        (DenseWatchLargeOk (h.set_oom 1#64) vs → DenseWatchLargeOk (h'.set_oom 1#64) vs') →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 →
        h'.fuel = h.fuel → h'.arena_len = h.arena_len → vs'.arena = vs.arena →
        (lit.toNat < 2 * h.cur_vars.toNat → ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (SubstMem hp h' denseUnitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem substAssignUnitSpec_xfree : Spec.XFree substAssignUnitSpec := by xfree

/-- Exact `17`-array (`denseUnitArrs`) contract for `kissat_backtrack(h, 0)`. -/
@[expose] public def substBacktrackSpec : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ target_lvl = 0#64 ∧ h.cur_level ≠ 0#64 ∧
      (SubstMem hp h denseUnitArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode →
        h'.fuel = h.fuel → h'.arena_len = h.arena_len → vs'.arena = vs.arena →
        (SubstMem hp h' denseUnitArrs vs' ⋆ R) m' →
        Q () m'

public theorem substBacktrackSpec_xfree : Spec.XFree substBacktrackSpec := by xfree

/-! ## 3. Framed External Callee Interfaces (`*SpecWith`) -/

/-- Framed `ArrSet` contract for `kissat_arena_next(h, cref)`. -/
@[expose] public def arenaNextSpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64, i32] [i32] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h as vs ∧
      (SubstMem hp h as vs ⋆ F hp h ⋆ R) m ∧
      Q (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ()) m

/-- Framed `substElimArrs` contract for `kissat_weaken_binary(h, blk, other)`. -/
@[expose] public def weakenBinarySpecWith (F : SubstExtraFrame) : Spec [i64, i32, i32] [.bool] :=
  fun (hp, _blk, _other, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substElimArrs vs ∧
      (SubstMem hp h substElimArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SubstHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' substElimArrs vs' →
        h'.inconsistent = h.inconsistent → h'.arena_len = h.arena_len → h'.wlen = h.wlen →
        h'.dense_mode = h.dense_mode → h'.cur_level = h.cur_level →
        h'.trail_end = h.trail_end → h'.fuel = h.fuel → h'.oom = h.oom →
        vs'.values = vs.values → vs'.level = vs.level → vs'.reason = vs.reason →
        vs'.trail = vs.trail → vs'.trail_pos = vs.trail_pos →
        vs'.frame_trail = vs.frame_trail → vs'.watch_vec = vs.watch_vec →
        vs'.arena = vs.arena → vs'.watch_stk = vs.watch_stk → vs'.repr = vs.repr →
        vs'.glue_used = vs.glue_used →
        (SubstMem hp h' substElimArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substElimArrs` contract for `kissat_deactivate_variable(h, v, flag)`. -/
@[expose] public def deactivateVarSpecWith (F : SubstExtraFrame) : Spec [i64, i32, i32] [] :=
  fun (hp, v, _flag, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substElimArrs vs ∧ v.toNat < h.cur_vars.toNat ∧
      (SubstMem hp h substElimArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SubstHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' substElimArrs vs' →
        h'.inconsistent = h.inconsistent → h'.arena_len = h.arena_len → h'.wlen = h.wlen →
        h'.dense_mode = h.dense_mode → h'.cur_level = h.cur_level →
        h'.trail_end = h.trail_end → h'.fuel = h.fuel → h'.oom = h.oom →
        vs'.values = vs.values → vs'.level = vs.level → vs'.reason = vs.reason →
        vs'.trail = vs.trail → vs'.trail_pos = vs.trail_pos →
        vs'.frame_trail = vs.frame_trail → vs'.watch_vec = vs.watch_vec →
        vs'.arena = vs.arena → vs'.watch_stk = vs.watch_stk → vs'.repr = vs.repr →
        vs'.glue_used = vs.glue_used →
        (SubstMem hp h' substElimArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed `as`-indexed level-`0` sparse contract for `kissat_assign_unit(h, lit)`. -/
@[expose] public def assignUnitSpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      (SubstMem hp h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' as vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        (DenseWatchLargeOk (h.set_oom 1#64) vs → DenseWatchLargeOk (h'.set_oom 1#64) vs') →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 →
        h'.fuel = h.fuel → h'.arena_len = h.arena_len → vs'.arena = vs.arena →
        (∀ a ∈ as, a ∉ Spec.Clause.assignUnitArrs → vs' a = vs a) →
        (lit.toNat < 2 * h.cur_vars.toNat → ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (SubstMem hp h' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `as`-indexed contract for `kissat_new_binary_clause_raw(h, a, b)`. -/
@[expose] public def addBinRawSpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64, i32, i32] [i64] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
          ar vs.watch_vec vs.watch_stk) ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
      (SubstMem hp h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' as vs' →
        AddBinRawPost F_cur h h' vs vs' r →
        h' = Spec.Clause.addBinRawHdr h h'.wlen h'.wusable h'.num_binary h'.oom →
        (∀ t ∈ as, t ∉ addBinRawArrs → vs' t = vs t) →
        (SubstMem hp h' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `as`-indexed contract for `kissat_push_watch(h, lit, w0, w1, cnt)`. -/
@[expose] public def substPushWatchSpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (SubstMem hp h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64)
        (m' : Mem 64),
        let h' := Spec.Watch.pushWatchHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        Spec.Watch.WatchHdrBounds h' → ArrLensOk h' as vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (ok = true →
          lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
          watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
          (∀ k < watchSize vs.watch_vec lit.toNat,
            wstk'[watchOff wvec' lit.toNat + k]? =
              vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0 ∧
          (cnt.toNat = 2 →
            wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? = some w1)) →
        (ok = false →
          (lit.toNat < 2 * h.cur_vars.toNat →
            watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
            ∀ k < watchSize vs.watch_vec lit.toNat,
              wstk'[watchOff wvec' lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
            (wvec' = vs.watch_vec ∧ wstk' = vs.watch_stk ∧ wlen' = h.wlen ∧
              wu' = h.wusable ∧ wsort' = vs.wsort) ∨ wu' = 0#64)) →
        (SubstMem hp h' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `as`-indexed contract for `kissat_defrag_vectors(h)`. -/
@[expose] public def defragVectorsSpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (SubstMem hp h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := Spec.Watch.defragHdr h wlen'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        Spec.Watch.WatchHdrBounds h' → ArrLensOk h' as vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (SubstMem hp h' as vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed `M6HdrExt` contract for `kissat_get_watermark4(h)`. -/
@[expose] public def substGetWm4SpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      (SubstM6Mem hp h ext as vs ⋆ F hp h ⋆ R) m ∧
      ∀ r : BitVec 64, r = wm4Read ext → (SubstM6Mem hp h ext as vs ⋆ F hp h ⋆ R) m → Q (r, ()) m

/-- Framed `M6HdrExt` contract for `kissat_set_watermark4(h, v)`. -/
@[expose] public def substSetWm4SpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64, i64] [] :=
  fun (hp, v, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      (SubstM6Mem hp h ext as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        ext' = wm4Write ext v →
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        (SubstM6Mem hp h ext' as vs ⋆ F hp h ⋆ R) m' → Q () m'

/-- Framed `M6HdrExt` contract for `kissat_get_watermark(h, kind)` (`kind < 8`). -/
@[expose] public def substGetWmSpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64, i64] [i64] :=
  fun (hp, kind, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      kind.toNat < 8 ∧ M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      (SubstM6Mem hp h ext as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → (M6ExtInitOk ext → ext' = ext) →
        (SubstM6Mem hp h ext' as vs ⋆ F hp h ⋆ R) m' → Q (r, ()) m'

/-- Framed `as`-indexed + `M6HdrExt` level-`0` sparse contract for `kissat_search_propagate(h)`. -/
@[expose] public def propSearchSpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (SubstM6Mem hp h ext as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → DenseHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' as vs' → CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 →
        h'.arena_len = h.arena_len → ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (.repr ∈ as → vs'.repr = vs.repr) → (.lit_mark ∈ as → vs'.lit_mark = vs.lit_mark) →
        (.last_learned ∈ as → vs'.last_learned = vs.last_learned) →
        (.glue_used ∈ as → vs'.glue_used[23]? = vs.glue_used[23]?) →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 1#64 → F0.Unsat) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        (SubstM6Mem hp h' ext' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `substArrs` level-`0` sparse contract for `kissat_watch_large_clauses(h)`. -/
@[expose] public def substWatchLargeSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchLargeOk h vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort ∧
      SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧
      (∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) =
          []) ∧
      h.cur_level = 0#64 ∧
      (SubstMem hp h substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        HFr h h' → SubstHdrBounds h' → ArrLensOk h' substArrs vs' →
        SubstSparseInvW F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        h'.cur_level = 0#64 → h'.fuel = h.fuel →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstMem hp h' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed `substArrs` + `M6HdrExt` level-`0` contract for `kissat_flush_trail(h)`. -/
@[expose] public def substFlushTrailSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧ h.cur_level = 0#64 ∧
      (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → HFr h h' → SubstHdrBounds h' →
        ArrLensOk h' substArrs vs' → SubstSparseInv F0 h' vs' →
        DenseWatchLargeOk h' vs' → h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `substArrs` contract for `kissat_backtrack(h, 0)`. -/
@[expose] public def backtrackSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      target_lvl = 0#64 ∧ h.cur_level ≠ 0#64 ∧
      (SubstMem hp h substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        HFr h h' → SubstHdrBounds h' → ArrLensOk h' substArrs vs' →
        SubstSparseInvW F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        h'.cur_level = 0#64 → h'.fuel = h.fuel →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstMem hp h' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-! ## 4. Framed Internal `Substitute` Contracts (`*SpecWith`) -/

/-- Framed `tarjanSccArrs` contract for `kissat_tarjan_pop_scc` (called inside
`kissat_determine_representatives`). -/
@[expose] public def tarjanPopSccSpecWith (F : SubstExtraFrame)
    (P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop := fun _ _ _ => True) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, root_lit, lit, mark_root, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (k0 : Nat) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h tarjanSccArrs vs ∧ P_w F_cur vs.watch_vec vs.watch_stk ∧
      h.inconsistent = 0#64 ∧
      root_lit.toNat < 2 * h.cur_vars.toNat ∧ lit.toNat < 2 * h.cur_vars.toNat ∧
      h.tmp_cnt.toNat ≤ 2 * h.cur_vars.toNat ∧ h.res_sz.toNat ≤ h.max_vars.toNat ∧
      k0 < h.tmp_cnt.toNat ∧ vs.work_stk1[k0]?.getD 0#32 = lit ∧
      (∀ j, k0 < j → j < h.tmp_cnt.toNat → vs.work_stk1[j]?.getD 0#32 ≠ lit) ∧
      (∀ j < h.tmp_cnt.toNat, (vs.work_stk1[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
        LitEquiv (cnfOfClauses F_cur) (vs.work_stk1[j]?.getD 0#32).toNat lit.toNat) ∧
      PartialReprInv F_cur h.cur_vars.toNat vs.repr ∧
      UnitsSoundInv F_cur h.cur_vars.toNat vs.shrink_stk h.res_sz.toNat ∧
      (mark_root ≠ 0xFFFFFFFF#32 →
        (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
          BinReach (cnfOfClauses F_cur) root_lit.toNat (vs.work_stk1[j]?.getD 0#32).toNat) ∧
        (∀ l < 2 * h.cur_vars.toNat,
          mark_root.toNat ≤ (vs.tarjan_mark[l]?.getD 0#32).toNat →
          BinReach (cnfOfClauses F_cur) root_lit.toNat l)) ∧
      (SubstMem hp h tarjanSccArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (failed' : Bool) (inc' res_sz' : BitVec 64)
        (repr' trc' units' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz res_sz').set_inconsistent inc'
        let vs' := { vs with repr := repr', tarjan_reach := trc', shrink_stk := units' }
        repr'.length = 2 * h.max_vars.toNat →
        trc'.length = 2 * h.max_vars.toNat →
        units'.length = h.max_vars.toNat →
        res_sz'.toNat ≤ h.max_vars.toNat →
        PartialReprInv F_cur h.cur_vars.toNat repr' →
        UnitsSoundInv F_cur h.cur_vars.toNat units' res_sz'.toNat →
        (inc' = 0#64 ∨ inc' = 1#64) →
        (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
        (inc' = 0#64 →
          (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
            let x := (vs.work_stk1[j]?.getD 0#32).toNat
            repr'[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
            trc'[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
          (∀ l < 2 * h.cur_vars.toNat,
            (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat → (vs.work_stk1[j]?.getD 0#32).toNat ≠ l) →
            repr'[l]? = vs.repr[l]? ∧ trc'[l]? = vs.tarjan_reach[l]?)) →
        (SubstMem hp h' tarjanSccArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (failed', ()) m'

/-- Framed `tarjanSccArrs` contract for `kissat_determine_representatives`. -/
@[expose] public def tarjanSccSpecWith (F : SubstExtraFrame)
    (P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop := fun _ _ _ => True) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (ar : List (BitVec 32)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h tarjanSccArrs vs ∧ P_w F_cur vs.watch_vec vs.watch_stk ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        ar vs.watch_vec vs.watch_stk ∧
      (h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat) ∧
      (SubstMem hp h tarjanSccArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r tc' inc' rsz' asz' : BitVec 64)
        (repr' tmk' trc' ws1' ws2' wsort' sstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := (((h.set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz').set_ant_sz asz'
        let vs' :=
          { vs with
            repr := repr', tarjan_mark := tmk', tarjan_reach := trc'
            work_stk1 := ws1', work_stk2 := ws2', wsort := wsort', shrink_stk := sstk' }
        ArrLensOk h' tarjanSccArrs vs' →
        r = rsz' → r.toNat ≤ h.max_vars.toNat →
        (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
        UnitsSoundInv F_cur h.cur_vars.toNat sstk' r.toNat →
        (inc' = 0#64 → ReprEquiv F_cur h.cur_vars.toNat repr') →
        (∀ l < 2 * h.cur_vars.toNat,
          tmk'[l]?.getD 0#32 = 0#32 ∧ trc'[l]?.getD 0#32 = 0#32) →
        (SubstMem hp h' tarjanSccArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `substArrs` callee contract for `kissat_determine_representatives` inside
`kissat_substitute`. -/
@[expose] public def tarjanSccCallSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧ h.cur_level = 0#64 ∧
      (SubstMem hp h substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        HFr h h' → SubstHdrBounds h' → ArrLensOk h' substArrs vs' →
        SubstSparseInvW F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        h'.cur_level = 0#64 → h'.fuel = h.fuel →
        r.toNat ≤ h.max_vars.toNat →
        UnitsSoundInv F_cur h'.cur_vars.toNat vs'.shrink_stk r.toNat →
        (h'.inconsistent = 0#64 → ReprEquiv F_cur h'.cur_vars.toNat vs'.repr) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstMem hp h' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `substElimArrs` contract for `kissat_substitute_eliminate_vars`. -/
@[expose] public def substElimVarsSpecWith (F : SubstExtraFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64, i64] [.bool] :=
  fun (hp, ucnt, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substElimArrs vs ∧
      SubstCoreInvW F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      ucnt.toNat ≤ h.max_vars.toNat ∧
      UnitsSoundInv F_cur h.cur_vars.toNat vs.shrink_stk ucnt.toNat ∧
      (SubstM6Mem hp h ext substElimArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → SubstHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substElimArrs vs' → SubstCoreInvW F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' → h'.fuel.toNat ≤ h.fuel.toNat → h'.arena_len = h.arena_len →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substElimArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substArrs` callee contract for `kissat_substitute_eliminate_vars` inside
`kissat_substitute`. -/
@[expose] public def substElimVarsCallSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64, i64] [.bool] :=
  fun (hp, ucnt, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧ h.cur_level = 0#64 ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧ ucnt.toNat ≤ h.max_vars.toNat ∧
      UnitsSoundInv F_cur h.cur_vars.toNat vs.shrink_stk ucnt.toNat ∧
      (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → HFr h h' → SubstHdrBounds h' →
        ArrLensOk h' substArrs vs' → SubstSparseInvW F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' → h'.cur_level = 0#64 →
        h'.fuel.toNat ≤ h.fuel.toNat → ReprEquiv F_cur h'.cur_vars.toNat vs'.repr →
        (ok = false → F0.Unsat) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substBinsArrs` + `M6HdrExt` contract for `kissat_substitute_binaries`. -/
@[expose] public def substBinsSpecWith (F : SubstExtraFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substBinsArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → DenseHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substBinsArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.arena_len = h.arena_len →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
        (ok = true → h'.oom = 0#64 → ∀ l < 2 * h'.cur_vars.toNat,
          arenaWatchLargePairs vs'.watch_stk
            (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substArrs` + `M6HdrExt` callee contract for `kissat_substitute_binaries` inside
`kissat_substitute`. -/
@[expose] public def substBinsCallSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      h.cur_level = 0#64 ∧ ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → HFr h h' → SubstHdrBounds h' →
        ArrLensOk h' substArrs vs' →
        SubstSparseInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
        (ok = true → h'.oom = 0#64 → ∀ l < 2 * h'.cur_vars.toNat,
          arenaWatchLargePairs vs'.watch_stk
            (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substClausesArrs` + `M6HdrExt` contract for `kissat_substitute_clauses`. -/
@[expose] public def substClausesSpecWith (F : SubstExtraFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substClausesArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      (h.oom = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstM6Mem hp h ext substClausesArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → DenseHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substClausesArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.arena_len = h.arena_len →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        (ok = false → F0.Unsat) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substArrs` + `M6HdrExt` callee contract for `kissat_substitute_clauses` inside
`kissat_substitute`. -/
@[expose] public def substClausesCallSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      (h.oom = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) ∧
      h.cur_level = 0#64 ∧ ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → HFr h h' → SubstHdrBounds h' →
        ArrLensOk h' substArrs vs' →
        SubstSparseInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        (ok = false → F0.Unsat) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substArrs` + `M6HdrExt` contract for `kissat_substitute`. -/
@[expose] public def substituteSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInv F0 h vs ∧ ((h.oom = 0#64 ∨ h.cur_level ≠ 0#64) → DenseWatchLargeOk h vs) ∧
      (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → HFr h h' → SubstHdrBounds h' →
        ArrLensOk h' substArrs vs' → SubstSparseInv F0 h' vs' →
        (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') → h'.cur_level = 0#64 →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-! ## 5. `Spec.XFree` Proofs -/

public theorem tarjanPopSccSpec_xfree : Spec.XFree tarjanPopSccSpec := by xfree
public theorem tarjanSccSpec_xfree : Spec.XFree tarjanSccSpec := by xfree
public theorem substElimVarsSpec_xfree : Spec.XFree substElimVarsSpec := by xfree
public theorem substBinsSpec_xfree : Spec.XFree substBinsSpec := by xfree
public theorem substClausesSpec_xfree : Spec.XFree substClausesSpec := by xfree
public theorem substituteSpec_xfree : Spec.XFree substituteSpec := by xfree

/-! ## 6. Specialization Bridges at `F = substEmpFrame` -/

public theorem arenaNextSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (har : .arena ∈ as) :
    (arenaNextSpecWith as substEmpFrame).Le arenaNextSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm, hQ⟩
  have hsub : ([.arena] : List ArrayFieldTag) ⊆ as := by intro a ha; simp at ha; subst ha; exact har
  have hm1 := substMem_carve_sub hnd hsub (by decide) hp h vs (substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm)
  simp only [SubstMem, ArrSet.cons, ArrSet.nil, arrAtom, substEmpFrame, sep_emp, sep_assoc] at hm1
  have hac := hb.arena_cap_lt; unfold dimacsBound at hac
  refine ⟨h, vs.arena, ArrSet h (as.filter (· ∉ [.arena])) vs ⋆ R,
    ⟨hb.arena_len_le, hlen .arena har, by omega⟩, by framecalc using hm1, hQ⟩

public theorem weakenBinarySpecWith_of_spec :
    (weakenBinarySpecWith substEmpFrame).Le weakenBinarySpec := by
  rintro ⟨hp, blk, other, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm, hQ⟩
  have hm1 := substMem_carve_sub substElimArrs_nodup weakenBin_sub_substElim weakenBinArrs_nodup
    hp h vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  have hsub_eq : ∀ h0 vs0, ArrSet h0 weakenBinArrs vs0 =
      (array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.level vs0.level ⋆
        array (t := i32) h0.extend_stk vs0.extend_stk) := fun h0 vs0 => by
    simp only [weakenBinArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
  unfold SubstMem substEmpFrame at hm1
  rw [hsub_eq] at hm1
  have hmx := hb.dense.max_vars_lt; have hec := hb.extend_cap_lt
  unfold dimacsBound at hmx hec
  refine ⟨h, vs.values, vs.level, vs.extend_stk,
    ArrSet h (substElimArrs.filter (· ∉ weakenBinArrs)) vs ⋆ R,
    ⟨hlen .values (by decide), hlen .level (by decide), hlen .extend_stk (by decide),
      hb.extend_len_le, hb.dense.cur_vars_le, by omega, by omega⟩,
    by framecalc using hm1, ?_⟩
  intro ok el' ext' m' hel_len hel_le _ hm'
  let h' := h.set_extend_len el'
  let vs' := { vs with extend_stk := ext' }
  have hm2 : (SubstMem hp h' weakenBinArrs vs' ⋆
      ArrSet h (substElimArrs.filter (· ∉ weakenBinArrs)) vs ⋆ substEmpFrame hp h' ⋆ R) m' := by
    unfold SubstMem substEmpFrame; rw [hsub_eq]; dsimp only [h', vs']; framecalc using hm'
  have hm3 := substMem_merge_sub substElimArrs_nodup weakenBin_sub_substElim weakenBinArrs_nodup
    hp (h := h) (h' := h') rfl (vs := vs) (vs' := vs') (Rest := substEmpFrame hp h' ⋆ R)
    (by simpa only [sep_assoc] using hm2)
  have hvs_eq : mergeArrVals weakenBinArrs vs' vs = vs' := by cases vs; rfl
  rw [hvs_eq] at hm3
  have hfr : SubstHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb' : SubstHdrBounds h' :=
    { dense := { hb.dense with }, caps := { hb.caps with }, tmp_len_le := hb.tmp_len_le
      min_clr_len_le := hb.min_clr_len_le, extend_cap_lt := hb.extend_cap_lt
      extend_len_le := hel_le }
  have hlen' : ArrLensOk h' substElimArrs vs' := fun a ha => by
    cases a with
    | extend_stk => exact hel_len.trans (hlen .extend_stk (by decide))
    | _ => exact hlen _ ha
  exact hQ ok h' vs' m' hfr hb' hlen' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (by framecalc using hm3)

public theorem deactivateVarSpecWith_of_spec :
    (deactivateVarSpecWith substEmpFrame).Le kissatDeactivateVariableSpec := by
  rintro ⟨hp, v, flag, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hv_lt, hm, hQ⟩
  have hm1 := substMem_carve_sub substElimArrs_nodup deactivate_sub_substElim deactivateArrs_nodup
    hp h vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  have hsub_eq : ∀ h0 vs0, ArrSet h0 deactivateArrs vs0 =
      (array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.flags vs0.flags ⋆
       array (t := i32) h0.q_prev vs0.q_prev ⋆ array (t := i32) h0.q_next vs0.q_next ⋆
       array (t := i32) h0.q_stamp vs0.q_stamp ⋆ array (t := i32) h0.heap vs0.heap ⋆
       array (t := i32) h0.pos vs0.pos ⋆ array64 h0.score vs0.score) := fun h0 vs0 => by
    simp only [deactivateArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
  unfold SubstMem substEmpFrame at hm1
  rw [hsub_eq] at hm1
  have hmx := hb.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hb.dense.cur_vars_le
  have hlv : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlf : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hlqp : vs.q_prev.length = h.max_vars.toNat := hlen .q_prev (by decide)
  have hlqn : vs.q_next.length = h.max_vars.toNat := hlen .q_next (by decide)
  have hlqs : vs.q_stamp.length = h.max_vars.toNat := hlen .q_stamp (by decide)
  have hlhp : vs.heap.length = h.max_vars.toNat := hlen .heap (by decide)
  have hlps : vs.pos.length = h.max_vars.toNat := hlen .pos (by decide)
  have hlsc : vs.score.length = h.max_vars.toNat := hlen .score (by decide)
  refine ⟨h, vs.values, vs.flags, vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.score,
    ArrSet h (substElimArrs.filter (· ∉ deactivateArrs)) vs ⋆ R,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by unfold deactivateMem; framecalc using hm1, ?_⟩
  simp only [show ¬ h.cur_vars.toNat ≤ v.toNat by omega, ↓reduceIte]
  intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' hfl hqp hqn hhp hps hm'
  let h' :=
    (((((h.set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
      qss').set_q_first qf').set_q_last ql').set_heap_len hl'
  let vs' : ArrVals :=
    { vs with flags := fl', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
  have hfr : DenseHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' : ArrLensOk h' substElimArrs vs' := fun a ha => by
    cases a <;> first
      | (change fl'.length = _; rw [hfl]; exact hlf)
      | (change qp'.length = _; rw [hqp]; exact hlqp)
      | (change qn'.length = _; rw [hqn]; exact hlqn)
      | (change hp'.length = _; rw [hhp]; exact hlhp)
      | (change ps'.length = _; rw [hps]; exact hlps)
      | exact hlen _ ha
  have hm2 : (SubstMem hp h' deactivateArrs vs' ⋆
      ArrSet h (substElimArrs.filter (· ∉ deactivateArrs)) vs ⋆ substEmpFrame hp h' ⋆ R) m' := by
    unfold deactivateMem at hm'
    unfold SubstMem substEmpFrame; rw [hsub_eq]; dsimp only [h', vs'] at hm' ⊢; framecalc using hm'
  have hm3 := substMem_merge_sub substElimArrs_nodup deactivate_sub_substElim deactivateArrs_nodup
    hp (h := h) (h' := h') rfl (vs := vs) (vs' := vs') (Rest := substEmpFrame hp h' ⋆ R)
    (by simpa only [sep_assoc] using hm2)
  have hvs_eq : mergeArrVals deactivateArrs vs' vs = vs' := by cases vs; rfl
  rw [hvs_eq] at hm3
  exact hQ h' vs' m' (substHdrFrame_of_dense hfr)
    (substHdrBounds_of_denseFrame hfr { hb.dense with } hb)
    hlen' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by framecalc using hm3)

private theorem coreWitnessInv_toClauseTrailOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    Spec.Clause.ClauseTrailOk F0 F_cur h vs :=
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    cur_level_le := hw.cur_level_le, trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup, vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff, trail_vals_true := hw.trail_vals_true
    vals_pos_on_trail := hw.vals_pos_on_trail, vals_lvl_le := hw.vals_lvl_le
    dec_earliest := hw.dec_earliest, levels_inhabited := hw.levels_inhabited
    vals_level0_sound := hw.vals_level0_sound, trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none, frame_trail_lt := hw.frame_trail_lt
    frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := hw.frame_trail_before_lt }

private theorem coreWitness_lvl0_of_clauseTrail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : FullHdr} {vs1 vs2 : ArrVals} (tok : Spec.Clause.ClauseTrailOk F0 F_cur h' vs1)
    (hcl0 : h'.cur_level = 0#64)
    (har_cl : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs2.arena)
    (hwat : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs2.arena vs2.watch_vec vs2.watch_stk)
    (hsrch : Spec.Arena.arenaLargeSrchOk
      (arenaClauseRefs vs2.arena h'.arena_len.toNat) vs2.arena)
    (hva : vs2.values = vs1.values) (hlv : vs2.level = vs1.level) (hrs : vs2.reason = vs1.reason)
    (htr : vs2.trail = vs1.trail) (htp : vs2.trail_pos = vs1.trail_pos)
    (_hft : vs2.frame_trail = vs1.frame_trail) : CoreWitnessInv F0 F_cur h' vs2 := by
  have hcl0_nat : h'.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have hl0 : Level0WitnessInv F0 F_cur h' vs2 :=
    { cur_level_zero := hcl0, ext_sound := tok.ext_sound
      inconsistent_sound := tok.inconsistent_sound, arena := har_cl, watches := hwat
      trail_lits_lt := htr ▸ tok.trail_lits_lt, trail_vars_nodup := htr ▸ tok.trail_vars_nodup
      vals_domain := hva ▸ tok.vals_domain, vals_neg_iff := hva ▸ tok.vals_neg_iff
      trail_vals_true := hva ▸ htr ▸ tok.trail_vals_true
      vals_lvl_zero := fun l hl h1 => by
        rw [hva] at h1; rw [hlv]; exact Nat.le_zero.mp (hcl0_nat ▸ tok.vals_lvl_le l hl h1)
      vals_level0_sound := fun l hl h1 => by
        rw [hva] at h1; exact tok.vals_level0_sound l hl h1
          (Nat.le_zero.mp (hcl0_nat ▸ tok.vals_lvl_le l hl h1))
      trail_pos_inv := htp ▸ htr ▸ tok.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 => by
        rw [hva] at h1; rw [hrs]; exact tok.vals_level0_rsn_none l hl h1
          (Nat.le_zero.mp (hcl0_nat ▸ tok.vals_lvl_le l hl h1))
      srch_ok := hsrch }
  exact hl0.toCore0

public theorem assignUnitSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Clause.assignUnitArrs ⊆ as) :
    (assignUnitSpecWith as substEmpFrame).Le Spec.Clause.assignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hwat, hl0, hdm, hent, hm, hQ⟩
  have hm1 := substMem_carve_sub hnd hsub assignUnitArrs_nodup hp h vs (substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm)
  unfold SubstMem substEmpFrame at hm1
  refine ⟨F0, F_cur, h, vs, ArrSet h (as.filter (· ∉ Spec.Clause.assignUnitArrs)) vs ⋆ R,
    { max_vars_lt := hb.dense.max_vars_lt, cur_vars_le := hb.dense.cur_vars_le
      trail_end_le := hb.dense.trail_end_le, propagated_le := hb.dense.propagated_le
      cur_level_lt := BitVec.isLt _, arr_lens := arrLensOk_mono hsub hlen
      trail_ok := coreWitnessInv_toClauseTrailOk hw },
    hent, by framecalc using hm1, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h' hpst hm'
  let vs'' := mergeArrVals Spec.Clause.assignUnitArrs vs' vs
  have hfr : DenseHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm2 : (SubstMem hp h' Spec.Clause.assignUnitArrs vs' ⋆
      (ArrSet h (as.filter (· ∉ Spec.Clause.assignUnitArrs)) vs ⋆ substEmpFrame hp h' ⋆ R)) m' := by
    unfold SubstMem substEmpFrame; framecalc using hm'
  have hm3 := substMem_merge_sub hnd hsub assignUnitArrs_nodup hp (h := h) (h' := h') rfl
    (by simpa only [sep_assoc] using hm2)
  have e_ar : vs''.arena = vs.arena := mergeArrVals_not_mem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs.watch_vec := mergeArrVals_not_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs.watch_stk := mergeArrVals_not_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitness_lvl0_of_clauseTrail hpst.ok_post.trail_ok hpst.cur_level_zero
      (by change ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs''.arena
          rw [e_ar]; exact hw.arena)
      (by change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
            h.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk
          rw [e_ar, e_wv, e_ws]; exact hw.watches)
      (by change Spec.Arena.arenaLargeSrchOk
            (arenaClauseRefs vs''.arena h.arena_len.toNat) vs''.arena
          rw [e_ar]; exact hw.srch_ok)
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
  have hd' : DenseHdrBounds h' :=
    { hb.dense with
      trail_end_le := hpst.ok_post.trail_end_le
      propagated_le := hpst.ok_post.propagated_le }
  have hwat_fn'' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs'' := fun hdw =>
    denseWatchLargeOk_congr hdw rfl rfl rfl rfl e_ar e_wv e_ws
  have hwat_so_fn'' :
      DenseWatchLargeOk (h.set_oom 1#64) vs → DenseWatchLargeOk (h'.set_oom 1#64) vs'' :=
    fun hdw => denseWatchLargeOk_congr hdw rfl rfl rfl rfl e_ar e_wv e_ws
  refine hQ ok h' vs'' m' hfr (substHdrBounds_of_denseFrame hfr hd' hb)
    (arrLensOk_merge_sub rfl hpst.ok_post.arr_lens hlen) hw'' hwat_fn'' hwat_so_fn''
    hpst.cur_level_zero hdm rfl rfl e_ar (fun a _ hnot => mergeArrVals_not_mem hnot)
    hpst.on_false_lt ?_
  dsimp only [substEmpFrame] at hm3 ⊢
  framecalc using hm3

public theorem addBinRawSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : addBinRawArrs ⊆ as) :
    (addBinRawSpecWith as substEmpFrame).Le addBinRawSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, hb, hlen, hmw, hlay, hent, hm, hQ⟩
  have hm1 := substMem_carve_sub hnd hsub addBinRawArrs_nodup hp h vs (substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm)
  unfold SubstMem substEmpFrame at hm1
  have hok : AddBinRawOk h vs :=
    ⟨hb.dense.max_vars_lt, hb.dense.wcap_lt, hb.dense.cur_vars_le, hb.dense.wlen_le,
      arrLensOk_mono hsub hlen, hlay⟩
  refine ⟨F_cur, h, vs, ArrSet h (as.filter (· ∉ addBinRawArrs)) vs ⋆ R,
    hok, hmw, hent, by framecalc using hm1, ?_⟩
  intro r wlen' wu' nb' oom' vs' m' _ hpost hm'
  let h' := addBinRawHdr h wlen' wu' nb' oom'
  let vs'' := mergeArrVals addBinRawArrs vs' vs
  have hfr : DenseHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcfg : h.CfgEq h' := rfl
  have hm2 : (Eq (h'.At hp) ⋆ ArrSet h' addBinRawArrs vs' ⋆
      (ArrSet h (as.filter (· ∉ addBinRawArrs)) vs ⋆ R)) m' := hm'
  have hm2' : (SubstMem hp h' addBinRawArrs vs' ⋆
      ArrSet h (as.filter (· ∉ addBinRawArrs)) vs ⋆ R) m' := by
    unfold SubstMem; framecalc using hm2
  have hm3 := substMem_merge_sub hnd hsub addBinRawArrs_nodup hp hcfg hm2'
  have hvs''_eq : vs'' = vs' := mergeArrVals_eq_of_unowned hpost.unowned_eq
  have hd' : DenseHdrBounds h' :=
    { hb.dense with wlen_le := hpost.ok.wlen_le }
  have hb' : SubstHdrBounds h' := substHdrBounds_of_denseFrame hfr hd' hb
  have hlen'' : ArrLensOk h' as vs'' := arrLensOk_merge_sub hcfg hpost.ok.arr_lens hlen
  have hpost'' : AddBinRawPost F_cur h h' vs vs'' r := by simpa only [hvs''_eq] using hpost
  refine hQ r h' vs'' m' hfr hb' hlen'' hpost'' rfl (fun t _ hnt => mergeArrVals_not_mem hnt) ?_
  dsimp only [substEmpFrame]
  framecalc using hm3

public theorem substPushWatchSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Watch.watchPushArrs ⊆ as) :
    (substPushWatchSpecWith as substEmpFrame).Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hc1, hc2, hm, hQ⟩
  have hm1 := substMem_carve_sub hnd hsub watchPushArrs_nodup hp h vs (substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm)
  unfold SubstMem substEmpFrame at hm1
  have hwb : Spec.Watch.WatchHdrBounds h :=
    ⟨hb.dense.max_vars_lt, hb.dense.wcap_lt, hb.dense.cur_vars_le, hb.dense.wlen_le⟩
  refine ⟨h, vs, ArrSet h (as.filter (· ∉ Spec.Watch.watchPushArrs)) vs ⋆ R,
    hwb, arrLensOk_mono hsub hlen, hlay, hc1, hc2, by framecalc using hm1, ?_⟩
  intro ok wvec' wstk' wsort' wlen' wu' m' _ _ hwb' hlen' hlay' hoth hok hff hm'
  let h' := Spec.Watch.pushWatchHdr h wlen' wu'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : h.CfgEq h' := rfl
  have hm2 : (SubstMem hp h' Spec.Watch.watchPushArrs vs' ⋆
      ArrSet h (as.filter (· ∉ Spec.Watch.watchPushArrs)) vs ⋆ R) m' := by
    unfold SubstMem; dsimp only [h', vs']; framecalc using hm'
  have hm3 := substMem_merge_sub hnd hsub watchPushArrs_nodup hp hcfg hm2
  have hvs_eq : mergeArrVals Spec.Watch.watchPushArrs vs' vs = vs' := by cases vs; rfl
  rw [hvs_eq] at hm3
  have hlen_full : ArrLensOk h' as vs' := arrLensOk_merge_sub hcfg hlen' hlen |> fun hh => by
    rwa [hvs_eq] at hh
  refine hQ ok wvec' wstk' wsort' wlen' wu' m' hwb' hlen_full hlay' hoth hok hff ?_
  dsimp only [substEmpFrame]
  framecalc using hm3

public theorem defragVectorsSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Watch.watchPushArrs ⊆ as) :
    (defragVectorsSpecWith as substEmpFrame).Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hm, hQ⟩
  have hm1 := substMem_carve_sub hnd hsub watchPushArrs_nodup hp h vs (substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm)
  unfold SubstMem substEmpFrame at hm1
  have hwb : Spec.Watch.WatchHdrBounds h :=
    ⟨hb.dense.max_vars_lt, hb.dense.wcap_lt, hb.dense.cur_vars_le, hb.dense.wlen_le⟩
  refine ⟨h, vs, ArrSet h (as.filter (· ∉ Spec.Watch.watchPushArrs)) vs ⋆ R,
    hwb, arrLensOk_mono hsub hlen, hlay, by framecalc using hm1, ?_⟩
  intro wvec' wstk' wsort' wlen' m' _ _ hwb' hlen' hlay' hw1 hslices hm'
  let h' := Spec.Watch.defragHdr h wlen'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : h.CfgEq h' := rfl
  have hm2 : (SubstMem hp h' Spec.Watch.watchPushArrs vs' ⋆
      ArrSet h (as.filter (· ∉ Spec.Watch.watchPushArrs)) vs ⋆ R) m' := by
    unfold SubstMem; dsimp only [h', vs']; framecalc using hm'
  have hm3 := substMem_merge_sub hnd hsub watchPushArrs_nodup hp hcfg hm2
  have hvs_eq : mergeArrVals Spec.Watch.watchPushArrs vs' vs = vs' := by cases vs; rfl
  rw [hvs_eq] at hm3
  have hlen_full : ArrLensOk h' as vs' := arrLensOk_merge_sub hcfg hlen' hlen |> fun hh => by
    rwa [hvs_eq] at hh
  refine hQ wvec' wstk' wsort' wlen' m' hwb' hlen_full hlay' hw1 hslices ?_
  dsimp only [substEmpFrame]
  framecalc using hm3

public theorem substGetWm4SpecWith_of_spec {as : List ArrayFieldTag} :
    (substGetWm4SpecWith as substEmpFrame).Le getWatermark4Spec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hmg, _, _, hm, hQ⟩
  unfold SubstM6Mem substEmpFrame at hm
  refine ⟨ext, Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R, hmg, by framecalc using hm, fun r hr hm' => ?_⟩
  refine hQ r hr ?_
  unfold SubstM6Mem substEmpFrame; framecalc using hm'

public theorem substSetWm4SpecWith_of_spec {as : List ArrayFieldTag} :
    (substSetWm4SpecWith as substEmpFrame).Le setWatermark4Spec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hmg, _, _, hm, hQ⟩
  unfold SubstM6Mem substEmpFrame at hm
  refine ⟨ext, Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R, hmg, by framecalc using hm,
    fun ext' m' hex hm' => ?_⟩
  refine hQ ext' m' hex (hex ▸ subst_m6Geom_wm4Write hmg v)
    (hex ▸ subst_m6ExtW2aRel_wm4Write ext v) ?_
  unfold SubstM6Mem substEmpFrame; framecalc using hm'

public theorem substGetWmSpecWith_of_spec {as : List ArrayFieldTag} :
    (substGetWmSpecWith as substEmpFrame).Le getWatermarkSpec := by
  rintro ⟨hp, kind, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hk8, hmg, _, _, hm, hQ⟩
  dsimp only [getWatermarkSpec]
  simp only [hk8, ite_true]
  dsimp only [substEmpFrame] at hm
  rw [sep_assoc, substM6Mem_to_wmMem] at hm
  refine ⟨false, ext, h.switched,
    (bytes hp ((FullHdr.toBytes h).take 560) ⋆
      bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆ ArrSet h as vs ⋆ (emp ⋆ R),
    hk8, hmg.len, (fun hc => by cases hc), hm, ?_⟩
  intro r ext' m' hinit' hpres _ _ hm'
  rw [← substM6Mem_to_wmMem] at hm'
  exact hQ r ext' m' ⟨hmg.cfg, hinit'.1⟩ hpres
    (by dsimp only [substEmpFrame]; framecalc using hm')

private theorem level0WitnessInv_merge {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    (hva : .values ∈ sub) (hlv : .level ∈ sub) (hrs : .reason ∈ sub) (htr : .trail ∈ sub)
    (htp : .trail_pos ∈ sub) (hwv : .watch_vec ∈ sub) (har : .arena ∈ sub) (hws : .watch_stk ∈ sub)
    (hw : Level0WitnessInv F0 F_cur h vs') :
    Level0WitnessInv F0 F_cur h (mergeArrVals sub vs' vs) := by
  let vs'' := mergeArrVals sub vs' vs
  have e_va : vs''.values = vs'.values := mergeArrVals_mem hva
  have e_lv : vs''.level = vs'.level := mergeArrVals_mem hlv
  have e_rs : vs''.reason = vs'.reason := mergeArrVals_mem hrs
  have e_tr : vs''.trail = vs'.trail := mergeArrVals_mem htr
  have e_tp : vs''.trail_pos = vs'.trail_pos := mergeArrVals_mem htp
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem hwv
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem har
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem hws
  exact
    { cur_level_zero := hw.cur_level_zero, ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := e_ar.symm ▸ hw.arena
      watches := e_ar.symm ▸ e_wv.symm ▸ e_ws.symm ▸ hw.watches
      trail_lits_lt := e_tr.symm ▸ hw.trail_lits_lt
      trail_vars_nodup := e_tr.symm ▸ hw.trail_vars_nodup
      vals_domain := e_va.symm ▸ hw.vals_domain
      vals_neg_iff := e_va.symm ▸ hw.vals_neg_iff
      trail_vals_true := e_va.symm ▸ e_tr.symm ▸ hw.trail_vals_true
      vals_lvl_zero := e_va.symm ▸ e_lv.symm ▸ hw.vals_lvl_zero
      vals_level0_sound := e_va.symm ▸ hw.vals_level0_sound
      trail_pos_inv := e_tp.symm ▸ e_tr.symm ▸ hw.trail_pos_inv
      vals_level0_rsn_none := e_va.symm ▸ e_rs.symm ▸ hw.vals_level0_rsn_none
      srch_ok := e_ar.symm ▸ hw.srch_ok }

private theorem level0_unsat_of_propConflict {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) (hcf : Spec.PropSearch.PropConflictOkW F_cur h vs) :
    F0.Unsat := by
  have hw0 := hw.toLevel0 hl0
  apply hw0.ext_sound.2
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  have hfalse : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0xFF#8 → ¬(cnfClause [l]).Sat α := by
    intro l hl hval hsl
    have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := litNeg_lt_two_mul hl
    have h1v : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hw0.vals_neg_iff l hl).mp hval
    have hent := hw0.vals_level0_sound (l ^^^ 1) hl1 h1v
    rw [CNF.entails_clause_def] at hent
    have h1 := (sat_cnfClause_singleton α (l ^^^ 1)).mp (hent α hsat)
    have h2 := (sat_cnfClause_singleton α l).mp hsl
    have hv : litVar (l ^^^ 1) = litVar l := litVar_litNeg l
    have hs : litSign (l ^^^ 1) = !(litSign l) := litSign_litNeg l
    rw [hv, hs, Bool.not_not] at h1; simp [h1] at h2
  rcases hcf.type_ok with hc1 | hc2
  · obtain ⟨hl0_lt, hl1_lt, hv0, hv1, hent⟩ := hcf.bin hc1
    rw [CNF.entails_clause_def] at hent
    have hcl := hent α hsat; rw [clause_sat_cnfClause_iff] at hcl
    rcases hcl with ⟨l, hlmem, hlsat⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlmem
    rcases hlmem with rfl | rfl
    · exact hfalse _ hl0_lt hv0 ((sat_cnfClause_singleton α _).mpr hlsat)
    · exact hfalse _ hl1_lt hv1 ((sat_cnfClause_singleton α _).mpr hlsat)
  · obtain ⟨_, href, hng, _, hvs⟩ := hcf.large hc2
    have hent := hw0.arena.entails h.confl_ref.toNat href hng
    rw [CNF.entails_clause_def] at hent
    have hcl := hent α hsat; rw [clause_sat_cnfClause_iff] at hcl
    obtain ⟨l, hlmem, hlsat⟩ := hcl
    exact hfalse l (hw0.arena.lits_lt h.confl_ref.toNat href hng l hlmem)
      (hvs l hlmem) ((sat_cnfClause_singleton α l).mpr hlsat)

public theorem propSearchSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.PropSearch.propSearchArrs ⊆ as) (_hft : .frame_trail ∈ as) :
    (propSearchSpecWith as substEmpFrame).Le Spec.PropSearch.searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hw, hwat, _hnd_ar, hl0, hdm, hm,
    hQ⟩
  have hm1 := substM6Mem_carve_sub hnd hsub Spec.PropSearch.propSearchArrs_nodup hp h ext vs
    (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  unfold SubstM6Mem substEmpFrame at hm1
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (as.filter (· ∉ Spec.PropSearch.propSearchArrs)) vs ⋆ R,
    hm6, Spec.PropSearch.PropSearchHdrBounds.ofDenseCaps hb.dense hb.caps,
    arrLensOk_mono hsub hlen, hw, fun _ => hwat, _hnd_ar, hdm,
    by unfold Spec.PropSearch.PropSearchM6Mem; framecalc using hm1, ?_⟩
  intro r h' ext' vs' m' sp_fn _ hm'
  have sp := sp_fn hwat
  let vs'' := mergeArrVals Spec.PropSearch.propSearchArrs vs' vs
  have hvs''_eq : vs'' = vs' := mergeArrVals_eq_of_unowned sp.unowned
  have hfr_d := sp.hdr.toDenseHdrFrame
  have hcfg := sp.hdr.cfg
  have e_wv : vs''.watch_vec = vs'.watch_vec := hvs''_eq ▸ rfl
  have e_ar : vs''.arena = vs'.arena := hvs''_eq ▸ rfl
  have e_ws : vs''.watch_stk = vs'.watch_stk := hvs''_eq ▸ rfl
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr sp.watch_ok rfl rfl rfl rfl e_ar e_wv e_ws
  have hm2 : (SubstM6Mem hp h' ext' Spec.PropSearch.propSearchArrs vs' ⋆
      ArrSet h (as.filter (· ∉ Spec.PropSearch.propSearchArrs)) vs ⋆ substEmpFrame hp h' ⋆
      R) m' := by
    unfold Spec.PropSearch.PropSearchM6Mem at hm'
    unfold SubstM6Mem substEmpFrame; framecalc using hm'
  have hm3 := substM6Mem_merge_sub hnd hsub Spec.PropSearch.propSearchArrs_nodup hp hcfg
    (by simpa only [sep_assoc] using hm2)
  have hperm'' : ArenaPermEq h.arena_len.toNat vs.arena vs''.arena := by
    rw [e_ar]; exact sp.arena_perm
  have huns : r = 1#64 → F0.Unsat := fun hr1 =>
    level0_unsat_of_propConflict sp.core (sp.hdr.cur_level.trans hl0) (sp.on_1 rfl hr1).2.2.1
  have hnl :
      (∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) =
          []) →
      ∀ l < 2 * h'.cur_vars.toNat,
        arenaWatchLargePairs vs''.watch_stk (watchOff vs''.watch_vec l)
          (watchSize vs''.watch_vec l) = [] := fun hpre l hl => by
    rw [e_ws, e_wv]; exact sp.no_large_pres hpre l hl
  exact hQ r h' ext' vs'' m' sp.m6 sp.ext_step.toW2aRel hfr_d
    (substHdrBounds_of_denseFrame hfr_d sp.bounds.dense hb)
    (arrLensOk_merge_sub hcfg sp.lens hlen) (hvs''_eq ▸ sp.core) hwat''
    (sp.hdr.cur_level.trans hl0) (sp.hdr.dense_mode.trans hdm) sp.hdr.arena_len hperm''
    (fun _ => mergeArrVals_not_mem (a := .repr) (by decide))
    (fun _ => mergeArrVals_not_mem (a := .lit_mark) (by decide))
    (fun _ => mergeArrVals_not_mem (a := .last_learned) (by decide))
    (fun _ => by rw [hvs''_eq]; exact sp.glue_used_23_eq)
    sp.fuel_le sp.ret_cases huns hnl (by framecalc using hm3)

public theorem substWatchLargeSpecWith_of_spec :
    (substWatchLargeSpecWith substEmpFrame).Le Spec.Collect.watchLargeClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hwl_ok, hb, hlen, hsp, hpairs, hl0, hm, hQ⟩
  have hm1 := substMem_carve_sub substArrs_nodup watchLarge_sub_subst watchLargeArrs_nodup
    hp h vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  unfold SubstMem substEmpFrame at hm1
  have hw0 := hsp.witness.watches
  rw [hsp.dense_zero] at hw0
  have hwl_eq : ∀ h0 vs0, ArrSet h0 watchLargeArrs vs0 =
      (array (t := i32) h0.arena vs0.arena ⋆ array (t := i8) h0.values vs0.values ⋆
       array (t := i32) h0.level vs0.level ⋆ array (t := i32) h0.watch_vec vs0.watch_vec ⋆
       array (t := i32) h0.watch_stk vs0.watch_stk ⋆ array (t := i32) h0.wsort vs0.wsort) :=
    fun h0 vs0 => by
      simp only [watchLargeArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
  rw [hwl_eq] at hm1
  refine ⟨h, F_cur, vs.arena, vs.values, vs.level, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (substArrs.filter (· ∉ watchLargeArrs)) vs ⋆ R,
    hwl_ok, hsp.witness.arena, hsp.arena_nodup, hsp.witness.srch_ok, hw0, hpairs,
    by framecalc using hm1, ?_⟩
  intro oom' wlen' wusable' ar' wvec' wstk' wsort' m' _ hwl' ha' hsrch' hw' hwat' hperm' hm'
  let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
  let vs' : ArrVals :=
    { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hfr : DenseHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcfg : h.CfgEq h' := rfl
  have hm2 : (SubstMem hp h' watchLargeArrs vs' ⋆
      ArrSet h (substArrs.filter (· ∉ watchLargeArrs)) vs ⋆ R) m' := by
    unfold SubstMem; rw [hwl_eq]; dsimp only [h', vs']; framecalc using hm'
  have hm3 := substMem_merge_sub substArrs_nodup watchLarge_sub_subst watchLargeArrs_nodup
    hp hcfg hm2
  have hvs_eq : mergeArrVals watchLargeArrs vs' vs = vs' := by cases vs; rfl
  rw [hvs_eq] at hm3
  have hw_l0 := hsp.witness.toLevel0 hl0
  have hw_l0' : Level0WitnessInv F0 F_cur h' vs' :=
    { hw_l0 with
      arena := ha'
      watches := by
        change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat h.dense_mode
          ar' wvec' wstk'
        simp only [ModeWatchesInv, hsp.dense_zero, ↓reduceIte]
        exact hw'
      srch_ok := hsrch' }
  have hsp' : SubstSparseInvW F0 F_cur h' vs' :=
    { witness := hw_l0'.toCore0
      lit_mark_zero := hsp.lit_mark_zero
      arena_nodup := arenaPermEq_pres_nodup hperm' hsp.arena_nodup
      last_learned := arenaPermEq_pres_lastLearned hperm' hsp.last_learned
      dense_zero := hsp.dense_zero }
  have hd' : DenseHdrBounds h' :=
    { hb.dense with wlen_le := hwl'.wlen_le }
  have hlen' : ArrLensOk h' substArrs vs' := fun a ha => by
    cases a with
    | arena => exact hwl'.ar_len
    | watch_vec => exact hwl'.wvec_len
    | watch_stk => exact hwl'.wstk_len
    | wsort => exact hwl'.wsort_len
    | _ => exact hlen _ ha
  exact hQ h' vs' m' (substHdrFrame_of_dense hfr) (substHdrBounds_of_denseFrame hfr hd' hb)
    hlen' hsp' (fun _ => hwat' hsp.dense_zero) hl0 rfl rfl
    (by dsimp only [substEmpFrame]; framecalc using hm3)

public theorem substFlushTrailSpecWith_of_spec :
    (substFlushTrailSpecWith substEmpFrame).Le Spec.PropSearch.flushTrailSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hl0, hm, hQ⟩
  have hm1 := substM6Mem_carve_sub substArrs_nodup flushTrail_sub_subst flushTrailArrs_nodup
    hp h ext vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  unfold SubstM6Mem substEmpFrame at hm1
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (substArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆ R,
    hm6, Spec.PropSearch.PropSearchHdrBounds.ofDenseCaps hb.dense hb.caps,
    arrLensOk_mono flushTrail_sub_subst hlen, hsp.witness, fun _ => hwat, hsp.arena_nodup,
    hsp.dense_zero,
    by unfold Spec.PropSearch.FlushTrailM6Mem; framecalc using hm1, ?_⟩
  intro r h' ext' vs' m' hm6' hm6r' hfr hb' hlen' hunown hgu hw'_ex _ _ hwat' hnd' hperm'
    hrdom _ hfl' _ _ _ h20 hr0 hr1 hm'
  let vs'' := mergeArrVals Spec.PropSearch.flushTrailArrs vs' vs
  have hcfg := hfr.cfg
  have hfr_d := hfr.toDenseHdrFrame
  have hm2 : (SubstM6Mem hp h' ext' Spec.PropSearch.flushTrailArrs vs' ⋆
      ArrSet h (substArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs ⋆ R) m' := by
    unfold Spec.PropSearch.FlushTrailM6Mem at hm'
    unfold SubstM6Mem
    framecalc using hm'
  have hm3 := substM6Mem_merge_sub substArrs_nodup flushTrail_sub_subst flushTrailArrs_nodup
    hp hcfg hm2
  have hvs''_eq : vs'' = vs' := mergeArrVals_eq_of_unowned hunown
  obtain ⟨F_cur', hw'_w⟩ := hw'_ex
  have e_wv : vs''.watch_vec = vs'.watch_vec := hvs''_eq ▸ rfl
  have har_eq : vs''.arena = vs'.arena := hvs''_eq ▸ rfl
  have e_ws : vs''.watch_stk = vs'.watch_stk := hvs''_eq ▸ rfl
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr (hwat'.1 hwat) rfl rfl rfl rfl har_eq e_wv e_ws
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs''.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have hll_eq : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hcl' : h'.cur_level = 0#64 := by
    rcases hrdom with rfl | rfl | rfl
    · exact (hr0 rfl).1
    · exact (hr1 rfl).1
    · exact (h20 rfl).2.2.2 hl0
  have hsp'' : SubstSparseInv F0 h' vs'' :=
    ⟨F_cur',
      { witness := hvs''_eq ▸ hw'_w
        lit_mark_zero := fun l hl => by rw [hlm_eq]; exact hsp.lit_mark_zero l (hmv ▸ hl)
        arena_nodup := by rw [har_eq]; exact hnd'
        last_learned := by
          rw [har_eq, hll_eq, hfr.arena_len]
          exact arenaPermEq_pres_lastLearned hperm' hsp.last_learned
        dense_zero := hfr.dense_mode.trans hsp.dense_zero }⟩
  exact hQ r h' ext' vs'' m' hm6' hm6r'.toW2aRel (substHdrFrame_of_dense hfr_d)
    (substHdrBounds_of_denseFrame hfr_d hb'.dense hb)
    (arrLensOk_merge_sub hcfg hlen' hlen) hsp'' hwat'' hcl' hfl' (by rw [hvs''_eq]; exact hgu)
    (by dsimp only [substEmpFrame]; framecalc using hm3)

public theorem backtrackSpecWith_of_spec :
    (backtrackSpecWith substEmpFrame).Le substBacktrackSpec := by
  rintro ⟨hp, tlvl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat, htl, hcl, hm, hQ⟩
  have hm1 := substMem_carve_sub substArrs_nodup denseUnit_sub_subst denseUnitArrs_nodup
    hp h vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, vs,
    ArrSet h (substArrs.filter (· ∉ denseUnitArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hb.dense, arrLensOk_mono denseUnit_sub_subst hlen, hsp.witness, htl, hcl,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro h' vs' m' hfr hd' hlen' hw' hwat_fn hl0' hdm' hfl' hal' har' hm'
  let vs'' := mergeArrVals denseUnitArrs vs' vs
  have hm2 := substMem_merge_sub substArrs_nodup denseUnit_sub_subst denseUnitArrs_nodup
    hp hfr.cfg (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hw'
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr (hwat_fn hwat) rfl rfl rfl rfl e_ar e_wv e_ws
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have har'' : vs''.arena = vs.arena := e_ar.trans har'
  have hlm'' : vs''.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have hll'' : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hsp'' : SubstSparseInvW F0 F_cur h' vs'' :=
    { witness := hw''
      lit_mark_zero := fun l hl => by rw [hlm'']; exact hsp.lit_mark_zero l (hmv ▸ hl)
      arena_nodup := by rw [hal', har'']; exact hsp.arena_nodup
      last_learned := by rw [hal', har'', hll'']; exact hsp.last_learned
      dense_zero := hdm'.trans hsp.dense_zero }
  refine hQ h' vs'' m' (substHdrFrame_of_dense hfr) (substHdrBounds_of_denseFrame hfr hd' hb)
    (arrLensOk_merge_sub hfr.cfg hlen' hlen) hsp'' hwat'' hl0' hfl'
    (congrArg (·[23]?) (mergeArrVals_not_mem (a := .glue_used) (by decide))) ?_
  dsimp only [substEmpFrame] at hm2 ⊢
  framecalc using hm2

public theorem tarjanPopSccSpecWith_of_spec :
    (tarjanPopSccSpecWith substEmpFrame).Le tarjanPopSccSpec := by
  rintro ⟨hp, root_lit, lit, mark_root, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, k0, R, hb, hlen, _, hinc0, hrt, hlt, htc, hrsz, hk0, hwk0, hlast,
     hscc_lt, hscc_eq, hpr, hus, hmr, hm, hQ⟩
  have hm1 := substMem_carve_sub tarjanSccArrs_nodup tarjanPop_sub_tarjanScc tarjanPopArrs_nodup
    hp h vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F_cur, h, vs, k0,
    ArrSet h (tarjanSccArrs.filter (· ∉ tarjanPopArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hb.max_vars_lt, hb.cur_vars_le, arrLensOk_mono tarjanPop_sub_tarjanScc hlen,
    hinc0, hrt, hlt, htc, hrsz, hk0, hwk0, hlast, hscc_lt, hscc_eq, hpr, hus, hmr,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro failed' inc' res_sz' repr' trc' units' m' _ _ hrp htr hun hrsz' hpr' hus' hincd hincu
    heff hm'
  let h' := ((h.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz res_sz').set_inconsistent inc'
  let vs' := { vs with repr := repr', tarjan_reach := trc', shrink_stk := units' }
  have hm2 := substMem_merge_sub tarjanSccArrs_nodup tarjanPop_sub_tarjanScc tarjanPopArrs_nodup
    hp (h := h) (h' := h') rfl (vs := vs) (vs' := vs') (Rest := substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm')
  have hvs_eq : mergeArrVals tarjanPopArrs vs' vs = vs' := by cases vs; rfl
  rw [hvs_eq] at hm2
  refine hQ failed' inc' res_sz' repr' trc' units' m' hrp htr hun hrsz' hpr' hus' hincd hincu
    heff ?_
  dsimp only [substEmpFrame] at hm2 ⊢
  framecalc using hm2

public theorem tarjanSccSpec_to_emp :
    (tarjanSccSpecWith substEmpFrame).Le tarjanSccSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h, ar, vs, R, hb, hlen, _, hwat, hinc, hm, hQ⟩
  refine ⟨F_cur, h, ar, vs, R, hb, hlen, hwat, hinc,
    by dsimp only [substEmpFrame] at hm; framecalc using hm, ?_⟩
  intro r tc' inc' rsz' asz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' _ _ hl' hr hrl hiu hus hrep
    hclr hm'
  exact hQ r tc' inc' rsz' asz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' hl' hr hrl hiu hus hrep
    hclr (by dsimp only [substEmpFrame]; framecalc using hm')

public theorem substElimVarsSpec_to_emp :
    (substElimVarsSpecWith substEmpFrame).Le substElimVarsSpec := by
  rintro ⟨hp, ucnt, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hcore, hwat, hrep, huc, hus, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hcore, hwat, hrep, huc, hus,
    by dsimp only [substEmpFrame] at hm; framecalc using hm,
    fun ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hcore' hwat' hfl' hal' hrefs' hrep' hfail
        hnol hgu hm' =>
      hQ ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hcore' hwat' hfl' hal' hrefs' hrep' hfail hnol
        hgu (by dsimp only [substEmpFrame]; framecalc using hm')⟩

public theorem substBinsSpec_to_emp :
    (substBinsSpecWith substEmpFrame).Le substBinsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hrw, hwat, hrep, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hrw, hwat, hrep,
    by dsimp only [substEmpFrame] at hm; framecalc using hm,
    fun ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hrw' hwat' hfl' hal' hrefs' hrep' hfail hnol
        hgu hm' =>
      hQ ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hrw' hwat' hfl' hal' hrefs' hrep' hfail hnol
        hgu (by dsimp only [substEmpFrame]; framecalc using hm')⟩

public theorem substClausesSpec_to_emp :
    (substClausesSpecWith substEmpFrame).Le substClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hrw, hwat, hnol0, hrep, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hrw, hwat, hnol0, hrep,
    by dsimp only [substEmpFrame] at hm; framecalc using hm,
    fun ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hrw' hwat' hfl' hal' hrefs' hfail hnol
        hgu hm' =>
      hQ ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hrw' hwat' hfl' hal' hrefs' hfail hnol
        hgu (by dsimp only [substEmpFrame]; framecalc using hm')⟩

public theorem substituteSpec_to_emp :
    (substituteSpecWith substEmpFrame).Le substituteSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hm, hQ⟩
  refine ⟨F0, h, ext, vs, R, hm6, hb, hlen, hsp, hwat,
    by dsimp only [substEmpFrame] at hm; framecalc using hm,
    fun r h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hsp' hwat' hl0' hfl' hr h20 hgu hm' =>
      hQ r h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hsp' hwat' hl0' hfl' hr h20 hgu
        (by dsimp only [substEmpFrame]; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
