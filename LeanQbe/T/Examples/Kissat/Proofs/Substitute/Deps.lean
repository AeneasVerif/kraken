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
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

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
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Internal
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
`{tmp_cnt, inconsistent, res_sz}`. -/
@[expose] public def TarjanExtraFrameOk (F : SubstExtraFrame) : Prop :=
  ∀ hp h0 h, h = ((h0.set_tmp_cnt h.tmp_cnt).set_inconsistent h.inconsistent).set_res_sz h.res_sz →
    F hp h0 = F hp h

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

public theorem m6ExtW2aRel_ops : SubstExtRelOps M6ExtW2aRel :=
  ⟨m6ExtW2aRel_refl, m6ExtW2aRel_trans⟩

/-- Empty frame predicate (`fun _ _ => emp`) for canonical unframed `Proofs.Substitute.cert`. -/
@[expose] public def substEmpFrame : SubstExtraFrame := fun _ _ => emp

public theorem substEmpFrame_ok : SubstExtraFrameOk substEmpFrame := fun _ _ _ _ => rfl

public theorem substEmpFrame_tarjan_ok : TarjanExtraFrameOk substEmpFrame := fun _ _ _ _ => rfl

/-- Exact `12`-array transitive footprint of `kissat_new_binary_clause`. -/
@[expose] public def addBinArrs : List ArrayFieldTag :=
  densePropArrs ++ [.frame_trail, .wsort]

/-- Exact `3`-array footprint of `kissat_weaken_binary`. -/
@[expose] public def weakenBinArrs : List ArrayFieldTag :=
  [.values, .level, .extend_stk]

/-- Exact `8`-array footprint of `kissat_deactivate_variable`. -/
@[expose] public def deactivateArrs : List ArrayFieldTag :=
  [.values, .flags, .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

public theorem addBinArrs_nodup : addBinArrs.Nodup := by decide
public theorem weakenBinArrs_nodup : weakenBinArrs.Nodup := by decide
public theorem deactivateArrs_nodup : deactivateArrs.Nodup := by decide
public theorem addBin_sub_substBins : addBinArrs ⊆ substBinsArrs := by decide
public theorem addBin_sub_substClauses : addBinArrs ⊆ substClausesArrs := by decide
public theorem weakenBin_sub_substElim : weakenBinArrs ⊆ substElimArrs := by decide
public theorem deactivate_sub_substElim : deactivateArrs ⊆ substElimArrs := by decide
public theorem propSearch_sub_substElim : propSearchArrs ⊆ substElimArrs := by decide
public theorem propSearch_sub_subst : propSearchArrs ⊆ substArrs := by decide
public theorem sparseCollect_sub_subst : sparseCollectArrs ⊆ substArrs := by decide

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

/-- Exact `12`-array (`addBinArrs`) level-`0` sparse contract for
`kissat_new_binary_clause(h, a, b)`. -/
@[expose] public def substAddBinSpec : Spec [i64, i32, i32] [i64] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h addBinArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
      (SubstMem hp h addBinArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' addBinArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        (DenseWatchLargeOk (h.set_oom 1#64) vs → DenseWatchLargeOk (h'.set_oom 1#64) vs') →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 →
        h'.fuel = h.fuel → h'.arena_len = h.arena_len → vs'.arena = vs.arena →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (r = 2#64 → h'.oom ≠ 0#64) →
        (SubstMem hp h' addBinArrs vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem substAddBinSpec_xfree : Spec.XFree substAddBinSpec := by xfree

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
        (∀ a ∈ as, a ∉ denseUnitArrs → vs' a = vs a) →
        (lit.toNat < 2 * h.cur_vars.toNat → ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (SubstMem hp h' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `as`-indexed level-`0` sparse contract for `kissat_new_binary_clause(h, a, b)`. -/
@[expose] public def addBinSpecWith (as : List ArrayFieldTag) (F : SubstExtraFrame) :
    Spec [i64, i32, i32] [i64] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h as vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
      (SubstMem hp h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' as vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        (DenseWatchLargeOk (h.set_oom 1#64) vs → DenseWatchLargeOk (h'.set_oom 1#64) vs') →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 →
        h'.fuel = h.fuel → h'.arena_len = h.arena_len → vs'.arena = vs.arena →
        (∀ a ∈ as, a ∉ addBinArrs → vs' a = vs a) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (r = 2#64 → h'.oom ≠ 0#64) →
        (SubstMem hp h' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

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
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 1#64 → F0.Unsat) →
        (SubstM6Mem hp h' ext' as vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `substArrs` level-`0` sparse contract for `kissat_sparse_collect(h)`. -/
@[expose] public def sparseCollectSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      h.cur_level = 0#64 ∧
      (SubstMem hp h substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        HFr h h' → SubstHdrBounds h' → ArrLensOk h' substArrs vs' →
        SubstSparseInvW F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        h'.cur_level = 0#64 → h'.fuel = h.fuel →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) → (r = 2#64 → F0.Unsat) →
        (SubstMem hp h' substArrs vs' ⋆ F hp h' ⋆ R) m' →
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
      ∀ (r tc' inc' rsz' : BitVec 64)
        (repr' tmk' trc' ws1' ws2' wsort' sstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz'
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
        (SubstM6Mem hp h' ext' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substBinsArrs` contract for `kissat_substitute_binaries`. -/
@[expose] public def substBinsSpecWith (F : SubstExtraFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substBinsArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstMem hp h substBinsArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' substBinsArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel = h.fuel →
        h'.arena_len = h.arena_len → vs'.arena = vs.arena →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
        (SubstMem hp h' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substArrs` callee contract for `kissat_substitute_binaries` inside
`kissat_substitute`. -/
@[expose] public def substBinsCallSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      h.cur_level = 0#64 ∧ ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstMem hp h substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        HFr h h' → SubstHdrBounds h' → ArrLensOk h' substArrs vs' →
        SubstSparseInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.cur_level = 0#64 → h'.fuel = h.fuel →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
        (SubstMem hp h' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substClausesArrs` contract for `kissat_substitute_clauses`. -/
@[expose] public def substClausesSpecWith (F : SubstExtraFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substClausesArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstMem hp h substClausesArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel = h.fuel →
        h'.arena_len = h.arena_len →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        (ok = false → F0.Unsat) →
        (SubstMem hp h' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substArrs` callee contract for `kissat_substitute_clauses` inside
`kissat_substitute`. -/
@[expose] public def substClausesCallSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      h.cur_level = 0#64 ∧ ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstMem hp h substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        HFr h h' → SubstHdrBounds h' → ArrLensOk h' substArrs vs' →
        SubstSparseInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.cur_level = 0#64 → h'.fuel = h.fuel →
        (ok = false → F0.Unsat) →
        (SubstMem hp h' substArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `substArrs` + `M6HdrExt` contract for `kissat_substitute`. -/
@[expose] public def substituteSpecWith (F : SubstExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := SubstHdrFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInv F0 h vs ∧ DenseWatchLargeOk h vs ∧
      (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' → HFr h h' → SubstHdrBounds h' →
        ArrLensOk h' substArrs vs' → SubstSparseInv F0 h' vs' →
        (r = 1#64 → DenseWatchLargeOk h' vs') → h'.cur_level = 0#64 →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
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
    rfl rfl rfl (by framecalc using hm3)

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
    hlen' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by framecalc using hm3)

public theorem assignUnitSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : denseUnitArrs ⊆ as) :
    (assignUnitSpecWith as substEmpFrame).Le substAssignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hwat, hl0, hdm, hent, hm, hQ⟩
  have hm1 := substMem_carve_sub hnd hsub denseUnitArrs_nodup hp h vs (substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, vs,
    ArrSet h (as.filter (· ∉ denseUnitArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hb.dense, arrLensOk_mono hsub hlen, hw, hwat, hl0, hdm, hent,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro ok h' vs' m' hfr hd' hlen' hw' hwat_fn hwat_so_fn hl0' hdm' hfl' hal' har' hfail hm'
  let vs'' := mergeArrVals denseUnitArrs vs' vs
  have hm2 := substMem_merge_sub hnd hsub denseUnitArrs_nodup hp hfr.cfg
    (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hw'
  have hwat_fn'' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs'' := fun hwat =>
    denseWatchLargeOk_congr (hwat_fn hwat) rfl rfl rfl rfl e_ar e_wv e_ws
  have hwat_so_fn'' :
      DenseWatchLargeOk (h.set_oom 1#64) vs → DenseWatchLargeOk (h'.set_oom 1#64) vs'' :=
    fun hwat => denseWatchLargeOk_congr (hwat_so_fn hwat) rfl rfl rfl rfl e_ar e_wv e_ws
  have har'' : vs''.arena = vs.arena := e_ar.trans har'
  refine hQ ok h' vs'' m' hfr (substHdrBounds_of_denseFrame hfr hd' hb)
    (arrLensOk_merge_sub hfr.cfg hlen' hlen) hw'' hwat_fn'' hwat_so_fn'' hl0' hdm' hfl' hal'
    har'' (fun a _ hnot => mergeArrVals_not_mem hnot) hfail ?_
  dsimp only [substEmpFrame] at hm2 ⊢
  framecalc using hm2

public theorem addBinSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : addBinArrs ⊆ as) :
    (addBinSpecWith as substEmpFrame).Le substAddBinSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hwat, hl0, hdm, hent, hm, hQ⟩
  have hm1 := substMem_carve_sub hnd hsub addBinArrs_nodup hp h vs (substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, vs,
    ArrSet h (as.filter (· ∉ addBinArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hb.dense, arrLensOk_mono hsub hlen, hw, hwat, hl0, hdm, hent,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro r h' vs' m' hfr hd' hlen' hw' hwat_fn hwat_so_fn hl0' hdm' hfl' hal' har' hr h20 h2 hm'
  let vs'' := mergeArrVals addBinArrs vs' vs
  have hm2 := substMem_merge_sub hnd hsub addBinArrs_nodup hp hfr.cfg
    (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hw'
  have hwat_fn'' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs'' := fun hwat =>
    denseWatchLargeOk_congr (hwat_fn hwat) rfl rfl rfl rfl e_ar e_wv e_ws
  have hwat_so_fn'' :
      DenseWatchLargeOk (h.set_oom 1#64) vs → DenseWatchLargeOk (h'.set_oom 1#64) vs'' :=
    fun hwat => denseWatchLargeOk_congr (hwat_so_fn hwat) rfl rfl rfl rfl e_ar e_wv e_ws
  have har'' : vs''.arena = vs.arena := e_ar.trans har'
  refine hQ r h' vs'' m' hfr (substHdrBounds_of_denseFrame hfr hd' hb)
    (arrLensOk_merge_sub hfr.cfg hlen' hlen) hw'' hwat_fn'' hwat_so_fn'' hl0' hdm' hfl' hal'
    har'' (fun t _ hnot => mergeArrVals_not_mem hnot) hr h20 h2 ?_
  dsimp only [substEmpFrame] at hm2 ⊢
  framecalc using hm2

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
      vals_true_iff := e_va.symm ▸ e_tr.symm ▸ hw.vals_true_iff
      vals_false_iff := e_va.symm ▸ e_tr.symm ▸ hw.vals_false_iff
      lvl_zero := e_lv.symm ▸ e_tr.symm ▸ hw.lvl_zero
      level0_sound := e_tr.symm ▸ hw.level0_sound
      trail_pos_inv := e_tp.symm ▸ e_tr.symm ▸ hw.trail_pos_inv
      level0_rsn_none := e_rs.symm ▸ e_tr.symm ▸ hw.level0_rsn_none
      srch_ok := e_ar.symm ▸ hw.srch_ok }

public theorem propSearchSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : propSearchArrs ⊆ as) (_hft : .frame_trail ∈ as) :
    (propSearchSpecWith as substEmpFrame).Le searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hw, hwat, _hnd_ar, hl0, hdm, hm,
    hQ⟩
  have hm1 := substM6Mem_carve_sub hnd hsub propSearchArrs_nodup hp h ext vs
    (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  unfold SubstM6Mem substEmpFrame at hm1
  refine ⟨h, F0, F_cur, ext, vs,
    ArrSet h (as.filter (· ∉ propSearchArrs)) vs ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono hsub hlen, hw.toLevel0 hl0, hwat, _hnd_ar, hdm,
    by framecalc using hm1, ?_⟩
  intro r h' ext' vs' m' hm6' hm6r' hfr hd' hlen' hw' hwat' hdm' hal' hperm' hte' hfl' hr hr1 hm'
  let vs'' := mergeArrVals propSearchArrs vs' vs
  have hft_eq : vs''.frame_trail = vs.frame_trail :=
    mergeArrVals_not_mem (a := .frame_trail) (by decide)
  have hft0 : (vs''.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat := by
    rw [hft_eq]; have h0 := hw.frame_trail_lt 0 (Nat.zero_le _); omega
  have hw_l0 : Level0WitnessInv F0 F_cur h' vs'' :=
    level0WitnessInv_merge (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hw'
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar e_wv e_ws
  have hm2 : (SubstM6Mem hp h' ext' propSearchArrs vs' ⋆
      ArrSet h (as.filter (· ∉ propSearchArrs)) vs ⋆ substEmpFrame hp h' ⋆ R) m' := by
    unfold SubstM6Mem substEmpFrame; framecalc using hm'
  have hm3 := substM6Mem_merge_sub hnd hsub propSearchArrs_nodup hp hfr.cfg
    (by simpa only [sep_assoc] using hm2)
  have hperm'' : ArenaPermEq h.arena_len.toNat vs.arena vs''.arena := by
    rw [e_ar]; exact hperm'
  exact hQ r h' ext' vs'' m' hm6' hm6r' hfr (substHdrBounds_of_denseFrame hfr hd' hb)
    (arrLensOk_merge_sub hfr.cfg hlen' hlen) (hw_l0.toCore hft0) hwat'' hw'.cur_level_zero
    hdm' hal' hperm'' (fun _ => mergeArrVals_not_mem (a := .repr) (by decide))
    (fun _ => mergeArrVals_not_mem (a := .lit_mark) (by decide))
    (fun _ => mergeArrVals_not_mem (a := .last_learned) (by decide)) hfl' hr hr1
    (by framecalc using hm3)

public theorem sparseCollectSpecWith_of_spec :
    (sparseCollectSpecWith substEmpFrame).Le sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat, hl0, hm, hQ⟩
  have hm1 := substMem_carve_sub substArrs_nodup sparseCollect_sub_subst sparseCollectArrs_nodup
    hp h vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  unfold SubstMem substEmpFrame at hm1
  refine ⟨h, F0, F_cur, vs,
    ArrSet h (substArrs.filter (· ∉ sparseCollectArrs)) vs ⋆ R,
    hb.dense, hb.caps, arrLensOk_mono sparseCollect_sub_subst hlen,
    hsp.witness.toLevel0 hl0, Or.inl hwat, hsp.arena_nodup, hsp.dense_zero,
    by framecalc using hm1, ?_⟩
  intro r h' vs' m' hfr hd' hlen' hw' hwat' hnd' hll' hdm' hfl' hte' hr _ hr2 hm'
  let vs'' := mergeArrVals sparseCollectArrs vs' vs
  have hft_eq : vs''.frame_trail = vs.frame_trail :=
    mergeArrVals_not_mem (a := .frame_trail) (by decide)
  have hlm_eq : vs''.lit_mark = vs.lit_mark :=
    mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have har_eq : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hll_eq : vs''.last_learned = vs'.last_learned :=
    mergeArrVals_mem (a := .last_learned) (by decide)
  have hft0 : (vs''.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat := by
    rw [hft_eq]; have h0 := hsp.witness.frame_trail_lt 0 (Nat.zero_le _); omega
  have hw_l0 : Level0WitnessInv F0 F_cur h' vs'' :=
    level0WitnessInv_merge (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hw'
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl har_eq e_wv e_ws
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hsp'' : SubstSparseInvW F0 F_cur h' vs'' :=
    { witness := hw_l0.toCore hft0
      lit_mark_zero := fun l hl => by rw [hlm_eq]; exact hsp.lit_mark_zero l (hmv ▸ hl)
      arena_nodup := by rw [har_eq]; exact hnd'
      last_learned := by rw [har_eq, hll_eq]; exact hll'
      dense_zero := hdm' }
  have hm2 : (SubstMem hp h' sparseCollectArrs vs' ⋆
      ArrSet h (substArrs.filter (· ∉ sparseCollectArrs)) vs ⋆ substEmpFrame hp h' ⋆ R) m' := by
    unfold SubstMem substEmpFrame; framecalc using hm'
  have hm3 := substMem_merge_sub substArrs_nodup sparseCollect_sub_subst sparseCollectArrs_nodup
    hp hfr.cfg (by simpa only [sep_assoc] using hm2)
  exact hQ r h' vs'' m' (substHdrFrame_of_dense hfr) (substHdrBounds_of_denseFrame hfr hd' hb)
    (arrLensOk_merge_sub hfr.cfg hlen' hlen) hsp'' hwat'' hw'.cur_level_zero hfl' hr hr2
    (by framecalc using hm3)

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
    (arrLensOk_merge_sub hfr.cfg hlen' hlen) hsp'' hwat'' hl0' hfl' ?_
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
  intro r tc' inc' rsz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' _ _ hl' hr hrl hiu hus hrep
    hclr hm'
  exact hQ r tc' inc' rsz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' hl' hr hrl hiu hus hrep hclr
    (by dsimp only [substEmpFrame]; framecalc using hm')

public theorem substElimVarsSpec_to_emp :
    (substElimVarsSpecWith substEmpFrame).Le substElimVarsSpec := by
  rintro ⟨hp, ucnt, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hcore, hwat, hrep, huc, hus, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hcore, hwat, hrep, huc, hus,
    by dsimp only [substEmpFrame] at hm; framecalc using hm,
    fun ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hcore' hwat' hfl' hal' hrefs' hrep' hfail
        hm' =>
      hQ ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hcore' hwat' hfl' hal' hrefs' hrep' hfail
        (by dsimp only [substEmpFrame]; framecalc using hm')⟩

public theorem substBinsSpec_to_emp :
    (substBinsSpecWith substEmpFrame).Le substBinsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hrw, hwat, hrep, hm, hQ⟩
  refine ⟨F0, F_cur, h, vs, R, hb, hlen, hrw, hwat, hrep,
    by dsimp only [substEmpFrame] at hm; framecalc using hm,
    fun ok h' vs' m' hfr' hb' hlen' hrw' hwat' hfl' hal' har' hrep' hfail hm' =>
      hQ ok h' vs' m' hfr' hb' hlen' hrw' hwat' hfl' hal' har' hrep' hfail
        (by dsimp only [substEmpFrame]; framecalc using hm')⟩

public theorem substClausesSpec_to_emp :
    (substClausesSpecWith substEmpFrame).Le substClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hrw, hwat, hrep, hm, hQ⟩
  refine ⟨F0, F_cur, h, vs, R, hb, hlen, hrw, hwat, hrep,
    by dsimp only [substEmpFrame] at hm; framecalc using hm,
    fun ok h' vs' m' hfr' hb' hlen' hrw' hwat' hfl' hal' hrefs' hfail hm' =>
      hQ ok h' vs' m' hfr' hb' hlen' hrw' hwat' hfl' hal' hrefs' hfail
        (by dsimp only [substEmpFrame]; framecalc using hm')⟩

public theorem substituteSpec_to_emp :
    (substituteSpecWith substEmpFrame).Le substituteSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hm, hQ⟩
  refine ⟨F0, h, ext, vs, R, hm6, hb, hlen, hsp, hwat,
    by dsimp only [substEmpFrame] at hm; framecalc using hm,
    fun r h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hsp' hwat' hl0' hfl' hr h20 hm' =>
      hQ r h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hsp' hwat' hl0' hfl' hr h20
        (by dsimp only [substEmpFrame]; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
