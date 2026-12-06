/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_allocate_clause
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_dense_collect
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_connected
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates_dir
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_extended
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_mode
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_weaken_binary
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_weaken_clause
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_nlogpown
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_subsume_during_elimination
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_eliminate_variable_score
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_push
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_classify
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_elim_delta_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_scale_delta
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_update
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_generate_resolvent_pair_lit
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_generate_resolvent_pair
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_flush_units_while_connected
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_collect_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_weaken_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_commit_resolvents
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_extend_need
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_bve_weaken_unit
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_pop
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_collect_neighbors
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variables
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Small-Footprint & Framed Callee Contracts for `Proofs.Eliminate` (`Proofs.Eliminate.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Defines:
1. `ElimExtraFrame`, `elimEmpFrame`, and `ElimFrameOk` (invariance under `FullHdr.CfgEq`).
2. Small-footprint framed external `Watch` callee contracts (`defragVectorsSpecWith`,
   `pushWatchSpecWith`, `deleteBinarySpecWith`, `removeBinaryWatchSpecWith`) and their
   canonical `elimEmpFrame` specializations.
3. Framed wrappers (`*SpecWith F`) for upstream `Spec.{Arena,Backtrack,Clause,Definition,Dense,
   Extend,Forward,Internal,Limits}` callees and own `Spec.Eliminate.*` callees, plus empty-frame
   bridges (`*_emp_of_spec`, `*_of_emp`) so every proof with callees provides both `*_wp_framed`
   (reusable by Phase-2 legacy shims) and canonical `*_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Extra-Frame Type & Empty Frame -/

/-- Extra heap frame parameterized by `(hp, h)` (instantiated to `emp` in `Proofs.Eliminate`
and to the legacy `FullMem` remainder in future Phase-2 shims). -/
public abbrev ElimExtraFrame := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Trivial empty extra frame for canonical `Spec.Eliminate` proofs. -/
@[expose] public def elimEmpFrame : ElimExtraFrame := fun _ _ => emp

/-- Extra-frame invariance under Option D `FullHdr.CfgEq`. -/
@[expose] public def ElimFrameOk (F : ElimExtraFrame) : Prop :=
  ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2

public theorem elimEmpFrame_ok : ElimFrameOk elimEmpFrame := fun _ _ _ _ => rfl

public theorem elim_assignUnitArrs_sub_commit : assignUnitArrs ⊆ bveCommitArrs := by decide
public theorem elim_addBinArrs_sub_commit : addBinArrs ⊆ bveCommitArrs := by decide

/-! ## 2. Small-Footprint External `Watch` Callee Specs (`4` Functions) -/

/-- Small-footprint `3`-array framed contract for `kissat_defrag_vectors(h)`. -/
@[expose] public def defragVectorsSpecWith (F : ElimExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      FlushLargeOk h wvec wstk wsort ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m ∧
      ∀ (wlen' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable 0#64
        FlushLargeOk h' wvec' wstk' wsort' →
        WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize wvec l ∧
          ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev defragVectorsSpec : Spec [i64] [] := defragVectorsSpecWith elimEmpFrame
public theorem defragVectorsSpec_xfree : Spec.XFree defragVectorsSpec := by xfree

/-- Small-footprint `3`-array framed contract for `kissat_push_watch(h, lit, w0, w1, cnt)`. -/
@[expose] public def pushWatchSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      FlushLargeOk h wvec wstk wsort ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wusable'
        PushWatchPost h wvec wstk lit w0 w1 cnt ok wlen' wvec' wstk' wsort' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public abbrev pushWatchSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  pushWatchSpecWith elimEmpFrame
public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree

/-- Small-footprint `3`-array framed contract for `kissat_delete_binary(h, a, b)`. -/
@[expose] public def deleteBinarySpecWith (F : ElimExtraFrame) : Spec [i64, i32, i32] [] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (fl wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      fl.length = h.max_vars.toNat ∧ wvec.length = 4 * h.max_vars.toNat ∧
      wstk.length = h.wcap.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      a.toNat < 2 * h.max_vars.toNat ∧ b.toNat < 2 * h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ F hp h ⋆ R) m ∧
      ∀ (wu' nb' : BitVec 64) (fl' wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wusable wu').set_num_binary nb'
        fl'.length = h.max_vars.toNat → wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' →
        (∀ (F_cur : List (List Nat)) (al : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat al h.wlen.toNat h.dense_mode ar wvec wstk →
          ModeWatchesInv F_cur h.cur_vars.toNat al h.wlen.toNat h.dense_mode ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ array (t := i32) h.flags fl' ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev deleteBinarySpec : Spec [i64, i32, i32] [] := deleteBinarySpecWith elimEmpFrame
public theorem deleteBinarySpec_xfree : Spec.XFree deleteBinarySpec := by xfree

/-- Small-footprint `2`-array framed contract for `kissat_remove_binary_watch(h, lit, other)`. -/
@[expose] public def removeBinaryWatchSpecWith (F : ElimExtraFrame) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, _other, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ F hp h ⋆ R) m ∧
      ∀ (wu' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_wusable wu'
        wvec'.length = 4 * h.max_vars.toNat → wstk'.length = h.wcap.toNat →
        WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' →
        (lit.toNat < 2 * h.cur_vars.toNat →
          watchOff wvec' lit.toNat = watchOff wvec lit.toNat ∧
          watchSize wvec' lit.toNat ≤ watchSize wvec lit.toNat) →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchOff wvec' l = watchOff wvec l ∧ watchSize wvec' l = watchSize wvec l) →
        (∀ idx < h.wcap.toNat,
          (lit.toNat < 2 * h.cur_vars.toNat →
            idx < watchOff wvec lit.toNat ∨
            watchOff wvec lit.toNat + watchSize wvec lit.toNat ≤ idx) →
          wstk'[idx]? = wstk[idx]?) →
        (∀ (F_cur : List (List Nat)) (al : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat al h.wlen.toNat h.dense_mode ar wvec wstk →
          ModeWatchesInv F_cur h.cur_vars.toNat al h.wlen.toNat h.dense_mode ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev removeBinaryWatchSpec : Spec [i64, i32, i32] [] :=
  removeBinaryWatchSpecWith elimEmpFrame
public theorem removeBinaryWatchSpec_xfree : Spec.XFree removeBinaryWatchSpec := by xfree

/-! ## 3. Framed Wrappers for Upstream Canonical `Spec.*` Callees (`17` Functions) -/

@[expose] public def allocClauseSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, sz, glue, red, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (R : Mem 64 → Prop),
      ArenaOk h ar ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ F hp h ⋆ R) m ∧
      let a := h.arena_len.toNat
      if h.arena_cap.toNat - a < 3 + sz.toNat then
        Q (0xFFFFFFFF#64, ()) m
      else
        ∀ m',
          let h' := h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64)
          (Eq (h'.At hp) ⋆
            array (t := i32) h.arena
              (((ar.set a (arenaHdrWord glue red)).set (a + 1) 2#32).set (a + 2) sz) ⋆
            F hp h' ⋆ R) m' →
          Q (h.arena_len, ()) m'

public theorem allocClauseSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_allocate_clause" allocClauseSpec) :
    Γ.Has "kissat_allocate_clause" (allocClauseSpecWith elimEmpFrame) := by
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X ⟨hdr, ar, R, hok, hm, hQ⟩
  refine h (hp, sz, glue, red, ()) m Q X ⟨hdr, ar, R, hok,
    by simpa only [elimEmpFrame, sep_emp] using hm, ?_⟩
  dsimp only at hQ ⊢
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hQ; exact hQ
  · rename_i hc; simp only [hc, ↓reduceIte] at hQ
    intro m' hm'; exact hQ m' (by simpa only [elimEmpFrame, sep_emp] using hm')

@[expose] public def assignAtLevelSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32, i32] [] :=
  fun (p, lit, rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vals ph : List (BitVec 8))
      (fl lvl rsns trl tpos : List (BitVec 32)) (R : Mem 64 → Prop),
      AssignOk h vals ph fl lvl rsns trl tpos ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vals[lit.toNat]?.getD 0#8 ≠ 0#8 ∨ alvl ≠ 0#32 then
        (AssignMem p h vals ph fl lvl rsns trl tpos ⋆ F p h ⋆ R) m ∧
        if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
            vals[lit.toNat]?.getD 0#8 ≠ 0#8 then
          Q () m
        else
          ∀ m', assignPostMem p h vals ph fl lvl rsns trl tpos lit rsn alvl
            (F p (assignHdrSet h lit fl alvl) ⋆ R) m' → Q () m'
      else
        ∃ (qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)),
          AssignDeactOk h qp qn qs hp ps sc ∧
          (AssignMem p h vals ph fl lvl rsns trl tpos ⋆
            AssignDeactExtraMem h qp qn qs hp ps sc ⋆ F p h ⋆ R) m ∧
          ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
            fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
            hp'.length = hp.length → ps'.length = ps.length →
            assignPostLvl0Mem p h vals ph lvl rsns trl tpos lit
              unass' qsi' qss' qf' ql' hl' fl' qp' qn' qs hp' ps' sc
              (F p (assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl') ⋆ R) m' →
            Q () m'

public theorem assignAtLevelSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_assign_at_level" Backtrack.assignAtLevelSpec) :
    Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith elimEmpFrame) := by
  rintro ⟨p, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨hdr, vals, ph, fl, lvl, rsns, trl, tpos, R, hok, hrest⟩
  refine h (p, lit, rsn, alvl, ()) m Q X ⟨hdr, vals, ph, fl, lvl, rsns, trl, tpos, R, hok, ?_⟩
  split at hrest
  · rename_i hc
    simp only [hc, ↓reduceIte]
    rcases hrest with ⟨hm, hQ⟩
    refine ⟨by simpa only [elimEmpFrame, sep_emp] using hm, ?_⟩
    split at hQ
    · rename_i hc2; simp only [hc2, ↓reduceIte]; exact hQ
    · rename_i hc2; simp only [hc2, ↓reduceIte]
      intro m' hm'
      refine hQ m' ?_
      unfold assignPostMem at hm' ⊢
      simpa only [elimEmpFrame, emp_sep] using hm'
  · rename_i hc
    simp only [hc, ↓reduceIte]
    rcases hrest with ⟨qp, qn, qs, hp, ps, sc, hdok, hm, hQ⟩
    refine ⟨qp, qn, qs, hp, ps, sc, hdok,
      by simpa only [elimEmpFrame, sep_emp] using hm, ?_⟩
    intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' l1 l2 l3 l4 l5 hm'
    refine hQ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' l1 l2 l3 l4 l5 ?_
    unfold assignPostLvl0Mem at hm' ⊢
    simpa only [elimEmpFrame, emp_sep] using hm'

@[expose] public def assignUnitSpecWith (F : ElimExtraFrame) : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      AssignUnitOk F0 F_cur h vs ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
        AssignUnitPost F0 F_cur h h' vs vs' lit ok →
        (Eq (h'.At hp) ⋆ ArrSet h' assignUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem assignUnitSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec) :
    Γ.Has "kissat_assign_unit" (assignUnitSpecWith elimEmpFrame) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F0, F_cur, hdr, vs, R, hok, hent, hm, hQ⟩
  exact h (hp, lit, ()) m Q X
    ⟨F0, F_cur, hdr, vs, R, hok, hent, by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' hpost hm' =>
        hQ ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' hpost
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def addBinTopSpecWith (F : ElimExtraFrame) : Spec [i64, i32, i32] [i64] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      AddBinOk F0 F_cur h vs ∧
      (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        Spec.Dense.ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
          ar vs.watch_vec vs.watch_stk) ∧
      (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h addBinArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
        AddBinPost F0 F_cur h h' vs vs' r →
        (Eq (h'.At hp) ⋆ ArrSet h' addBinArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem addBinTopSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith elimEmpFrame) := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F0, F_cur, hdr, vs, R, hok, hmw, hent, hm, hQ⟩
  exact h (hp, a, b, ()) m Q X
    ⟨F0, F_cur, hdr, vs, R, hok, hmw, hent, by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' hpost hm' =>
        hQ r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' hpost
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def findGatesSpecWith (F : ElimExtraFrame) : Spec [i64, i32, i32, i32] [] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefGatesM8Bounds h ∧ DefArrLensOk h defGatesM8Arrs vs ∧
      DefValsOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      LitMarkClear vs.lit_mark ∧ TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        DefEntryOk F_cur vs.arena h.cur_vars.toNat (2 * v.toNat)
          (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        DefEntryOk F_cur vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
          (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      DefNonBinDisjoint vs.scratch_buf vs.arena np.toNat nn.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h defGatesM8Arrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefGatesM8Ext F_cur np.toNat nn.toNat vs.scratch_buf (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public theorem findGatesSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_find_gates" findGatesSpec) :
    Γ.Has "kissat_find_gates" (findGatesSpecWith elimEmpFrame) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, hv, hlm, htmk, hlay, hvlt, hnp, hnn, hpos, hneg, hhi, hdisj,
      hm, hQ⟩
  exact h (hp, v, np, nn, ()) m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, hv, hlm, htmk, hlay, hvlt, hnp, hnn, hpos, hneg, hhi, hdisj,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun h' vs' m' hext htmk' hp' hn' hhi' hm' =>
        hQ h' vs' m' hext htmk' hp' hn' hhi' (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def findGatesDirSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32, i32, .bool] [] :=
  fun (hp, v, np, nn, _swap, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefGatesM8Bounds h ∧ DefArrLensOk h defGatesM8Arrs vs ∧
      DefValsOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      LitMarkClear vs.lit_mark ∧ TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        DefEntryOk F_cur vs.arena h.cur_vars.toNat (2 * v.toNat)
          (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        DefEntryOk F_cur vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
          (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      DefNonBinDisjoint vs.scratch_buf vs.arena np.toNat nn.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h defGatesM8Arrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefGatesM8Ext F_cur np.toNat nn.toNat vs.scratch_buf (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public theorem findGatesDirSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_find_gates_dir" findGatesDirSpec) :
    Γ.Has "kissat_find_gates_dir" (findGatesDirSpecWith elimEmpFrame) := by
  rintro ⟨hp, v, np, nn, sw, ⟨⟩⟩ m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, hv, hlm, htmk, hlay, hvlt, hnp, hnn, hpos, hneg, hhi, hdisj,
      hm, hQ⟩
  exact h (hp, v, np, nn, sw, ()) m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, hv, hlm, htmk, hlay, hvlt, hnp, hnn, hpos, hneg, hhi, hdisj,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun h' vs' m' hext htmk' hp' hn' hhi' hm' =>
        hQ h' vs' m' hext htmk' hp' hn' hhi' (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def findGatesFallbackSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGatesArrs vs ∧
      DefValsOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      LitMarkClear vs.lit_mark ∧ TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      m7MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m7NegOff ∧ nn.toNat ≤ m7NegOff ∧
      (∀ i < np.toNat,
        DefEntryOk F_cur vs.arena h.cur_vars.toNat (2 * v.toNat)
          (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        DefEntryOk F_cur vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
          (vs.scratch_buf[m7NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefUnitExt F_cur true (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs.scratch_buf[m7NegOff + j]?) →
        (1059 < h.scratch_cap.toNat → vs'.scratch_buf[1059]? = vs.scratch_buf[1059]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defGatesArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public theorem findGatesFallbackSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_find_gates_fallback" findGatesFallbackSpec) :
    Γ.Has "kissat_find_gates_fallback" (findGatesFallbackSpecWith elimEmpFrame) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, hv, hlm, htmk, hcap, hvlt, hnp, hnn, hpos, hneg, hm, hQ⟩
  exact h (hp, v, np, nn, ()) m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, hv, hlm, htmk, hcap, hvlt, hnp, hnn, hpos, hneg,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun h' vs' m' hext htmk' hp' hn' h1059 hm' =>
        hQ h' vs' m' hext htmk' hp' hn' h1059 (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def densePropagateSpecWith (F : ElimExtraFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h densePropArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DensePropFrame h h' vs vs' → DenseHdrBounds h' →
        ArrLensOk h' densePropArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = true ↔ h'.inconsistent = 0#64) →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem densePropagateSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    Γ.Has "kissat_dense_propagate" (densePropagateSpecWith elimEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, F0, F_cur, vs, R, hb, hl, hw, hnd, hdm, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hl, hw, hnd, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hb' hl' hw' hnd' hte hok huns hm' =>
        hQ ok h' vs' m' hfr hb' hl' hw' hnd' hte hok huns
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def decClauseCountSpecWith (F : ElimExtraFrame) : Spec [i64, i32] [] :=
  fun (hp, hdr, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ F hp h ⋆ R) m ∧
      ∀ m', (Eq ((decClauseCountHdr h hdr).At hp) ⋆ F hp (decClauseCountHdr h hdr) ⋆ R) m' →
        Q () m'

public theorem decClauseCountSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith elimEmpFrame) := by
  rintro ⟨hp, hdr, ⟨⟩⟩ m Q X ⟨hd, R, hm, hQ⟩
  exact h (hp, hdr, ()) m Q X
    ⟨hd, R, by simpa only [elimEmpFrame, sep_emp] using hm,
      fun m' hm' => hQ m' (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def markAddedLiteralSpecWith (F : ElimExtraFrame) : Spec [i64, i32] [] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (fl gu : List (BitVec 32)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧ h.cur_vars.toNat ≤ fl.length ∧ gu.length = 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.glue_used gu ⋆
        F hp h ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 then
        Q () m
      else
        ∀ m',
          let v := lit.toNat / 2
          let fv := fl[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := fl.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32
            then extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
          (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
            array (t := i32) h.glue_used gu' ⋆ F hp h ⋆ R) m' →
          Q () m'

public theorem markAddedLiteralSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith elimEmpFrame) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨hd, fl, gu, R, hcv, hfl, hgu, hm, hQ⟩
  refine h (hp, lit, ()) m Q X
    ⟨hd, fl, gu, R, hcv, hfl, hgu, by simpa only [elimEmpFrame, sep_emp] using hm, ?_⟩
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hQ; exact hQ
  · rename_i hc; simp only [hc, ↓reduceIte] at hQ
    intro m'; dsimp only; intro hm'
    exact hQ m' (by simpa only [elimEmpFrame, sep_emp] using hm')

@[expose] public def setWatermarkSpecWith (F : ElimExtraFrame) : Spec [i64, i64, i64] [] :=
  fun (hp, kind, val, ()) m Q _ =>
    if kind.toNat < 8 then
      ∃ (init : Bool) (hd : FullHdr) (ext : List (BitVec 64)) (sw : BitVec 64)
        (R : Mem 64 → Prop),
        M6ExtOk ext ∧ (init = true → Config.M6ExtInitOk ext) ∧
        (wmMem init hp sw ext ⋆ Eq (hd.At hp) ⋆ F hp hd ⋆ R) m ∧
        ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
          Config.M6ExtInitOk ext' →
          (Config.M6ExtInitOk ext → ext' = ext.set (m6WWmBase + kind.toNat) val) →
          (¬ Config.M6ExtInitOk ext →
            ext'[m6WWmBase + kind.toNat]? = some val ∧
            ∀ j, 26 ≤ j → j < 32 → j ≠ m6WWmBase + kind.toNat → ext'[j]? = some 0#64) →
          (wmMem init hp sw ext' ⋆ Eq (hd.At hp) ⋆ F hp hd ⋆ R) m' →
          Q () m'
    else Q () m

public theorem setWatermarkSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_set_watermark" setWatermarkSpec) :
    Γ.Has "kissat_set_watermark" (setWatermarkSpecWith elimEmpFrame) := by
  rintro ⟨hp, kind, val, ⟨⟩⟩ m Q X hpre
  dsimp only [setWatermarkSpecWith] at hpre
  split at hpre
  · rename_i hlt
    rcases hpre with ⟨init, hd, ext, sw, R, hex, hinit, hm, hQ⟩
    refine h (hp, kind, val, ()) m Q X ?_
    simp only [setWatermarkSpec, hlt, ↓reduceIte]
    refine ⟨init, ext, sw, Eq (hd.At hp) ⋆ R, hlt, hex, hinit, ?_, ?_⟩
    · simpa only [elimEmpFrame, sep_emp, sep_assoc] using hm
    · intro ext' m' hok h1 h2 hm'
      exact hQ ext' m' hok h1 h2 (by simpa only [elimEmpFrame, sep_emp, sep_assoc] using hm')
  · rename_i hge
    exact h (hp, kind, val, ()) m Q X (by simpa only [setWatermarkSpec, hge, ↓reduceIte] using hpre)

@[expose] public def flushLargeConnectedSpecWith (F : ElimExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧ ArrLensOk h watchPushArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public theorem flushLargeConnectedSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_flush_large_connected" flushLargeConnectedSpec) :
    Γ.Has "kissat_flush_large_connected" (flushLargeConnectedSpecWith elimEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hd, F_cur, alen, ar, vs, R, hwb, hl, hw, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hd, F_cur, alen, ar, vs, R, hwb, hl, hw, by simpa only [elimEmpFrame, sep_emp] using hm,
      fun wvec' wstk' wsort' wlen' wu' m' hwb' hl' hbw' hm' =>
        hQ wvec' wstk' wsort' wlen' wu' m' hwb' hl' hbw'
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def denseCollectSpecWith (F : ElimExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h collectDenseArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (Eq (h.At hp) ⋆ ArrSet h collectDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (alen' fred' ni' nr' : BitVec 64) (ar' ll' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((((h.set_arena_len alen').set_arena_garbage 0#64).set_first_reducible
          fred').set_num_irred ni').set_num_redundant nr'
        let vs' := (vs.set .arena ar').set .last_learned ll'
        alen'.toNat ≤ h.arena_cap.toNat → ArrLensOk h' collectDenseArrs vs' →
        ArenaClausesInv F_cur h.cur_vars.toNat alen'.toNat ar' →
        ArenaVarsNodup alen'.toNat ar' → LastLearnedWf alen'.toNat ar' ll' →
        (Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
          Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen'.toNat) ar') →
        (∀ r ∈ arenaClauseRefs ar' alen'.toNat,
          arenaClauseGarb ar' r = false ∧ (arenaHdr ar' r &&& 0x00800000#32) = 0#32) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public theorem denseCollectSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_dense_collect" denseCollectSpec) :
    Γ.Has "kissat_dense_collect" (denseCollectSpecWith elimEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hd, F_cur, vs, R, h1, h2, h3, h4, hl, ha, hnd, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hd, F_cur, vs, R, h1, h2, h3, h4, hl, ha, hnd,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun alen' fred' ni' nr' ar' ll' m' hal' hl' ha' hnd' hll' hsrch' hng' hm' =>
        hQ alen' fred' ni' nr' ar' ll' m' hal' hl' ha' hnd' hll' hsrch' hng'
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def enterDenseModeExtendedSpecWith (F : ElimExtraFrame) :
    Spec [i64, .bool] [.bool] :=
  fun (hp, _connect_large, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) →
        (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆
          F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem enterDenseModeExtendedSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec) :
    Γ.Has "kissat_enter_dense_mode_extended" (enterDenseModeExtendedSpecWith elimEmpFrame) := by
  rintro ⟨hp, cl, ⟨⟩⟩ m Q X
    ⟨hdr, F0, ext, vs, R, hmg, hb, hcap, hl, hw, hwat, hnd, hll, hdm, hm, hQ⟩
  exact h (hp, cl, ()) m Q X
    ⟨hdr, F0, ext, vs, R, hmg, hb, hcap, hl, hw, hwat, hnd, hll, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok h' ext' vs' m' hmg' hr' hfr hb' hl' hnd' hll' hfl hl0' hw' ht hf hwat' hgu hlm hm' =>
        hQ ok h' ext' vs' m' hmg' hr' hfr hb' hl' hnd' hll' hfl hl0' hw' ht hf hwat' hgu hlm
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def resumeSparseModeSpecWith (F : ElimExtraFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h resumeSparseArrs vs ∧
      (∃ F_cur, Level0WitnessInv F0 F_cur h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' resumeSparseArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.dense_mode = 0#64 →
        (r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' resumeSparseArrs vs' ⋆
          F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem resumeSparseModeSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_resume_sparse_mode" resumeSparseModeSpec) :
    Γ.Has "kissat_resume_sparse_mode" (resumeSparseModeSpecWith elimEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨hdr, F0, ext, vs, R, hmg, hb, hcap, hl, hw, hnd, hll, hdm, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hdr, F0, ext, vs, R, hmg, hb, hcap, hl, hw, hnd, hll, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' ext' vs' m' hmg' hr' hfr hb' hl' hw' hnd' hll' hdm' hwat' hfl hrdom huns hgu
          hm' =>
        hQ r h' ext' vs' m' hmg' hr' hfr hb' hl' hw' hnd' hll' hdm' hwat' hfl hrdom huns hgu
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def weakenBinarySpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32] [.bool] :=
  fun (hp, _blkLit, _other, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (lvl ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      WeakenOk h vals lvl ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.extend_stk ext ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (el' : BitVec 64) (ext' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_extend_len el'
        ext'.length = ext.length →
        el'.toNat ≤ h.extend_cap.toNat →
        (∀ i < h.extend_len.toNat, ext'[i]? = ext[i]?) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.extend_stk ext' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem weakenBinarySpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_weaken_binary" weakenBinarySpec) :
    Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith elimEmpFrame) := by
  rintro ⟨hp, blk, ot, ⟨⟩⟩ m Q X ⟨hdr, vals, lvl, ext, R, hok, hm, hQ⟩
  exact h (hp, blk, ot, ()) m Q X
    ⟨hdr, vals, lvl, ext, R, hok, by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok el' ext' m' hlen hel hpres hm' =>
        hQ ok el' ext' m' hlen hel hpres (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def weakenClauseSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32] [.bool] :=
  fun (hp, _blkLit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (lvl ar ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      WeakenClauseOk h vals lvl ar ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.extend_stk ext ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (el' : BitVec 64) (ext' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_extend_len el'
        ext'.length = ext.length →
        el'.toNat ≤ h.extend_cap.toNat →
        (∀ i < h.extend_len.toNat, ext'[i]? = ext[i]?) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.extend_stk ext' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem weakenClauseSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_weaken_clause" weakenClauseSpec) :
    Γ.Has "kissat_weaken_clause" (weakenClauseSpecWith elimEmpFrame) := by
  rintro ⟨hp, blk, cr, ⟨⟩⟩ m Q X ⟨hdr, vals, lvl, ar, ext, R, hok, hm, hQ⟩
  exact h (hp, blk, cr, ()) m Q X
    ⟨hdr, vals, lvl, ar, ext, R, hok, by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok el' ext' m' hlen hel hpres hm' =>
        hQ ok el' ext' m' hlen hel hpres (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def forwardSubsumeDuringEliminationSpecWith (F : ElimExtraFrame) :
    Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ForwardCapBounds h ∧ ArrLensOk h forwardSubArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' forwardSubArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem forwardSubsumeDuringEliminationSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_subsume_during_elimination" forwardSubsumeDuringEliminationSpec) :
    Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith elimEmpFrame) := by
  rintro ⟨hp, bud, ⟨⟩⟩ m Q X ⟨hdr, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, hnd, hl0, hdm, hm, hQ⟩
  exact h (hp, bud, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, hnd, hl0, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr hb' hl' hw' hlm' hnd' hrefs hrdom huns hgu23' hm' =>
        hQ r h' vs' m' hfr hb' hl' hw' hlm' hnd' hrefs hrdom huns hgu23'
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def deactivateVariableSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32] [] :=
  fun (p, v, _flag, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl qp qn qs hp ps : List (BitVec 32))
      (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧
      2 * h.cur_vars.toNat ≤ vals.length ∧
      h.cur_vars.toNat ≤ fl.length ∧ h.cur_vars.toNat ≤ qp.length ∧
      h.cur_vars.toNat ≤ qn.length ∧ h.cur_vars.toNat ≤ qs.length ∧
      h.cur_vars.toNat ≤ hp.length ∧ h.cur_vars.toNat ≤ ps.length ∧
      h.cur_vars.toNat ≤ sc.length ∧
      (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ F p h ⋆ R) m ∧
      if h.cur_vars.toNat ≤ v.toNat then
        Q () m
      else
        ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
          let h' :=
            (((((h.set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
              qss').set_q_first qf').set_q_last ql').set_heap_len hl'
          fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
          hp'.length = hp.length → ps'.length = ps.length →
          (deactivateMem p h' vals fl' qp' qn' qs hp' ps' sc ⋆ F p h' ⋆ R) m' → Q () m'

public theorem deactivateVariableSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec) :
    Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith elimEmpFrame) := by
  rintro ⟨p, v, flg, ⟨⟩⟩ m Q X
    ⟨hdr, vals, fl, qp, qn, qs, hp, ps, sc, R, hcv, h1, h2, h3, h4, h5, h6, h7, h8, hm, hQ⟩
  refine h (p, v, flg, ()) m Q X
    ⟨hdr, vals, fl, qp, qn, qs, hp, ps, sc, R, hcv, h1, h2, h3, h4, h5, h6, h7, h8,
      by simpa only [elimEmpFrame, sep_emp] using hm, ?_⟩
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hQ; exact hQ
  · rename_i hc; simp only [hc, ↓reduceIte] at hQ
    dsimp only at hQ ⊢
    intro u qsi qss qf ql hl fl' qp' qn' hp' ps' m' l1 l2 l3 l4 l5 hm'
    exact hQ u qsi qss qf ql hl fl' qp' qn' hp' ps' m' l1 l2 l3 l4 l5
      (by simpa only [elimEmpFrame, sep_emp] using hm')

@[expose] public def classifySpecWith (F : ElimExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (hd : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ F hp hd ⋆ R) m ∧
      let clauses := hd.num_binary + hd.num_irred
      let bigbig : Bool :=
        (100000#64).ult clauses && (clauses * 990#64).ule (hd.num_binary * 1000#64)
      let wm4 := wm4Read ext
      let wm4' := if bigbig then wm4 ||| 2#64 else wm4 &&& ~~~2#64
      ∀ ext' m',
        ext' = wm4Write ext wm4' →
        (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ F hp hd ⋆ R) m' →
        Q () m'

public theorem classifySpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_classify" kissatClassifySpec) :
    Γ.Has "kissat_classify" (classifySpecWith elimEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hd, ext, R, hmg, hm, hQ⟩
  exact h (hp, ()) m Q X ⟨hd, ext, R, hmg, by simpa only [elimEmpFrame, sep_emp] using hm,
    fun ext' m' heq hm' => hQ ext' m' heq (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def elimDeltaTicksSpecWith (F : ElimExtraFrame) : Spec [i64, .bool] [i64] :=
  fun (hp, initial, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ F hp h ⋆ R) m ∧
      Q (elimDeltaTicksVal h ext initial, ()) m

public theorem elimDeltaTicksSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_elim_delta_ticks" elimDeltaTicksSpec) :
    Γ.Has "kissat_elim_delta_ticks" (elimDeltaTicksSpecWith elimEmpFrame) := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨hdr, ext, R, hmg, hm, hQ⟩
  exact h (hp, initial, ()) m Q X
    ⟨hdr, ext, R, hmg, by simpa only [elimEmpFrame, sep_emp] using hm, hQ⟩

@[expose] public def scaleDeltaSpecWith (F : ElimExtraFrame) : Spec [i64, i64] [i64] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ F hp h ⋆ R) m ∧ ∀ r : BitVec 64, Q (r, ()) m

public theorem scaleDeltaSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_scale_delta" scaleDeltaSpec) :
    Γ.Has "kissat_scale_delta" (scaleDeltaSpecWith elimEmpFrame) := by
  rintro ⟨hp, delta, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  exact h (hp, delta, ()) m Q X ⟨hdr, R, by simpa only [elimEmpFrame, sep_emp] using hm, hQ⟩

/-! ## 4. Framed Wrappers for Own `Spec.Eliminate.*` Callees (`8` Functions) -/

@[expose] public def bveWeakenClausesSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, blk_lit, off, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      BveWeakenBounds h ∧ ArrLensOk h bveWeakenArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      blk_lit.toNat < 2 * h.cur_vars.toNat ∧
      off.toNat + cnt.toNat ≤ h.scratch_cap.toNat ∧
      off.toNat + cnt.toNat ≤ bveHeapIdx h ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (∀ i < cnt.toNat,
        BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveWeakenArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveWeakenFrame h h' →
        ArrLensOk h' bveWeakenArrs vs' →
        vs'.values = vs.values →
        vs'.level = vs.level →
        vs'.q_stamp = vs.q_stamp →
        vs'.score = vs.score →
        ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
        Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem bveWeakenClausesSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_bve_weaken_clauses" bveWeakenClausesSpec) :
    Γ.Has "kissat_bve_weaken_clauses" (bveWeakenClausesSpecWith elimEmpFrame) := by
  rintro ⟨hp, blk, off, cnt, ⟨⟩⟩ m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, ha, hsrch, hnd, hw, hblk, hcap, hdisj, hhi, hit, hm, hQ⟩
  exact h (hp, blk, off, cnt, ()) m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, ha, hsrch, hnd, hw, hblk, hcap, hdisj, hhi, hit,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hl' hva hlv hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs hm' =>
        hQ ok h' vs' m' hfr hl' hva hlv hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def bveWeakenUnitSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, blk_lit, off, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      BveWeakenBounds h ∧ ArrLensOk h bveWeakenUnitArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      blk_lit.toNat < 2 * h.cur_vars.toNat ∧
      off.toNat + cnt.toNat ≤ h.scratch_cap.toNat ∧
      off.toNat + cnt.toNat ≤ bveHeapIdx h ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (∀ i < cnt.toNat,
        BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveWeakenUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveWeakenFrame h h' →
        ArrLensOk h' bveWeakenUnitArrs vs' →
        vs'.values = vs.values →
        vs'.q_stamp = vs.q_stamp →
        vs'.score = vs.score →
        ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
        Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem bveWeakenUnitSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_bve_weaken_unit" bveWeakenUnitSpec) :
    Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith elimEmpFrame) := by
  rintro ⟨hp, blk, off, cnt, ⟨⟩⟩ m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, ha, hsrch, hnd, hw, hblk, hcap, hdisj, hhi, hit, hm, hQ⟩
  exact h (hp, blk, off, cnt, ()) m Q X
    ⟨hdr, F_cur, vs, R, hb, hl, ha, hsrch, hnd, hw, hblk, hcap, hdisj, hhi, hit,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hl' hva hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs hm' =>
        hQ ok h' vs' m' hfr hl' hva hqs hsc hscr hhi' ha' hsrch' hnd' hw' hrefs
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def bveCommitResolventsSpecWith (F : ElimExtraFrame) :
    Spec [i64, i64, i64] [i64] :=
  fun (hp, r_off, r_end, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ 1060 ≤ h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveCommitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      r_off.toNat ≤ r_end.toNat ∧ r_end.toNat ≤ h.scratch_cap.toNat ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      ResBufOk F_cur h.cur_vars.toNat vs.scratch_buf r_end.toNat r_off.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bveCommitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveCommitFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' bveCommitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        vs'.scratch_buf = vs.scratch_buf →
        (∀ cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' bveCommitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem bveCommitResolventsSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_bve_commit_resolvents" bveCommitResolventsSpec) :
    Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith elimEmpFrame) := by
  rintro ⟨hp, ro, re, ⟨⟩⟩ m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hsc0, hsc, hl, hw, hnd, hl0, hdm, hle, hre, hhi, hbuf, hm, hQ⟩
  exact h (hp, ro, re, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hsc0, hsc, hl, hw, hnd, hl0, hdm, hle, hre, hhi, hbuf,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr hb' hl' hw' hnd' hscr' hmono hrdom huns hgu23 hm' =>
        hQ r h' vs' m' hfr hb' hl' hw' hnd' hscr' hmono hrdom huns hgu23
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def elimHeapUpdateSpecWith (F : ElimExtraFrame) :
    Spec [i64, i64, i32] [] :=
  fun (hp, _hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs ws1 : List (BitVec 32)) (sc ss : List (BitVec 64))
      (R : Mem 64 → Prop),
      ElimHeapPushOk h wvec wstk qs ws1 sc ss ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array64 h.sim_sig ss ⋆ F hp h ⋆ R) m ∧
      ∀ (ws1' : List (BitVec 32)) (ss' : List (BitVec 64)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        ss'.length = h.max_vars.toNat →
        (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
          array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
          array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array64 h.sim_sig ss' ⋆ F hp h ⋆ R) m' →
        Q () m'

public theorem elimHeapUpdateSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_elim_heap_update" elimHeapUpdateSpec) :
    Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith elimEmpFrame) := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m Q X ⟨hdr, wvec, wstk, qs, ws1, sc, ss, R, hok, hlay, hm, hQ⟩
  exact h (hp, hlen, v, ()) m Q X
    ⟨hdr, wvec, wstk, qs, ws1, sc, ss, R, hok, hlay,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ws1' ss' m' l1 l2 hm' =>
        hQ ws1' ss' m' l1 l2 (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def bveFlushUnitsWhileConnectedSpecWith (F : ElimExtraFrame) :
    Spec [i64, .bool] [.bool] :=
  fun (hp, has_heap, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveFlushArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (has_heap = true → 2048 ≤ h.scratch_cap.toNat →
        (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveFlushArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveFlushFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' bveFlushArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        vs'.frame_trail = vs.frame_trail →
        (has_heap = false → vs'.scratch_buf = vs.scratch_buf) →
        (has_heap = true → 2048 ≤ h.scratch_cap.toNat →
          ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) ∧
          (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveFlushArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem bveFlushUnitsWhileConnectedSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_bve_flush_units_while_connected" bveFlushUnitsWhileConnectedSpec) :
    Γ.Has "kissat_bve_flush_units_while_connected"
      (bveFlushUnitsWhileConnectedSpecWith elimEmpFrame) := by
  rintro ⟨hp, hh, ⟨⟩⟩ m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hsc, hl, hw, hnd, hl0, hdm, hhi, hm, hQ⟩
  exact h (hp, hh, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hsc, hl, hw, hnd, hl0, hdm, hhi,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hb' hl' hw' hnd' hrefs hft hno hhi' huns hm' =>
        hQ ok h' vs' m' hfr hb' hl' hw' hnd' hrefs hft hno hhi' huns
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def eliminateVariableScoreSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32] [i64] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs : List (BitVec 32)) (sc : List (BitVec 64))
      (R : Mem 64 → Prop),
      ElimVarScoreOk h wvec wstk qs sc ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ F hp h ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

public theorem eliminateVariableScoreSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_eliminate_variable_score" eliminateVariableScoreSpec) :
    Γ.Has "kissat_eliminate_variable_score" (eliminateVariableScoreSpecWith elimEmpFrame) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨hdr, wvec, wstk, qs, sc, R, hok, hlay, hm, hQ⟩
  exact h (hp, v, ()) m Q X
    ⟨hdr, wvec, wstk, qs, sc, R, hok, hlay, by simpa only [elimEmpFrame, sep_emp] using hm, hQ⟩

@[expose] public def elimHeapPushSpecWith (F : ElimExtraFrame) :
    Spec [i64, i64, i32] [i64] :=
  fun (hp, hlen, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs ws1 : List (BitVec 32)) (sc ss : List (BitVec 64))
      (R : Mem 64 → Prop),
      ElimHeapPushOk h wvec wstk qs ws1 sc ss ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array64 h.sim_sig ss ⋆ F hp h ⋆ R) m ∧
      ∀ (hlen' : BitVec 64) (ws1' : List (BitVec 32)) (ss' : List (BitVec 64)) (m' : Mem 64),
        ws1'.length = 2 * h.max_vars.toNat →
        ss'.length = h.max_vars.toNat →
        (hlen.toNat ≤ h.cur_vars.toNat → hlen'.toNat ≤ h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
          array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
          array64 h.score sc ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array64 h.sim_sig ss' ⋆ F hp h ⋆ R) m' →
        Q (hlen', ()) m'

public theorem elimHeapPushSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith elimEmpFrame) := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m Q X ⟨hdr, wvec, wstk, qs, ws1, sc, ss, R, hok, hlay, hm, hQ⟩
  exact h (hp, hlen, v, ()) m Q X
    ⟨hdr, wvec, wstk, qs, ws1, sc, ss, R, hok, hlay,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun hlen' ws1' ss' m' l1 l2 hbd hm' =>
        hQ hlen' ws1' ss' m' l1 l2 hbd (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def eliminateVariableSpecWith (F : ElimExtraFrame) :
    Spec [i64, i32] [i64] :=
  fun (hp, v, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ElimCapBounds h ∧ ArrLensOk h elimVarArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      v.toNat < h.cur_vars.toNat ∧
      vs.values[2 * v.toNat]?.getD 0#8 = 0#8 ∧
      (2048 ≤ h.scratch_cap.toNat →
        (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ElimVarFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' elimVarArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        (2048 ≤ h'.scratch_cap.toNat →
          (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
        (∀ cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem eliminateVariableSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_eliminate_variable" eliminateVariableSpec) :
    Γ.Has "kissat_eliminate_variable" (eliminateVariableSpecWith elimEmpFrame) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hl0, hdm, hv, hval0, hhi, hm, hQ⟩
  exact h (hp, v, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hl0, hdm, hv, hval0, hhi,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr hb' hl' hw' hlm' htmk' hnd' hhi' hmono hrdom huns hgu23 hm' =>
        hQ r h' vs' m' hfr hb' hl' hw' hlm' htmk' hnd' hhi' hmono hrdom huns hgu23
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def eliminateVariablesSpecWith (F : ElimExtraFrame) :
    Spec [i64, i64] [i64] :=
  fun (hp, _res_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ElimVarsCapBounds h ∧ ArrLensOk h elimVarsArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ElimVarFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' elimVarsArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem eliminateVariablesSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_eliminate_variables" eliminateVariablesSpec) :
    Γ.Has "kissat_eliminate_variables" (eliminateVariablesSpecWith elimEmpFrame) := by
  rintro ⟨hp, lim, ⟨⟩⟩ m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hll, hl0, hdm, hm, hQ⟩
  exact h (hp, lim, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hll, hl0, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr hb' hl' hw' hlm' htmk' hnd' hll' hrdom huns hgu23 hm' =>
        hQ r h' vs' m' hfr hb' hl' hw' hlm' htmk' hnd' hll' hrdom huns hgu23
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

@[expose] public def eliminateSpecWith (F : ElimExtraFrame) : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ElimM6CapBounds h ∧
      ArrLensOk h eliminateArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h eliminateArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        EliminateFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' eliminateArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' eliminateArrs vs' ⋆
          F hp h' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
