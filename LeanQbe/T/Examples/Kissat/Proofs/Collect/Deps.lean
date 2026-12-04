/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_collect_lit_rank
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_pass2
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_buffered
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# `Spec.Collect` `XFree` Witnesses, `ArrSet` Helpers & Framed Callee Bridges (`Proofs.Collect.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect

/-! ## 1. `Spec.XFree` Witnesses -/

public theorem arenaNextSpec_xfree : Spec.XFree arenaNextSpec := by xfree
public theorem assignAtLevelSpec_xfree : Spec.XFree assignAtLevelSpec := by xfree
public theorem defragVectorsImplSpec_xfree : Spec.XFree defragVectorsImplSpec := by xfree
public theorem defragVectorsSpec_xfree : Spec.XFree defragVectorsSpec := by xfree
public theorem pushWatchImplSpec_xfree : Spec.XFree pushWatchImplSpec := by xfree
public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree
public theorem popWatchSpec_xfree : Spec.XFree popWatchSpec := by xfree

public theorem collectLitRankSpec_xfree : Spec.XFree collectLitRankSpec := by xfree
public theorem flushBinaryWatchesRangeSpec_xfree :
    Spec.XFree flushBinaryWatchesRangeSpec := by xfree
public theorem rewatchClausesRangeSpec_xfree : Spec.XFree rewatchClausesRangeSpec := by xfree
public theorem rewatchArenaImplSpec_xfree : Spec.XFree rewatchArenaImplSpec := by xfree
public theorem flushBinaryWatchesImplSpec_xfree :
    Spec.XFree flushBinaryWatchesImplSpec := by xfree
public theorem flushBinaryWatchesSpec_xfree : Spec.XFree flushBinaryWatchesSpec := by xfree
public theorem sparseSweepClauseSpec_xfree : Spec.XFree sparseSweepClauseSpec := by xfree
public theorem rewatchArenaSpec_xfree : Spec.XFree rewatchArenaSpec := by xfree
public theorem sparseCollectImplSpec_xfree : Spec.XFree sparseCollectImplSpec := by xfree
public theorem sparseCollectSpec_xfree : Spec.XFree sparseCollectSpec := by xfree

/-! ## 2. Footprint `Nodup`, `Subset`, `ArrLensOk` & `ArrVals` Merge Helpers -/

public theorem collectFlushArrs_nodup : collectFlushArrs.Nodup := by decide
public theorem collectRewatchArrs_nodup : collectRewatchArrs.Nodup := by decide
public theorem collectSweepClauseArrs_nodup : collectSweepClauseArrs.Nodup := by decide
public theorem sparseCollectArrs_nodup : sparseCollectArrs.Nodup := by decide
public theorem collectAssignArrs_nodup : collectAssignArrs.Nodup := by decide
public theorem collectMoveEndArrs_nodup : collectMoveEndArrs.Nodup := by decide
public theorem watchPushArrs_nodup : watchPushArrs.Nodup := by decide
public theorem watchBaseArrs_nodup : watchBaseArrs.Nodup := by decide

public theorem watchPushArrs_sub_collectFlush : watchPushArrs ⊆ collectFlushArrs := by decide
public theorem watchPushArrs_sub_collectRewatch : watchPushArrs ⊆ collectRewatchArrs := by decide
public theorem watchPushArrs_sub_sweepClause : watchPushArrs ⊆ collectSweepClauseArrs := by decide
public theorem watchBaseArrs_sub_sweepClause : watchBaseArrs ⊆ collectSweepClauseArrs := by decide
public theorem collectAssignArrs_sub_sweepClause :
    collectAssignArrs ⊆ collectSweepClauseArrs := by decide
public theorem collectFlushArrs_sub_sparse : collectFlushArrs ⊆ sparseCollectArrs := by decide
public theorem collectSweepClauseArrs_sub_sparse :
    collectSweepClauseArrs ⊆ sparseCollectArrs := by decide
public theorem collectMoveEndArrs_sub_sparse : collectMoveEndArrs ⊆ sparseCollectArrs := by decide
public theorem collectRewatchArrs_sub_sparse : collectRewatchArrs ⊆ sparseCollectArrs := by decide

public theorem col_arrLensOk_get {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} (ha : a ∈ as) :
    (vs a).length = expectedArrLen h a :=
  hl a ha

public theorem col_arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs := by
  intro a ha
  rw [expectedArrLen_congr_hdr hc a]
  exact hl a ha

public theorem col_arrLensOk_mono {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hl : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hl a (hsub ha)

public theorem col_arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hxs : xs.length = expectedArrLen h a) : ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; simpa [ArrVals.get_set_self] using hxs
  · rw [ArrVals.get_set_ne vs hba xs]; exact hl b hb

@[expose] public def colMergeArrVals (sub : List ArrayFieldTag) (vsNew vsOld : ArrVals) :
    ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vsNew a else vsOld a

public theorem colMergeArrVals_mem {sub : List ArrayFieldTag} {vsNew vsOld : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ sub) :
    (colMergeArrVals sub vsNew vsOld) a = vsNew a := by
  simp only [colMergeArrVals, ArrVals.get_ofFn, ha, ↓reduceIte]

public theorem colMergeArrVals_not_mem {sub : List ArrayFieldTag} {vsNew vsOld : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ sub) :
    (colMergeArrVals sub vsNew vsOld) a = vsOld a := by
  simp only [colMergeArrVals, ArrVals.get_ofFn, ha, ↓reduceIte]

public theorem col_arrLensOk_merge {h h' : FullHdr} {sup sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h')
    (hsub : ArrLensOk h' sub vs') (hsup : ArrLensOk h sup vs) :
    ArrLensOk h' sup (colMergeArrVals sub vs' vs) := by
  intro a ha
  by_cases hm : a ∈ sub
  · rw [colMergeArrVals_mem hm]; exact hsub a hm
  · rw [colMergeArrVals_not_mem hm, expectedArrLen_congr_hdr hc]; exact hsup a ha

private theorem arrLensOk_upd_sub {h h' : FullHdr} {sup sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h')
    (hsub : ArrLensOk h' sub vs') (hsup : ArrLensOk h sup vs)
    (hunw : ∀ a ∉ sub, vs' a = vs a) : ArrLensOk h' sup vs' := fun a ha => by
  by_cases hm : a ∈ sub
  · exact hsub a hm
  · rw [hunw a hm, expectedArrLen_congr_hdr hc]; exact hsup a ha

private theorem arrVals_set2_ne {vs : ArrVals} {a1 a2 : ArrayFieldTag}
    {x1 : List (Val a1.elemTy)} {x2 : List (Val a2.elemTy)}
    {b : ArrayFieldTag} (h1 : b ≠ a1) (h2 : b ≠ a2) :
    ((vs.set a1 x1).set a2 x2) b = vs b := by
  rw [ArrVals.get_set_ne _ h2, ArrVals.get_set_ne _ h1]

private theorem arrVals_set3_ne {vs : ArrVals} {a1 a2 a3 : ArrayFieldTag}
    {x1 : List (Val a1.elemTy)} {x2 : List (Val a2.elemTy)} {x3 : List (Val a3.elemTy)}
    {b : ArrayFieldTag} (h1 : b ≠ a1) (h2 : b ≠ a2) (h3 : b ≠ a3) :
    (((vs.set a1 x1).set a2 x2).set a3 x3) b = vs b := by
  rw [ArrVals.get_set_ne _ h3, ArrVals.get_set_ne _ h2, ArrVals.get_set_ne _ h1]

private theorem arrVals_set4_ne {vs : ArrVals} {a1 a2 a3 a4 : ArrayFieldTag}
    {x1 : List (Val a1.elemTy)} {x2 : List (Val a2.elemTy)}
    {x3 : List (Val a3.elemTy)} {x4 : List (Val a4.elemTy)}
    {b : ArrayFieldTag} (h1 : b ≠ a1) (h2 : b ≠ a2) (h3 : b ≠ a3) (h4 : b ≠ a4) :
    ((((vs.set a1 x1).set a2 x2).set a3 x3).set a4 x4) b = vs b := by
  rw [ArrVals.get_set_ne _ h4, ArrVals.get_set_ne _ h3, ArrVals.get_set_ne _ h2,
    ArrVals.get_set_ne _ h1]

private theorem arrVals_set7_ne {vs : ArrVals} {a1 a2 a3 a4 a5 a6 a7 : ArrayFieldTag}
    {x1 : List (Val a1.elemTy)} {x2 : List (Val a2.elemTy)}
    {x3 : List (Val a3.elemTy)} {x4 : List (Val a4.elemTy)}
    {x5 : List (Val a5.elemTy)} {x6 : List (Val a6.elemTy)}
    {x7 : List (Val a7.elemTy)}
    {b : ArrayFieldTag} (h1 : b ≠ a1) (h2 : b ≠ a2) (h3 : b ≠ a3) (h4 : b ≠ a4)
    (h5 : b ≠ a5) (h6 : b ≠ a6) (h7 : b ≠ a7) :
    (((((((vs.set a1 x1).set a2 x2).set a3 x3).set a4 x4).set a5 x5).set a6 x6).set a7 x7) b =
      vs b := by
  rw [ArrVals.get_set_ne _ h7, ArrVals.get_set_ne _ h6, ArrVals.get_set_ne _ h5,
    ArrVals.get_set_ne _ h4, ArrVals.get_set_ne _ h3, ArrVals.get_set_ne _ h2,
    ArrVals.get_set_ne _ h1]

/-! ## 3. Generic `ArrSet` Carve/Merge Framing Helpers -/

private theorem arrSet_carve_wrap {hp : BitVec 64} {h : FullHdr} {sup sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ sup) (hnd_sup : sup.Nodup) (hnd_sub : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sup vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (sup.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd_sup hnd_sub] at hm
  framecalc using hm

private theorem arrSet_merge_wrap {hp : BitVec 64} {h h' : FullHdr} {sup sub : List ArrayFieldTag}
    {vs vs' vsM : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hc : h.CfgEq h') (hsub : sub ⊆ sup) (hnd_sup : sup.Nodup) (hnd_sub : sub.Nodup)
    (hIn : ∀ a ∈ sub, vs' a = vsM a)
    (hOut : ∀ a ∉ sub, vs a = vsM a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (sup.filter (· ∉ sub)) vs ⋆ R)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' sup vsM ⋆ R) m' := by
  have hL : ArrSet h' sub vs' = ArrSet h' sub vsM :=
    ArrSet.congr_vals fun a ha => hIn a ha
  have hR : ArrSet h (sup.filter (· ∉ sub)) vs = ArrSet h' (sup.filter (· ∉ sub)) vsM := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun a ha =>
      hOut a (by simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2)
  rw [ArrSet.carve sub hsub hnd_sup hnd_sub, ← hL, ← hR]
  framecalc using hm'

/-! ## 4. Framed `Watch` Callee Specs for `col-a` (`collectFlushArrs`, `collectRewatchArrs`) -/

/-- Framed `collectFlushArrs` contract for `kissat_defrag_vectors_impl(h)`. -/
@[expose] public def defragVectorsImplFlushSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectFlushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h collectFlushArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := defragHdr h wlen'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' collectFlushArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' →
        Q () m'

public theorem defragVectorsImplFlushSpec_of_spec {Γ : Env}
    (hImpl : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplFlushSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hm, hQ⟩
  refine hImpl (hp, ()) m Q X ⟨h, vs, ArrSet h (collectFlushArrs.filter (· ∉ watchPushArrs)) vs ⋆ R,
    hb, col_arrLensOk_mono watchPushArrs_sub_collectFlush hlen, hlay,
    arrSet_carve_wrap watchPushArrs_sub_collectFlush collectFlushArrs_nodup watchPushArrs_nodup hm,
    fun wvec' wstk' wsort' wlen' m' hb' hlen' hlay' h1 hpres hm' => ?_⟩
  let h' := defragHdr h wlen'
  have hc : h.CfgEq h' := rfl
  have hunw : ∀ a ∉ watchPushArrs,
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') a = vs a := by
    intro a ha
    exact arrVals_set3_ne (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide))
  refine hQ wvec' wstk' wsort' wlen' m' hb' (arrLensOk_upd_sub hc hlen' hlen hunw) hlay' h1 hpres ?_
  exact arrSet_merge_wrap hc watchPushArrs_sub_collectFlush collectFlushArrs_nodup
    watchPushArrs_nodup (fun _ _ => rfl) (fun a ha => (hunw a ha).symm) hm'

/-- Framed `collectFlushArrs` contract for `kissat_defrag_vectors(h)`. -/
@[expose] public def defragVectorsFlushSpec : Spec [i64] [] :=
  defragVectorsImplFlushSpec

public theorem defragVectorsFlushSpec_of_spec {Γ : Env}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    Γ.Has "kissat_defrag_vectors" defragVectorsFlushSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hm, hQ⟩
  refine hDefrag (hp, ()) m Q X
    ⟨h, vs, ArrSet h (collectFlushArrs.filter (· ∉ watchPushArrs)) vs ⋆ R,
    hb, col_arrLensOk_mono watchPushArrs_sub_collectFlush hlen, hlay,
    arrSet_carve_wrap watchPushArrs_sub_collectFlush collectFlushArrs_nodup watchPushArrs_nodup hm,
    fun wvec' wstk' wsort' wlen' m' hb' hlen' hlay' h1 hpres hm' => ?_⟩
  let h' := defragHdr h wlen'
  have hc : h.CfgEq h' := rfl
  have hunw : ∀ a ∉ watchPushArrs,
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') a = vs a := by
    intro a ha
    exact arrVals_set3_ne (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide))
  refine hQ wvec' wstk' wsort' wlen' m' hb' (arrLensOk_upd_sub hc hlen' hlen hunw) hlay' h1 hpres ?_
  exact arrSet_merge_wrap hc watchPushArrs_sub_collectFlush collectFlushArrs_nodup
    watchPushArrs_nodup (fun _ _ => rfl) (fun a ha => (hunw a ha).symm) hm'

/-- Framed `collectRewatchArrs` contract for `kissat_push_watch_impl(h, lit, w0, w1, cnt)`. -/
@[expose] public def pushWatchImplRewatchSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectRewatchArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h collectRewatchArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64)
        (m' : Mem 64),
        let h' := pushWatchHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' collectRewatchArrs vs' →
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
            wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? =
              some w1)) →
        (ok = false →
          (lit.toNat < 2 * h.cur_vars.toNat →
            watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
            ∀ k < watchSize vs.watch_vec lit.toNat,
              wstk'[watchOff wvec' lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
            (wvec' = vs.watch_vec ∧ wstk' = vs.watch_stk ∧ wlen' = h.wlen ∧
              wu' = h.wusable ∧ wsort' = vs.wsort) ∨ wu' = 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectRewatchArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchImplRewatchSpec_of_spec {Γ : Env}
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec) :
    Γ.Has "kissat_push_watch_impl" pushWatchImplRewatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hc1, hc2, hm, hQ⟩
  refine hPush (hp, lit, w0, w1, cnt, ()) m Q X
    ⟨h, vs, ArrSet h (collectRewatchArrs.filter (· ∉ watchPushArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono watchPushArrs_sub_collectRewatch hlen, hlay, hc1, hc2,
      arrSet_carve_wrap watchPushArrs_sub_collectRewatch collectRewatchArrs_nodup
        watchPushArrs_nodup hm,
      fun ok wvec' wstk' wsort' wlen' wu' m' hb' hlen' hlay' hoth hok hfail hm' => ?_⟩
  let h' := pushWatchHdr h wlen' wu'
  have hc : h.CfgEq h' := rfl
  have hunw : ∀ a ∉ watchPushArrs,
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') a = vs a := by
    intro a ha
    exact arrVals_set3_ne (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide))
  refine hQ ok wvec' wstk' wsort' wlen' wu' m' hb' (arrLensOk_upd_sub hc hlen' hlen hunw)
    hlay' hoth hok hfail ?_
  exact arrSet_merge_wrap hc watchPushArrs_sub_collectRewatch collectRewatchArrs_nodup
    watchPushArrs_nodup (fun _ _ => rfl) (fun a ha => (hunw a ha).symm) hm'

/-! ## 5. Framed Callee Specs for `col-b` (`collectSweepClauseArrs`, `sparseCollectArrs`) -/

/-- Framed `collectSweepClauseArrs` contract for `kissat_assign_at_level(h, lit, rsn, alvl)`. -/
@[expose] public def assignAtLevelSweepSpec : Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h collectSweepClauseArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        let v := lit.toNat / 2
        let h' := assignHdrSet h lit vs.flags alvl
        let vals' := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        let ph' :=
          if h.probing = 0#64 then vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
          else vs.phases
        let fl' := if alvl = 0#32 then vs.flags.set v (vs.flags[v]?.getD 0#32 &&& ~~~1#32)
          else vs.flags
        let lvl' := vs.level.set v alvl
        let rsns' := vs.reason.set v (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn)
        let tpos' := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
        let trl' := vs.trail.set h.trail_end.toNat lit
        let vs' := ((((((vs.set .values vals').set .phases ph').set .flags fl').set .level
          lvl').set .reason rsns').set .trail trl').set .trail_pos tpos'
        ∀ m', (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' → Q () m'

public theorem assignAtLevelSweepSpec_of_spec {Γ : Env}
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec) :
    Γ.Has "kissat_assign_at_level" assignAtLevelSweepSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm, hQ⟩
  have hmv := hb.max_vars_lt
  have hcv := hb.cur_vars_le
  unfold dimacsBound at hmv
  have hok : AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos :=
    { cur_vars_le := hcv
      max_vars_lt := by omega
      vals_len := by
        have hv : vs.values.length = expectedArrLen h .values :=
          col_arrLensOk_get hlen (a := .values) (by decide)
        dsimp only [expectedArrLen] at hv; omega
      ph_len := by
        have hv : vs.phases.length = expectedArrLen h .phases :=
          col_arrLensOk_get hlen (a := .phases) (by decide)
        dsimp only [expectedArrLen] at hv; omega
      fl_len := by
        have hv : vs.flags.length = expectedArrLen h .flags :=
          col_arrLensOk_get hlen (a := .flags) (by decide)
        dsimp only [expectedArrLen] at hv; omega
      lvl_len := by
        have hv : vs.level.length = expectedArrLen h .level :=
          col_arrLensOk_get hlen (a := .level) (by decide)
        dsimp only [expectedArrLen] at hv; omega
      rsns_len := by
        have hv : vs.reason.length = expectedArrLen h .reason :=
          col_arrLensOk_get hlen (a := .reason) (by decide)
        dsimp only [expectedArrLen] at hv; omega
      tpos_len := by
        have hv : vs.trail_pos.length = expectedArrLen h .trail_pos :=
          col_arrLensOk_get hlen (a := .trail_pos) (by decide)
        dsimp only [expectedArrLen] at hv; omega
      trl_len := by
        have hv : vs.trail.length = expectedArrLen h .trail :=
          col_arrLensOk_get hlen (a := .trail) (by decide)
        dsimp only [expectedArrLen] at hv; exact Nat.le_of_eq hv.symm }
  have hm_carve := arrSet_carve_wrap collectAssignArrs_sub_sweepClause collectSweepClauseArrs_nodup
    collectAssignArrs_nodup hm
  have hm_assign : (AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail
      vs.trail_pos ⋆
      (ArrSet h (collectSweepClauseArrs.filter (· ∉ collectAssignArrs)) vs ⋆ R)) m := by
    simp only [AssignMem, collectAssignArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array,
      ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get] at hm_carve ⊢
    framecalc using hm_carve
  refine hAssign (hp, lit, rsn, alvl, ()) m Q X
    ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
      ArrSet h (collectSweepClauseArrs.filter (· ∉ collectAssignArrs)) vs ⋆ R, hok, hm_assign, ?_⟩
  split
  · next hcond => exact by simpa [hcond] using hQ
  · next hcond =>
    simp only [hcond, ↓reduceIte] at hQ
    intro m' hm'
    refine hQ m' ?_
    let h' := assignHdrSet h lit vs.flags alvl
    have hc : h.CfgEq h' := rfl
    dsimp only [assignPostMem, AssignMem] at hm'
    have hunw : ∀ a ∉ collectAssignArrs,
        (((((((vs.set .values
          ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)).set .phases
          (if h.probing = 0#64 then
            vs.phases.set (lit.toNat / 2) (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
          else vs.phases)).set .flags
          (if alvl = 0#32 then
            vs.flags.set (lit.toNat / 2) (vs.flags[lit.toNat / 2]?.getD 0#32 &&& ~~~1#32)
          else vs.flags)).set .level (vs.level.set (lit.toNat / 2) alvl)).set .reason
          (vs.reason.set (lit.toNat / 2) (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn))).set
          .trail (vs.trail.set h.trail_end.toNat lit)).set .trail_pos
          (vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat))) a = vs a := by
      intro a ha
      exact arrVals_set7_ne (fun e => ha (e ▸ by decide)) (fun e => ha (e ▸ by decide))
        (fun e => ha (e ▸ by decide)) (fun e => ha (e ▸ by decide))
        (fun e => ha (e ▸ by decide)) (fun e => ha (e ▸ by decide))
        (fun e => ha (e ▸ by decide))
    refine arrSet_merge_wrap hc collectAssignArrs_sub_sweepClause collectSweepClauseArrs_nodup
      collectAssignArrs_nodup
      (fun a ha => by
        rcases (by simpa [collectAssignArrs] using ha :
          a = .values ∨ a = .phases ∨ a = .flags ∨ a = .level ∨ a = .reason ∨
          a = .trail ∨ a = .trail_pos) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun a ha => (hunw a ha).symm) ?_
    simp only [collectAssignArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
    framecalc using hm'

/-- Framed `collectSweepClauseArrs` contract for `kissat_push_watch(h, lit, w0, w1, cnt)`. -/
@[expose] public def pushWatchSweepSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectSweepClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64)
        (m' : Mem 64),
        let h' := pushWatchHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' collectSweepClauseArrs vs' →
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
            wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? =
              some w1)) →
        (ok = false →
          (lit.toNat < 2 * h.cur_vars.toNat →
            watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
            ∀ k < watchSize vs.watch_vec lit.toNat,
              wstk'[watchOff wvec' lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
            (wvec' = vs.watch_vec ∧ wstk' = vs.watch_stk ∧ wlen' = h.wlen ∧
              wu' = h.wusable ∧ wsort' = vs.wsort) ∨ wu' = 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchSweepSpec_of_spec {Γ : Env}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    Γ.Has "kissat_push_watch" pushWatchSweepSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hc1, hc2, hm, hQ⟩
  refine hPush (hp, lit, w0, w1, cnt, ()) m Q X
    ⟨h, vs, ArrSet h (collectSweepClauseArrs.filter (· ∉ watchPushArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono watchPushArrs_sub_sweepClause hlen, hlay, hc1, hc2,
      arrSet_carve_wrap watchPushArrs_sub_sweepClause collectSweepClauseArrs_nodup
        watchPushArrs_nodup hm,
      fun ok wvec' wstk' wsort' wlen' wu' m' hb' hlen' hlay' hoth hok hfail hm' => ?_⟩
  let h' := pushWatchHdr h wlen' wu'
  have hc : h.CfgEq h' := rfl
  have hunw : ∀ a ∉ watchPushArrs,
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') a = vs a := by
    intro a ha
    exact arrVals_set3_ne (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide))
  refine hQ ok wvec' wstk' wsort' wlen' wu' m' hb' (arrLensOk_upd_sub hc hlen' hlen hunw)
    hlay' hoth hok hfail ?_
  exact arrSet_merge_wrap hc watchPushArrs_sub_sweepClause collectSweepClauseArrs_nodup
    watchPushArrs_nodup (fun _ _ => rfl) (fun a ha => (hunw a ha).symm) hm'

/-- Framed `collectSweepClauseArrs` contract for `kissat_pop_watch(h, lit, cnt)`. -/
@[expose] public def popWatchSweepSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectSweepClauseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      0 < cnt.toNat ∧
      cnt.toNat ≤ watchSize vs.watch_vec lit.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' collectSweepClauseArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchOff wvec' l = watchOff vs.watch_vec l ∧
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat →
        watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat - cnt.toNat →
        (∀ k < watchSize vs.watch_vec lit.toNat - cnt.toNat,
          wstk'[watchOff wvec' lit.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' →
        Q () m'

public theorem popWatchSweepSpec_of_spec {Γ : Env}
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec) :
    Γ.Has "kissat_pop_watch" popWatchSweepSpec := by
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hlit, hcnt0, hcnt_le, hm, hQ⟩
  refine hPop (hp, lit, cnt, ()) m Q X
    ⟨h, vs, ArrSet h (collectSweepClauseArrs.filter (· ∉ watchBaseArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono watchBaseArrs_sub_sweepClause hlen, hlay, hlit, hcnt0, hcnt_le,
      arrSet_carve_wrap watchBaseArrs_sub_sweepClause collectSweepClauseArrs_nodup
        watchBaseArrs_nodup hm,
      fun wvec' wstk' wu' m' hlen' hlay' hoth hoff hsz hpre hm' => ?_⟩
  let h' := h.set_wusable wu'
  have hc : h.CfgEq h' := rfl
  have hunw : ∀ a ∉ watchBaseArrs,
      ((vs.set .watch_vec wvec').set .watch_stk wstk') a = vs a := by
    intro a ha
    exact arrVals_set2_ne (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
  refine hQ wvec' wstk' wu' m' (arrLensOk_upd_sub hc hlen' hlen hunw)
    hlay' hoth hoff hsz hpre ?_
  exact arrSet_merge_wrap hc watchBaseArrs_sub_sweepClause collectSweepClauseArrs_nodup
    watchBaseArrs_nodup (fun _ _ => rfl) (fun a ha => (hunw a ha).symm) hm'

/-- Framed `sparseCollectArrs` contract for `kissat_arena_next(h, cref)`. -/
@[expose] public def arenaNextSparseSpec : Spec [i64, i32] [i32] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ArenaOk h vs.arena ∧
      ArrLensOk h sparseCollectArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ()) m

public theorem arenaNextSparseSpec_of_spec {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    Γ.Has "kissat_arena_next" arenaNextSparseSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, _, hm, hQ⟩
  have hm1 := arrSet_carve_wrap (sub := [.arena]) (by decide) sparseCollectArrs_nodup
    (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr,
    ArrVals.get] at hm1
  exact hNext (hp, cref, ()) m Q X
    ⟨h, vs.arena, ArrSet h (sparseCollectArrs.filter (· ∉ [.arena])) vs ⋆ R, hok,
      by framecalc using hm1, hQ⟩

/-- Framed `sparseCollectArrs` contract for `kissat_flush_binary_watches_range(h, keep)`. -/
@[expose] public def flushBinRangeSparseSpec : Spec [i64, i64] [] :=
  fun (hp, keep_before, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h sparseCollectArrs vs ∧
      (0 < keep_before.toNat → h.dense_mode = 0#64) ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      (0 < keep_before.toNat → ∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
          h.oom h.cur_vars.toNat l
          (Arena.arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
        let h' := collectFlushHdr h wlen' wu' nb'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' sparseCollectArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena
            wstk' l (watchOff wvec' l) (watchSize wvec' l)) →
        (h'.dense_mode = 0#64 → ∀ l < 2 * h'.cur_vars.toNat,
          Arena.arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
            h'.oom h'.cur_vars.toNat l
            (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q () m'

public theorem flushBinRangeSparseSpec_of_spec {Γ : Env}
    (hFlush : Γ.Has "kissat_flush_binary_watches_range" flushBinaryWatchesRangeSpec) :
    Γ.Has "kissat_flush_binary_watches_range" flushBinRangeSparseSpec := by
  rintro ⟨hp, keep_before, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hb, hlen, hdm, hwat, hok0, hm, hQ⟩
  refine hFlush (hp, keep_before, ()) m Q X
    ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
      ArrSet h (sparseCollectArrs.filter (· ∉ collectFlushArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono collectFlushArrs_sub_sparse hlen, hdm, hwat, hok0,
      arrSet_carve_wrap collectFlushArrs_sub_sparse sparseCollectArrs_nodup
        collectFlushArrs_nodup hm,
      fun wvec' wstk' wsort' wlen' wu' nb' m' hb' hlen' hlay' hmode' hlt' hok' hm' => ?_⟩
  let h' := collectFlushHdr h wlen' wu' nb'
  have hc : h.CfgEq h' := rfl
  have hunw : ∀ a ∉ collectFlushArrs,
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') a = vs a := by
    intro a ha
    exact arrVals_set3_ne (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide))
  have har_eq : (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort').arena =
      vs.arena := rfl
  have hal_eq : (collectFlushHdr h wlen' wu' nb').arena_len = h.arena_len := by cases h; rfl
  have hcv_eq : (collectFlushHdr h wlen' wu' nb').cur_vars = h.cur_vars := by cases h; rfl
  have hoom_eq : (collectFlushHdr h wlen' wu' nb').oom = h.oom := by cases h; rfl
  refine hQ wvec' wstk' wsort' wlen' wu' nb' m' hb' (arrLensOk_upd_sub hc hlen' hlen hunw)
    hlay' (by simpa [har_eq, hal_eq] using hmode') (by simpa [har_eq] using hlt')
    (by simpa [har_eq, hal_eq, hcv_eq, hoom_eq] using hok') ?_
  exact arrSet_merge_wrap hc collectFlushArrs_sub_sparse sparseCollectArrs_nodup
    collectFlushArrs_nodup (fun _ _ => rfl) (fun a ha => (hunw a ha).symm) hm'

/-- Framed `sparseCollectArrs` contract for
`kissat_sparse_sweep_clause(h, src, dst, old_sz, at_root)`. -/
@[expose] public def sweepClauseSparseSpec : Spec [i64, i64, i64, i32, .bool] [i64] :=
  fun (hp, src, dst, old_sz, at_root, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h sparseCollectArrs vs ∧
      dst.toNat ≤ src.toNat ∧
      3 ≤ old_sz.toNat ∧
      src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat ∧
      (at_root = true → h.cur_level = 0#64) ∧
      (∀ j < old_sz.toNat,
        (vs.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (at_root = true →
        Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs ∧
        BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause
            (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (r unass' unfl' te' wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := collectSweepClauseHdr h unass' unfl' te' wlen' wu' nb' oom'
        DenseHdrBounds h' →
        ArrLensOk h' sparseCollectArrs vs' →
        (∀ a, a ∉ sparseCollectArrs → vs' a = vs a) →
        (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
          vs'.arena[i]? = vs.arena[i]?) →
        (at_root = false →
          r = old_sz.setWidth 64 ∧ h' = h ∧
          (∀ a, a ≠ .arena → vs' a = vs a) ∧
          ∀ j < old_sz.toNat, vs'.arena[dst.toNat + 3 + j]? = vs.arena[src.toNat + 3 + j]?) →
        (at_root = true →
          Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vs' ∧
          BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
          h.trail_end.toNat ≤ te'.toNat ∧
          (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
            (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) ∧
          (r = 0xFFFFFFFE#64 → F0.Unsat) ∧
          (r = 0xFFFFFFFD#64 → oom' = 1#64) ∧
          (r ≠ 0xFFFFFFFD#64 → oom' = h.oom) ∧
          (r = 1#64 → h.trail_end.toNat < te'.toNat) ∧
          (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
            (∀ j < r.toNat,
              (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
            List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
              (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause
                (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)))) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem sweepClauseSparseSpec_of_spec {Γ : Env}
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec) :
    Γ.Has "kissat_sparse_sweep_clause" sweepClauseSparseSpec := by
  rintro ⟨hp, src, dst, old_sz, at_root, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hds, hsz, hfit, hroot, hlits, hinv, hm, hQ⟩
  refine hSweep (hp, src, dst, old_sz, at_root, ()) m Q X
    ⟨h, F0, F_cur, vs, ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono collectSweepClauseArrs_sub_sparse hlen, hds, hsz, hfit, hroot, hlits,
      hinv,
      arrSet_carve_wrap collectSweepClauseArrs_sub_sparse sparseCollectArrs_nodup
        collectSweepClauseArrs_nodup hm,
      fun r unass' unfl' te' wlen' wu' nb' oom' vs' m' hb' hlen' hunw hout hnf htr hm' => ?_⟩
  let h' := collectSweepClauseHdr h unass' unfl' te' wlen' wu' nb' oom'
  let vsM := colMergeArrVals collectSweepClauseArrs vs' vs
  have hc : h.CfgEq h' := rfl
  have hlen_full := col_arrLensOk_merge hc hlen' hlen
  have hmem_eq : ∀ a ∈ collectSweepClauseArrs, vsM a = vs' a := fun _ ha => colMergeArrVals_mem ha
  have hunwM : ∀ a, a ∉ sparseCollectArrs → vsM a = vs a := fun a ha => by
    by_cases hc2 : a ∈ collectSweepClauseArrs
    · exact absurd (collectSweepClauseArrs_sub_sparse hc2) ha
    · exact colMergeArrVals_not_mem hc2
  have har_eq : vsM.arena = vs'.arena := colMergeArrVals_mem (a := .arena) (by decide)
  have hwv_eq : vsM.watch_vec = vs'.watch_vec := colMergeArrVals_mem (a := .watch_vec) (by decide)
  have hws_eq : vsM.watch_stk = vs'.watch_stk := colMergeArrVals_mem (a := .watch_stk) (by decide)
  have hnfM : at_root = false →
      r = old_sz.setWidth 64 ∧ h' = h ∧ (∀ a, a ≠ .arena → vsM a = vs a) ∧
      ∀ j < old_sz.toNat, vsM.arena[dst.toNat + 3 + j]? = vs.arena[src.toNat + 3 + j]? := by
    intro hf
    obtain ⟨hr, hh, hna, hcp⟩ := hnf hf
    refine ⟨hr, hh, fun a ha => ?_, fun j hj => by rw [har_eq]; exact hcp j hj⟩
    by_cases hs : a ∈ collectSweepClauseArrs
    · rw [colMergeArrVals_mem hs]; exact hna a ha
    · exact colMergeArrVals_not_mem hs
  have htrM : at_root = true →
      Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsM ∧
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vsM.watch_vec vsM.watch_stk ∧
      h.trail_end.toNat ≤ te'.toNat ∧
      (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
        (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) ∧
      (r = 0xFFFFFFFE#64 → F0.Unsat) ∧ (r = 0xFFFFFFFD#64 → oom' = 1#64) ∧
      (r ≠ 0xFFFFFFFD#64 → oom' = h.oom) ∧ (r = 1#64 → h.trail_end.toNat < te'.toNat) ∧
      (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
        (∀ j < r.toNat,
          (vsM.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        List.Sublist (((vsM.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
          (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause
            (((vsM.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) := by
    intro ht
    obtain ⟨hw, hb2, hte, hrc, h2, hd, hnd, h1, hsub⟩ := htr ht
    have hva : vsM.values = vs'.values := colMergeArrVals_mem (a := .values) (by decide)
    have hlv : vsM.level = vs'.level := colMergeArrVals_mem (a := .level) (by decide)
    have hrs : vsM.reason = vs'.reason := colMergeArrVals_mem (a := .reason) (by decide)
    have htl : vsM.trail = vs'.trail := colMergeArrVals_mem (a := .trail) (by decide)
    have htp : vsM.trail_pos = vs'.trail_pos := colMergeArrVals_mem (a := .trail_pos) (by decide)
    have hwM : Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsM :=
      { cur_level_zero := hw.cur_level_zero
        ext_sound := hw.ext_sound
        inconsistent_sound := hw.inconsistent_sound
        arena := by
          have ha := hw.arena
          simpa only [har_eq] using ha
        srch_ok := by
          have hs := hw.srch_ok
          simpa only [har_eq] using hs
        watches := by
          have hwt := hw.watches
          simpa only [har_eq, hwv_eq, hws_eq] using hwt
        trail_lits_lt := by simpa only [htl] using hw.trail_lits_lt
        trail_vars_nodup := by simpa only [htl] using hw.trail_vars_nodup
        vals_domain := by simpa only [hva] using hw.vals_domain
        vals_true_iff := by simpa only [hva, htl] using hw.vals_true_iff
        vals_false_iff := by simpa only [hva, htl] using hw.vals_false_iff
        lvl_zero := by simpa only [hlv, htl] using hw.lvl_zero
        level0_sound := by simpa only [htl] using hw.level0_sound
        trail_pos_inv := by simpa only [htp, htl] using hw.trail_pos_inv
        level0_rsn_none := by simpa only [hrs, htl] using hw.level0_rsn_none }
    refine ⟨hwM, by simpa only [hwv_eq, hws_eq] using hb2, hte, hrc, h2, hd, hnd, h1, ?_⟩
    simpa only [har_eq] using hsub
  refine hQ r unass' unfl' te' wlen' wu' nb' oom' vsM m' hb' hlen_full hunwM
    (fun i hi => by rw [har_eq]; exact hout i hi) hnfM htrM ?_
  exact arrSet_merge_wrap hc collectSweepClauseArrs_sub_sparse sparseCollectArrs_nodup
    collectSweepClauseArrs_nodup (fun a ha => (hmem_eq a ha).symm)
    (fun a ha => (colMergeArrVals_not_mem ha).symm) hm'

/-- Framed `sparseCollectArrs` contract for `kissat_move_redundant_clauses_to_end`. -/
@[expose] public def moveEndSparseSpec : Spec [i64, i64, i64] [] :=
  fun (hp, first_red, dst, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (rw0 : Nat) (R : Mem 64 → Prop),
      MoveEndPre h vs.arena vs.scratch_buf vs.reason vs.values first_red.toNat dst.toNat rw0 ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (ar' scr' rsns' : List (BitVec 32)) (fred' : BitVec 64) (rwOut : Nat) (m' : Mem 64),
        let h' := h.set_first_reducible fred'
        let vs' := ((vs.set .arena ar').set .scratch_buf scr').set .reason rsns'
        MoveEndPost h vs.arena ar' scr' vs.reason rsns' vs.values first_red.toNat dst.toNat rwOut →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q () m'

public theorem moveEndSparseSpec_of_spec {Γ : Env}
    (hMove : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec) :
    Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSparseSpec := by
  rintro ⟨hp, first_red, dst, ⟨⟩⟩ m Q X ⟨h, vs, rw0, R, hpre, hm, hQ⟩
  have hm1 := arrSet_carve_wrap collectMoveEndArrs_sub_sparse sparseCollectArrs_nodup
    collectMoveEndArrs_nodup hm
  simp only [collectMoveEndArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
    ArrayFieldTag.ptr, ArrVals.get] at hm1
  refine hMove (hp, first_red, dst, ()) m Q X
    ⟨h, vs.arena, vs.scratch_buf, vs.reason, vs.values, rw0,
      ArrSet h (sparseCollectArrs.filter (· ∉ collectMoveEndArrs)) vs ⋆ R, hpre,
      by framecalc using hm1, fun ar' scr' rsns' fred' rwOut m' hpost hm' => ?_⟩
  let h' := h.set_first_reducible fred'
  have hc : h.CfgEq h' := rfl
  have hunw : ∀ a ∉ collectMoveEndArrs,
      (((vs.set .arena ar').set .scratch_buf scr').set .reason rsns') a = vs a := by
    intro a ha
    exact arrVals_set3_ne (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide))
  refine hQ ar' scr' rsns' fred' rwOut m' hpost ?_
  refine arrSet_merge_wrap hc collectMoveEndArrs_sub_sparse sparseCollectArrs_nodup
    collectMoveEndArrs_nodup (fun a ha => by
      rcases (by simpa [collectMoveEndArrs] using ha :
        a = .arena ∨ a = .scratch_buf ∨ a = .values ∨ a = .reason) with
        rfl | rfl | rfl | rfl <;> rfl)
    (fun a ha => (hunw a ha).symm) ?_
  rw [ArrSet.congr_hdr hc.symm]
  simp only [collectMoveEndArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
    ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
  framecalc using hm'

/-- Framed `sparseCollectArrs` contract for `kissat_rewatch_clauses_range(h, start, dst)`. -/
@[expose] public def rewatchRangeSparseSpec : Spec [i64, i64, i64] [.bool] :=
  fun (hp, start, dst, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchArenaBounds h ∧
      ArrLensOk h sparseCollectArrs vs ∧
      start.toNat ≤ h.arena_len.toNat ∧
      (start.toNat < h.arena_len.toNat →
        start.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      dst.toNat = h.arena_len.toNat ∧
      h.dense_mode = 0#64 ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      DenseWatchLargeOk h vs ∧
      (∀ l < 2 * h.cur_vars.toNat,
        ∀ pr ∈ Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l),
          pr.2.toNat < start.toNat) ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
        arenaClauseGarb vs.arena r = false ∧
        (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (arena' wvec' wstk' wsort' : List (BitVec 32))
        (wlen' wu' oom' : BitVec 64) (m' : Mem 64),
        let h' := collectRewatchHdr h wlen' wu' oom'
        let vs' :=
          (((vs.set .arena arena').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchArenaBounds h' →
        ArrLensOk h' sparseCollectArrs vs' →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat arena' →
        WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          arena' wvec' wstk' →
        ArenaPermEq h.arena_len.toNat vs.arena arena' →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          arenaHdr arena' r = arenaHdr vs.arena r ∧
          arenaClauseSize arena' r = arenaClauseSize vs.arena r) →
        Arena.arenaLargeSrchOk (arenaClauseRefs arena' h'.arena_len.toNat) arena' →
        DenseWatchLargeOk h' vs' →
        (ok = false → oom' = 1#64) →
        (ok = true → oom' = h.oom) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem rewatchRangeSparseSpec_of_spec {Γ : Env}
    (hRew : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec) :
    Γ.Has "kissat_rewatch_clauses_range" rewatchRangeSparseSpec := by
  rintro ⟨hp, start, dst, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlen, hst, hst_mem, hdst, hdm, hnd, hsrch, hdwl, hlt, har, hwat, hng,
      hm, hQ⟩
  refine hRew (hp, start, dst, ()) m Q X
    ⟨h, F_cur, vs, ArrSet h (sparseCollectArrs.filter (· ∉ collectRewatchArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono collectRewatchArrs_sub_sparse hlen, hst, hst_mem, hdst, hdm,
      hnd, hsrch, hdwl, hlt, har, hwat, hng,
      arrSet_carve_wrap collectRewatchArrs_sub_sparse sparseCollectArrs_nodup
        collectRewatchArrs_nodup hm,
      fun ok arena' wvec' wstk' wsort' wlen' wu' oom' m' hb' hlen' har' hwat' hperm hhdr
        hsrch' hdwl' hfail hok hm' => ?_⟩
  let h' := collectRewatchHdr h wlen' wu' oom'
  have hc : h.CfgEq h' := rfl
  have hunw : ∀ a ∉ collectRewatchArrs,
      ((((vs.set .arena arena').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') a =
        vs a := by
    intro a ha
    exact arrVals_set4_ne (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
  refine hQ ok arena' wvec' wstk' wsort' wlen' wu' oom' m' hb'
    (arrLensOk_upd_sub hc hlen' hlen hunw) har' hwat' hperm hhdr hsrch' hdwl' hfail hok ?_
  exact arrSet_merge_wrap hc collectRewatchArrs_sub_sparse sparseCollectArrs_nodup
    collectRewatchArrs_nodup (fun _ _ => rfl) (fun a ha => (hunw a ha).symm) hm'

end LeanQbe.T.Examples.Kissat.Proofs.Collect
