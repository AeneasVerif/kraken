/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_one_literal_on_conflict_level
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitHelpers
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Contracts for `kissat_one_literal_on_conflict_level` (`Proofs.Learn.OneLitCtx`)

Parameterizes the `6` callees and top-level contract of `kissat_one_literal_on_conflict_level` by
an extra heap frame `F : OneLitExtraFrame` carried alongside `OneLitMem`. Specializing at
`oneLitEmpFrame` recovers the pure small-footprint `Spec.Learn.oneLitConflSpec` proof, while
specializing at `oneLitExtraFrame c` lets `Proof.Learn.Cert` adapt legacy `FullMem` callees.

Zero `Proof.*` imports, zero `FullMem`, zero hub imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. Extra-Frame Type & Framed `oneLitConflSpecWith` -/

/-- Extra frame carried alongside `OneLitMem` (`emp` for pure small-footprint proofs,
`oneLitExtraFrame c` for Stage-2a legacy `FullMem` certificates). -/
public abbrev OneLitExtraFrame := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Header fields preserved across in-place header updates (`set_oom`) in `OneLit`. -/
public abbrev OneLitFrameInv (h₁ h₂ : FullHdr) : Prop :=
  h₁.CfgEq h₂ ∧ h₂.cur_vars = h₁.cur_vars ∧ h₂.tmp_len = h₁.tmp_len ∧
  h₂.min_clr_len = h₁.min_clr_len ∧ h₂.cur_level = h₁.cur_level

/-- Empty extra frame (`emp`), recovering pure small-footprint `oneLitConflSpec`. -/
@[expose] public def oneLitEmpFrame : OneLitExtraFrame := fun _ _ => emp

public theorem oneLitEmpFrame_inv :
    ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → oneLitEmpFrame hp h₁ = oneLitEmpFrame hp h₂ :=
  fun _ _ _ _ => rfl

/-- Framed postcondition continuation for `kissat_one_literal_on_conflict_level`. -/
public abbrev OneLitPostF (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (F : OneLitExtraFrame) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    OneLitConflPost F0 F_cur h h' vs vs' r →
    (OneLitMem hp h' vs' ⋆ (F hp h' ⋆ R)) m' →
    Q (r, ()) m'

/-- Framed top-level contract for `kissat_one_literal_on_conflict_level`. -/
@[expose] public def oneLitConflSpecWith (F : OneLitExtraFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      LearnCutCoreInvW F0 F_cur cut h vs ∧
      SparseWatchLargePairs0 h vs ∧
      LearnConflictOkCut F_cur cut h vs ∧
      (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m ∧
      OneLitPostF F0 F_cur hp h vs F R Q

/-! ## 2. Six Framed Callee Contracts (`OneLitMem ⋆ (F hp h ⋆ R)`) -/

/-- Framed `kissat_determine_new_level` callee contract on `OneLitMem`. -/
@[expose] public def oneLitDetSpecWith (F : OneLitExtraFrame) : Spec [i64, i64] [i64] :=
  fun (hp, jump, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (h.cur_level = 0#64 → r = 0#64) →
        (0 < h.cur_level.toNat → jump.toNat < h.cur_level.toNat →
          jump.toNat ≤ r.toNat ∧ r.toNat < h.cur_level.toNat) →
        (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m' →
        Q (r, ()) m'

/-- Framed `kissat_backtrack_after_conflict` callee contract on `OneLitMem`. -/
@[expose] public def oneLitBtSpecWith (F : OneLitExtraFrame) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      LearnOtfsCoreInvW F0 F_cur h vs ∧
      (target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat) ∧
      (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (te' prop' cl' unass' ta' ba' hl' qsi' qss' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss'
        BacktrackPost F0 F_cur h h' vs vs' target_lvl →
        (OneLitMem hp h' vs' ⋆ (F hp h' ⋆ R)) m' →
        Q () m'

/-- Framed `kissat_assign_at_level` callee contract on `OneLitMem`. -/
@[expose] public def oneLitAsgnSpecWith (F : OneLitExtraFrame) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        ∀ (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64)
          (flags' qp' qn' hp' ps' : List (BitVec 32)) (phases' : List (BitVec 8))
          (m' : Mem 64),
          flags'.length = h.max_vars.toNat →
          phases'.length = h.max_vars.toNat →
          qp'.length = h.max_vars.toNat →
          qn'.length = h.max_vars.toNat →
          hp'.length = h.max_vars.toNat →
          ps'.length = h.max_vars.toNat →
          (alvl ≠ 0#32 →
            unfl' = h.unflushed ∧ qsi' = h.q_search_idx ∧ qss' = h.q_search_stamp ∧
            qf' = h.q_first ∧ ql' = h.q_last ∧ hl' = h.heap_len ∧
            qp' = vs.q_prev ∧ qn' = vs.q_next ∧ hp' = vs.heap ∧ ps' = vs.pos) →
          let h' := assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl'
          let vs' := assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases'
          (OneLitMem hp h' vs' ⋆ (F hp h' ⋆ R)) m' →
          Q () m'

/-- Framed `kissat_defrag_vectors` callee contract on `OneLitMem`. -/
@[expose] public def oneLitDefragSpecWith (F : OneLitExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := defragHdr h wlen'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        WatchSortLengthsOk h' vs' →
        WatchStackLayout h' wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (OneLitMem hp h' vs' ⋆ (F hp h' ⋆ R)) m' →
        Q () m'

/-- Framed `kissat_push_watch` callee contract on `OneLitMem`. -/
@[expose] public def oneLitPushSpecWith (F : OneLitExtraFrame) :
    Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
        let h' := pushWatchHdr h wlen' wu'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        WatchSortLengthsOk h' vs' →
        WatchStackLayout h' wvec' wstk' →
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
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)) →
        (OneLitMem hp h' vs' ⋆ (F hp h' ⋆ R)) m' →
        Q (ok, ()) m'

/-- Framed `kissat_unwatch_large` callee contract on `OneLitMem`. -/
@[expose] public def oneLitUnwSpecWith (F : OneLitExtraFrame) : Spec [i64, i32, i32] [] :=
  fun (hp, _lit, _cref, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      h.dense_mode = 0#64 ∧
      SparseWatchSlicesInv F_cur h vs.arena vs.watch_vec vs.watch_stk ∧
      (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        WatchStackLayout h' wvec' wstk' →
        SparseWatchSlicesInv F_cur h' vs.arena wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)).Sublist
            (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
              (watchSize vs.watch_vec l))) →
        (_lit.toNat < 2 * h.cur_vars.toNat → (_cref &&& 0xC0000000#32) = 0#32 →
          ((arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec _lit.toNat)
              (watchSize vs.watch_vec _lit.toNat)).map (·.2.toNat)).Nodup →
          ∀ pr ∈ arenaWatchLargePairs wstk' (watchOff wvec' _lit.toNat)
              (watchSize wvec' _lit.toNat), pr.2 ≠ _cref) →
        (OneLitMem hp h' vs' ⋆ (F hp h' ⋆ R)) m' →
        Q () m'

/-! ## 3. Pure Small-Footprint Specializations (`F := oneLitEmpFrame`) -/

public theorem oneLitDet_of_small {Γ : Env}
    (hDet : ∀ a m Q X, detNewLevelSpec a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X) :
    ∀ a m Q X, oneLitDetSpecWith oneLitEmpFrame a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X := by
  rintro ⟨hp, jump, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hm, hQ⟩
  exact hDet _ m Q X ⟨h, ArrSet h oneLitArrays vs ⋆ (oneLitEmpFrame hp h ⋆ R),
    by rw [sep_assoc] at hm; exact hm,
    hQ _ m (fun h0 => by rw [h0, detNewLevel_zero]) (fun hpos hlt => detNewLevel_bounds hpos hlt)
      hm⟩

public theorem oneLitBt_of_small {Γ : Env}
    (hBt : ∀ a m Q X, backtrackAfterConflictSpec a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X) :
    ∀ a m Q X, oneLitBtSpecWith oneLitEmpFrame a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hlen, hw, htl, hm, hQ⟩
  refine hBt _ m Q X ⟨F0, F_cur, h, vs, _, OneLitLengthsOk.toBacktrack hlen, hw, htl,
    oneLitMem_carve_bt hm, fun te' prop' cl' unass' ta' ba' hl' qsi' qss' vs' m' hbt hm' => ?_⟩
  exact hQ te' prop' cl' unass' ta' ba' hl' qsi' qss' vs' m' hbt
    (oneLitMem_merge_bt rfl hbt.unowned_eq hm')

public theorem oneLitAsgn_of_small {Γ : Env}
    (hAss : ∀ a m Q X, assignAtLevelSpec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X) :
    ∀ a m Q X, oneLitAsgnSpecWith oneLitEmpFrame a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen, hm, hQ⟩
  refine hAss _ m Q X ⟨h, vs, _, OneLitLengthsOk.toAssignLvl hlen,
    oneLitMem_carve_assign hm, ?_⟩
  by_cases hc : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8
  · simp only [hc, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [hc, ↓reduceIte] at hQ ⊢
    intro un' unfl' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' ph' m'
      hfl hph hqp hqn hhp hps hpres hm'
    exact hQ un' unfl' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' ph' m'
      hfl hph hqp hqn hhp hps hpres (oneLitMem_merge_assign rfl hm')

public theorem oneLitDefrag_of_small {Γ : Env}
    (hDefrag : ∀ a m Q X, defragVectorsSpec a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X) :
    ∀ a m Q X, oneLitDefragSpecWith oneLitEmpFrame a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen, hlay, hm, hQ⟩
  refine hDefrag _ m Q X ⟨h, vs, _, OneLitLengthsOk.toWatchSort hlen, hlay,
    oneLitMem_carve_wsort hm, fun wv' ws' wso' wl' m' hl' hlay' h1 hsame hm' => ?_⟩
  exact hQ wv' ws' wso' wl' m' hl' hlay' h1 hsame (oneLitMem_merge_wsort rfl hm')

public theorem oneLitPush_of_small {Γ : Env}
    (hPush : ∀ a m Q X, pushWatchSpec a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X) :
    ∀ a m Q X, oneLitPushSpecWith oneLitEmpFrame a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen, hlay, h1, h2, hm, hQ⟩
  refine hPush _ m Q X ⟨h, vs, _, OneLitLengthsOk.toWatchSort hlen, hlay, h1, h2,
    oneLitMem_carve_wsort hm, fun ok wv' ws' wso' wl' wu' m' hl' hlay' hoth hT hF hm' => ?_⟩
  exact hQ ok wv' ws' wso' wl' wu' m' hl' hlay' hoth hT hF (oneLitMem_merge_wsort rfl hm')

public theorem oneLitUnw_of_small {Γ : Env}
    (hUnw : ∀ a m Q X, unwatchLargeSpec a m Q X →
      Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X) :
    ∀ a m Q X, oneLitUnwSpecWith oneLitEmpFrame a m Q X →
      Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X := by
  rintro ⟨hp, _lit, _cref, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, _, hlen, hdm, hsw, hm, hQ⟩
  refine hUnw _ m Q X ⟨h, vs, _, hlen.max_vars_lt, hlen.wcap_lt, hlen.cur_vars_le, hlen.wlen_le,
    hlen.watch_vec_len, hlen.watch_stk_len,
      ⟨hsw.bounds, hsw.pos_off, hsw.disjoint, hsw.no_sentinel⟩,
    hdm, (by have := hlen.arena_cap_lt; have := hlen.arena_len_le; unfold dimacsBound at *; omega),
    oneLitMem_carve_unw hm, fun wv' ws' wu' m' hwv hws hlay' hsw_imp hm' => ?_⟩
  obtain ⟨hsl', hsub', hnot'⟩ := hsw_imp F_cur vs.arena hsw
  exact hQ wv' ws' wu' m' hwv hws hlay' hsl' hsub' hnot'
    (oneLitMem_merge_unw rfl hm')

end LeanQbe.T.Examples.Kissat.Proofs.Learn
