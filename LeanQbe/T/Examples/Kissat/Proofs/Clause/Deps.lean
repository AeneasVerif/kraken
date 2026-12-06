/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_allocate_clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Small-Footprint & Framed Callee Contracts for `Proofs.Clause` (`Proofs.Clause.Deps`)

Defines canonical small-footprint (`ArrSet` / `FullHdr`) contracts and parametric extra-frame
(`F : BitVec 64 → FullHdr → Mem 64 → Prop`) wrappers for the `5` unmigrated extern callees
of `Src.Clause` (`kissat_push_watch`, `kissat_pop_watch`, `kissat_has_binary`,
`kissat_assign_at_level`, `kissat_backtrack`) plus an `ArrSet` carving helper for canonical
`Spec.Arena.allocClauseSpec`:
- `F = clauseEmpFrame` specializations give pure small-footprint theorems in `Proofs.Clause.*`.
- Legacy `FullMem` adapters in `Proof.Clause.Shim` instantiate `F` and `W` directly.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause

/-! ## 1. Extra-Frame Predicate & Shared `ArrVals` Preservers -/

/-- Empty extra-frame predicate for pure `Proofs.Clause` specializations. -/
@[expose] public def clauseEmpFrame : BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun _ _ => emp

/-- Canonical header update for `kissat_push_watch`. -/
@[expose] public noncomputable def pushWatchHdr (h : FullHdr) (wlen' wu' : BitVec 64) :
    FullHdr :=
  (h.set_wlen wlen').set_wusable wu'

/-- Canonical header update for `kissat_assign_at_level(..., 0u)`. -/
@[expose] public noncomputable def assignLvlHdr (h : FullHdr)
    (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) : FullHdr :=
  (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
    unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
    ql').set_heap_len hl'

/-- Canonical header update for `kissat_backtrack(h, 0)`. -/
@[expose] public noncomputable def backtrackHdr (h : FullHdr)
    (te' prop' cl' unass' ta' ba' hl' qsi' qss' : BitVec 64) : FullHdr :=
  ((((((((h.set_trail_end te').set_propagated prop').set_cur_level cl').set_unassigned
    unass').set_target_assigned ta').set_best_assigned ba').set_heap_len hl').set_q_search_idx
    qsi').set_q_search_stamp qss'

/-- Shared unowned-array preservation helper across `ArrSet.carve`. -/
private theorem unowned_arrSet_eq {h : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hun : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h (as.filter (· ∉ sub)) vs' = ArrSet h (as.filter (· ∉ sub)) vs :=
  ArrSet.congr_vals fun a ha => hun a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)

/-! ## 2. `kissat_allocate_clause` Framed Helper (`Spec.Arena.allocClauseSpec`) -/

/-- Framed `ArrSet`-indexed contract for `kissat_allocate_clause(h, sz, glue, red)`. -/
@[expose] public def allocClauseSpecWith (as : List ArrayFieldTag)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → Prop := fun _ => True) : Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, sz, _glue, _red, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      vs.arena.length = h.arena_cap.toNat ∧
      h.arena_cap.toNat < 2 ^ 62 ∧
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      ArrLensOk h as vs ∧ W h ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      let a := h.arena_len.toNat
      if h.arena_cap.toNat - a < 3 + sz.toNat then
        Q (0xFFFFFFFF#64, ()) m
      else
        ∀ (arena' : List (BitVec 32)) (m' : Mem 64),
          arena'.length = h.arena_cap.toNat →
          (∀ i < a, arena'[i]? = vs.arena[i]?) →
          arena'[a]?.getD 0#32 &&& 0x00800000#32 = 0#32 →
          arena'[a]?.getD 0#32 &&& 0x00080000#32 = 0#32 →
          (arena'[a + 1]?.getD 0#32).toNat = 2 →
          (arena'[a + 2]?.getD 0#32).toNat = sz.toNat →
          (Eq ((h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64)).At hp) ⋆
            ArrSet (h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64)) as
              { vs with arena := arena' } ⋆
            F hp (h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64)) ⋆ R) m' →
          Q (h.arena_len, ()) m'

public theorem allocClauseSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hmem : .arena ∈ as)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2) :
    (allocClauseSpecWith as F).Le allocClauseSpec := by
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hle, hcap, h62, _, _, _, _, _, _, hm, hQ⟩
  have hsub : ([.arena] : List ArrayFieldTag) ⊆ as := by
    intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hmem
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) [.arena] hsub hnd (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
  refine ⟨h, vs.arena, ArrSet h (as.filter (· ∉ [.arena])) vs ⋆ F hp h ⋆ R,
    ⟨hle, hcap, h62⟩, by simpa only [sep_assoc] using hm, ?_⟩
  by_cases hoom : h.arena_cap.toNat - h.arena_len.toNat < 3 + sz.toNat
  · simp only [hoom, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [hoom, ↓reduceIte] at hQ ⊢
    intro m' hm'
    let a := h.arena_len.toNat
    let arena' := ((vs.arena.set a (arenaHdrWord glue red)).set (a + 1) 2#32).set (a + 2) sz
    let h' := h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64)
    let vs' := { vs with arena := arena' }
    have hcfg : h.CfgEq h' := rfl
    have hbits := arenaHdrWord_bits glue red
    have har'_len : arena'.length = h.arena_cap.toNat := by simp [arena', hcap]
    have hpre : ∀ i < a, arena'[i]? = vs.arena[i]? := fun i hi => by
      simp only [arena']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    have hbit1 : arena'[a]?.getD 0#32 &&& 0x00800000#32 = 0#32 := by
      have hget : arena'[a]? = some (arenaHdrWord glue red) := by
        simp only [arena']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by omega)]
      rw [hget]; exact hbits.1
    have hbit2 : arena'[a]?.getD 0#32 &&& 0x00080000#32 = 0#32 := by
      have hget : arena'[a]? = some (arenaHdrWord glue red) := by
        simp only [arena']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by omega)]
      rw [hget]; exact hbits.2
    have hsrch : (arena'[a + 1]?.getD 0#32).toNat = 2 := by
      have hget : arena'[a + 1]? = some 2#32 := by
        simp only [arena']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hcap]; omega)]
      rw [hget]; rfl
    have hsz : (arena'[a + 2]?.getD 0#32).toNat = sz.toNat := by
      have hget : arena'[a + 2]? = some sz :=
        List.getElem?_set_self (by simp [hcap]; omega)
      rw [hget]; rfl
    refine hQ arena' m' har'_len hpre hbit1 hbit2 hsrch hsz ?_
    rw [ArrSet.carve (h := h') (as := as) (vs := vs') [.arena] hsub hnd (by decide)]
    rw [← ArrSet.congr_hdr hcfg, ← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg,
      unowned_arrSet_eq (vs := vs)
        (fun x hx => by cases x <;> first | rfl | exact absurd (by decide) hx)]
    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
    simpa only [h', vs', arena', a, sep_assoc] using hm'

/-! ## 3. `kissat_push_watch` (`3` Arrays) -/

/-- Structural postcondition of `kissat_push_watch(h, lit, w0, w1, cnt)`. -/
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

/-- Canonical `3`-array small-footprint contract for `kissat_push_watch`. -/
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
      ∀ (ok : Bool) (wlen' wu' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        PushWatchPost h wvec wstk lit w0 w1 cnt ok wlen' wvec' wstk' wsort' →
        (Eq ((pushWatchHdr h wlen' wu').At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree

/-- Framed `ArrSet`-indexed contract for `kissat_push_watch`. -/
@[expose] public def pushWatchSpecWith (as : List ArrayFieldTag)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → Prop := fun _ => True) : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      ArrLensOk h as vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      W h ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wu' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        PushWatchPost h vs.watch_vec vs.watch_stk lit w0 w1 cnt ok wlen' wvec' wstk' wsort' →
        (Eq ((pushWatchHdr h wlen' wu').At hp) ⋆
          ArrSet (pushWatchHdr h wlen' wu') as
            { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } ⋆
          F hp (pushWatchHdr h wlen' wu') ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : watchSortArrs ⊆ as) :
    (pushWatchSpecWith as clauseEmpFrame).Le pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hlen, hlay, hc1, hc2, _, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) watchSortArrs hsub hnd watchSortArrs_nodup] at hm
  simp only [watchSortArrs, ArrSet.cons, ArrSet.nil, arrAtom, clauseEmpFrame,
    sep_emp, sep_assoc] at hm
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort, ArrSet h (as.filter (· ∉ watchSortArrs)) vs ⋆ R,
    hmv, hwc, hcv, hwl, hlen .watch_vec (hsub (by decide)), hlen .watch_stk (hsub (by decide)),
    hlen .wsort (hsub (by decide)), hlay, hc1, hc2,
    by simpa only [watchSortArrs, sep_assoc] using hm, ?_⟩
  intro ok wlen' wu' wvec' wstk' wsort' m' hpost hm'
  let h' := pushWatchHdr h wlen' wu'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hcfg : h.CfgEq h' := rfl
  refine hQ ok wlen' wu' wvec' wstk' wsort' m' hpost ?_
  rw [ArrSet.carve (h := h') (as := as) (vs := vs') watchSortArrs hsub hnd watchSortArrs_nodup]
  rw [← ArrSet.congr_hdr hcfg, ← ArrSet.congr_hdr hcfg,
    unowned_arrSet_eq (vs := vs)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)]
  simp only [watchSortArrs, ArrSet.cons, ArrSet.nil, arrAtom, clauseEmpFrame, sep_emp, sep_assoc]
  simpa only [h', vs', pushWatchHdr, watchSortArrs, sep_assoc] using hm'

/-! ## 4. `kissat_pop_watch` (`2` Arrays) -/

/-- Structural postcondition of `kissat_pop_watch(h, lit, cnt)`. -/
@[expose] public def PopWatchPost (h : FullHdr) (wvec wstk : List (BitVec 32))
    (lit cnt : BitVec 32) (wvec' wstk' : List (BitVec 32)) : Prop :=
  wvec'.length = 4 * h.max_vars.toNat ∧
  wstk'.length = h.wcap.toNat ∧
  WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' ∧
  (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
    watchOff wvec' l = watchOff wvec l ∧
    watchSize wvec' l = watchSize wvec l ∧
    ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) ∧
  watchOff wvec' lit.toNat = watchOff wvec lit.toNat ∧
  watchSize wvec' lit.toNat = watchSize wvec lit.toNat - cnt.toNat ∧
  ∀ k < watchSize wvec lit.toNat - cnt.toNat,
    wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?

/-- Canonical `2`-array small-footprint contract for `kissat_pop_watch`. -/
@[expose] public def popWatchSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧ 0 < cnt.toNat ∧ cnt.toNat ≤ watchSize wvec lit.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ R) m ∧
      ∀ (wu' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        PopWatchPost h wvec wstk lit cnt wvec' wstk' →
        (Eq ((h.set_wusable wu').At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ R) m' →
        Q () m'

public theorem popWatchSpec_xfree : Spec.XFree popWatchSpec := by xfree

/-- Framed `ArrSet`-indexed contract for `kissat_pop_watch`. -/
@[expose] public def popWatchSpecWith (as : List ArrayFieldTag)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → Prop := fun _ => True) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      ArrLensOk h as vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧ 0 < cnt.toNat ∧
      cnt.toNat ≤ watchSize vs.watch_vec lit.toNat ∧
      W h ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (wu' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        PopWatchPost h vs.watch_vec vs.watch_stk lit cnt wvec' wstk' →
        (Eq ((h.set_wusable wu').At hp) ⋆
          ArrSet (h.set_wusable wu') as { vs with watch_vec := wvec', watch_stk := wstk' } ⋆
          F hp (h.set_wusable wu') ⋆ R) m' →
        Q () m'

public theorem popWatchSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : popWatchArrs ⊆ as) :
    (popWatchSpecWith as clauseEmpFrame).Le popWatchSpec := by
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hlen, hlay, hlt, hc0, hcs, _, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) popWatchArrs hsub hnd popWatchArrs_nodup] at hm
  simp only [popWatchArrs, ArrSet.cons, ArrSet.nil, arrAtom, clauseEmpFrame,
    sep_emp, sep_assoc] at hm
  refine ⟨h, vs.watch_vec, vs.watch_stk, ArrSet h (as.filter (· ∉ popWatchArrs)) vs ⋆ R,
    hmv, hwc, hcv, hwl, hlen .watch_vec (hsub (by decide)), hlen .watch_stk (hsub (by decide)),
    hlay, hlt, hc0, hcs, by simpa only [popWatchArrs, sep_assoc] using hm, ?_⟩
  intro wu' wvec' wstk' m' hpost hm'
  let h' := h.set_wusable wu'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hcfg : h.CfgEq h' := rfl
  refine hQ wu' wvec' wstk' m' hpost ?_
  rw [ArrSet.carve (h := h') (as := as) (vs := vs') popWatchArrs hsub hnd popWatchArrs_nodup]
  rw [← ArrSet.congr_hdr hcfg, ← ArrSet.congr_hdr hcfg,
    unowned_arrSet_eq (vs := vs)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)]
  simp only [popWatchArrs, ArrSet.cons, ArrSet.nil, arrAtom, clauseEmpFrame, sep_emp, sep_assoc]
  simpa only [h', vs', popWatchArrs, sep_assoc] using hm'

/-! ## 5. `kissat_has_binary` (`2` Arrays) -/

/-- Canonical `2`-array read-only contract for `kissat_has_binary(h, a, b)`. -/
@[expose] public def hasBinSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, _a, _b, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ R) m ∧
      ∀ ok : Bool, Q (ok, ()) m

public theorem hasBinSpec_xfree : Spec.XFree hasBinSpec := by xfree

/-- Framed `ArrSet`-indexed contract for `kissat_has_binary` with witness predicate `W`. -/
@[expose] public def hasBinSpecWith (as : List ArrayFieldTag)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → ArrVals → Prop := fun _ _ => True) : Spec [i64, i32, i32] [.bool] :=
  fun (hp, _a, _b, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      ArrLensOk h as vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      W h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ ok : Bool, Q (ok, ()) m

public theorem hasBinSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : hasBinArrs ⊆ as) :
    (hasBinSpecWith as clauseEmpFrame (fun h vs =>
      ∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk)).Le hasBinSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hwc, hcv, hwl, hlen, hlay, hmw, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) hasBinArrs hsub hnd hasBinArrs_nodup] at hm
  simp only [hasBinArrs, ArrSet.cons, ArrSet.nil, arrAtom, clauseEmpFrame, sep_emp, sep_assoc] at hm
  exact ⟨h, vs.watch_vec, vs.watch_stk, ArrSet h (as.filter (· ∉ hasBinArrs)) vs ⋆ R,
    hmv, hwc, hcv, hwl, hlen .watch_vec (hsub (by decide)), hlen .watch_stk (hsub (by decide)),
    hlay, hmw, by simpa only [hasBinArrs, sep_assoc] using hm, hQ⟩

/-! ## 6. `kissat_assign_at_level` (`13` Arrays, Level-0 Branch with Deactivation) -/

/-- Canonical `13`-array small-footprint contract for level-0 `kissat_assign_at_level`. -/
@[expose] public def assignAtLevelSpec : Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, _rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat < h.cur_vars.toNat ∧ lit.toNat < 2 * h.cur_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧ alvl = 0#32 ∧
      ArrLensOk h assignLvlArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h assignLvlArrs vs ⋆ R) m ∧
      ∀ (flags' qprev' qnext' heap' pos' : List (BitVec 32)) (phases' : List (BitVec 8))
        (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) (m' : Mem 64),
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        qprev'.length = h.max_vars.toNat → qnext'.length = h.max_vars.toNat →
        heap'.length = h.max_vars.toNat → pos'.length = h.max_vars.toNat →
        (Eq ((assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl').At hp) ⋆
          ArrSet (assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl') assignLvlArrs
            { vs with
              values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
              flags := flags', level := vs.level.set (lit.toNat / 2) 0#32
              reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
              trail := vs.trail.set h.trail_end.toNat lit
              trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
              phases := phases', q_prev := qprev', q_next := qnext',
              heap := heap', pos := pos' } ⋆ R) m' →
        Q () m'

public theorem assignAtLevelSpec_xfree : Spec.XFree assignAtLevelSpec := by xfree

/-- Framed `ArrSet`-indexed contract for level-0 `kissat_assign_at_level`. -/
@[expose] public def assignAtLevelSpecWith (as : List ArrayFieldTag)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → Prop := fun _ => True) : Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, _rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat < h.cur_vars.toNat ∧ lit.toNat < 2 * h.cur_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧ alvl = 0#32 ∧
      ArrLensOk h as vs ∧ W h ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ (flags' qprev' qnext' heap' pos' : List (BitVec 32)) (phases' : List (BitVec 8))
        (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) (m' : Mem 64),
        flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
        qprev'.length = h.max_vars.toNat → qnext'.length = h.max_vars.toNat →
        heap'.length = h.max_vars.toNat → pos'.length = h.max_vars.toNat →
        (Eq ((assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl').At hp) ⋆
          ArrSet (assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl') as
            { vs with
              values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
              flags := flags', level := vs.level.set (lit.toNat / 2) 0#32
              reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
              trail := vs.trail.set h.trail_end.toNat lit
              trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
              phases := phases', q_prev := qprev', q_next := qnext',
              heap := heap', pos := pos' } ⋆
          F hp (assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl') ⋆ R) m' →
        Q () m'

public theorem assignAtLevelSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : assignLvlArrs ⊆ as) :
    (assignAtLevelSpecWith as clauseEmpFrame).Le assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hcv, hte, hlt, hz, hal, hlen, _, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) assignLvlArrs hsub hnd assignLvlArrs_nodup] at hm
  simp only [clauseEmpFrame, sep_emp, sep_assoc] at hm
  refine ⟨h, vs, ArrSet h (as.filter (· ∉ assignLvlArrs)) vs ⋆ R,
    hmv, hcv, hte, hlt, hz, hal, fun a ha => hlen a (hsub ha),
    by simpa only [sep_assoc] using hm, ?_⟩
  intro flags' qprev' qnext' heap' pos' phases' unass' unfl' qsi' qss' qf' ql' hl' m'
    hfl hph hqp hqn hhp hps hm'
  let v := lit.toNat / 2
  let h' := assignLvlHdr h unass' unfl' qsi' qss' qf' ql' hl'
  let vs' : ArrVals :=
    { vs with
      values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags', level := vs.level.set v 0#32
      reason := vs.reason.set v 0xFFFFFFFF#32
      trail := vs.trail.set h.trail_end.toNat lit
      trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
      phases := phases', q_prev := qprev', q_next := qnext', heap := heap', pos := pos' }
  have hcfg : h.CfgEq h' := rfl
  have hrest : ArrSet h' (as.filter (· ∉ assignLvlArrs)) vs' =
      ArrSet h (as.filter (· ∉ assignLvlArrs)) vs := by
    rw [unowned_arrSet_eq (vs := vs)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha),
      ← ArrSet.congr_hdr hcfg]
  refine hQ flags' qprev' qnext' heap' pos' phases' unass' unfl' qsi' qss' qf' ql' hl' m'
    hfl hph hqp hqn hhp hps ?_
  rw [ArrSet.carve (h := h') (as := as) (vs := vs') assignLvlArrs hsub hnd assignLvlArrs_nodup,
    hrest]
  simp only [clauseEmpFrame, sep_emp, sep_assoc]
  simpa only [h', vs', v, sep_assoc] using hm'

/-! ## 6b. `kissat_mark_added_literal` Framed Helper (`Spec.Limits.markAddedLiteralSpec`) -/

/-- Framed `ArrSet`-indexed contract for `kissat_mark_added_literal(h, lit)`. -/
@[expose] public def markAddedLitSpecWith (as : List ArrayFieldTag)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → Prop := fun _ => True) : Spec [i64, i32] [] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h as vs ∧ W h ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 then
        Q () m
      else
        ∀ m',
          let v := lit.toNat / 2
          let fv := vs.flags[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32 then
              Spec.Limits.extSet64List vs.glue_used 24
                (Spec.Limits.extGet64Val vs.glue_used 24 + 1#64)
            else vs.glue_used
          (Eq (h.At hp) ⋆
            ArrSet h as ((vs.set .flags fl').set .glue_used gu') ⋆ F hp h ⋆ R) m' →
          Q () m'

public theorem markAddedLitSpecWith_of_spec {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : markLitArrs ⊆ as) :
    (markAddedLitSpecWith as clauseEmpFrame).Le Spec.Limits.markAddedLiteralSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hcv, hlen, _, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) markLitArrs hsub hnd markLitArrs_nodup] at hm
  simp only [markLitArrs, ArrSet.cons, ArrSet.nil, arrAtom, clauseEmpFrame,
    sep_emp, sep_assoc] at hm
  have hcv32 : h.cur_vars.toNat < 2 ^ 32 := by unfold dimacsBound at hmv; omega
  have hfl_len' : vs.flags.length = h.max_vars.toNat := hlen .flags (hsub (by decide))
  have hfl_len : h.cur_vars.toNat ≤ vs.flags.length := by omega
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (hsub (by decide))
  refine ⟨h, vs.flags, vs.glue_used, ArrSet h (as.filter (· ∉ markLitArrs)) vs ⋆ R,
    hcv32, hfl_len, hgu_len, by simpa only [markLitArrs, sep_assoc] using hm, ?_⟩
  by_cases hge : h.cur_vars.toNat ≤ lit.toNat / 2
  · simp only [hge, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [hge, ↓reduceIte] at hQ ⊢
    intro m' hm'
    refine hQ m' ?_
    let v := lit.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32 then
        Spec.Limits.extSet64List vs.glue_used 24 (Spec.Limits.extGet64Val vs.glue_used 24 + 1#64)
      else vs.glue_used
    let vs' := (vs.set .flags fl').set .glue_used gu'
    rw [ArrSet.carve (h := h) (as := as) (vs := vs') markLitArrs hsub hnd markLitArrs_nodup]
    rw [unowned_arrSet_eq (vs := vs)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)]
    simp only [markLitArrs, ArrSet.cons, ArrSet.nil, arrAtom, clauseEmpFrame, sep_emp, sep_assoc]
    simpa only [vs', fl', gu', v, fv, fbit, ArrVals.set, markLitArrs, sep_assoc] using hm'

/-! ## 7. `kissat_backtrack` (`13` Arrays, Level-0 Target) -/

/-- Structural postcondition of `kissat_backtrack(h, 0)`. -/
public structure BacktrackPostOk (h h' : FullHdr) (vs vs' : ArrVals) : Prop where
  arr_lens : ArrLensOk h' backtrackArrs vs'
  unowned_eq : ∀ a, a ∉ backtrackArrs → vs' a = vs a
  trail_end_le : h'.trail_end.toNat ≤ h.trail_end.toNat
  propagated_le : h'.propagated.toNat ≤ h'.trail_end.toNat
  cur_level_zero : h'.cur_level = 0#64

/-- Canonical `13`-array small-footprint contract for `kissat_backtrack(h, 0)`. -/
@[expose] public def backtrackSpec : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧ h.propagated.toNat ≤ h.trail_end.toNat ∧
      h.cur_level.toNat < 2 ^ 64 ∧ ArrLensOk h backtrackArrs vs ∧
      ClauseTrailOk F0 F_cur h vs ∧ target_lvl = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h backtrackArrs vs ⋆ R) m ∧
      ∀ te' prop' cl' unass' ta' ba' hl' qsi' qss' (vs' : ArrVals) (m' : Mem 64),
        BacktrackPostOk h (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') vs vs' →
        ClauseTrailOk F0 F_cur (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') vs' →
        (Eq ((backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss').At hp) ⋆
          ArrSet (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss')
            backtrackArrs vs' ⋆ R) m' →
        Q () m'

public theorem backtrackSpec_xfree : Spec.XFree backtrackSpec := by xfree

/-- Framed `ArrSet`- and witness-indexed contract for `kissat_backtrack(h, 0)`. -/
@[expose] public def backtrackSpecWith (as : List ArrayFieldTag)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (W : FullHdr → ArrVals → Prop)
    (W' : FullHdr → ArrVals → FullHdr → ArrVals → Prop) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧ h.propagated.toNat ≤ h.trail_end.toNat ∧
      h.cur_level.toNat < 2 ^ 64 ∧ h.cur_level ≠ 0#64 ∧ ArrLensOk h as vs ∧ W h vs ∧
      target_lvl = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ F hp h ⋆ R) m ∧
      ∀ te' prop' cl' unass' ta' ba' hl' qsi' qss' (vs' : ArrVals) (m' : Mem 64),
        BacktrackPostOk h (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') vs vs' →
        W' h vs (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') vs' →
        (Eq ((backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss').At hp) ⋆
          ArrSet (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') as vs' ⋆
          F hp (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') ⋆ R) m' →
        Q () m'

public theorem backtrackSpecWith_of_spec {F0 : CNF Nat} {F_cur : List (List Nat)}
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hsub : backtrackArrs ⊆ as) :
    (backtrackSpecWith as clauseEmpFrame (ClauseTrailOk F0 F_cur)
      (fun _ _ h' vs' => ClauseTrailOk F0 F_cur h' vs')).Le backtrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hcv, hte, hpr, hcl, _, hlen, htr, htl, hm, hQ⟩
  rw [ArrSet.carve (h := h) (as := as) (vs := vs) backtrackArrs hsub hnd backtrackArrs_nodup] at hm
  simp only [clauseEmpFrame, sep_emp, sep_assoc] at hm
  refine ⟨F0, F_cur, h, vs, ArrSet h (as.filter (· ∉ backtrackArrs)) vs ⋆ R,
    hmv, hcv, hte, hpr, hcl, fun a ha => hlen a (hsub ha), htr, htl,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro te' prop' cl' unass' ta' ba' hl' qsi' qss' vs' m' hpost htr' hm'
  let h' := backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss'
  have hcfg : h.CfgEq h' := rfl
  have hrest : ArrSet h' (as.filter (· ∉ backtrackArrs)) vs' =
      ArrSet h (as.filter (· ∉ backtrackArrs)) vs := by
    rw [unowned_arrSet_eq hpost.unowned_eq, ← ArrSet.congr_hdr hcfg]
  refine hQ te' prop' cl' unass' ta' ba' hl' qsi' qss' vs' m' hpost htr' ?_
  rw [ArrSet.carve (h := h') (as := as) (vs := vs') backtrackArrs hsub hnd backtrackArrs_nodup,
    hrest]
  simp only [clauseEmpFrame, sep_emp, sep_assoc]
  simpa only [h', sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Clause
