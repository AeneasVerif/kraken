/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_unreason
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_watch_rank
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sift_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_by_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier_match
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Small-Footprint & Framed Callee Contracts for `Proofs.Vivify` (`Proofs.Vivify.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`.
Defines:
1. `VivExtraFrame`, `vivEmpFrame`, and `VivFrameOk`.
2. Small-footprint external callee spec `unwatchLargeSpec` (reusing `Dense.Deps.pushWatchSpec`).
3. Framed `ArrSet`-carving wrappers (`*SpecWith`) for `Spec.Backtrack.backtrackSpec`,
   `Spec.Arena.arenaNextSpec`, `unwatchLargeSpec`, `Dense.Deps.pushWatchSpec`, and internal
   V1 callees (`unreason`, `watch_rank`, `sift_counts`, `sort_by_counts`, `tier_match`),
   plus `*_of_spec` specialization bridges.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Extra-Frame Type & Empty Frame -/

/-- Extra heap frame parameterized by `(hp, h)` (instantiated to `emp` in `Proofs.Vivify`). -/
public abbrev VivExtraFrame := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Trivial empty extra frame for canonical `Spec.Vivify` proofs. -/
@[expose] public def vivEmpFrame : VivExtraFrame := fun _ _ => emp

/-- Extra-frame invariance under `FullHdr.CfgEq`. -/
@[expose] public def VivFrameOk (F : VivExtraFrame) : Prop :=
  ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2

public theorem vivEmpFrame_ok : VivFrameOk vivEmpFrame := fun _ _ _ _ => rfl

/-! ## 2. Small-Footprint External `Watch` Callee Spec (`unwatch_large`) -/

/-- Small-footprint `2`-array framed contract for `kissat_unwatch_large(h, lit, cref)`. -/
@[expose] public def unwatchLargeSpecWith (F : VivExtraFrame) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ F hp h ⋆ R) m ∧
      ∀ (wusable' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_wusable wusable'
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk →
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk') →
        (h.dense_mode = 0#64 →
          ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
            alen < 2 ^ 30 →
            WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar wvec wstk →
            ∀ l < 2 * h.cur_vars.toNat,
              (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l)
                (watchSize wvec' l)).Sublist
                (Spec.Arena.arenaWatchLargePairs wstk (watchOff wvec l)
                  (watchSize wvec l))) →
        (lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
          h.dense_mode = 0#64 →
          ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
            alen < 2 ^ 30 →
            WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar wvec wstk →
            ((Spec.Arena.arenaWatchLargePairs wstk (watchOff wvec lit.toNat)
              (watchSize wvec lit.toNat)).map (·.2.toNat)).Nodup →
            ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
              (watchSize wvec' lit.toNat), pr.2 ≠ cref) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev unwatchLargeSpec : Spec [i64, i32, i32] [] :=
  unwatchLargeSpecWith vivEmpFrame

public theorem unwatchLargeSpec_xfree : Spec.XFree unwatchLargeSpec := by xfree

/-- `ArrSet`-indexed wrapper for `unwatchLargeSpec` over any `as ⊇ [.watch_vec, .watch_stk]`. -/
@[expose] public def unwatchLargeArrSetSpec (as : List ArrayFieldTag) :
    Spec [i64, i32, i32] [] :=
  fun (hp, lit, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      ArrLensOk h as vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      ∀ (wusable' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_wusable wusable'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar vs.watch_vec
            vs.watch_stk →
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk') →
        (h.dense_mode = 0#64 →
          ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
            alen < 2 ^ 30 →
            WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
            ∀ l < 2 * h.cur_vars.toNat,
              (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l)
                (watchSize wvec' l)).Sublist
                (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                  (watchSize vs.watch_vec l))) →
        (lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
          h.dense_mode = 0#64 →
          ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
            alen < 2 ^ 30 →
            WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
            ((Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
              (watchSize vs.watch_vec lit.toNat)).map (·.2.toNat)).Nodup →
            ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
              (watchSize wvec' lit.toNat), pr.2 ≠ cref) →
        (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' →
        Q () m'

public theorem unwatchLargeArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : [.watch_vec, .watch_stk] ⊆ as)
    (h : Γ.Has "kissat_unwatch_large" unwatchLargeSpec) :
    Γ.Has "kissat_unwatch_large" (unwatchLargeArrSetSpec as) := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hmv, hwc, hcv, hwl, hlen, hlay, hm, hQ⟩
  have hcarve := ArrSet.carve (h := hdr) (as := as) (vs := vs)
    [.watch_vec, .watch_stk] hsub hnd (by decide)
  rw [hcarve] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
  have hwv : vs.watch_vec.length = 4 * hdr.max_vars.toNat :=
    hlen .watch_vec (hsub (by decide))
  have hws : vs.watch_stk.length = hdr.wcap.toNat :=
    hlen .watch_stk (hsub (by decide))
  refine h (hp, lit, cref, ()) m Q X
    ⟨hdr, vs.watch_vec, vs.watch_stk,
      ArrSet hdr (as.filter (· ∉ [.watch_vec, .watch_stk])) vs ⋆ R,
      hmv, hwc, hcv, hwl, hwv, hws, hlay,
      by simpa only [vivEmpFrame, sep_emp, sep_assoc] using hm,
      fun wu' wvec' wstk' m' hwv' hws' hlay' hmode hsublist hne hm' => ?_⟩
  let hdr' := hdr.set_wusable wu'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hcfg : hdr.CfgEq hdr' := rfl
  have hm'' : (Eq (hdr'.At hp) ⋆ ArrSet hdr' as vs' ⋆ R) m' := by
    rw [ArrSet.carve (h := hdr') (as := as) (vs := vs')
      [.watch_vec, .watch_stk] hsub hnd (by decide)]
    rw [← viv_arrSet_congr_unowned (h := hdr) (h' := hdr') (vs := vs) (vs' := vs') hcfg
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)]
    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
    simpa only [hdr', vs', vivEmpFrame, FullHdr.set_wusable, sep_emp, sep_assoc] using hm'
  exact hQ wu' wvec' wstk' m' hwv' hws' hlay' hmode hsublist hne hm''

/-- `ArrSet`-indexed wrapper for `Dense.Deps.pushWatchSpec` over any
`as ⊇ [.watch_vec, .watch_stk, .wsort]`. -/
public theorem viv_pushWatchArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : [.watch_vec, .watch_stk, .wsort] ⊆ as)
    (h : Γ.Has "kissat_push_watch" pushWatchSpec) :
    Γ.Has "kissat_push_watch" (pushWatchSpecWith as denseEmpFrame) := by
  intro a m Q X hs
  exact h a m Q X (pushWatchSpecWith_of_spec hnd hsub a m Q X hs)

/-! ## 3. `ArrSet` Wrappers for `Spec.Arena.arenaNextSpec` & `Spec.Backtrack.backtrackSpec` -/

/-- `ArrSet`-indexed wrapper for `Spec.Arena.arenaNextSpec` over any `as` containing `.arena`. -/
@[expose] public def arenaNextArrSetSpec (as : List ArrayFieldTag) : Spec [i64, i32] [i32] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ArenaOk h vs.arena ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ()) m

public theorem arenaNextArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hmem : .arena ∈ as)
    (h : Γ.Has "kissat_arena_next" arenaNextSpec) :
    Γ.Has "kissat_arena_next" (arenaNextArrSetSpec as) := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hok, hm, hQ⟩
  have hsub : ([.arena] : List ArrayFieldTag) ⊆ as := by
    intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hmem
  rw [ArrSet.carve (h := hdr) (as := as) (vs := vs) [.arena] hsub hnd (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
  exact h (hp, cref, ()) m Q X
    ⟨hdr, vs.arena, ArrSet hdr (as.filter (· ∉ [.arena])) vs ⋆ R, hok,
      by simpa only [sep_assoc] using hm, hQ⟩

/-- `ArrSet`-indexed wrapper for `Spec.Backtrack.backtrackSpec` over any `as ⊇ vivUnreasonArrs`. -/
@[expose] public def backtrackArrSetSpec (as : List ArrayFieldTag) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
        vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score target_lvl ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      if h.cur_level.toNat ≤ target_lvl.toNat then
        Q () m
      else
        ∀ ta' ba' hl' unass' qsi' qss' te' prop'
          (vals' ptgt' pbst' : List (BitVec 8)) (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32))
          m',
          let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
          let vs' : ArrVals :=
            { vs with
              values := vals', phases_target := ptgt', phases_best := pbst',
              level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
              heap := hp', pos := ps' }
          BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
            vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl
            hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps' →
          (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' →
          Q () m'

private theorem backtrackMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    BacktrackMem hp h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score =
    (Eq (h.At hp) ⋆ ArrSet h vivUnreasonArrs vs) := by
  have hp_eq : (ArrSet h vivUnreasonArrs vs) =
      (array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases_target vs.phases_target ⋆
       array (t := i8) h.phases_best vs.phases_best ⋆ array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
       array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
       array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
       array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
       array64 h.score vs.score) := by
    simp only [ArrSet, vivUnreasonArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
    ac_rfl
  unfold BacktrackMem
  rw [hp_eq]
  ac_rfl

public theorem backtrackArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : vivUnreasonArrs ⊆ as)
    (h : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) :
    Γ.Has "kissat_backtrack" (backtrackArrSetSpec as) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hok, hm, hQ⟩
  rw [ArrSet.carve (h := hdr) (as := as) (vs := vs) vivUnreasonArrs hsub hnd
    vivUnreasonArrs_nodup] at hm
  have hm' : (BacktrackMem hp hdr vs.values vs.phases_target vs.phases_best vs.flags vs.level
      vs.reason vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score ⋆
      (ArrSet hdr (as.filter (· ∉ vivUnreasonArrs)) vs ⋆ R)) m := by
    rw [backtrackMem_eq_arrSet]
    simpa only [sep_assoc] using hm
  refine h (hp, target_lvl, ()) m Q X
    ⟨hdr, vs.values, vs.phases_target, vs.phases_best, vs.flags, vs.level, vs.reason, vs.trail,
      vs.trail_pos, vs.q_stamp, vs.frame_trail, vs.heap, vs.pos, vs.score,
      ArrSet hdr (as.filter (· ∉ vivUnreasonArrs)) vs ⋆ R, hok, hm', ?_⟩
  by_cases hle : hdr.cur_level.toNat ≤ target_lvl.toNat
  · simp only [hle, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [hle, ↓reduceIte] at hQ ⊢
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' hpost hm''
    let hdr' := backtrackHdrSet hdr ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    have hcfg : hdr.CfgEq hdr' := rfl
    have hm''' : (Eq (hdr'.At hp) ⋆ ArrSet hdr' as vs' ⋆ R) m' := by
      rw [ArrSet.carve (h := hdr') (as := as) (vs := vs') vivUnreasonArrs hsub hnd
        vivUnreasonArrs_nodup]
      rw [← viv_arrSet_congr_unowned (h := hdr) (h' := hdr') (vs := vs) (vs' := vs') hcfg
        (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)]
      rw [← sep_assoc, ← backtrackMem_eq_arrSet hp hdr' vs']
      simpa only [hdr', vs', sep_assoc] using hm''
    exact hQ ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
      hp' ps' m' hpost hm'''

/-! ## 4. `ArrSet` Carving Wrappers for Internal V1 Callees -/

/-- `ArrSet`-indexed wrapper for `vivUnreasonSpec` over any `as ⊇ vivUnreasonArrs`. -/
@[expose] public def vivUnreasonArrSetSpec (as : List ArrayFieldTag) : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧
      h.cur_level.toNat ≤ h.trail_end.toNat ∧
      ArrLensOk h vivUnreasonArrs vs ∧
      BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail ∧
      Level0RsnNone h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivMetaPres h h' →
        ArrLensOk h' vivUnreasonArrs vs' →
        NonActiveReason h' vs' cref.toNat →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (h.cur_level = 0#64 → h' = h ∧ vs' = vs) →
        vs'.frame_trail = vs.frame_trail →
        (∀ a, a ∉ vivUnreasonArrs → vs' a = vs a) →
        ((h' = h ∧ vs' = vs) ∨
          (h'.cur_level = 0#64 ∧ 0 < h.cur_level.toNat ∧
            BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
              vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos 0#64 h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
              vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail
              vs'.trail_pos vs'.heap vs'.pos ∧
            h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end
              h'.propagated 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' →
        Q () m'

public theorem vivUnreasonArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : vivUnreasonArrs ⊆ as)
    (h : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec) :
    Γ.Has "kissat_vivify_unreason" (vivUnreasonArrSetSpec as) := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨hdr, vs, R, h1, h2, h3, h4, h5, h6, h7, hm, hQ⟩
  rw [ArrSet.carve (h := hdr) (as := as) (vs := vs) vivUnreasonArrs hsub hnd
    vivUnreasonArrs_nodup] at hm
  refine h (hp, cref, ()) m Q X
    ⟨hdr, vs, ArrSet hdr (as.filter (· ∉ vivUnreasonArrs)) vs ⋆ R,
      h1, h2, h3, h4, h5, h6, h7, by simpa only [sep_assoc] using hm,
      fun hdr' vs' m' hmpr hlen' hna hle hz hft hun hbt hm' => ?_⟩
  have hm'' : (Eq (hdr'.At hp) ⋆ ArrSet hdr' as vs' ⋆ R) m' := by
    rw [ArrSet.carve (h := hdr') (as := as) (vs := vs') vivUnreasonArrs hsub hnd
      vivUnreasonArrs_nodup]
    rw [← viv_arrSet_congr_unowned (h := hdr) (h' := hdr') (vs := vs) (vs' := vs') hmpr.cfg hun]
    simpa only [sep_assoc] using hm'
  exact hQ hdr' vs' m' hmpr hlen' hna hle hz hft hun hbt hm''

/-- `ArrSet`-indexed wrapper for `vivWatchRankSpec` over any `as ⊇ vivWatchRankArrs`. -/
@[expose] public def vivWatchRankArrSetSpec (as : List ArrayFieldTag) :
    Spec [i64, i32] [i64] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      ArrLensOk h vivWatchRankArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

public theorem vivWatchRankArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : vivWatchRankArrs ⊆ as)
    (h : Γ.Has "kissat_vivify_watch_rank" vivWatchRankSpec) :
    Γ.Has "kissat_vivify_watch_rank" (vivWatchRankArrSetSpec as) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨hdr, vs, R, h1, h2, h3, h4, hm, hQ⟩
  rw [ArrSet.carve (h := hdr) (as := as) (vs := vs) vivWatchRankArrs hsub hnd
    vivWatchRankArrs_nodup] at hm
  exact h (hp, lit, ()) m Q X
    ⟨hdr, vs, ArrSet hdr (as.filter (· ∉ vivWatchRankArrs)) vs ⋆ R,
      h1, h2, h3, h4, by simpa only [sep_assoc] using hm, hQ⟩

/-- `ArrSet`-indexed wrapper for `vivSortCountsSpec` over any `as ⊇ vivSiftCountsArrs`. -/
@[expose] public def vivSortCountsArrSetSpec (as : List ArrayFieldTag) : Spec [i64, i32] [] :=
  fun (hp, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h vivSiftCountsArrs vs ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      ∀ (tmp' : List (BitVec 32)) (m' : Mem 64),
        tmp'.length = h.max_vars.toNat →
        (tmp'.take sz.toNat).Perm (vs.tmp_lits.take sz.toNat) →
        (∀ k, sz.toNat ≤ k → k < h.max_vars.toNat → tmp'[k]? = vs.tmp_lits[k]?) →
        (Eq (h.At hp) ⋆ ArrSet h as { vs with tmp_lits := tmp' } ⋆ R) m' →
        Q () m'

public theorem vivSortCountsArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : vivSiftCountsArrs ⊆ as)
    (h : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec) :
    Γ.Has "kissat_vivify_sort_by_counts" (vivSortCountsArrSetSpec as) := by
  rintro ⟨hp, sz, ⟨⟩⟩ m Q X ⟨hdr, vs, R, h1, h2, h3, h4, hm, hQ⟩
  rw [ArrSet.carve (h := hdr) (as := as) (vs := vs) vivSiftCountsArrs hsub hnd
    vivSiftCountsArrs_nodup] at hm
  refine h (hp, sz, ()) m Q X
    ⟨hdr, vs, ArrSet hdr (as.filter (· ∉ vivSiftCountsArrs)) vs ⋆ R,
      h1, h2, h3, h4, by simpa only [sep_assoc] using hm,
      fun tmp' m' hlen hperm hrest hm' => ?_⟩
  let vs' := { vs with tmp_lits := tmp' }
  have hm'' : (Eq (hdr.At hp) ⋆ ArrSet hdr as vs' ⋆ R) m' := by
    rw [ArrSet.carve (h := hdr) (as := as) (vs := vs') vivSiftCountsArrs hsub hnd
      vivSiftCountsArrs_nodup]
    rw [← viv_arrSet_congr_unowned (h := hdr) (h' := hdr) (vs := vs) (vs' := vs') rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)]
    simpa only [vs', sep_assoc] using hm'
  exact hQ tmp' m' hlen hperm hrest hm''

/-- `ArrSet`-indexed wrapper for `vivTierMatchSpec` over any `as`. -/
@[expose] public def vivTierMatchArrSetSpec (as : List ArrayFieldTag) :
    Spec [i64, i32, i64] [.bool] :=
  fun (hp, _hdr, _tier_mode, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧ ∀ r : Bool, Q (r, ()) m

public theorem vivTierMatchArrSetSpec_of_spec {Γ : Env} (as : List ArrayFieldTag)
    (h : Γ.Has "kissat_vivify_tier_match" vivTierMatchSpec) :
    Γ.Has "kissat_vivify_tier_match" (vivTierMatchArrSetSpec as) := by
  rintro ⟨hp, hdr32, tm, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hm, hQ⟩
  exact h (hp, hdr32, tm, ()) m Q X
    ⟨hdr, ArrSet hdr as vs ⋆ R, by simpa only [sep_assoc] using hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
