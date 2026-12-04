/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_delete_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_xor_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_classify
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_binary_clauses_backbone
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_has_factor_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
import LeanQbe.T.Examples.Kissat.Spec.ArrSet
import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Calls

/-!
# Shard-2 `Spec.Le` Callee Adapters (`Proofs.Full.Adapters2`)

Weakens all `24` provable local callee contracts in `Forward`, `Eliminate`, `Sweep`,
`Definition`, and `Probe` to their canonical `Spec.<Callee>.<fn>Spec` counterparts.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Shared ArrSet & Frame Helpers -/

public theorem arrSet_carve_wrap {hp : BitVec 64} {h : FullHdr} {sup sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ sup) (hnd_sup : sup.Nodup) (hnd_sub : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sup vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (sup.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd_sup hnd_sub] at hm
  framecalc using hm

public theorem arrSet_merge_wrap {hp : BitVec 64} {h h' : FullHdr} {sup sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hc : h.CfgEq h') (hsub : sub ⊆ sup) (hnd_sup : sup.Nodup) (hnd_sub : sub.Nodup)
    (heq : ∀ a ∈ sup.filter (· ∉ sub), vs' a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (sup.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sup vs' ⋆ R) m := by
  rw [ArrSet.congr_hdr hc, ← ArrSet.congr_vals heq] at hm
  rw [← ArrSet.merge sub hsub hnd_sup hnd_sub]
  framecalc using hm

/-! ## 2. Forward & Eliminate Adapters (`Watch` & `Collect`) -/

private theorem arrSet_watchBase (h : FullHdr) (vs : ArrVals) :
    ArrSet h Spec.Watch.watchBaseArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk) := by
  simp only [Spec.Watch.watchBaseArrs, ArrSet, ArrSet.sepL, List.map, arrAtom_eq_array,
    ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, sep_emp]

private theorem arrSet_watchPush (h : FullHdr) (vs : ArrVals) :
    ArrSet h Spec.Watch.watchPushArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort) := by
  simp only [Spec.Watch.watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrAtom_eq_array,
    ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, sep_emp, sep_assoc]

private theorem arrSet_deleteBinary (h : FullHdr) (vs : ArrVals) :
    ArrSet h Spec.Watch.deleteBinaryArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk) := by
  simp only [Spec.Watch.deleteBinaryArrs, ArrSet, ArrSet.sepL, List.map, arrAtom_eq_array,
    ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, sep_emp, sep_assoc]

private theorem arrSet_collectFlush (h : FullHdr) (vs : ArrVals) :
    ArrSet h Spec.Collect.collectFlushArrs vs =
      (array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort) := by
  simp only [Spec.Collect.collectFlushArrs, ArrSet, ArrSet.sepL, List.map, arrAtom_eq_array,
    ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, sep_emp, sep_assoc]

private def mkWatchArrVals (fl wvec wstk wsort : List (BitVec 32)) : ArrVals :=
  ArrVals.ofFn fun a =>
    match a with
    | .flags => fl
    | .watch_vec => wvec
    | .watch_stk => wstk
    | .wsort => wsort
    | _ => []

private def mkFlushArrVals (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) : ArrVals :=
  ArrVals.ofFn fun a =>
    match a with
    | .values => vals
    | .level => lvl
    | .watch_vec => wvec
    | .watch_stk => wstk
    | .wsort => wsort
    | _ => []

@[simp] private theorem mkWatch_get_flags (fl wvec wstk wsort : List (BitVec 32)) :
    (mkWatchArrVals fl wvec wstk wsort).get .flags = fl :=
  ArrVals.get_ofFn _ .flags

@[simp] private theorem mkWatch_get_wvec (fl wvec wstk wsort : List (BitVec 32)) :
    (mkWatchArrVals fl wvec wstk wsort).get .watch_vec = wvec :=
  ArrVals.get_ofFn _ .watch_vec

@[simp] private theorem mkWatch_get_wstk (fl wvec wstk wsort : List (BitVec 32)) :
    (mkWatchArrVals fl wvec wstk wsort).get .watch_stk = wstk :=
  ArrVals.get_ofFn _ .watch_stk

@[simp] private theorem mkWatch_get_wsort (fl wvec wstk wsort : List (BitVec 32)) :
    (mkWatchArrVals fl wvec wstk wsort).get .wsort = wsort :=
  ArrVals.get_ofFn _ .wsort

@[simp] private theorem mkFlush_get_values (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) :
    (mkFlushArrVals vals lvl wvec wstk wsort).get .values = vals :=
  ArrVals.get_ofFn _ .values

@[simp] private theorem mkFlush_get_level (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) :
    (mkFlushArrVals vals lvl wvec wstk wsort).get .level = lvl :=
  ArrVals.get_ofFn _ .level

@[simp] private theorem mkFlush_get_wvec (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) :
    (mkFlushArrVals vals lvl wvec wstk wsort).get .watch_vec = wvec :=
  ArrVals.get_ofFn _ .watch_vec

@[simp] private theorem mkFlush_get_wstk (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) :
    (mkFlushArrVals vals lvl wvec wstk wsort).get .watch_stk = wstk :=
  ArrVals.get_ofFn _ .watch_stk

@[simp] private theorem mkFlush_get_wsort (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) :
    (mkFlushArrVals vals lvl wvec wstk wsort).get .wsort = wsort :=
  ArrVals.get_ofFn _ .wsort

private theorem defragVectors_core {hp : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    {h : FullHdr} {wvec wstk wsort : List (BitVec 32)} (R' : Mem 64 → Prop)
    (hb : Spec.Watch.WatchHdrBounds h)
    (hwvec : wvec.length = 4 * h.max_vars.toNat)
    (hwstk : wstk.length = h.wcap.toNat)
    (hwsort : wsort.length = 2 * h.max_vars.toNat)
    (hlay : Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R') m)
    (hQ : ∀ (wlen' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      let h' := (h.set_wlen wlen').set_wusable 0#64
      Spec.Watch.WatchHdrBounds h' →
      wvec'.length = 4 * h'.max_vars.toNat →
      wstk'.length = h'.wcap.toNat →
      wsort'.length = 2 * h'.max_vars.toNat →
      Spec.Dense.WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' →
      (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
      (∀ l < 2 * h.cur_vars.toNat,
        Spec.Dense.watchSize wvec' l = Spec.Dense.watchSize wvec l ∧
        ∀ k < Spec.Dense.watchSize wvec l,
          wstk'[Spec.Dense.watchOff wvec' l + k]? = wstk[Spec.Dense.watchOff wvec l + k]?) →
      (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R') m' →
      Q () m') :
    Spec.Watch.defragVectorsSpec (hp, ()) m Q X := by
  let vs := mkWatchArrVals [] wvec wstk wsort
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.watchPushArrs vs := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wvec]; exact hwvec
    · rcases List.mem_cons.mp ha with rfl | ha
      · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wstk]; exact hwstk
      · rcases List.mem_cons.mp ha with rfl | ha
        · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wsort]; exact hwsort
        · cases ha
  refine ⟨h, vs, R', hb, hlen, hlay, ?_, ?_⟩
  · rw [arrSet_watchPush]
    framecalc using hm
  · intro wvec' wstk' wsort' wlen' m'
    dsimp only
    intro hb' hlen' hlay' h1 hpres hmem
    have hdeq : Spec.Watch.defragHdr h wlen' = (h.set_wlen wlen').set_wusable 0#64 := by
      cases h; rfl
    have hmvh : (Spec.Watch.defragHdr h wlen').max_vars = h.max_vars := by cases h; rfl
    have hwch : (Spec.Watch.defragHdr h wlen').wcap = h.wcap := by cases h; rfl
    have hmvh2 : ((h.set_wlen wlen').set_wusable 0#64).max_vars = h.max_vars := by cases h; rfl
    have hwch2 : ((h.set_wlen wlen').set_wusable 0#64).wcap = h.wcap := by cases h; rfl
    have hwv : wvec'.length = 4 * ((h.set_wlen wlen').set_wusable 0#64).max_vars.toNat := by
      have h0 : wvec'.length = 4 * (Spec.Watch.defragHdr h wlen').max_vars.toNat :=
        hlen' .watch_vec (by decide)
      rwa [hmvh, ← hmvh2] at h0
    have hws : wstk'.length = ((h.set_wlen wlen').set_wusable 0#64).wcap.toNat := by
      have h0 : wstk'.length = (Spec.Watch.defragHdr h wlen').wcap.toNat :=
        hlen' .watch_stk (by decide)
      rwa [hwch, ← hwch2] at h0
    have hwo : wsort'.length = 2 * ((h.set_wlen wlen').set_wusable 0#64).max_vars.toNat := by
      have h0 : wsort'.length = 2 * (Spec.Watch.defragHdr h wlen').max_vars.toNat :=
        hlen' .wsort (by decide)
      rwa [hmvh, ← hmvh2] at h0
    rw [arrSet_watchPush, hdeq] at hmem
    have hp1 : ((h.set_wlen wlen').set_wusable 0#64).watch_vec = h.watch_vec := by cases h; rfl
    have hp2 : ((h.set_wlen wlen').set_wusable 0#64).watch_stk = h.watch_stk := by cases h; rfl
    have hp3 : ((h.set_wlen wlen').set_wusable 0#64).wsort = h.wsort := by cases h; rfl
    simp only [ArrVals.set, hp1, hp2, hp3] at hmem
    have hcv' : (Spec.Watch.defragHdr h wlen').cur_vars = h.cur_vars := by cases h; rfl
    have hwl' : (Spec.Watch.defragHdr h wlen').wlen = wlen' := by cases h; rfl
    have hpres' : ∀ l < 2 * h.cur_vars.toNat,
        Spec.Dense.watchSize wvec' l = Spec.Dense.watchSize wvec l ∧
        ∀ k < Spec.Dense.watchSize wvec l,
          wstk'[Spec.Dense.watchOff wvec' l + k]? = wstk[Spec.Dense.watchOff wvec l + k]? := by
      intro l hl
      exact hpres l hl
    exact hQ wlen' wvec' wstk' wsort' m' (by rwa [← hdeq]) hwv hws hwo
      (by simpa [hcv', hwl'] using hlay') h1 hpres' (by framecalc using hmem)

private theorem pushWatch_core {hp : BitVec 64} {lit p1 p2 p3 : BitVec 32}
    {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {wvec wstk wsort : List (BitVec 32)} (R' : Mem 64 → Prop)
    (hb : Spec.Watch.WatchHdrBounds h)
    (hwvec : wvec.length = 4 * h.max_vars.toNat)
    (hwstk : wstk.length = h.wcap.toNat)
    (hwsort : wsort.length = 2 * h.max_vars.toNat)
    (hlay : Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk)
    (h1 : p3.toNat = 1 → p1 ≠ 0xFFFFFFFF#32)
    (h2 : p3.toNat = 2 → p1 ≠ 0xFFFFFFFF#32 ∧ p2 ≠ 0xFFFFFFFF#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R') m)
    (hQ : ∀ (ok : Bool) (wlen' wu' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
      let h' := (h.set_wlen wlen').set_wusable wu'
      Proofs.Dense.PushWatchPost h wvec wstk lit p1 p2 p3 ok wlen' wvec' wstk' wsort' →
      (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R') m' →
      Q (ok, ()) m') :
    Spec.Watch.pushWatchSpec (hp, lit, p1, p2, p3, ()) m Q X := by
  let vs := mkWatchArrVals [] wvec wstk wsort
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.watchPushArrs vs := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wvec]; exact hwvec
    · rcases List.mem_cons.mp ha with rfl | ha
      · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wstk]; exact hwstk
      · rcases List.mem_cons.mp ha with rfl | ha
        · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wsort]; exact hwsort
        · cases ha
  refine ⟨h, vs, R', hb, hlen, hlay, h1, h2, ?_, ?_⟩
  · rw [arrSet_watchPush]
    framecalc using hm
  · intro ok wvec' wstk' wsort' wlen' wu' m'
    dsimp only
    intro hb' hlen' hlay' hoth hok_t hok_f hmem
    have hpeq : Spec.Watch.pushWatchHdr h wlen' wu' = (h.set_wlen wlen').set_wusable wu' := by
      cases h; rfl
    have hmvh : (Spec.Watch.pushWatchHdr h wlen' wu').max_vars = h.max_vars := by cases h; rfl
    have hwch : (Spec.Watch.pushWatchHdr h wlen' wu').wcap = h.wcap := by cases h; rfl
    have hwv : wvec'.length = 4 * h.max_vars.toNat := by
      have h0 : wvec'.length = 4 * (Spec.Watch.pushWatchHdr h wlen' wu').max_vars.toNat :=
        hlen' .watch_vec (by decide)
      rwa [hmvh] at h0
    have hws : wstk'.length = h.wcap.toNat := by
      have h0 : wstk'.length = (Spec.Watch.pushWatchHdr h wlen' wu').wcap.toNat :=
        hlen' .watch_stk (by decide)
      rwa [hwch] at h0
    have hwo : wsort'.length = 2 * h.max_vars.toNat := by
      have h0 : wsort'.length = 2 * (Spec.Watch.pushWatchHdr h wlen' wu').max_vars.toNat :=
        hlen' .wsort (by decide)
      rwa [hmvh] at h0
    rw [arrSet_watchPush, hpeq] at hmem
    have hp1 : ((h.set_wlen wlen').set_wusable wu').watch_vec = h.watch_vec := by cases h; rfl
    have hp2 : ((h.set_wlen wlen').set_wusable wu').watch_stk = h.watch_stk := by cases h; rfl
    have hp3 : ((h.set_wlen wlen').set_wusable wu').wsort = h.wsort := by cases h; rfl
    simp only [ArrVals.set, hp1, hp2, hp3] at hmem
    have hcv' : (Spec.Watch.pushWatchHdr h wlen' wu').cur_vars = h.cur_vars := by cases h; rfl
    have hwl' : (Spec.Watch.pushWatchHdr h wlen' wu').wlen = wlen' := by cases h; rfl
    have hwle : wlen'.toNat ≤ h.wcap.toNat := by
      have := hb'.wlen_le; rwa [hwl', hwch] at this
    exact hQ ok wlen' wu' wvec' wstk' wsort' m'
      ⟨hwle, hwv, hws, hwo, by simpa [hcv', hwl'] using hlay', hoth, hok_t,
        fun hf hlt => (hok_f hf).1 hlt⟩
      (by framecalc using hmem)

public theorem forward_defragVectors_le :
    Proofs.Forward.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, hm, hQ⟩
  exact defragVectors_core R
    ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le⟩
    hok.wvec_len hok.wstk_len hok.wsort_len hlay
    (by dsimp only [Proofs.Forward.fwdEmpFrame] at hm; framecalc using hm)
    fun wlen' wvec' wstk' wsort' m' hb' hwv hws hwo hlay' h1 hpres hm' =>
      hQ wlen' wvec' wstk' wsort' m'
        ⟨hb'.max_vars_lt, hb'.wcap_lt, hb'.cur_vars_le, hb'.wlen_le, hwv, hws, hwo⟩
        hlay' h1 hpres (by dsimp only [Proofs.Forward.fwdEmpFrame]; framecalc using hm')

public theorem forward_pushWatch_le :
    Proofs.Forward.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, p1, p2, p3, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, h1, h2, hm, hQ⟩
  exact pushWatch_core R
    ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le⟩
    hok.wvec_len hok.wstk_len hok.wsort_len hlay h1 h2
    (by dsimp only [Proofs.Forward.fwdEmpFrame] at hm; framecalc using hm)
    fun ok wlen' wu' wvec' wstk' wsort' m' hpost hm' =>
      hQ ok wlen' wu' wvec' wstk' wsort' m' hpost
        (by dsimp only [Proofs.Forward.fwdEmpFrame]; framecalc using hm')

public theorem forward_unwatchLarge_le :
    Proofs.Forward.unwatchLargeSpec.Le Spec.Watch.unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hm, hQ⟩
  let vs := mkWatchArrVals [] wvec wstk []
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.watchBaseArrs vs := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wvec]; exact hwv
    · rcases List.mem_cons.mp ha with rfl | ha
      · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wstk]; exact hws
      · cases ha
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩, hlen, hlay, ?_, ?_⟩
  · rw [arrSet_watchBase]
    dsimp only [Proofs.Forward.fwdEmpFrame] at hm; framecalc using hm
  · intro wvec' wstk' wu' m'
    dsimp only
    intro hlen' hlay' hmode _ _ hm'
    have hmvh : (h.set_wusable wu').max_vars = h.max_vars := by cases h; rfl
    have hwch : (h.set_wusable wu').wcap = h.wcap := by cases h; rfl
    have hwv' : wvec'.length = 4 * h.max_vars.toNat := by
      have h0 : wvec'.length = 4 * (h.set_wusable wu').max_vars.toNat :=
        hlen' .watch_vec (by decide)
      rwa [hmvh] at h0
    have hws' : wstk'.length = h.wcap.toNat := by
      have h0 : wstk'.length = (h.set_wusable wu').wcap.toNat :=
        hlen' .watch_stk (by decide)
      rwa [hwch] at h0
    rw [arrSet_watchBase] at hm'
    have hp1 : (h.set_wusable wu').watch_vec = h.watch_vec := by cases h; rfl
    have hp2 : (h.set_wusable wu').watch_stk = h.watch_stk := by cases h; rfl
    simp only [ArrVals.set, hp1, hp2] at hm'
    have hcv' : (h.set_wusable wu').cur_vars = h.cur_vars := by cases h; rfl
    have hwl' : (h.set_wusable wu').wlen = h.wlen := by cases h; rfl
    have hdm' : (h.set_wusable wu').dense_mode = h.dense_mode := by cases h; rfl
    refine hQ wu' wvec' wstk' m' hwv' hws' (by simpa [hcv', hwl'] using hlay')
      (fun F_cur al ar hm0 => by
        simpa [hcv', hwl', hdm'] using hmode F_cur al ar hm0) ?_
    dsimp only [Proofs.Forward.fwdEmpFrame]; framecalc using hm'

public theorem forward_flushBinaryWatches_le :
    Proofs.Forward.flushBinaryWatchesSpec.Le Spec.Collect.flushBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F_cur, alen, ar, vals, lvl, wvec, wstk, wsort, R,
      hmv, hwc, hcv, hwl, hvl, hll, hwv, hws, hwo, hwat, hm, hQ⟩
  let vs := mkFlushArrVals vals lvl wvec wstk wsort
  have hlen : Spec.Dense.ArrLensOk h Spec.Collect.collectFlushArrs vs := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkFlush_get_values]; exact hvl
    · rcases List.mem_cons.mp ha with rfl | ha
      · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkFlush_get_level]; exact hll
      · rcases List.mem_cons.mp ha with rfl | ha
        · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkFlush_get_wvec]; exact hwv
        · rcases List.mem_cons.mp ha with rfl | ha
          · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkFlush_get_wstk]; exact hws
          · rcases List.mem_cons.mp ha with rfl | ha
            · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkFlush_get_wsort]; exact hwo
            · cases ha
  refine ⟨h, F_cur, alen, ar, vs, R, ⟨hmv, hwc, hcv, hwl⟩, hlen, hwat, ?_, ?_⟩
  · rw [arrSet_collectFlush]
    dsimp only [Proofs.Forward.fwdEmpFrame] at hm; framecalc using hm
  · intro wvec' wstk' wsort' wlen' wu' nb' m'
    dsimp only
    intro hb' hlen' hbin hm'
    have hceq : Spec.Collect.collectFlushHdr h wlen' wu' nb' =
        ((h.set_wlen wlen').set_wusable wu').set_num_binary nb' := by cases h; rfl
    have hmvh : (Spec.Collect.collectFlushHdr h wlen' wu' nb').max_vars = h.max_vars := by
      cases h; rfl
    have hwch : (Spec.Collect.collectFlushHdr h wlen' wu' nb').wcap = h.wcap := by cases h; rfl
    have hwv' : wvec'.length = 4 * h.max_vars.toNat := by
      have h0 : wvec'.length = 4 * (Spec.Collect.collectFlushHdr h wlen' wu' nb').max_vars.toNat :=
        hlen' .watch_vec (by decide)
      rwa [hmvh] at h0
    have hws' : wstk'.length = h.wcap.toNat := by
      have h0 : wstk'.length = (Spec.Collect.collectFlushHdr h wlen' wu' nb').wcap.toNat :=
        hlen' .watch_stk (by decide)
      rwa [hwch] at h0
    have hwo' : wsort'.length = 2 * h.max_vars.toNat := by
      have h0 : wsort'.length = 2 * (Spec.Collect.collectFlushHdr h wlen' wu' nb').max_vars.toNat :=
        hlen' .wsort (by decide)
      rwa [hmvh] at h0
    rw [arrSet_collectFlush, hceq] at hm'
    have hp1 : (((h.set_wlen wlen').set_wusable wu').set_num_binary nb').values = h.values := by
      cases h; rfl
    have hp2 : (((h.set_wlen wlen').set_wusable wu').set_num_binary nb').level = h.level := by
      cases h; rfl
    have hp3 : (((h.set_wlen wlen').set_wusable wu').set_num_binary nb').watch_vec =
        h.watch_vec := by cases h; rfl
    have hp4 : (((h.set_wlen wlen').set_wusable wu').set_num_binary nb').watch_stk =
        h.watch_stk := by cases h; rfl
    have hp5 : (((h.set_wlen wlen').set_wusable wu').set_num_binary nb').wsort = h.wsort := by
      cases h; rfl
    simp only [ArrVals.set, vs, hp1, hp2, hp3, hp4, hp5] at hm'
    have hcv' : (Spec.Collect.collectFlushHdr h wlen' wu' nb').cur_vars = h.cur_vars := by
      cases h; rfl
    have hwl' : (Spec.Collect.collectFlushHdr h wlen' wu' nb').wlen = wlen' := by cases h; rfl
    have hwle : wlen'.toNat ≤ h.wcap.toNat := by
      have := hb'.wlen_le; rwa [hwl', hwch] at this
    have hmode' : Spec.Dense.ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat
        h.dense_mode ar wvec' wstk' := by
      simpa [hcv', hwl'] using Proofs.Collect.binOnlyWatchesInv_to_mode hbin
    have hnil' : ∀ l < 2 * h.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs wstk' (Spec.Dense.watchOff wvec' l)
          (Spec.Dense.watchSize wvec' l) = [] := fun l hl => by
      have hs := hbin.slices l (hcv' ▸ hl)
      generalize Spec.Dense.watchOff wvec' l = p at hs ⊢
      generalize Spec.Dense.watchSize wvec' l = rem at hs ⊢
      induction hs with
      | empty => rfl
      | @bin p rem w0 hp hf _ _ _ _ ih =>
        unfold Spec.Arena.arenaWatchLargePairs
        rw [hp]; dsimp only [Option.getD]; rw [ite_eq_right hf]; exact ih
    refine hQ wlen' wu' nb' wvec' wstk' wsort' m' hwle hwv' hws' hwo' hmode' hnil' ?_
    dsimp only [Proofs.Forward.fwdEmpFrame]; framecalc using hm'

public theorem eliminate_defragVectors_le :
    Proofs.Eliminate.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, hm, hQ⟩
  exact defragVectors_core R
    ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le⟩
    hok.wvec_len hok.wstk_len hok.wsort_len hlay
    (by dsimp only [Proofs.Eliminate.elimEmpFrame] at hm; framecalc using hm)
    fun wlen' wvec' wstk' wsort' m' hb' hwv hws hwo hlay' h1 hpres hm' =>
      hQ wlen' wvec' wstk' wsort' m'
        ⟨hb'.max_vars_lt, hb'.wcap_lt, hb'.cur_vars_le, hb'.wlen_le, hwv, hws, hwo⟩
        hlay' h1 hpres (by dsimp only [Proofs.Eliminate.elimEmpFrame]; framecalc using hm')

public theorem eliminate_pushWatch_le :
    Proofs.Eliminate.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, p1, p2, p3, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, h1, h2, hm, hQ⟩
  exact pushWatch_core R
    ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le⟩
    hok.wvec_len hok.wstk_len hok.wsort_len hlay h1 h2
    (by dsimp only [Proofs.Eliminate.elimEmpFrame] at hm; framecalc using hm)
    fun ok wlen' wu' wvec' wstk' wsort' m' hpost hm' =>
      hQ ok wlen' wu' wvec' wstk' wsort' m' hpost
        (by dsimp only [Proofs.Eliminate.elimEmpFrame]; framecalc using hm')

public theorem eliminate_deleteBinary_le :
    Proofs.Eliminate.deleteBinarySpec.Le Spec.Watch.deleteBinarySpec := by
  rintro ⟨hp, lit, oth, ⟨⟩⟩ m Q X
    ⟨h, fl, wvec, wstk, R, hmv, hwc, hcv, hwl, hfl, hwv, hws, hlay, hlit, hoth, hm, hQ⟩
  let vs := mkWatchArrVals fl wvec wstk []
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.deleteBinaryArrs vs := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_flags]; exact hfl
    · rcases List.mem_cons.mp ha with rfl | ha
      · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wvec]; exact hwv
      · rcases List.mem_cons.mp ha with rfl | ha
        · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wstk]; exact hws
        · cases ha
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩, hlen, hlay, hlit, hoth, ?_, ?_⟩
  · rw [arrSet_deleteBinary]
    dsimp only [Proofs.Eliminate.elimEmpFrame] at hm; framecalc using hm
  · intro fl' wvec' wstk' wu' nb' m'
    dsimp only
    intro hlen' hlay' hmode hm'
    have hdeq : Spec.Watch.deleteBinaryHdr h wu' nb' =
        (h.set_wusable wu').set_num_binary nb' := by cases h; rfl
    have hmvh : (Spec.Watch.deleteBinaryHdr h wu' nb').max_vars = h.max_vars := by cases h; rfl
    have hwch : (Spec.Watch.deleteBinaryHdr h wu' nb').wcap = h.wcap := by cases h; rfl
    have hfl' : fl'.length = h.max_vars.toNat := by
      have h0 : fl'.length = (Spec.Watch.deleteBinaryHdr h wu' nb').max_vars.toNat :=
        hlen' .flags (by decide)
      rwa [hmvh] at h0
    have hwv' : wvec'.length = 4 * h.max_vars.toNat := by
      have h0 : wvec'.length = 4 * (Spec.Watch.deleteBinaryHdr h wu' nb').max_vars.toNat :=
        hlen' .watch_vec (by decide)
      rwa [hmvh] at h0
    have hws' : wstk'.length = h.wcap.toNat := by
      have h0 : wstk'.length = (Spec.Watch.deleteBinaryHdr h wu' nb').wcap.toNat :=
        hlen' .watch_stk (by decide)
      rwa [hwch] at h0
    rw [arrSet_deleteBinary, hdeq] at hm'
    have hp1 : ((h.set_wusable wu').set_num_binary nb').flags = h.flags := by cases h; rfl
    have hp2 : ((h.set_wusable wu').set_num_binary nb').watch_vec = h.watch_vec := by
      cases h; rfl
    have hp3 : ((h.set_wusable wu').set_num_binary nb').watch_stk = h.watch_stk := by
      cases h; rfl
    simp only [ArrVals.set, hp1, hp2, hp3] at hm'
    have hcv' : (Spec.Watch.deleteBinaryHdr h wu' nb').cur_vars = h.cur_vars := by cases h; rfl
    have hwl' : (Spec.Watch.deleteBinaryHdr h wu' nb').wlen = h.wlen := by cases h; rfl
    have hdm' : (Spec.Watch.deleteBinaryHdr h wu' nb').dense_mode = h.dense_mode := by
      cases h; rfl
    refine hQ wu' nb' fl' wvec' wstk' m' hfl' hwv' hws' (by simpa [hcv', hwl'] using hlay')
      (fun F_cur al ar hm0 => by
        simpa [hcv', hwl', hdm'] using hmode F_cur al ar hm0) ?_
    dsimp only [Proofs.Eliminate.elimEmpFrame]; framecalc using hm'

public theorem eliminate_removeBinaryWatch_le :
    Proofs.Eliminate.removeBinaryWatchSpec.Le Spec.Watch.removeBinaryWatchSpec := by
  rintro ⟨hp, lit, oth, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hm, hQ⟩
  let vs := mkWatchArrVals [] wvec wstk []
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.watchBaseArrs vs := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wvec]; exact hwv
    · rcases List.mem_cons.mp ha with rfl | ha
      · dsimp only [Spec.Dense.expectedArrLen, vs]; rw [mkWatch_get_wstk]; exact hws
      · cases ha
  have hvs_wv : vs.watch_vec = wvec := mkWatch_get_wvec [] wvec wstk []
  have hvs_ws : vs.watch_stk = wstk := mkWatch_get_wstk [] wvec wstk []
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩, hlen,
    by rw [hvs_wv]; exact hlay.bounds lit.toNat, ?_, ?_⟩
  · rw [arrSet_watchBase, hvs_wv, hvs_ws]
    dsimp only [Proofs.Eliminate.elimEmpFrame] at hm; framecalc using hm
  · intro wvec' wstk' wu' m'
    dsimp only
    intro hlen' hlit hoth hstk _ _ hlay' hmode _ hm'
    have hmvh : (h.set_wusable wu').max_vars = h.max_vars := by cases h; rfl
    have hwch : (h.set_wusable wu').wcap = h.wcap := by cases h; rfl
    have hwv' : wvec'.length = 4 * h.max_vars.toNat := by
      have h0 : wvec'.length = 4 * (h.set_wusable wu').max_vars.toNat :=
        hlen' .watch_vec (by decide)
      rwa [hmvh] at h0
    have hws' : wstk'.length = h.wcap.toNat := by
      have h0 : wstk'.length = (h.set_wusable wu').wcap.toNat :=
        hlen' .watch_stk (by decide)
      rwa [hwch] at h0
    rw [arrSet_watchBase] at hm'
    have hp1 : (h.set_wusable wu').watch_vec = h.watch_vec := by cases h; rfl
    have hp2 : (h.set_wusable wu').watch_stk = h.watch_stk := by cases h; rfl
    simp only [ArrVals.set, hp1, hp2] at hm'
    have hcv' : (h.set_wusable wu').cur_vars = h.cur_vars := by cases h; rfl
    have hwl' : (h.set_wusable wu').wlen = h.wlen := by cases h; rfl
    have hdm' : (h.set_wusable wu').dense_mode = h.dense_mode := by cases h; rfl
    have hlay_out : Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' := by
      rw [← hcv', ← hwl']
      exact hlay' (by rw [hvs_wv, hvs_ws]; exact hlay)
    refine hQ wu' wvec' wstk' m' hwv' hws' hlay_out
      (by simpa [hvs_wv] using hlit)
      (by simpa [hvs_wv] using hoth)
      (by simpa [hvs_wv, hvs_ws] using hstk)
      (fun F_cur al ar hm0 => by
        simpa [hvs_wv, hvs_ws, hcv', hwl', hdm'] using hmode F_cur al ar hm0) ?_
    dsimp only [Proofs.Eliminate.elimEmpFrame]; framecalc using hm'

/-! ## 3. Sweep & Dense Adapters (`Congruence` & `Watch`) -/

public theorem sweep_congFind_le :
    Proofs.Sweep.congFindSpec.Le Spec.Congruence.congFindSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F_cur, nv, repr, R, hc, hlt, hm, hQ⟩
  refine ⟨F_cur, nv, repr, R, ⟨⟨hc.1.1, hc.1.2⟩, hc.2⟩, hlt, hm, ?_⟩
  intro r repr' m' hlen hc' hle hr heq hm'
  exact hQ r repr' m' hlen ⟨⟨hc'.1.1, hc'.1.2⟩, hc'.2⟩ hle hr heq hm'

public theorem dense_pushWatch_le :
    Proofs.Dense.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, p1, p2, p3, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, wsort, R, hmv, hwc, hcv, hwl, hwv, hws, hwo, hlay, h1, h2, hm, hQ⟩
  exact pushWatch_core R ⟨hmv, hwc, hcv, hwl⟩ hwv hws hwo hlay h1 h2 hm hQ

public theorem sweep_kitten_init_le :
    Proofs.Sweep.sweepKittenInitSpec.Le Spec.Kitten.kittenInitFullSpec := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨h, gu, scr, R, hgu, hscr, hlt, hge, hnv, hhwm, hm, hQ⟩
  exact ⟨h, gu, scr, R, hgu, hscr, hlt, hge, hnv, hhwm, hm, hQ⟩

public theorem sweep_kitten_addClause_le :
    Proofs.Sweep.sweepKittenAddClauseSpec.Le Spec.Kitten.kittenAddClauseFullSpec := by
  rintro ⟨hp, lp, sz, ⟨⟩⟩ m Q X
    ⟨h, P, gu, scr, xs, R, hge, hlt, hgu, hscr, hinv, hsync, hlvl, hsz_le, hsz_lt,
      hxs, hent, hhwm, hm, hQ⟩
  exact ⟨h, P, gu, scr, xs, R, hge, hlt, hgu, hscr, hinv, hsync, hlvl, hsz_le, hsz_lt,
    hxs, hent, hhwm, hm, hQ⟩

public theorem sweep_kitten_solve_le :
    Proofs.Sweep.sweepKittenSolveSpec.Le Spec.Kitten.kittenSolveFullSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨P, h, scr, R, hpre, hm, hQ⟩
  exact ⟨P, h, scr, R, hpre, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Full
