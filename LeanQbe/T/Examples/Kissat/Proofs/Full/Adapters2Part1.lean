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
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters1Base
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
# Shard-2 `Spec.Le` Callee Adapters (`Proofs.Full.Adapters2Part1`)

Weakens `Forward`, `Eliminate`, `Sweep`, and `Dense` local callee contracts to canonical
`Spec.<Callee>.<fn>Spec` counterparts, reusing `Adapters1Base` watch/defrag cores.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Shared ArrSet & Watch/Collect Helpers -/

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

private theorem defragVectors_raw_le {hp : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    {h : FullHdr} {wvec wstk wsort : List (BitVec 32)} {R' : Mem 64 → Prop}
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hwc : h.wcap.toNat < 2 * dimacsBound)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwl : h.wlen.toNat ≤ h.wcap.toNat)
    (hwvec : wvec.length = 4 * h.max_vars.toNat) (hwstk : wstk.length = h.wcap.toNat)
    (hwsort : wsort.length = 2 * h.max_vars.toNat)
    (hlay : Spec.Dense.WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R') m)
    (hQ : ∀ (wlen' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      let h' := (h.set_wlen wlen').set_wusable 0#64
      wlen'.toNat ≤ h.wcap.toNat →
      wvec'.length = 4 * h.max_vars.toNat → wstk'.length = h.wcap.toNat →
      wsort'.length = 2 * h.max_vars.toNat →
      Spec.Dense.WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' →
      (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
      (∀ l < 2 * h.cur_vars.toNat, WatchSliceEq wvec wstk wvec' wstk' l) →
      (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R') m' →
      Q () m') :
    Spec.Watch.defragVectorsSpec (hp, ()) m Q X := by
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk, wsort := wsort }
  refine defrag_core (vs := vs) rfl hmv hwc hcv hwl hwvec hwstk hwsort hlay
    (by rw [watchPushArrs_mem_iff]; framecalc using hm)
    fun wlen' wvec' wstk' wsort' m' hwl' hw1 hwv' hws' hwo' hlay' hpres hmem => ?_
  have hdeq : Spec.Watch.defragHdr h wlen' = (h.set_wlen wlen').set_wusable 0#64 := by
    cases h; rfl
  have hpv : ((h.set_wlen wlen').set_wusable 0#64).watch_vec = h.watch_vec := by cases h; rfl
  have hps : ((h.set_wlen wlen').set_wusable 0#64).watch_stk = h.watch_stk := by cases h; rfl
  have hpo : ((h.set_wlen wlen').set_wusable 0#64).wsort = h.wsort := by cases h; rfl
  have hcv' : (Spec.Watch.defragHdr h wlen').cur_vars = h.cur_vars := by cases h; rfl
  have hwln' : (Spec.Watch.defragHdr h wlen').wlen = wlen' := by cases h; rfl
  rw [watchPushArrs_mem_iff, hdeq, hpv, hps, hpo] at hmem
  exact hQ wlen' wvec' wstk' wsort' m' hwl' hwv' hws' hwo'
    (by simpa only [hcv', hwln'] using hlay') hw1 hpres (by framecalc using hmem)

public theorem dense_pushWatch_le :
    Proofs.Dense.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, p1, p2, p3, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, wsort, R, hmv, hwc, hcv, hwl, hwv, hws, hwo, hlay, h1, h2, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk, wsort := wsort }
  refine pushWatch_core (vs := vs) rfl hmv hwc hcv hwl hwv hws hwo hlay h1 h2
    (by rw [watchPushArrs_mem_iff]; framecalc using hm)
    fun ok wvec' wstk' wsort' wlen' wu' m' hwl' hwv' hws' hwo' hlay' hoth hok1 hok0 hmem => ?_
  have hpeq : Spec.Watch.pushWatchHdr h wlen' wu' = (h.set_wlen wlen').set_wusable wu' := by
    cases h; rfl
  have hpv : ((h.set_wlen wlen').set_wusable wu').watch_vec = h.watch_vec := by cases h; rfl
  have hps : ((h.set_wlen wlen').set_wusable wu').watch_stk = h.watch_stk := by cases h; rfl
  have hpo : ((h.set_wlen wlen').set_wusable wu').wsort = h.wsort := by cases h; rfl
  have hcv' : (Spec.Watch.pushWatchHdr h wlen' wu').cur_vars = h.cur_vars := by cases h; rfl
  have hwln' : (Spec.Watch.pushWatchHdr h wlen' wu').wlen = wlen' := by cases h; rfl
  rw [watchPushArrs_mem_iff, hpeq, hpv, hps, hpo] at hmem
  exact hQ ok wlen' wu' wvec' wstk' wsort' m'
    ⟨hwl', hwv', hws', hwo', by simpa only [hcv', hwln'] using hlay', hoth, hok1, hok0⟩
    (by framecalc using hmem)

/-! ## 2. Forward & Eliminate Adapters (`Watch` & `Collect`) -/

public theorem forward_defragVectors_le :
    Proofs.Forward.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, hm, hQ⟩
  refine defragVectors_raw_le hok.max_vars_lt hok.wcap_lt hok.cur_vars_le hok.wlen_le
    hok.wvec_len hok.wstk_len hok.wsort_len hlay
    (by dsimp only [Proofs.Forward.fwdEmpFrame] at hm; framecalc using hm)
    fun wlen' wvec' wstk' wsort' m' hwl' hwv hws hwo hlay' h1 hpres hm' => ?_
  have hmvh : ((h.set_wlen wlen').set_wusable 0#64).max_vars = h.max_vars := by cases h; rfl
  have hwch : ((h.set_wlen wlen').set_wusable 0#64).wcap = h.wcap := by cases h; rfl
  have hcvh : ((h.set_wlen wlen').set_wusable 0#64).cur_vars = h.cur_vars := by cases h; rfl
  have hwlh : ((h.set_wlen wlen').set_wusable 0#64).wlen = wlen' := by cases h; rfl
  exact hQ wlen' wvec' wstk' wsort' m'
    ⟨hmvh ▸ hok.max_vars_lt, hwch ▸ hok.wcap_lt, hcvh ▸ hmvh ▸ hok.cur_vars_le,
      hwlh ▸ hwch ▸ hwl', hmvh ▸ hwv, hwch ▸ hws, hmvh ▸ hwo⟩
    hlay' h1 hpres (by dsimp only [Proofs.Forward.fwdEmpFrame]; framecalc using hm')

public theorem forward_pushWatch_le :
    Proofs.Forward.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, p1, p2, p3, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, h1, h2, hm, hQ⟩
  exact dense_pushWatch_le (hp, lit, p1, p2, p3, ()) m Q X
    ⟨h, wvec, wstk, wsort, R, hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le,
      hok.wvec_len, hok.wstk_len, hok.wsort_len, hlay, h1, h2,
      by dsimp only [Proofs.Forward.fwdEmpFrame] at hm; framecalc using hm,
      fun ok wlen' wu' wvec' wstk' wsort' m' hpost hm' =>
        hQ ok wlen' wu' wvec' wstk' wsort' m' hpost
          (by dsimp only [Proofs.Forward.fwdEmpFrame]; framecalc using hm')⟩

public theorem forward_unwatchLarge_le :
    Proofs.Forward.unwatchLargeSpec.Le Spec.Watch.unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk }
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.watchBaseArrs vs := fun a ha => by
    cases a <;> first | exact hwv | exact hws | exact absurd ha (by decide)
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩, hlen, hlay,
    by rw [watchBaseArrs_mem_iff]; dsimp only [Proofs.Forward.fwdEmpFrame] at hm
       framecalc using hm, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hlay' hmode _ _ hm'
  have hmvh : h'.max_vars = h.max_vars := by cases h; rfl
  have hwch : h'.wcap = h.wcap := by cases h; rfl
  have hpv : h'.watch_vec = h.watch_vec := by cases h; rfl
  have hps : h'.watch_stk = h.watch_stk := by cases h; rfl
  have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hwl' : h'.wlen = h.wlen := by cases h; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
  rw [watchBaseArrs_mem_iff] at hm'
  dsimp only [vs', ArrVals.set] at hm'
  rw [hpv, hps] at hm'
  exact hQ wu' wvec' wstk' m' (hmvh ▸ hlen' .watch_vec (by decide))
    (hwch ▸ hlen' .watch_stk (by decide)) (by simpa [hcv', hwl'] using hlay')
    (fun F_cur al ar hm0 => by simpa [hcv', hwl', hdm'] using hmode F_cur al ar hm0)
    (by dsimp only [Proofs.Forward.fwdEmpFrame]; framecalc using hm')

public theorem forward_flushBinaryWatches_le :
    Proofs.Forward.flushBinaryWatchesSpec.Le Spec.Collect.flushBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F_cur, alen, ar, vals, lvl, wvec, wstk, wsort, R,
      hmv, hwc, hcv, hwl, hvl, hll, hwv, hws, hwo, hwat, hm, hQ⟩
  let vs : ArrVals :=
    { ArrVals.empty with
      values := vals, level := lvl, watch_vec := wvec, watch_stk := wstk, wsort := wsort }
  have hlen : Spec.Dense.ArrLensOk h Spec.Collect.collectFlushArrs vs := fun a ha => by
    cases a <;>
      first | exact hvl | exact hll | exact hwv | exact hws | exact hwo
            | exact absurd ha (by decide)
  refine ⟨h, F_cur, alen, ar, vs, R, ⟨hmv, hwc, hcv, hwl⟩, hlen, hwat,
    by rw [arrSet_collectFlush]; dsimp only [Proofs.Forward.fwdEmpFrame] at hm
       framecalc using hm, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' nb' m' h' vs' hb' hlen' hbin hm'
  have hceq : h' = ((h.set_wlen wlen').set_wusable wu').set_num_binary nb' := by cases h; rfl
  have hmvh : h'.max_vars = h.max_vars := by cases h; rfl
  have hwch : h'.wcap = h.wcap := by cases h; rfl
  have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hwl' : h'.wlen = wlen' := by cases h; rfl
  have hp1 : h'.values = h.values := by cases h; rfl
  have hp2 : h'.level = h.level := by cases h; rfl
  have hp3 : h'.watch_vec = h.watch_vec := by cases h; rfl
  have hp4 : h'.watch_stk = h.watch_stk := by cases h; rfl
  have hp5 : h'.wsort = h.wsort := by cases h; rfl
  rw [arrSet_collectFlush, hp1, hp2, hp3, hp4, hp5] at hm'
  dsimp only [vs', vs, ArrVals.set] at hm'
  rw [hceq] at hm'
  have hnil' : ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs wstk' (Spec.Dense.watchOff wvec' l)
        (Spec.Dense.watchSize wvec' l) = [] := fun l hl => by
    have hs := hbin.slices l (hcv' ▸ hl)
    generalize Spec.Dense.watchOff wvec' l = p at hs ⊢
    generalize Spec.Dense.watchSize wvec' l = rem at hs ⊢
    induction hs with
    | empty => rfl
    | @bin p rem w0 hp_b hf _ _ _ _ ih =>
      unfold Spec.Arena.arenaWatchLargePairs
      rw [hp_b]; dsimp only [Option.getD]; rw [ite_eq_right hf]; exact ih
  exact hQ wlen' wu' nb' wvec' wstk' wsort' m' (hwl' ▸ hwch ▸ hb'.wlen_le)
    (hmvh ▸ hlen' .watch_vec (by decide)) (hwch ▸ hlen' .watch_stk (by decide))
    (hmvh ▸ hlen' .wsort (by decide))
    (by simpa [hcv', hwl'] using Proofs.Collect.binOnlyWatchesInv_to_mode hbin) hnil'
    (by dsimp only [Proofs.Forward.fwdEmpFrame]; framecalc using hm')

public theorem eliminate_defragVectors_le :
    Proofs.Eliminate.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, hm, hQ⟩
  exact forward_defragVectors_le (hp, ()) m Q X
    ⟨h, wvec, wstk, wsort, R, hok, hlay,
      by dsimp only [Proofs.Eliminate.elimEmpFrame, Proofs.Forward.fwdEmpFrame] at hm ⊢
         framecalc using hm,
      fun wlen' wvec' wstk' wsort' m' hok' hlay' h1 hpres hm' =>
        hQ wlen' wvec' wstk' wsort' m' hok' hlay' h1 hpres
          (by dsimp only [Proofs.Eliminate.elimEmpFrame, Proofs.Forward.fwdEmpFrame] at hm' ⊢
              framecalc using hm')⟩

public theorem eliminate_pushWatch_le :
    Proofs.Eliminate.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, p1, p2, p3, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, h1, h2, hm, hQ⟩
  exact forward_pushWatch_le (hp, lit, p1, p2, p3, ()) m Q X
    ⟨h, wvec, wstk, wsort, R, hok, hlay, h1, h2,
      by dsimp only [Proofs.Eliminate.elimEmpFrame, Proofs.Forward.fwdEmpFrame] at hm ⊢
         framecalc using hm,
      fun ok wlen' wu' wvec' wstk' wsort' m' hpost hm' =>
        hQ ok wlen' wu' wvec' wstk' wsort' m' hpost
          (by dsimp only [Proofs.Eliminate.elimEmpFrame, Proofs.Forward.fwdEmpFrame] at hm' ⊢
              framecalc using hm')⟩

public theorem eliminate_deleteBinary_le :
    Proofs.Eliminate.deleteBinarySpec.Le Spec.Watch.deleteBinarySpec := by
  rintro ⟨hp, lit, oth, ⟨⟩⟩ m Q X
    ⟨h, fl, wvec, wstk, R, hmv, hwc, hcv, hwl, hfl, hwv, hws, hlay, hlit, hoth, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with flags := fl, watch_vec := wvec, watch_stk := wstk }
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.deleteBinaryArrs vs := fun a ha => by
    cases a <;> first | exact hfl | exact hwv | exact hws | exact absurd ha (by decide)
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩, hlen, hlay, hlit, hoth,
    by rw [arrSet_deleteBinary]; dsimp only [Proofs.Eliminate.elimEmpFrame] at hm
       framecalc using hm, ?_⟩
  intro fl' wvec' wstk' wu' nb' m' h' vs' hlen' hlay' hmode hm'
  have hdeq : h' = (h.set_wusable wu').set_num_binary nb' := by cases h; rfl
  have hmvh : h'.max_vars = h.max_vars := by cases h; rfl
  have hwch : h'.wcap = h.wcap := by cases h; rfl
  have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hwl' : h'.wlen = h.wlen := by cases h; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hp1 : h'.flags = h.flags := by cases h; rfl
  have hp2 : h'.watch_vec = h.watch_vec := by cases h; rfl
  have hp3 : h'.watch_stk = h.watch_stk := by cases h; rfl
  rw [arrSet_deleteBinary, hp1, hp2, hp3, hdeq] at hm'
  dsimp only [vs', ArrVals.set] at hm'
  exact hQ wu' nb' fl' wvec' wstk' m' (hmvh ▸ hlen' .flags (by decide))
    (hmvh ▸ hlen' .watch_vec (by decide)) (hwch ▸ hlen' .watch_stk (by decide))
    (by simpa [hcv', hwl'] using hlay')
    (fun F_cur al ar hm0 => by simpa [hcv', hwl', hdm'] using hmode F_cur al ar hm0)
    (by dsimp only [Proofs.Eliminate.elimEmpFrame]; framecalc using hm')

public theorem eliminate_removeBinaryWatch_le :
    Proofs.Eliminate.removeBinaryWatchSpec.Le Spec.Watch.removeBinaryWatchSpec := by
  rintro ⟨hp, lit, oth, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk }
  have hlen : Spec.Dense.ArrLensOk h Spec.Watch.watchBaseArrs vs := fun a ha => by
    cases a <;> first | exact hwv | exact hws | exact absurd ha (by decide)
  refine ⟨h, vs, R, ⟨hmv, hwc, hcv, hwl⟩, hlen, hlay.bounds lit.toNat,
    by rw [watchBaseArrs_mem_iff]; dsimp only [Proofs.Eliminate.elimEmpFrame] at hm
       framecalc using hm, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hlen' hlit hoth hstk _ _ hlay' hmode _ hm'
  have hmvh : h'.max_vars = h.max_vars := by cases h; rfl
  have hwch : h'.wcap = h.wcap := by cases h; rfl
  have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hwl' : h'.wlen = h.wlen := by cases h; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hpv : h'.watch_vec = h.watch_vec := by cases h; rfl
  have hps : h'.watch_stk = h.watch_stk := by cases h; rfl
  rw [watchBaseArrs_mem_iff, hpv, hps] at hm'
  dsimp only [vs', ArrVals.set] at hm'
  exact hQ wu' wvec' wstk' m' (hmvh ▸ hlen' .watch_vec (by decide))
    (hwch ▸ hlen' .watch_stk (by decide)) (hcv' ▸ hwl' ▸ hlay' hlay) hlit hoth hstk
    (fun F_cur al ar hm0 => by simpa [hcv', hwl', hdm'] using hmode F_cur al ar hm0)
    (by dsimp only [Proofs.Eliminate.elimEmpFrame]; framecalc using hm')

/-! ## 3. Sweep Adapters (`Congruence` & `Kitten`) -/

public theorem sweep_congFind_le :
    Proofs.Sweep.congFindSpec.Le Spec.Congruence.congFindSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F_cur, nv, repr, R, hc, hlt, hm, hQ⟩
  exact ⟨F_cur, nv, repr, R, ⟨⟨hc.1.1, hc.1.2⟩, hc.2⟩, hlt, hm,
    fun r repr' m' hlen hc' hle hr heq hm' =>
      hQ r repr' m' hlen ⟨⟨hc'.1.1, hc'.1.2⟩, hc'.2⟩ hle hr heq hm'⟩

public theorem sweep_kitten_init_le :
    Proofs.Sweep.sweepKittenInitSpec.Le Spec.Kitten.kittenInitFullSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ h => h

public theorem sweep_kitten_addClause_le :
    Proofs.Sweep.sweepKittenAddClauseSpec.Le Spec.Kitten.kittenAddClauseFullSpec :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ h => h

public theorem sweep_kitten_solve_le :
    Proofs.Sweep.sweepKittenSolveSpec.Le Spec.Kitten.kittenSolveFullSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ h => h

end LeanQbe.T.Examples.Kissat.Proofs.Full
