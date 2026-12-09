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
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_classify
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_binary_clauses_backbone
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
import LeanQbe.T.Examples.Kissat.Spec.ArrSet
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shard-2 `Spec.Le` Callee Adapters (`Proofs.Full.Adapters2Part1`)

Weakens `Forward`, `Eliminate`, `Sweep`, and `Dense` local callee contracts to canonical
`Spec.<Callee>.<fn>Spec` counterparts directly via `Proofs.{Watch,Collect}.Contracts` and
`ArrContractLemmas` (`0` `FrameCalc`, `0` 41-way `cases`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib

/-! ## 1. Shared `ArrSet` Carve/Merge Delegates & Small-Footprint Bridges -/

public theorem arrSet_carve_wrap {hp : BitVec 64} {h : FullHdr} {sup sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ sup) (hnd_sup : sup.Nodup) (hnd_sub : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sup vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (sup.filter (· ∉ sub)) vs ⋆ R)) m :=
  ArrSet.carve_mem hsub hnd_sup hnd_sub hp h vs hm

public theorem arrSet_merge_wrap {hp : BitVec 64} {h h' : FullHdr} {sup sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hc : h.CfgEq h') (hsub : sub ⊆ sup) (hnd_sup : sup.Nodup) (hnd_sub : sub.Nodup)
    (heq : ∀ a ∈ sup.filter (· ∉ sub), vs' a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (sup.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sup vs' ⋆ R) m := by
  rw [ArrSet.congr_hdr hc, ← ArrSet.congr_vals heq] at hm
  rw [← ArrSet.merge sub hsub hnd_sup hnd_sub]
  exact sep_cast hm (by ac_rfl)

private theorem arrSet_watchPush (h : FullHdr) (vs : ArrVals) :
    ArrSet h Spec.Watch.watchPushArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
  simp only [Spec.Watch.watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp,
    sep_assoc]

private theorem arrSet_watchBase (h : FullHdr) (vs : ArrVals) :
    ArrSet h Spec.Watch.watchBaseArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk) := by
  simp only [Spec.Watch.watchBaseArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]

private theorem arrSet_deleteBinary (h : FullHdr) (vs : ArrVals) :
    ArrSet h Spec.Watch.deleteBinaryArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk) := by
  simp only [Spec.Watch.deleteBinaryArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp,
    sep_assoc]

private theorem arrSet_collectFlush (h : FullHdr) (vs : ArrVals) :
    ArrSet h Spec.Collect.collectFlushArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
  simp only [Spec.Collect.collectFlushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp,
    sep_assoc]

public theorem dense_pushWatch_le :
    Proofs.Dense.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, wsort, R, hmv, hwc, hcv, hwl, hwv, hws, hwo, hlay, h1, h2, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk, wsort := wsort }
  refine Proofs.Watch.pushWatchC_le (hp, lit, w0, w1, cnt, ()) m Q X
    ⟨(), h, vs, R, ⟨⟨hmv, hwc, hcv, hwl⟩, by arr_lens_ok, hlay, h1, h2⟩,
      by dsimp [Proofs.Watch.pushWatchC]; rw [arrSet_watchPush]; exact sep_cast hm (by ac_rfl),
      fun _ hf => False.elim hf, ?_⟩
  rintro ⟨ok, ⟨⟩⟩ h' vs' m' ⟨_, ⟨wlen', wu', rfl⟩, hb', hlen', hlay', hoth, hok1, hok0⟩ hm'
  dsimp only [Proofs.Watch.pushWatchC] at hm'; rw [arrSet_watchPush] at hm'
  exact hQ ok wlen' wu' vs'.watch_vec vs'.watch_stk vs'.wsort m'
    ⟨hb'.wlen_le, hlen' .watch_vec (by decide), hlen' .watch_stk (by decide),
      hlen' .wsort (by decide), hlay', hoth, hok1, fun hf => (hok0 hf).1⟩
    (sep_cast hm' (by ac_rfl))

/-! ## 2. Forward & Eliminate Adapters (`Watch` & `Collect`) -/

public theorem forward_pushWatch_le :
    Proofs.Forward.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, p1, p2, p3, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, h1, h2, hm, hQ⟩
  exact dense_pushWatch_le (hp, lit, p1, p2, p3, ()) m Q X
    ⟨h, wvec, wstk, wsort, R, hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le,
      hok.wvec_len, hok.wstk_len, hok.wsort_len, hlay, h1, h2,
      by simpa only [Proofs.Forward.fwdEmpFrame, sep_emp, sep_assoc] using hm,
      fun ok wlen' wu' wvec' wstk' wsort' m' hpost hm' =>
        hQ ok wlen' wu' wvec' wstk' wsort' m' hpost
          (by simpa only [Proofs.Forward.fwdEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem forward_unwatchLarge_le :
    Proofs.Forward.unwatchLargeSpec.Le Spec.Watch.unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk }
  refine Proofs.Watch.unwatchLargeC_le (hp, lit, cref, ()) m Q X
    ⟨(), h, vs, R, ⟨⟨hmv, hwc, hcv, hwl⟩, by arr_lens_ok, hlay⟩,
      by dsimp [Proofs.Watch.unwatchLargeC]; rw [arrSet_watchBase]
         simpa only [Proofs.Forward.fwdEmpFrame, sep_emp, sep_assoc] using hm,
      fun _ hf => False.elim hf, ?_⟩
  rintro ⟨⟩ h' vs' m' ⟨_, ⟨wu', rfl⟩, hlen', hlay', hmode, _, _⟩ hm'
  dsimp only [Proofs.Watch.unwatchLargeC] at hm'; rw [arrSet_watchBase] at hm'
  exact hQ wu' vs'.watch_vec vs'.watch_stk m'
    (hlen' .watch_vec (by decide)) (hlen' .watch_stk (by decide)) hlay' hmode
    (sep_cast hm' (by simp only [Proofs.Forward.fwdEmpFrame, sep_emp, sep_assoc]; ac_rfl))

public theorem forward_flushBinaryWatches_le :
    Proofs.Forward.flushBinaryWatchesSpec.Le Spec.Collect.flushBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F_cur, alen, ar, vals, lvl, fl, wvec, wstk, wsort, R,
      hmv, hwc, hcv, hwl, hvl, hll, hfl, hwv, hws, hwo, hwat, hm, hQ⟩
  let vs : ArrVals :=
    { ArrVals.empty with
      values := vals, level := lvl, flags := fl, watch_vec := wvec, watch_stk := wstk,
      wsort := wsort }
  refine Proofs.Collect.flushBinaryWatchesC_le (hp, ()) m Q X
    ⟨(F_cur, alen, ar), h, vs, R, ⟨⟨hmv, hwc, hcv, hwl⟩, by arr_lens_ok, hwat⟩,
      by dsimp [Proofs.Collect.flushBinaryWatchesC, Proofs.Collect.flushBinaryWatchesImplC]
         rw [arrSet_collectFlush]
         simpa only [Proofs.Forward.fwdEmpFrame, sep_emp, sep_assoc] using hm,
      fun _ hf => False.elim hf, ?_⟩
  rintro ⟨⟩ h' vs' m' ⟨_, hv_eq, hl_eq, ⟨wlen', wu', nb', rfl⟩, hb', hlen', hbin⟩ hm'
  dsimp only [Proofs.Collect.flushBinaryWatchesC, Proofs.Collect.flushBinaryWatchesImplC] at hm'
  rw [arrSet_collectFlush, hv_eq, hl_eq] at hm'
  have hnil' : ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs'.watch_stk (Spec.Dense.watchOff vs'.watch_vec l)
        (Spec.Dense.watchSize vs'.watch_vec l) = [] := fun l hl => by
    have hs := hbin.slices l hl
    generalize Spec.Dense.watchOff vs'.watch_vec l = p at hs ⊢
    generalize Spec.Dense.watchSize vs'.watch_vec l = rem at hs ⊢
    induction hs with
    | empty => rfl
    | @bin p rem w0 hp_b hf _ _ _ _ ih =>
      unfold Spec.Arena.arenaWatchLargePairs
      rw [hp_b]; dsimp only [Option.getD]; rw [ite_eq_right hf]; exact ih
  exact hQ wlen' wu' nb' vs'.flags vs'.watch_vec vs'.watch_stk vs'.wsort m' hb'.wlen_le
    (hlen' .flags (by decide))
    (hlen' .watch_vec (by decide)) (hlen' .watch_stk (by decide)) (hlen' .wsort (by decide))
    (Proofs.Collect.binOnlyWatchesInv_to_mode hbin) hnil'
    (sep_cast hm' (by
      simp only [Proofs.Forward.fwdEmpFrame, Spec.Collect.collectFlushHdr, sep_emp, sep_assoc]
      ac_rfl))

public theorem eliminate_defragVectors_le :
    Proofs.Eliminate.defragVectorsSpec.Le Spec.Watch.defragVectorsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk, wsort := wsort }
  refine Proofs.Watch.defragVectorsC_le (hp, ()) m Q X
    ⟨(), h, vs, R,
      ⟨⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le⟩,
        ArrLensOk.cons hok.wvec_len (ArrLensOk.cons hok.wstk_len
          (ArrLensOk.cons hok.wsort_len ArrLensOk.nil)), hlay⟩,
      by dsimp [Proofs.Watch.defragVectorsC]; rw [arrSet_watchPush]
         simpa only [Proofs.Eliminate.elimEmpFrame, sep_emp, sep_assoc] using hm,
      fun _ hf => False.elim hf, ?_⟩
  rintro ⟨⟩ h' vs' m' ⟨_, ⟨wlen', rfl⟩, hb', hlen', hlay', h1, hpres⟩ hm'
  dsimp only [Proofs.Watch.defragVectorsC] at hm'; rw [arrSet_watchPush] at hm'
  exact hQ wlen' vs'.watch_vec vs'.watch_stk vs'.wsort m'
    ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hb'.wlen_le,
      hlen' .watch_vec (by decide), hlen' .watch_stk (by decide), hlen' .wsort (by decide)⟩
    hlay' h1 hpres
    (sep_cast hm' (by
      simp only [Proofs.Eliminate.elimEmpFrame, Spec.Watch.defragHdr, sep_emp, sep_assoc]; ac_rfl))

public theorem eliminate_pushWatch_le :
    Proofs.Eliminate.pushWatchSpec.Le Spec.Watch.pushWatchSpec := by
  rintro ⟨hp, lit, p1, p2, p3, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, h1, h2, hm, hQ⟩
  exact forward_pushWatch_le (hp, lit, p1, p2, p3, ()) m Q X
    ⟨h, wvec, wstk, wsort, R, hok, hlay, h1, h2, hm, hQ⟩

public theorem eliminate_deleteBinary_le :
    Proofs.Eliminate.deleteBinarySpec.Le Spec.Watch.deleteBinarySpec := by
  rintro ⟨hp, lit, oth, ⟨⟩⟩ m Q X
    ⟨h, fl, wvec, wstk, R, hmv, hwc, hcv, hwl, hfl, hwv, hws, hlay, hlit, hoth, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with flags := fl, watch_vec := wvec, watch_stk := wstk }
  refine Proofs.Watch.deleteBinaryC_le (hp, lit, oth, ()) m Q X
    ⟨(), h, vs, R, ⟨⟨hmv, hwc, hcv, hwl⟩, by arr_lens_ok, hlay, hlit, hoth⟩,
      by dsimp [Proofs.Watch.deleteBinaryC]; rw [arrSet_deleteBinary]
         simpa only [Proofs.Eliminate.elimEmpFrame, sep_emp, sep_assoc] using hm,
      fun _ hf => False.elim hf, ?_⟩
  rintro ⟨⟩ h' vs' m' ⟨_, ⟨wu', nb', rfl⟩, hlen', hlay', hmode⟩ hm'
  dsimp only [Proofs.Watch.deleteBinaryC] at hm'; rw [arrSet_deleteBinary] at hm'
  exact hQ wu' nb' vs'.flags vs'.watch_vec vs'.watch_stk m'
    (hlen' .flags (by decide)) (hlen' .watch_vec (by decide)) (hlen' .watch_stk (by decide))
    hlay' hmode
    (sep_cast hm' (by
      simp only [Proofs.Eliminate.elimEmpFrame, Spec.Watch.deleteBinaryHdr, sep_emp, sep_assoc]
      ac_rfl))

public theorem eliminate_removeBinaryWatch_le :
    Proofs.Eliminate.removeBinaryWatchSpec.Le Spec.Watch.removeBinaryWatchSpec := by
  rintro ⟨hp, lit, oth, ⟨⟩⟩ m Q X
    ⟨h, wvec, wstk, R, hmv, hwc, hcv, hwl, hwv, hws, hlay, hm, hQ⟩
  let vs : ArrVals := { ArrVals.empty with watch_vec := wvec, watch_stk := wstk }
  refine Proofs.Watch.removeBinaryWatchC_le (hp, lit, oth, ()) m Q X
    ⟨(), h, vs, R, ⟨⟨hmv, hwc, hcv, hwl⟩, by arr_lens_ok, hlay.bounds lit.toNat⟩,
      by dsimp [Proofs.Watch.removeBinaryWatchC]; rw [arrSet_watchBase]
         simpa only [Proofs.Eliminate.elimEmpFrame, sep_emp, sep_assoc] using hm,
      fun _ hf => False.elim hf, ?_⟩
  rintro ⟨⟩ h' vs' m' ⟨_, ⟨wu', rfl⟩, hlen', hlit, hoth, hstk, _, _, hlay', hmode, _⟩ hm'
  dsimp only [Proofs.Watch.removeBinaryWatchC] at hm'; rw [arrSet_watchBase] at hm'
  exact hQ wu' vs'.watch_vec vs'.watch_stk m'
    (hlen' .watch_vec (by decide)) (hlen' .watch_stk (by decide)) (hlay' hlay) hlit hoth hstk hmode
    (sep_cast hm' (by simp only [Proofs.Eliminate.elimEmpFrame, sep_emp, sep_assoc]; ac_rfl))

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
