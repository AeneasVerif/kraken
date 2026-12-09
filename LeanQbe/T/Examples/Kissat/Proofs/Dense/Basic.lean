/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Header, Array-Length & `ArrSet` Helpers for `Proofs.Dense` (`Proofs.Dense.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Pure `BitVec`/arithmetic helpers now live in `Proofs.Common.BitVec`; arena scanner and
mutation lemmas live in `Proofs.Dense.Arena`; watch-slice lemmas live in `Proofs.Dense.Watch`;
CNF resolution and witness invariant lemmas live in `Proofs.Dense.Witness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Header, Array-Length & `M6ExtW2aRel` Helpers -/

public theorem m6ExtW2aRel_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

public theorem m6ExtW2aRel_trans {e0 e1 e2 : List (BitVec 64)}
    (h01 : M6ExtW2aRel e0 e1) (h12 : M6ExtW2aRel e1 e2) : M6ExtW2aRel e0 e2 :=
  fun hi0 =>
    let ⟨hi1, hp01⟩ := h01 hi0
    let ⟨hi2, hp12⟩ := h12 hi1
    ⟨hi2, fun k h1 h8 => (hp12 k h1 h8).trans (hp01 k h1 h8)⟩

public theorem denseHdrBounds_max_vars_lt32 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.max_vars.toNat < 2 ^ 32 := by
  have hm := hb.max_vars_lt; unfold dimacsBound at hm; omega

public theorem arrLensOk_get {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} (ha : a ∈ as) :
    (vs a).length = expectedArrLen h a :=
  hl a ha

public theorem arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs :=
  fun a ha => (hl a ha).trans (expectedArrLen_congr_hdr hc a).symm

public theorem arrLensOk_mono {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hl : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hl a (hsub ha)

/-! ## 5. `ArrSet` Carving Helpers for `Dense` Footprints -/

public theorem arrSet_carve_denseProp_scan (h : FullHdr) (vs : ArrVals) :
    ArrSet h densePropArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .phases,
          .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) := by
  have h1 := ArrSet.carve (h := h) (as := densePropArrs) (vs := vs)
    [.values, .watch_vec, .watch_stk, .arena] (by decide) densePropArrs_nodup (by decide)
  have hfilt : densePropArrs.filter (· ∉ [.values, .watch_vec, .watch_stk, .arena]) =
      [.flags, .level, .reason, .trail, .trail_pos, .phases,
       .q_prev, .q_next, .q_stamp, .heap, .pos, .score] := by decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_denseProp_trail (h : FullHdr) (vs : ArrVals) :
    ArrSet h densePropArrs vs =
      (array (t := i32) h.trail vs.trail ⋆
        ArrSet h [.values, .flags, .level, .reason, .trail_pos, .watch_vec, .arena,
          .watch_stk, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score] vs) := by
  have h1 := ArrSet.carve (h := h) (as := densePropArrs) (vs := vs)
    [.trail] (by decide) densePropArrs_nodup (by decide)
  have hfilt : densePropArrs.filter (· ∉ [.trail]) =
      [.values, .flags, .level, .reason, .trail_pos, .watch_vec, .arena, .watch_stk, .phases,
       .q_prev, .q_next, .q_stamp, .heap, .pos, .score] := by
    decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_denseUnit_scan (h : FullHdr) (vs : ArrVals) :
    ArrSet h denseUnitArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .phases, .q_prev, .q_next,
          .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best] vs) := by
  have h1 := ArrSet.carve (h := h) (as := denseUnitArrs) (vs := vs)
    [.values, .watch_vec, .watch_stk, .arena] (by decide) denseUnitArrs_nodup (by decide)
  have hfilt : denseUnitArrs.filter (· ∉ [.values, .watch_vec, .watch_stk, .arena]) =
      [.flags, .level, .reason, .trail, .trail_pos, .phases, .q_prev, .q_next,
        .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best] := by decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_denseUnit_trail (h : FullHdr) (vs : ArrVals) :
    ArrSet h denseUnitArrs vs =
      (array (t := i32) h.trail vs.trail ⋆
        ArrSet h [.values, .flags, .level, .reason, .trail_pos, .watch_vec, .arena,
          .watch_stk, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score,
          .frame_trail, .phases_target, .phases_best] vs) := by
  have h1 := ArrSet.carve (h := h) (as := denseUnitArrs) (vs := vs)
    [.trail] (by decide) denseUnitArrs_nodup (by decide)
  have hfilt : denseUnitArrs.filter (· ∉ [.trail]) =
      [.values, .flags, .level, .reason, .trail_pos, .watch_vec, .arena, .watch_stk,
        .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score,
        .frame_trail, .phases_target, .phases_best] := by
    decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_enterDense_scan (h : FullHdr) (vs : ArrVals) :
    ArrSet h enterDenseArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
          .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score, .frame_trail,
          .phases_target, .phases_best, .wsort, .last_learned, .delayed, .scratch_buf,
          .lit_mark, .glue_used] vs) := by
  have h1 := ArrSet.carve (h := h) (as := enterDenseArrs) (vs := vs)
    [.values, .arena] (by decide) enterDenseArrs_nodup (by decide)
  have hfilt : enterDenseArrs.filter (· ∉ [.values, .arena]) =
      [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk,
        .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score, .frame_trail,
        .phases_target, .phases_best, .wsort, .last_learned, .delayed, .scratch_buf,
        .lit_mark, .glue_used] := by decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem arrSet_carve_enterDense_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h enterDenseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec,
          .watch_stk, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score,
          .frame_trail, .phases_target, .phases_best, .wsort, .last_learned, .delayed,
          .scratch_buf, .lit_mark, .glue_used] vs) := by
  have h1 := ArrSet.carve (h := h) (as := enterDenseArrs) (vs := vs)
    [.arena] (by decide) enterDenseArrs_nodup (by decide)
  have hfilt : enterDenseArrs.filter (· ∉ [.arena]) =
      [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec,
        .watch_stk, .phases, .q_prev, .q_next, .q_stamp, .heap, .pos, .score,
        .frame_trail, .phases_target, .phases_best, .wsort, .last_learned, .delayed,
        .scratch_buf, .lit_mark, .glue_used] := by decide
  rw [hfilt] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

end LeanQbe.T.Examples.Kissat.Proofs.Dense
