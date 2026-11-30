/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Inv
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Legacy `FullMem` ↔ Canonical Array-View Bridges (`Proof.Definition.ShimCommon`)

Provides:
1. Definitional predicate equivalences between `Spec.Definition` and legacy `Proof.Definition.Spec`
   (`k6BufOk_iff`, `fidK6BufOk_iff`, `fidK6MaxV_eq`, `tmkZeroArr_iff`).
2. `FullMem` ⇄ `(Eq (h.At hp) ⋆ array h.scratch_buf scr ⋆ rest)` open/close lemmas for
   `scratch_buf`-only and `(fuel, scratch_buf)` updates (using `Inv` + `LegacyBridgeArrSet`,
   zero witness construction).
3. All `20` `Spec.Le` bridges for the M7 fallback (`9`) and fidelity (`11`) kitten-clone specs,
   so `ShimM7a` / `ShimFa1` / `ShimFa2` reduce each function to a one-line `Spec.Le.mono_wp` call.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec

/-! ## 1. Definitional Predicate Equivalences -/

public theorem k6BufOk_iff (slab : List (BitVec 32)) :
    Spec.Definition.K6BufOk slab ↔ Proof.Definition.Spec.K6BufOk slab :=
  Iff.rfl

public theorem fidK6BufOk_iff (scr : List (BitVec 32)) :
    Spec.Definition.FidK6BufOk scr ↔ Proof.Definition.Spec.FidK6BufOk scr :=
  Iff.rfl

public theorem fidK6MaxV_eq (cap : Nat) :
    Spec.Definition.fidK6MaxV cap = Proof.Definition.Spec.fidK6MaxV cap :=
  rfl

public theorem tmkZeroArr_iff (s : FullState) :
    Spec.Definition.TmkZeroArr s.scratch.tarjan_mark s.core.cur_vars ↔
      Proof.Definition.Spec.TmkZero s :=
  Iff.rfl

/-! ## 2. `FullMem` ⇄ `Eq (h.At c.hdr) ⋆ array scratch_buf ⋆ rest` -/

/-- Remaining arrays + padding of `FullMem c s` after carving out `scratch_buf`. -/
@[expose] public def scrRest (c : FullCfg) (s : FullState) : Mem 64 → Prop :=
  ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ [.scratch_buf])) (toArrVals s) ⋆ c.pad

public theorem fullMem_eq_hdr_scr (c : FullCfg) (s : FullState) :
    FullMem c s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆
        array (t := i32) (toFullHdr c s).scratch_buf s.scratch.scratch_buf ⋆ scrRest c s) := by
  rw [fullMem_carve_arrSet c s [.scratch_buf] (by decide)]
  unfold scrRest
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
  rfl

public theorem toFullHdr_m8ScrSt (c : FullCfg) (s : FullState) (scr' : List (BitVec 32)) :
    toFullHdr c (m8ScrSt s scr') = toFullHdr c s :=
  rfl

public theorem toFullHdr_m8ScrFuelSt (c : FullCfg) (s : FullState) (fuel' : BitVec 64)
    (scr' : List (BitVec 32)) :
    toFullHdr c (m8ScrFuelSt s fuel' scr') = (toFullHdr c s).set_fuel fuel' :=
  rfl

private theorem scrRest_m8ScrSt (c : FullCfg) (s : FullState) (scr' : List (BitVec 32)) :
    scrRest c (m8ScrSt s scr') = scrRest c s := rfl

private theorem scrRest_m8ScrFuelSt (c : FullCfg) (s : FullState) (fuel' : BitVec 64)
    (scr' : List (BitVec 32)) :
    scrRest c (m8ScrFuelSt s fuel' scr') = scrRest c s := rfl

public theorem fullMem_open_scr {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆
      array (t := i32) (toFullHdr c s).scratch_buf s.scratch.scratch_buf ⋆
      (scrRest c s ⋆ R)) m := by
  rw [fullMem_eq_hdr_scr] at hm
  simpa only [sep_assoc] using hm

public theorem fullMem_close_scr {c : FullCfg} {s : FullState} {scr' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((toFullHdr c s).At c.hdr) ⋆
      array (t := i32) (toFullHdr c s).scratch_buf scr' ⋆ (scrRest c s ⋆ R)) m) :
    (FullMem c (m8ScrSt s scr') ⋆ R) m := by
  rw [fullMem_eq_hdr_scr, toFullHdr_m8ScrSt, scrRest_m8ScrSt]
  simpa only [m8ScrSt_buf, sep_assoc] using hm

public theorem fullMem_close_scr_fuel {c : FullCfg} {s : FullState} {fuel' : BitVec 64}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (((toFullHdr c s).set_fuel fuel').At c.hdr) ⋆
      array (t := i32) (toFullHdr c s).scratch_buf scr' ⋆ (scrRest c s ⋆ R)) m) :
    (FullMem c (m8ScrFuelSt s fuel' scr') ⋆ R) m := by
  rw [fullMem_eq_hdr_scr, toFullHdr_m8ScrFuelSt, scrRest_m8ScrFuelSt]
  change (Eq (((toFullHdr c s).set_fuel fuel').At c.hdr) ⋆
    array (t := i32) (toFullHdr c s).scratch_buf scr' ⋆ scrRest c s ⋆ R) m
  simpa only [sep_assoc] using hm

/-! ## 3. M7 Fallback Kitten-Clone `Spec.Le` Bridges (`9` functions, definitional) -/

public theorem watch_fallback_legacy_le :
    fullK6WatchM7Spec.Le defKittenWatchFallbackSpec := fun _ _ _ _ h => h

public theorem assign_fallback_legacy_le :
    fullK6AssignM7Spec.Le defKittenAssignFallbackSpec := fun _ _ _ _ h => h

public theorem mtf_fallback_legacy_le :
    fullK6MtfM7Spec.Le defKittenMtfFallbackSpec := fun _ _ _ _ h => h

public theorem backtrack_fallback_legacy_le :
    fullK6BacktrackM7Spec.Le defKittenBacktrackFallbackSpec := fun _ _ _ _ h => h

public theorem propagate_fallback_legacy_le :
    fullK6PropM7Spec.Le defKittenPropagateFallbackSpec := fun _ _ _ _ h => h

public theorem analyze_clause_fallback_legacy_le :
    fullK6AnaClM7Spec.Le defKittenAnalyzeClauseFallbackSpec := fun _ _ _ _ h => h

public theorem analyze_fallback_legacy_le :
    fullK6AnalyzeM7Spec.Le defKittenAnalyzeFallbackSpec := fun _ _ _ _ h => h

public theorem solve_fallback_legacy_le :
    fullK6SolveM7Spec.Le defKittenSolveFallbackSpec := fun _ _ _ _ h => h

public theorem core_fallback_legacy_le :
    fullK6CoreM7Spec.Le defKittenCoreFallbackSpec := fun _ _ _ _ h => h

/-! ## 4. Fidelity Kitten-Clone `Spec.Le` Bridges (`11` functions) -/

public theorem max_vars_legacy_le :
    fidBveK6MvSpec.Le defKittenMaxVarsSpec := fun _ _ _ _ h => h

public theorem add_ticks_legacy_le :
    fidK6AddTicksSpec.Le defKittenAddTicksSpec := by
  rintro ⟨hp, delta, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hsc, hm, hQ⟩
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R,
    by rw [hlen.scratch_ok.scratch_buf_len]; exact hsc, fullMem_open_scr hm, ?_⟩
  intro tk' m' hm'
  exact hQ tk' m' (fullMem_close_scr hm')

public theorem watch_legacy_le :
    fidK6WatchSpec.Le defKittenWatchSpec := by
  rintro ⟨hp, cid, l0, l1, sz, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, fullMem_open_scr hm, ?_⟩
  intro scr' m' hlen' hpres hm'
  exact hQ scr' m' (hlen'.trans hsl) (fun idx hidx => hpres idx (by omega)) (fullMem_close_scr hm')

public theorem assign_legacy_le :
    fidK6AssignSpec.Le defKittenAssignSpec := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, fullMem_open_scr hm, ?_⟩
  intro scr' m' hlen' hpres hm'
  exact hQ scr' m' (hlen'.trans hsl) (fun idx hidx => hpres idx (by omega)) (fullMem_close_scr hm')

public theorem mtf_legacy_le :
    fidK6MtfSpec.Le defKittenMtfSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, fullMem_open_scr hm, ?_⟩
  intro scr' m' hlen' hpres hm'
  exact hQ scr' m' (hlen'.trans hsl) (fun idx hidx => hpres idx (by omega)) (fullMem_close_scr hm')

public theorem backtrack_legacy_le :
    fidK6BacktrackSpec.Le defKittenBacktrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, fullMem_open_scr hm, ?_⟩
  intro scr' m' hlen' hpres hm'
  exact hQ scr' m' (hlen'.trans hsl) (fun idx hidx => hpres idx (by omega)) (fullMem_close_scr hm')

public theorem propagate_legacy_le :
    fidK6PropSpec.Le defKittenPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, fullMem_open_scr hm, ?_⟩
  intro r scr' m' hok' hlen' h1 h2 h3 h4 h5 h6 hm'
  exact hQ r scr' m' hok' (hlen'.trans hsl) h1 h2 h3 h4 h5 h6 (fullMem_close_scr hm')

public theorem analyze_clause_legacy_le :
    fidK6AnaClSpec.Le defKittenAnalyzeClauseSpec := by
  rintro ⟨hp, cid, skip_v, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, fullMem_open_scr hm, ?_⟩
  intro scr' m' hlen' hpres hm'
  exact hQ scr' m' (hlen'.trans hsl) (fun idx hidx => hpres idx (by omega)) (fullMem_close_scr hm')

public theorem analyze_legacy_le :
    fidK6AnalyzeSpec.Le defKittenAnalyzeSpec := by
  rintro ⟨hp, confl_cid, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, fullMem_open_scr hm, ?_⟩
  intro ok scr' m' hok' hlen' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hm'
  exact hQ ok scr' m' hok' (hlen'.trans hsl) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    (fullMem_close_scr hm')

public theorem solve_legacy_le :
    fidK6SolveSpec.Le defKittenSolveSpec := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hnc, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, hnc, fullMem_open_scr hm, ?_⟩
  intro r scr' fuel' m'
  dsimp only
  intro hok' hlen' h1 h2 h3 h4 h5 hfuel hm'
  exact hQ r scr' fuel' m' hok' (hlen'.trans hsl) h1 h2 h3 h4 h5 hfuel
    (fullMem_close_scr_fuel hm')

public theorem core_legacy_le :
    fidK6CoreSpec.Le defKittenCoreSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok, fullMem_open_scr hm, ?_⟩
  intro scr' m' hlen' hpres hok' hm'
  exact hQ scr' m' (hlen'.trans hsl) (fun idx hidx => hpres idx (by omega)) hok'
    (fullMem_close_scr hm')

/-! ## 5. Stage B Witness-Safe Bridges (`FullDenseInvW` ↔ `DefHdrBounds`/`DefUnitExt`) -/

private theorem ofNat64_toNat_of_lt {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem fullDenseInvW_gu_only {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hi : FullDenseInvW c F0 F_cur s)
    {gu' : List (BitVec 32)} (hgu : gu'.length = 64) :
    FullDenseInvW c F0 F_cur
      { s with scratch := { s.scratch with glue_used := gu' } } :=
  ⟨⟨hi.1.core_ok, { hi.1.scratch_ok with glue_used_len := hgu }⟩,
   hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2⟩

/-- Extract `DefHdrBounds (toFullHdr c s)` from `FullDenseInvW c F0 F_cur s` (projections only). -/
public theorem fullDenseInvW_to_defHdrBounds {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hi : FullDenseInvW c F0 F_cur s) :
    DefHdrBounds (toFullHdr c s) := by
  have hmv : c.max_vars < 2 * Ref.dimacsBound := c.hmaxv
  have hac : c.arena_cap < 2 * Ref.dimacsBound := c.harena
  have hsc : c.scratch_cap < Ref.dimacsBound := c.hscr
  have hcv : s.core.cur_vars ≤ c.max_vars := hi.1.core_ok.cur_vars_le
  have hal : s.core.arena_len ≤ c.arena_cap := hi.1.core_ok.arena_len_le
  have hte : s.core.trail_end ≤ s.core.cur_vars := hi.1.core_ok.trail_end_le
  have hcl0 : s.core.cur_level = 0 := hi.2.2.2.2.2.1
  have hdm : s.core.dense_mode ≠ 0#64 := hi.2.2.2.2.2.2
  have hd : Ref.dimacsBound = 2 ^ 28 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hdm⟩
  · change (BitVec.ofNat 64 c.max_vars).toNat < _; rw [ofNat64_toNat_of_lt (by omega)]; exact hmv
  · change (BitVec.ofNat 64 c.arena_cap).toNat < _; rw [ofNat64_toNat_of_lt (by omega)]; exact hac
  · change (BitVec.ofNat 64 c.scratch_cap).toNat < _; rw [ofNat64_toNat_of_lt (by omega)]; exact hsc
  · change (BitVec.ofNat 64 s.core.cur_vars).toNat ≤ (BitVec.ofNat 64 c.max_vars).toNat
    rw [ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)]; exact hcv
  · change (BitVec.ofNat 64 s.core.arena_len).toNat ≤ (BitVec.ofNat 64 c.arena_cap).toNat
    rw [ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)]; exact hal
  · change (BitVec.ofNat 64 s.core.trail_end).toNat ≤ (BitVec.ofNat 64 s.core.cur_vars).toNat
    rw [ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)]; exact hte
  · change BitVec.ofNat 64 s.core.cur_level = 0#64; rw [hcl0]

/-- Extract `DefArrLensOk` for any subset of `defGatesArrs` from `s.LengthsOk c`. -/
public theorem lengthsOk_to_defArrLensOk {c : FullCfg} {s : FullState}
    (hl : s.LengthsOk c) {as : List ArrayFieldTag} (hsub : as ⊆ defGatesArrs) :
    DefArrLensOk (toFullHdr c s) as (toArrVals s) := by
  have hd : Ref.dimacsBound = 2 ^ 28 := rfl
  have hmv : (toFullHdr c s).max_vars.toNat = c.max_vars :=
    ofNat64_toNat_of_lt (by have := c.hmaxv; omega)
  have hac : (toFullHdr c s).arena_cap.toNat = c.arena_cap :=
    ofNat64_toNat_of_lt (by have := c.harena; omega)
  have hsc : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap :=
    ofNat64_toNat_of_lt (by have := c.hscr; omega)
  intro a ha
  have hmem := hsub ha
  cases a with
  | values =>
    change s.core.vals.length = 2 * (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.core_ok.vals_len
  | lit_mark =>
    change s.core.lit_mark.length = 2 * (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.core_ok.lit_mark_len
  | flags =>
    change s.core.flags.length = (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.core_ok.flags_len
  | level =>
    change s.core.lvl.length = (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.core_ok.lvl_len
  | reason =>
    change s.core.rsns.length = (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.core_ok.rsns_len
  | trail =>
    change s.core.trl.length = (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.core_ok.trl_len
  | trail_pos =>
    change s.core.trail_pos.length = (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.core_ok.trail_pos_len
  | tmp_lits =>
    change s.core.tmp.length = (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.core_ok.tmp_len_arr
  | arena =>
    change s.core.arena.length = (toFullHdr c s).arena_cap.toNat
    rw [hac]; exact hl.core_ok.arena_len_arr
  | phases =>
    change s.scratch.phases.length = (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.scratch_ok.phases_len
  | wsort =>
    change s.scratch.wsort.length = 2 * (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.scratch_ok.wsort_len
  | tarjan_mark =>
    change s.scratch.tarjan_mark.length = 2 * (toFullHdr c s).max_vars.toNat
    rw [hmv]; exact hl.scratch_ok.tarjan_mark_len
  | glue_used => exact hl.scratch_ok.glue_used_len
  | scratch_buf =>
    change s.scratch.scratch_buf.length = (toFullHdr c s).scratch_cap.toNat
    rw [hsc]; exact hl.scratch_ok.scratch_buf_len
  | _ => exact absurd hmem (by decide)

/-- Extract `DefValsOk` from `FullDenseInvW` using projections only (zero witness constructors). -/
public theorem fullDenseInvW_to_defValsOk {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hi : FullDenseInvW c F0 F_cur s) :
    DefValsOk F_cur s.core.cur_vars s.core.trail_end s.core.vals := by
  have hw := hi.2.1
  have hcl0 : s.core.cur_level = 0 := hi.2.2.2.2.2.1
  refine ⟨fun l hl => hw.vals_domain l hl, ?_, ?_, fun l hl h0 =>
    hw.trail_end_lt_of_unassigned hl h0⟩
  · intro l hl h1
    obtain ⟨i, hi_lt, htrl⟩ := (hw.vals_true_iff l hl).mp h1
    have hl0 : (s.core.lvl[(s.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      have := hw.lvl_le i hi_lt; omega
    have hs := hw.level0_sound i hi_lt hl0
    rwa [htrl] at hs
  · intro l hl hf
    exact m6_lvl0_false_entails hw hcl0 hl hf

/-- Extract `DefEntryOk` from `FullDenseInvW` + `FullBveEntryOkW` (projections only). -/
public theorem fullBveEntryOkW_to_defEntryOk {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} {lit : Nat} {w : BitVec 32}
    (hi : FullDenseInvW c F0 F_cur s) (he : FullBveEntryOkW F_cur s lit w) :
    DefEntryOk F_cur s.core.arena s.core.cur_vars lit w := by
  unfold DefEntryOk Spec.Gates.GateEntryOk
  by_cases hbin : (w &&& 0x80000000#32) ≠ 0#32
  · unfold FullBveEntryOkW at he
    rw [ite_eq_left hbin] at he
    rw [ite_eq_left hbin, ite_eq_left hbin]
    exact ⟨he.1, he.2⟩
  · have hzero : (w &&& 0x80000000#32) = 0#32 := Classical.not_not.mp hbin
    obtain ⟨hle, hlits⟩ := m7_p6_entry_large_bounds hi he hzero
    have har_le : s.core.arena_len ≤ s.core.arena.length := by
      have := hi.1.core_ok.arena_len_arr; have := hi.1.core_ok.arena_len_le; omega
    unfold FullBveEntryOkW at he
    rw [ite_eq_right hbin] at he
    rw [ite_eq_right hbin, ite_eq_right hbin]
    exact ⟨⟨by omega, hlits⟩, hi.2.1.arena.entails w.toNat he.1 he.2⟩

/-- Extract `LitMarkClear s.core.lit_mark` from `FullDenseInvW` (projections only). -/
public theorem fullDenseInvW_to_litMarkClear {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hi : FullDenseInvW c F0 F_cur s) :
    Spec.Gates.LitMarkClear s.core.lit_mark := by
  intro l hl
  rw [hi.1.core_ok.lit_mark_len] at hl
  exact hi.2.2.1.2 l hl

/-- Single-step `DefUnitStep` preservation of `FullDenseInvW` using ONLY statement-stable
`Inv` lemmas (zero `FullWitnessInv` constructors; s2345-safe). -/
public theorem defUnitStep_preserves_fullDenseInvW {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {allowLm : Bool} {as : List ArrayFieldTag}
    (hallow_as : allowLm = false → as = defUnitArrs)
    (hallow_g : allowLm = true → as = defGatesArrs)
    {s : FullState} {vs vs' : ArrVals} {h' : FullHdr}
    (hi : FullDenseInvW c F0 F_cur s)
    (hin : ∀ a ∈ as, (toArrVals s) a = vs a)
    (hstep : DefUnitStep F_cur allowLm (toFullHdr c s, vs) (h', vs')) :
    ∃ s' : FullState,
      h' = toFullHdr c s' ∧
      (∀ a ∈ as, (toArrVals s') a = vs' a) ∧
      (∀ a ∉ as, (toArrVals s') a = (toArrVals s) a) ∧
      FullDenseInvW c F0 F_cur s' ∧
      s'.core.cur_vars = s.core.cur_vars ∧ s'.core.arena = s.core.arena ∧
      s'.core.arena_len = s.core.arena_len ∧ s'.core.fuel.toNat ≤ s.core.fuel.toNat := by
  have hd : Ref.dimacsBound = 2 ^ 28 := rfl
  have hmv_eq : (toFullHdr c s).max_vars.toNat = c.max_vars :=
    ofNat64_toNat_of_lt (by have := c.hmaxv; omega)
  have hsc_eq : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap :=
    ofNat64_toNat_of_lt (by have := c.hscr; omega)
  have hcv_eq : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars :=
    ofNat64_toNat_of_lt (by have := hi.1.core_ok.cur_vars_le; have := c.hmaxv; omega)
  have hte_eq : (toFullHdr c s).trail_end.toNat = s.core.trail_end :=
    ofNat64_toNat_of_lt (by
      have := hi.1.core_ok.trail_end_le; have := hi.1.core_ok.cur_vars_le
      have := c.hmaxv; omega)
  have has_unit : defUnitArrs ⊆ as := by
    cases allowLm
    · rw [hallow_as rfl]; exact List.Subset.refl _
    · rw [hallow_g rfl]; exact fun a ha => List.mem_cons_of_mem _ ha
  cases hstep with
  | assignL0 lit flags' phases' unass' unfl' hlit hun hent hfl hph =>
    have hvals_eq : s.core.vals = vs.values := hin .values (has_unit (by decide))
    rw [hcv_eq] at hlit
    rw [← hvals_eq] at hun
    rw [hmv_eq] at hfl hph
    let s' : FullState :=
      { s with
        core :=
          { s.core with
            vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', lvl := s.core.lvl.set (lit.toNat / 2) 0#32
            rsns := s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
            trl := s.core.trl.set s.core.trail_end lit
            trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
            trail_end := s.core.trail_end + 1
            unassigned := unass', unflushed := unfl' }
        scratch := { s.scratch with phases := phases' } }
    have hi' : FullDenseInvW c F0 F_cur s' :=
      (assignLvl0_preserves_denseInvW hi hfl hph hlit hun hent).1
    have hte_inc : BitVec.ofNat 64 (s.core.trail_end + 1) = (toFullHdr c s).trail_end + 1#64 := by
      change BitVec.ofNat 64 (s.core.trail_end + 1) = BitVec.ofNat 64 s.core.trail_end + 1#64
      exact BitVec.ofNat_add _ 1
    have hhdr' :
        (((toFullHdr c s).set_trail_end ((toFullHdr c s).trail_end + 1#64)).set_unassigned
          unass').set_unflushed unfl' = toFullHdr c s' := by
      rw [← hte_inc]; cases s; rfl
    refine ⟨s', hhdr', ?_, ?_, hi', rfl, rfl, rfl, Nat.le_refl _⟩
    · intro a ha
      cases a with
      | values =>
        change (s.core.vals.set _ _).set _ _ = (vs.values.set _ _).set _ _
        rw [hvals_eq]
      | flags => rfl
      | level =>
        have h1 : s.core.lvl = vs.level := hin .level (has_unit (by decide))
        change s.core.lvl.set _ _ = vs.level.set _ _
        rw [h1]
      | reason =>
        have h1 : s.core.rsns = vs.reason := hin .reason (has_unit (by decide))
        change s.core.rsns.set _ _ = vs.reason.set _ _
        rw [h1]
      | trail =>
        have h1 : s.core.trl = vs.trail := hin .trail (has_unit (by decide))
        change s.core.trl.set _ _ = vs.trail.set _ _
        rw [h1, hte_eq]
      | trail_pos =>
        have h1 : s.core.trail_pos = vs.trail_pos := hin .trail_pos (has_unit (by decide))
        change s.core.trail_pos.set _ _ = vs.trail_pos.set _ _
        rw [h1, hte_eq]
      | phases => rfl
      | _ => exact hin _ ha
    · intro a ha
      have hna : a ∉ defUnitArrs := fun h => ha (has_unit h)
      cases a <;> first | exact absurd (by decide) hna | rfl
  | setInconsistent lit hlit hfalse hent =>
    have hvals_eq : s.core.vals = vs.values := hin .values (has_unit (by decide))
    rw [hcv_eq] at hlit
    rw [← hvals_eq] at hfalse
    have huns : (Ref.cnfOfClauses F_cur).Unsat :=
      m6_lvl0_unit_contra_unsat hi.2.1 hi.2.2.2.2.2.1 hlit hfalse hent
    let s' : FullState :=
      { s with core :=
        { s.core with inconsistent := 1#64, confl_type := s.core.confl_type,
                      confl_lit0 := s.core.confl_lit0, confl_lit1 := s.core.confl_lit1,
                      confl_ref := s.core.confl_ref } }
    have hi' : FullDenseInvW c F0 F_cur s' :=
      m6_denseInvW_set_inconsistent hi s.core.confl_type s.core.confl_lit0
        s.core.confl_lit1 s.core.confl_ref huns
    have hhdr' : (toFullHdr c s).set_inconsistent 1#64 = toFullHdr c s' := by cases s; rfl
    exact ⟨s', hhdr', hin, fun _ _ => rfl, hi', rfl, rfl, rfl, Nat.le_refl _⟩
  | workScr fuel' tmp' wsort' tmk' gu' scr' hfuel htmp hwsort htmk hgu hscr =>
    rw [hmv_eq] at htmp hwsort htmk
    rw [hsc_eq] at hscr
    let s1 : FullState :=
      { s with
        core := { s.core with tmp := tmp' }
        scratch := { s.scratch with wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' } }
    let s2 : FullState := { s1 with scratch := { s1.scratch with glue_used := gu' } }
    let s' : FullState := { s2 with core := { s2.core with fuel := fuel' } }
    have hi1 : FullDenseInvW c F0 F_cur s1 := m8_fullDenseInvW_def hi htmp hwsort htmk hscr
    have hi2 : FullDenseInvW c F0 F_cur s2 := fullDenseInvW_gu_only hi1 hgu
    have hi' : FullDenseInvW c F0 F_cur s' := m8_fullDenseInvW_fuel hi2 fuel'
    have hhdr' : (toFullHdr c s).set_fuel fuel' = toFullHdr c s' := by cases s; rfl
    refine ⟨s', hhdr', ?_, ?_, hi', rfl, rfl, rfl, hfuel⟩
    · intro a ha
      cases a with
      | tmp_lits | wsort | tarjan_mark | glue_used | scratch_buf => rfl
      | _ => exact hin _ ha
    · intro a ha
      have hna : a ∉ defUnitArrs := fun h => ha (has_unit h)
      cases a <;> first | exact absurd (by decide) hna | rfl
  | litMarkScr lm' scr' hallow hlm_len hlm_clr hscr =>
    rw [hmv_eq] at hlm_len
    rw [hsc_eq] at hscr
    have hclr : ∀ l < 2 * c.max_vars, lm'[l]?.getD 0#8 = 0#8 :=
      fun l hl => hlm_clr l (by omega)
    let s' : FullState :=
      { s with
        core := { s.core with lit_mark := lm' }
        scratch := { s.scratch with scratch_buf := scr' } }
    have hi' : FullDenseInvW c F0 F_cur s' := m8_fullDenseInvW_lm_scr hi hlm_len hclr hscr
    have hhdr' : toFullHdr c s = toFullHdr c s' := by cases s; rfl
    have has_g : as = defGatesArrs := hallow_g hallow
    refine ⟨s', hhdr', ?_, ?_, hi', rfl, rfl, rfl, Nat.le_refl _⟩
    · intro a ha
      cases a with
      | lit_mark | scratch_buf => rfl
      | _ => exact hin _ ha
    · intro a ha
      rw [has_g] at ha
      cases a <;> first | exact absurd (by decide) ha | rfl

/-- Multi-step `DefUnitExt` induction preserving `FullDenseInvW` (zero witness constructors;
s2345-safe; shared across DM7b, DFc, and DFb). -/
public theorem defUnitExt_preserves_fullDenseInvW {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {allowLm : Bool} {as : List ArrayFieldTag}
    (hallow_as : allowLm = false → as = defUnitArrs)
    (hallow_g : allowLm = true → as = defGatesArrs)
    {s0 : FullState} {h' : FullHdr} {vs' : ArrVals}
    (hi0 : FullDenseInvW c F0 F_cur s0)
    (hext : DefUnitExt F_cur allowLm (toFullHdr c s0, toArrVals s0) (h', vs')) :
    ∃ s' : FullState,
      h' = toFullHdr c s' ∧
      (∀ a ∈ as, (toArrVals s') a = vs' a) ∧
      (∀ a ∉ as, (toArrVals s') a = (toArrVals s0) a) ∧
      FullDenseInvW c F0 F_cur s' ∧
      s'.core.cur_vars = s0.core.cur_vars ∧ s'.core.arena = s0.core.arena ∧
      s'.core.arena_len = s0.core.arena_len ∧ s'.core.fuel.toNat ≤ s0.core.fuel.toNat := by
  suffices ∀ st1 st2, DefUnitExt F_cur allowLm st1 st2 →
      ∀ s1 : FullState,
        st1.1 = toFullHdr c s1 →
        (∀ a ∈ as, (toArrVals s1) a = st1.2 a) →
        FullDenseInvW c F0 F_cur s1 →
        ∃ s2 : FullState,
          st2.1 = toFullHdr c s2 ∧
          (∀ a ∈ as, (toArrVals s2) a = st2.2 a) ∧
          (∀ a ∉ as, (toArrVals s2) a = (toArrVals s1) a) ∧
          FullDenseInvW c F0 F_cur s2 ∧
          s2.core.cur_vars = s1.core.cur_vars ∧ s2.core.arena = s1.core.arena ∧
          s2.core.arena_len = s1.core.arena_len ∧ s2.core.fuel.toNat ≤ s1.core.fuel.toNat from
    this (toFullHdr c s0, toArrVals s0) (h', vs') hext s0 rfl (fun _ _ => rfl) hi0
  intro st1 st2 hrel
  induction hrel with
  | refl =>
    intro s1 hh1 hin1 hi1
    exact ⟨s1, hh1, hin1, fun _ _ => rfl, hi1, rfl, rfl, rfl, Nat.le_refl _⟩
  | @tail st2 st3 _ hstep ih =>
    intro s1 hh1 hin1 hi1
    obtain ⟨s2, hh2, hin2, hout2, hi2, hcv2, har2, hal2, hf2⟩ := ih s1 hh1 hin1 hi1
    rcases st2 with ⟨h2, vs2⟩
    rcases st3 with ⟨h3, vs3⟩
    dsimp only at hh2 hin2
    subst hh2
    obtain ⟨s3, hh3, hin3, hout3, hi3, hcv3, har3, hal3, hf3⟩ :=
      defUnitStep_preserves_fullDenseInvW hallow_as hallow_g hi2 hin2 hstep
    exact ⟨s3, hh3, hin3, fun a ha => (hout3 a ha).trans (hout2 a ha), hi3,
      hcv3.trans hcv2, har3.trans har2, hal3.trans hal2, Nat.le_trans hf3 hf2⟩

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
