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

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
