/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Arena, Split-Watch Large Pairs & Postcondition Helpers (`Proofs.PropSearch.ArenaSplitHelpers`)

Provides:
1. `arena_set_srch_preserves` & `arena_swap_watched_preserves` (maintaining `ArenaClausesInv`,
   `ArenaPermEq`, `arenaLargeSrchOk`, `ArenaVarsNodup`, and watched-literal positions).
2. `watchSliceOk_congr_refs`, `splitWatchesInv_congr_refs`, `arenaWatchLargePairs_append_bin`,
   and `arenaWatchLargePairsOk_update_ar`.
3. `SplitLargePairsOk` invariant and transition lemmas across inner-loop compaction, binary/large
   skips/keeps, delayed/overflow writes, and final watch-list shrinking.
4. `SearchPropPost` assembly helpers (`searchPropPost_noop`, `searchPropPost_entry_oom`).

Zero `Proof.*` imports (`R3`), zero hub imports (`R9`), zero `public section` (`R2`),
`framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Disjoint Clause & Arena `srch`/Swap Helpers -/

private theorem arena_disj_lits_pres {F_cur : List (List Nat)} {cv al cref l : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    (hal_len : al ≤ ar.length)
    (href : cref ∈ arenaClauseRefs ar al) (hl : l ∈ arenaClauseRefs ar al) (hne : l ≠ cref)
    (hlen' : ar'.length = ar.length)
    (hout : ∀ i, i < cref + 1 ∨ cref + 3 + arenaClauseSize ar cref ≤ i → ar'[i]? = ar[i]?) :
    arenaClauseGarb ar' l = arenaClauseGarb ar l ∧
    arenaClauseSize ar' l = arenaClauseSize ar l ∧
    (arenaClauseLits ar' l).Perm (arenaClauseLits ar l) := by
  have hl_wf := ha.refs_wf l hl
  have hwf := ha.refs_wf cref href
  have hlen_l : l + 3 + arenaClauseSize ar l ≤ ar.length := by omega
  have hout_l : ∀ i, l ≤ i → i < l + 3 + arenaClauseSize ar l → ar'[i]? = ar[i]? :=
      fun i hi1 hi2 => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdis := arenaScanRefs_disjoint hl href hlt
      exact hout i (Or.inl (by omega))
    · have hdis := arenaScanRefs_disjoint href hl hgt
      exact hout i (Or.inr (by omega))
  have h0 : ar'[l]? = ar[l]? := hout_l l (Nat.le_refl _) (by omega)
  have hl2 : ar'[l + 2]? = ar[l + 2]? := hout_l (l + 2) (by omega) (by omega)
  have hsz_eq : arenaClauseSize ar' l = arenaClauseSize ar l := by unfold arenaClauseSize; rw [hl2]
  have hlits : arenaClauseLits ar' l = arenaClauseLits ar l := by
    refine List.ext_getElem ?_ ?_
    · rw [arenaClauseLits_length (by rw [hlen', hsz_eq]; exact hlen_l),
        arenaClauseLits_length hlen_l, hsz_eq]
    · intro k hk1 _
      rw [arenaClauseLits_length (by rw [hlen', hsz_eq]; exact hlen_l), hsz_eq] at hk1
      rw [arenaClauseLits_getElem (by rw [hsz_eq]; exact hk1) (by rw [hlen', hsz_eq]; exact hlen_l),
        arenaClauseLits_getElem hk1 hlen_l]
      have hkr := hout_l (l + 3 + k) (by omega) (by omega)
      have h1 := List.getElem?_eq_getElem (by rw [hlen']; omega : l + 3 + k < ar'.length)
      have h2 := List.getElem?_eq_getElem (by omega : l + 3 + k < ar.length)
      rw [h1, h2] at hkr
      exact congrArg BitVec.toNat (Option.some.inj hkr)
  exact ⟨by simp [arenaClauseGarb, arenaHdr, h0], hsz_eq, by rw [hlits]⟩

public theorem arena_set_srch_preserves {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hnd : ArenaVarsNodup al ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cref = false)
    {nsrch : BitVec 32} (hnsrch : 2 ≤ nsrch.toNat ∧ nsrch.toNat < arenaClauseSize ar cref)
    (hal_len : al ≤ ar.length) :
    let ar' := ar.set (cref + 1) nsrch
    ArenaClausesInv F_cur cv al ar' ∧ ArenaPermEq al ar ar' ∧
    arenaLargeSrchOk (arenaClauseRefs ar' al) ar' ∧ ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    (∀ l ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' l = arenaClauseGarb ar l ∧
      arenaClauseSize ar' l = arenaClauseSize ar l ∧
      (arenaClauseLits ar' l).Perm (arenaClauseLits ar l)) := by
  intro ar'
  let _ := hng
  have hwf := ha.refs_wf cref href
  have hlen' : ar'.length = ar.length := List.length_set
  have hout : ∀ i, i < cref + 1 ∨ cref + 3 + arenaClauseSize ar cref ≤ i → ar'[i]? = ar[i]? :=
    fun i hi => by
      by_cases h1 : i = cref + 1
      · omega
      · exact List.getElem?_set_ne (Ne.symm h1)
  have h2 : ar'[cref + 2]? = ar[cref + 2]? := List.getElem?_set_ne (by omega)
  have hcsz' : arenaClauseSize ar' cref = arenaClauseSize ar cref := by
    unfold arenaClauseSize; rw [h2]
  have hlits_eq : arenaClauseLits ar' cref = arenaClauseLits ar cref := by
    refine List.ext_getElem ?_ ?_
    · rw [arenaClauseLits_length (by rw [hlen', hcsz']; omega),
        arenaClauseLits_length (by omega), hcsz']
    · intro k hk1 _
      rw [arenaClauseLits_length (by rw [hlen', hcsz']; omega)] at hk1
      rw [arenaClauseLits_getElem hk1 (by rw [hlen', hcsz']; omega),
        arenaClauseLits_getElem (by rw [← hcsz']; exact hk1) (by omega)]
      simp only [ar', List.getElem_set_ne (by omega : cref + 1 ≠ cref + 3 + k)]
  have ⟨ha', hperm_ar⟩ :=
    modifyClauseBody_preserves_arena hal_len hlen' ha href hout h2 (by rw [hlits_eq])
  have hrefs_eq : arenaClauseRefs ar' al = arenaClauseRefs ar al := hperm_ar.1
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' al) ar' :=
    arenaLargeSrchOk_disj_upd ha href hsrch hrefs_eq
      (fun i _ => List.getElem?_set_ne (by omega))
      (fun _ => by
        have h1 : ar'[cref + 1]? = some nsrch := List.getElem?_set_self (by omega)
        rw [h1, h2]; simpa [arenaClauseSize] using hnsrch)
  have hdisj : ∀ l ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' l = arenaClauseGarb ar l ∧
      arenaClauseSize ar' l = arenaClauseSize ar l ∧
      (arenaClauseLits ar' l).Perm (arenaClauseLits ar l) := fun l hl => by
    by_cases hlc : l = cref
    · subst hlc
      have h0 : ar'[l]? = ar[l]? := List.getElem?_set_ne (by omega)
      have hg : arenaClauseGarb ar' l = arenaClauseGarb ar l := by
        dsimp only [arenaClauseGarb, arenaHdr]; rw [h0]
      exact ⟨hg, hcsz', by rw [hlits_eq]⟩
    · exact arena_disj_lits_pres ha hal_len href hl hlc hlen' hout
  have hnd' : ArenaVarsNodup al ar' := fun l hl hlg => by
    rw [hrefs_eq] at hl
    obtain ⟨hg, _, hpm⟩ := hdisj l hl
    rw [hg] at hlg
    exact (hpm.map (· / 2)).nodup_iff.mpr (hnd l hl hlg)
  exact ⟨ha', hperm_ar, hsrch', hnd', hrefs_eq, hdisj⟩

public theorem arena_set_srch_slots {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar al) (nsrch : BitVec 32) :
    let ar' := ar.set (cref + 1) nsrch
    ∀ r ∈ arenaClauseRefs ar al,
      ar'[r]? = ar[r]? ∧ ar'[r + 3]? = ar[r + 3]? ∧ ar'[r + 4]? = ar[r + 4]? := fun r hr => by
  by_cases hrc : r = cref
  · subst hrc
    exact ⟨List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)⟩
  · have hr_wf := ha.refs_wf r hr
    have hc_wf := ha.refs_wf cref href
    have hdisj : cref + 1 ≠ r ∧ cref + 1 ≠ r + 3 ∧ cref + 1 ≠ r + 4 := by
      rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
      · have hd := arenaScanRefs_disjoint hr href hlt
        omega
      · have hd := arenaScanRefs_disjoint href hr hgt
        omega
    exact ⟨List.getElem?_set_ne hdisj.1, List.getElem?_set_ne hdisj.2.1,
      List.getElem?_set_ne hdisj.2.2⟩

private theorem swap_watched_lits_perm {ar : List (BitVec 32)} {cref : Nat}
    {other not_lit repl : BitVec 32} {ri : Nat}
    (hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length)
    (hsz3 : 3 ≤ arenaClauseSize ar cref)
    (hri : 2 ≤ ri ∧ ri < arenaClauseSize ar cref)
    (hrep : repl = ar[cref + 3 + ri]?.getD 0#32)
    (hpair : ((ar[cref + 3]?.getD 0#32) = not_lit ∧ (ar[cref + 4]?.getD 0#32) = other) ∨
      ((ar[cref + 4]?.getD 0#32) = not_lit ∧ (ar[cref + 3]?.getD 0#32) = other)) :
    let ar' := ((ar.set (cref + 3) other).set (cref + 4) repl).set (cref + 3 + ri) not_lit
    (arenaClauseLits ar' cref).Perm (arenaClauseLits ar cref) := by
  intro ar'
  have h2 : ar'[cref + 2]? = ar[cref + 2]? := by
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hcsz' : arenaClauseSize ar' cref = arenaClauseSize ar cref := by
    unfold arenaClauseSize; rw [h2]
  rcases hpair with ⟨hl0, hl1⟩ | ⟨hl1, hl0⟩
  · have h0eq : not_lit = ar[cref + 3 + 0]'(by omega) :=
      hl0.symm.trans (by rw [List.getElem?_eq_getElem (by omega)]; rfl)
    have h1eq : other = ar[cref + 3 + 1]'(by omega) :=
      hl1.symm.trans (by rw [List.getElem?_eq_getElem (by omega)]; rfl)
    let ar1 := (ar.set (cref + 3) other).set (cref + 4) not_lit
    have ha_eq01 : ar1 =
        (ar.set (cref + 3) (ar[cref + 3 + 1]'(by omega))).set (cref + 3 + 1)
          (ar[cref + 3 + 0]'(by omega)) := by
      dsimp only [ar1]; rw [← h0eq, ← h1eq]
    have hc1 : arenaClauseSize ar1 cref = arenaClauseSize ar cref := by
      unfold arenaClauseSize ar1
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have har1_perm : (arenaClauseLits ar1 cref).Perm (arenaClauseLits ar cref) := by
      have hp1 := swapClauseLits_perm (ar := ar) (p := cref) (sz := arenaClauseSize ar cref)
        (a := 0) (b := 1) (by omega) (by omega) hbd
      simpa only [arenaClauseLits, hc1, Nat.add_zero, ← ha_eq01] using hp1
    have h1v : ar1[cref + 3 + 1]'(by simp [ar1]; omega) = not_lit := by
      have h1q : ar1[cref + 3 + 1]? = some not_lit := by
        dsimp only [ar1]; rw [show cref + 3 + 1 = cref + 4 by omega]
        exact List.getElem?_set_self (by simp; omega)
      exact Option.some.inj ((List.getElem?_eq_getElem (by simp [ar1]; omega)).symm.trans h1q)
    have hrv : ar1[cref + 3 + ri]'(by simp [ar1]; omega) = repl := by
      have hrq : ar1[cref + 3 + ri]? = some repl := by
        dsimp only [ar1]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        rw [hrep, List.getElem?_eq_getElem (by omega)]; rfl
      exact Option.some.inj ((List.getElem?_eq_getElem (by simp [ar1]; omega)).symm.trans hrq)
    have har'_eq : ar' = (ar1.set (cref + 3 + 1) (ar1[cref + 3 + ri]'(by simp [ar1]; omega))).set
        (cref + 3 + ri) (ar1[cref + 3 + 1]'(by simp [ar1]; omega)) := by
      rw [h1v, hrv, show cref + 3 + 1 = cref + 4 by omega]
      dsimp only [ar', ar1]; rw [List.set_set]
    have hbd1 : cref + 3 + arenaClauseSize ar1 cref ≤ ar1.length := by
      simp [ar1, hc1]; exact hbd
    have har'_perm : (arenaClauseLits ar' cref).Perm (arenaClauseLits ar1 cref) := by
      have hp2 := swapClauseLits_perm (ar := ar1) (p := cref) (sz := arenaClauseSize ar1 cref)
        (a := 1) (b := ri) (by omega) (by omega) hbd1
      simpa only [arenaClauseLits, hc1, hcsz', ← har'_eq] using hp2
    exact har'_perm.trans har1_perm
  · have har_self : ar.set (cref + 3) other = ar :=
      list_set_eq_self (by rw [← hl0, List.getElem?_eq_getElem (by omega)]; rfl)
    have h1v : ar[cref + 3 + 1]'(by omega) = not_lit := by
      have h1q : ar[cref + 3 + 1]? = some not_lit := by
        rw [show cref + 3 + 1 = cref + 4 by omega, ← hl1, List.getElem?_eq_getElem (by omega)]; rfl
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h1q)
    have hrv : ar[cref + 3 + ri]'(by omega) = repl := by
      have hrq : ar[cref + 3 + ri]? = some repl := by
        rw [hrep, List.getElem?_eq_getElem (by omega)]; rfl
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hrq)
    have har'_eq : ar' = (ar.set (cref + 3 + 1) (ar[cref + 3 + ri]'(by omega))).set
        (cref + 3 + ri) (ar[cref + 3 + 1]'(by omega)) := by
      simp only [ar', har_self, show cref + 3 + 1 = cref + 4 by omega, h1v, hrv]
    have hp := swapClauseLits_perm (ar := ar) (p := cref) (sz := arenaClauseSize ar cref)
      (a := 1) (b := ri) (by omega) (by omega) hbd
    simpa only [arenaClauseLits, hcsz', ← har'_eq] using hp

public theorem arena_swap_watched_preserves {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hnd : ArenaVarsNodup al ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar al)
    {other not_lit repl : BitVec 32} {ri : Nat}
    (hri : 2 ≤ ri ∧ ri < arenaClauseSize ar cref)
    (hrep : repl = ar[cref + 3 + ri]?.getD 0#32)
    (hpair : ((ar[cref + 3]?.getD 0#32) = not_lit ∧ (ar[cref + 4]?.getD 0#32) = other) ∨
      ((ar[cref + 4]?.getD 0#32) = not_lit ∧ (ar[cref + 3]?.getD 0#32) = other))
    (hal_len : al ≤ ar.length) :
    let ar' := ((ar.set (cref + 3) other).set (cref + 4) repl).set (cref + 3 + ri) not_lit
    ArenaClausesInv F_cur cv al ar' ∧ ArenaPermEq al ar ar' ∧
    arenaLargeSrchOk (arenaClauseRefs ar' al) ar' ∧ ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    (ar'[cref + 3]?.getD 0#32) = other ∧ (ar'[cref + 4]?.getD 0#32) = repl ∧
    (∀ r ∈ arenaClauseRefs ar al, r ≠ cref →
      ar'[r]? = ar[r]? ∧ ar'[r + 3]? = ar[r + 3]? ∧ ar'[r + 4]? = ar[r + 4]?) ∧
    (∀ r ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      (arenaClauseLits ar' r).Perm (arenaClauseLits ar r)) := by
  intro ar'
  have hwf := ha.refs_wf cref href
  have hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length := by omega
  have hlen' : ar'.length = ar.length := by simp [ar']
  have hout : ∀ i, i < cref + 1 ∨ cref + 3 + arenaClauseSize ar cref ≤ i → ar'[i]? = ar[i]? :=
    fun i hi => by
      dsimp only [ar']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
  have h2_exact : ar'[cref + 2]? = ar[cref + 2]? := by
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hperm_c := swap_watched_lits_perm hbd hwf.2.1 hri hrep hpair
  have ⟨ha', hperm_ar⟩ :=
    modifyClauseBody_preserves_arena hal_len hlen' ha href hout h2_exact hperm_c
  have hrefs_eq : arenaClauseRefs ar' al = arenaClauseRefs ar al := hperm_ar.1
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' al) ar' :=
    arenaLargeSrchOk_disj_upd ha href hsrch hrefs_eq
      (fun i _ => by
        dsimp only [ar']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)])
      (fun hng' => by
        have h0 : ar'[cref]? = ar[cref]? := hout cref (Or.inl (by omega))
        have h1 : ar'[cref + 1]? = ar[cref + 1]? := by
          dsimp only [ar']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]
        rw [h0] at hng'
        have hs0 := hsrch cref href hng'
        rw [h1, h2_exact]; exact hs0)
  have hself3 : ar'[cref + 3]?.getD 0#32 = other := by
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]; rfl
  have hself4 : ar'[cref + 4]?.getD 0#32 = repl := by
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]; rfl
  have hother_refs : ∀ r ∈ arenaClauseRefs ar al, r ≠ cref →
      ar'[r]? = ar[r]? ∧ ar'[r + 3]? = ar[r + 3]? ∧ ar'[r + 4]? = ar[r + 4]? := by
    intro r hr hne
    have hrwf := ha.refs_wf r hr
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdis := arenaScanRefs_disjoint hr href hlt
      exact ⟨hout r (Or.inl (by omega)), hout (r + 3) (Or.inl (by omega)),
        hout (r + 4) (Or.inl (by omega))⟩
    · have hdis := arenaScanRefs_disjoint href hr hgt
      exact ⟨hout r (Or.inr (by omega)), hout (r + 3) (Or.inr (by omega)),
        hout (r + 4) (Or.inr (by omega))⟩
  have hdisj : ∀ r ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      (arenaClauseLits ar' r).Perm (arenaClauseLits ar r) := fun r hr => by
    by_cases hrc : r = cref
    · subst hrc
      have h0 := hout r (Or.inl (by omega))
      have hg : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
        dsimp only [arenaClauseGarb, arenaHdr]; rw [h0]
      exact ⟨hg, hperm_c⟩
    · obtain ⟨hg, _, hp⟩ := arena_disj_lits_pres ha hal_len href hr hrc hlen' hout
      exact ⟨hg, hp⟩
  have hnd' : ArenaVarsNodup al ar' := fun r hr hrg => by
    rw [hrefs_eq] at hr
    obtain ⟨hg, hpm⟩ := hdisj r hr
    rw [hg] at hrg
    exact (hpm.map (· / 2)).nodup_iff.mpr (hnd r hr hrg)
  exact ⟨ha', hperm_ar, hsrch', hnd', hrefs_eq, hself3, hself4, hother_refs, hdisj⟩

/-! ## 2. `WatchSliceOk` Ref Congruence & `SplitLargePairsOk` -/

public theorem watchSliceOk_congr_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' wstk : List (BitVec 32)} {lit : Nat}
    (hsub : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al') :
    ∀ {p rem : Nat}, WatchSliceOk F_cur cv al ar wstk lit p rem →
      WatchSliceOk F_cur cv al' ar' wstk lit p rem
  | _, _, .empty => .empty
  | _, _, .bin hp hhi hne hlt hent hrest =>
    .bin hp hhi hne hlt hent (watchSliceOk_congr_refs hsub hrest)
  | _, _, .large hp hp1 h0 hcr href hrest =>
    .large hp hp1 h0 hcr (hsub _ href) (watchSliceOk_congr_refs hsub hrest)

public theorem splitWatchesInv_congr_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar ar' wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat}
    (hsub : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al)
    (hsw : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v) :
    SplitWatchesInv F_cur cv al wl ar' wvec wstk not_lit off q p end_v :=
  ⟨hsw.layout, hsw.off_eq, hsw.sz_eq, hsw.sz_pos, hsw.q_ge, hsw.q_le_p, hsw.p_le_end,
    fun l hl hne => watchSliceOk_congr_refs hsub (hsw.other_slices l hl hne),
    watchSliceOk_congr_refs hsub hsw.kept_slice,
    watchSliceOk_congr_refs hsub hsw.rem_slice⟩

public theorem arenaWatchLargePairs_append_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (hs : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    wstk[p + rem]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 →
    arenaWatchLargePairs wstk p (rem + 1) = arenaWatchLargePairs wstk p rem := by
  induction hs with
  | empty =>
    intro hw0 hfl
    rw [Nat.add_zero] at hw0
    rw [show (1 : Nat) = 0 + 1 from rfl, arenaWatchLargePairs_succ]
    simp [hw0, hfl, arenaWatchLargePairs]
  | @bin p r bw hp hhi _ _ _ _ ih =>
    intro hw0 hfl
    rw [show p + (r + 1) = p + 1 + r by omega] at hw0
    rw [show r + 1 + 1 = (r + 1) + 1 from rfl]
    conv => lhs; rw [arenaWatchLargePairs_succ]
    conv => rhs; rw [arenaWatchLargePairs_succ]
    simp only [hp, Option.getD_some, hhi, ↓reduceIte]
    exact ih hw0 hfl
  | @large p r lw cref hp hp1 hlo _ _ _ ih =>
    intro hw0 hfl
    rw [show p + (r + 2) = p + 2 + r by omega] at hw0
    cases r with
    | zero =>
      rw [Nat.add_zero] at hw0
      rw [show 0 + 2 + 1 = (1 + 1) + 1 by omega, show (0 + 2 : Nat) = 1 + 1 by omega]
      conv => lhs; rw [arenaWatchLargePairs_succ]
      conv => rhs; rw [arenaWatchLargePairs_succ]
      simp only [hp, hp1, Option.getD_some, hlo, ↓reduceIte]
      rw [arenaWatchLargePairs_succ]
      simp [hw0, hfl, arenaWatchLargePairs]
    | succ r' =>
      rw [show r' + 1 + 2 + 1 = (r' + 2) + 1 + 1 by omega,
        show r' + 1 + 2 = (r' + 1) + 1 + 1 by omega]
      conv => lhs; rw [arenaWatchLargePairs_succ]
      conv => rhs; rw [arenaWatchLargePairs_succ]
      simp only [hp, hp1, Option.getD_some, hlo, ↓reduceIte]
      have hl : arenaWatchLargePairs wstk (p + 2) (r' + 2) =
          arenaWatchLargePairs wstk (p + 2) (r' + 1) := by
        exact ih hw0 hfl
      exact congrArg ((lw, cref) :: ·) hl

@[expose] public def SplitLargePairsOk (cv al : Nat) (oom : BitVec 64)
    (ar wstk : List (BitVec 32)) (not_lit off q p end_v : Nat) : Prop :=
  arenaWatchLargePairsOk (arenaClauseRefs ar al) ar oom cv not_lit
    (arenaWatchLargePairs wstk off (q - off) ++ arenaWatchLargePairs wstk p (end_v - p))

public theorem splitLargePairsOk_init {cv al : Nat} {oom : BitVec 64}
    {ar wstk : List (BitVec 32)} {not_lit off end_v : Nat}
    (hok : arenaWatchLargePairsOk (arenaClauseRefs ar al) ar oom cv not_lit
      (arenaWatchLargePairs wstk off (end_v - off))) :
    SplitLargePairsOk cv al oom ar wstk not_lit off off off end_v := by
  simpa [SplitLargePairsOk, Nat.sub_self, arenaWatchLargePairs] using hok

private theorem arenaWatchLargePairsOk_perm {refs : List Nat} {ar : List (BitVec 32)}
    {oom : BitVec 64} {cv lit : Nat} {ps1 ps2 : List (BitVec 32 × BitVec 32)}
    (hp : ps1.Perm ps2) (hok : arenaWatchLargePairsOk refs ar oom cv lit ps1) :
    arenaWatchLargePairsOk refs ar oom cv lit ps2 :=
  ⟨(hp.map (·.2.toNat)).nodup_iff.mp hok.1, fun pr hpr => hok.2 pr (hp.mem_iff.mpr hpr)⟩

private theorem arenaWatchLargePairsOk_tail {refs : List Nat} {ar : List (BitVec 32)}
    {oom : BitVec 64} {cv lit : Nat} {ps1 ps2 : List (BitVec 32 × BitVec 32)}
    {x : BitVec 32 × BitVec 32}
    (hok : arenaWatchLargePairsOk refs ar oom cv lit (ps1 ++ x :: ps2)) :
    arenaWatchLargePairsOk refs ar oom cv lit (ps1 ++ ps2) := by
  have hp : (ps1 ++ x :: ps2).Perm (x :: (ps1 ++ ps2)) := List.perm_middle
  have h1 := arenaWatchLargePairsOk_perm hp hok
  exact ⟨(List.nodup_cons.mp (by simpa using h1.1)).2,
    fun pr hpr => h1.2 pr (List.mem_cons_of_mem _ hpr)⟩

public theorem splitLargePairsOk_step_bin_skip {cv al : Nat} {oom : BitVec 64}
    {ar wstk : List (BitVec 32)} {not_lit off q p end_v : Nat} {w0 : BitVec 32}
    (h : SplitLargePairsOk cv al oom ar wstk not_lit off q p end_v)
    (hp_lt : p < end_v) (hp0 : wstk[p]? = some w0) (hfl : (w0 &&& pwBinFlag) ≠ 0#32) :
    SplitLargePairsOk cv al oom ar wstk not_lit off q (p + 1) end_v := by
  have hrem : arenaWatchLargePairs wstk p (end_v - p) =
      arenaWatchLargePairs wstk (p + 1) (end_v - (p + 1)) := by
    rw [show end_v - p = (end_v - (p + 1)) + 1 by omega, arenaWatchLargePairs_succ]
    simp [hp0, show (w0 &&& 0x80000000#32) ≠ 0#32 from hfl]
  simpa [SplitLargePairsOk, hrem] using h

public theorem splitLargePairsOk_step_bin_keep {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat} {w0 : BitVec 32}
    (hsw : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v)
    (hlp : SplitLargePairsOk cv al 0#64 ar wstk not_lit off q p end_v)
    (hq_le : q ≤ p) (hp_lt : p < end_v) (hp0 : wstk[p]? = some w0)
    (hfl : (w0 &&& pwBinFlag) ≠ 0#32) :
    SplitLargePairsOk cv al 0#64 ar (wstk.set q w0) not_lit off (q + 1) (p + 1) end_v := by
  let wstk' := wstk.set q w0
  have hq_ge := hsw.q_ge
  have hp_len : p < wstk.length := (List.getElem?_eq_some_iff.mp hp0).1
  have hkept_eq : arenaWatchLargePairs wstk' off (q + 1 - off) =
      arenaWatchLargePairs wstk off (q - off) := by
    have hpre : arenaWatchLargePairs wstk' off (q - off) =
        arenaWatchLargePairs wstk off (q - off) :=
      Dense.arenaWatchLargePairs_congr_slice fun j hj => List.getElem?_set_ne (by omega)
    have hslice' : WatchSliceOk F_cur cv al ar wstk' not_lit off (q - off) :=
      Dense.watchSliceOk_relocate (fun j hj => List.getElem?_set_ne (by omega)) hsw.kept_slice
    rw [show q + 1 - off = (q - off) + 1 by omega,
      arenaWatchLargePairs_append_bin hslice'
        (by rw [show off + (q - off) = q by omega]; exact List.getElem?_set_self (by omega)) hfl,
      hpre]
  have hrem_eq : arenaWatchLargePairs wstk' (p + 1) (end_v - (p + 1)) =
      arenaWatchLargePairs wstk (p + 1) (end_v - (p + 1)) :=
    Dense.arenaWatchLargePairs_congr_slice fun j _ => List.getElem?_set_ne (by omega)
  have hrem_step : arenaWatchLargePairs wstk p (end_v - p) =
      arenaWatchLargePairs wstk (p + 1) (end_v - (p + 1)) := by
    rw [show end_v - p = (end_v - (p + 1)) + 1 by omega, arenaWatchLargePairs_succ]
    simp [hp0, show (w0 &&& 0x80000000#32) ≠ 0#32 from hfl]
  dsimp only [SplitLargePairsOk] at hlp ⊢
  rw [hkept_eq, hrem_eq, ← hrem_step]; exact hlp

public theorem splitLargePairsOk_step_large_skip {cv al : Nat} {oom : BitVec 64}
    {ar wstk : List (BitVec 32)} {not_lit off q p end_v : Nat} {w0 cref : BitVec 32}
    (h : SplitLargePairsOk cv al oom ar wstk not_lit off q p end_v)
    (hp_le : p + 2 ≤ end_v) (hp0 : wstk[p]? = some w0) (hp1 : wstk[p + 1]? = some cref)
    (hfl : (w0 &&& pwBinFlag) = 0#32) :
    SplitLargePairsOk cv al oom ar wstk not_lit off q (p + 2) end_v := by
  have hrem : arenaWatchLargePairs wstk p (end_v - p) =
      (w0, cref) :: arenaWatchLargePairs wstk (p + 2) (end_v - (p + 2)) := by
    rw [show end_v - p = (end_v - (p + 2)) + 1 + 1 by omega, arenaWatchLargePairs_succ]
    simp [hp0, hp1, show (w0 &&& 0x80000000#32) = 0#32 from hfl]
  dsimp only [SplitLargePairsOk] at h ⊢
  rw [hrem] at h
  exact arenaWatchLargePairsOk_tail h

public theorem splitLargePairsOk_step_large_keep_lit {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat} {w0 w_new cref : BitVec 32}
    (hsw : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v)
    (hlp : SplitLargePairsOk cv al 0#64 ar wstk not_lit off q p end_v)
    (hq_le : q ≤ p) (hp_le : p + 2 ≤ end_v) (hq_lt : q + 1 < wstk.length)
    (hp0 : wstk[p]? = some w0) (hp1 : wstk[p + 1]? = some cref)
    (hfl0 : (w0 &&& pwBinFlag) = 0#32)
    (hw_lt : w_new.toNat < 2 * cv) (hfl_new : (w_new &&& pwBinFlag) = 0#32) :
    SplitLargePairsOk cv al 0#64 ar ((wstk.set q w_new).set (q + 1) cref)
      not_lit off (q + 2) (p + 2) end_v := by
  let wstk' := (wstk.set q w_new).set (q + 1) cref
  have hq_ge := hsw.q_ge
  have hkept_eq : arenaWatchLargePairs wstk' off (q + 2 - off) =
      arenaWatchLargePairs wstk off (q - off) ++ [(w_new, cref)] := by
    have hpre : arenaWatchLargePairs wstk' off (q - off) =
        arenaWatchLargePairs wstk off (q - off) :=
      Dense.arenaWatchLargePairs_congr_slice fun j hj => by
        dsimp only [wstk']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have hslice' : WatchSliceOk F_cur cv al ar wstk' not_lit off (q - off) :=
      Dense.watchSliceOk_relocate (fun j hj => by
        dsimp only [wstk']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
        hsw.kept_slice
    rw [show q + 2 - off = (q - off) + 2 by omega,
      Dense.arenaWatchLargePairs_append_pair hslice'
        (by rw [show off + (q - off) = q by omega]; dsimp only [wstk']
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)])
        (by rw [show off + (q - off) + 1 = q + 1 by omega]; dsimp only [wstk']
            exact List.getElem?_set_self (by simp; omega))
        hfl_new,
      hpre]
  have hrem_eq : arenaWatchLargePairs wstk' (p + 2) (end_v - (p + 2)) =
      arenaWatchLargePairs wstk (p + 2) (end_v - (p + 2)) :=
    Dense.arenaWatchLargePairs_congr_slice fun j _ => by
      dsimp only [wstk']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hrem_step : arenaWatchLargePairs wstk p (end_v - p) =
      (w0, cref) :: arenaWatchLargePairs wstk (p + 2) (end_v - (p + 2)) := by
    rw [show end_v - p = (end_v - (p + 2)) + 1 + 1 by omega, arenaWatchLargePairs_succ]
    simp [hp0, hp1, show (w0 &&& 0x80000000#32) = 0#32 from hfl0]
  dsimp only [SplitLargePairsOk] at hlp ⊢
  rw [hkept_eq, hrem_eq, List.append_assoc]
  rw [hrem_step] at hlp
  refine ⟨?_, fun pr hpr => ?_⟩
  · have hnd := hlp.1
    simp only [List.map_append, List.map_cons] at hnd ⊢
    exact hnd
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with hpr | rfl | hpr
    · exact hlp.2 pr (List.mem_append_left _ hpr)
    · obtain ⟨_, href, hslot⟩ := hlp.2 (w0, cref) (List.mem_append_right _ (List.mem_cons_self ..))
      exact ⟨hw_lt, href, hslot⟩
    · exact hlp.2 pr (List.mem_append_right _ (List.mem_cons_of_mem _ hpr))

public theorem splitLargePairsOk_step_large_keep {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit off q p end_v : Nat} {w0 cref : BitVec 32}
    (hsw : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q p end_v)
    (hlp : SplitLargePairsOk cv al 0#64 ar wstk not_lit off q p end_v)
    (hq_le : q ≤ p) (hp_le : p + 2 ≤ end_v) (hq_lt : q + 1 < wstk.length)
    (hp0 : wstk[p]? = some w0) (hp1 : wstk[p + 1]? = some cref)
    (hfl : (w0 &&& pwBinFlag) = 0#32) :
    SplitLargePairsOk cv al 0#64 ar ((wstk.set q w0).set (q + 1) cref)
      not_lit off (q + 2) (p + 2) end_v := by
  have hrem_step : arenaWatchLargePairs wstk p (end_v - p) =
      (w0, cref) :: arenaWatchLargePairs wstk (p + 2) (end_v - (p + 2)) := by
    rw [show end_v - p = (end_v - (p + 2)) + 1 + 1 by have := hsw.q_ge; omega,
      arenaWatchLargePairs_succ]
    simp [hp0, hp1, show (w0 &&& 0x80000000#32) = 0#32 from hfl]
  have hw0_lt : w0.toNat < 2 * cv := by
    dsimp only [SplitLargePairsOk] at hlp
    rw [hrem_step] at hlp
    exact (hlp.2 (w0, cref) (List.mem_append_right _ (List.mem_cons_self ..))).1
  exact splitLargePairsOk_step_large_keep_lit hsw hlp hq_le hp_le hq_lt hp0 hp1 hfl hw0_lt hfl

public theorem splitLargePairsOk_finish_compact {cv al : Nat} {oom : BitVec 64}
    {ar wvec' wstk wstk' : List (BitVec 32)} {not_lit off q end_v : Nat}
    (hlp : SplitLargePairsOk cv al oom ar wstk not_lit off q end_v end_v)
    (hoff' : watchOff wvec' not_lit = off) (hsz' : watchSize wvec' not_lit = q - off)
    (hout : ∀ idx, idx < q → wstk'[idx]? = wstk[idx]?) :
    arenaWatchLargePairsOk (arenaClauseRefs ar al) ar oom cv not_lit
      (arenaWatchLargePairs wstk' (watchOff wvec' not_lit) (watchSize wvec' not_lit)) := by
  have hrem : arenaWatchLargePairs wstk end_v (end_v - end_v) = [] := by
    simp [Nat.sub_self, arenaWatchLargePairs]
  dsimp only [SplitLargePairsOk] at hlp
  rw [hrem, List.append_nil] at hlp
  have hcong := Dense.arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := wstk)
    (rem := q - off) (p1 := off) (p2 := off) fun j hj => by
      have hq : off + j < q := by omega
      exact hout (off + j) hq
  rw [hoff', hsz', hcong]; exact hlp

public theorem arenaWatchLargePairsOk_update_ar {refs refs' : List Nat} {ar ar' : List (BitVec 32)}
    {oom : BitVec 64} {cv lit : Nat} {ps : List (BitVec 32 × BitVec 32)}
    (hok : arenaWatchLargePairsOk refs ar oom cv lit ps)
    (hrefs : ∀ r ∈ refs, r ∈ refs')
    (hother : ∀ pr ∈ ps,
      ar'[pr.2.toNat]? = ar[pr.2.toNat]? ∧
      (ar'[pr.2.toNat + 3]?.getD 0#32 = ar[pr.2.toNat + 3]?.getD 0#32) ∧
      (ar'[pr.2.toNat + 4]?.getD 0#32 = ar[pr.2.toNat + 4]?.getD 0#32)) :
    arenaWatchLargePairsOk refs' ar' oom cv lit ps := by
  refine ⟨hok.1, fun pr hpr => ?_⟩
  obtain ⟨hw0, href, hslot⟩ := hok.2 pr hpr
  obtain ⟨h0, h3, h4⟩ := hother pr hpr
  refine ⟨hw0, hrefs _ href, fun hoom hng => ?_⟩
  rw [h0] at hng
  rw [h3, h4]
  exact hslot hoom hng

public theorem splitLargePairsOk_update_ar {cv al : Nat} {oom : BitVec 64}
    {ar ar' wstk : List (BitVec 32)} {not_lit off q p end_v : Nat}
    (hlp : SplitLargePairsOk cv al oom ar wstk not_lit off q p end_v)
    (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al)
    (hother : ∀ pr ∈ arenaWatchLargePairs wstk off (q - off) ++
        arenaWatchLargePairs wstk p (end_v - p),
      ar'[pr.2.toNat]? = ar[pr.2.toNat]? ∧
      ar'[pr.2.toNat + 3]?.getD 0#32 = ar[pr.2.toNat + 3]?.getD 0#32 ∧
      ar'[pr.2.toNat + 4]?.getD 0#32 = ar[pr.2.toNat + 4]?.getD 0#32) :
    SplitLargePairsOk cv al oom ar' wstk not_lit off q p end_v :=
  arenaWatchLargePairsOk_update_ar hlp hrefs hother

public theorem delayedWatchesOk_congr_ar {cv al dlen skip_lit : Nat}
    {ar ar' del : List (BitVec 32)}
    (hd : DelayedWatchesOk cv al ar del dlen skip_lit)
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al) :
    DelayedWatchesOk cv al ar' del dlen skip_lit := fun j hj =>
  let ⟨h1, h2, h3, h4, h5⟩ := hd j hj
  ⟨h1, h2, h3, h4, href _ h5⟩

public theorem delayedWatchesPairsOk_congr_ar {cv al al' idx dlen skip_lit : Nat}
    {ar ar' wvec wstk del : List (BitVec 32)}
    (hd : DelayedWatchesPairsOk cv al ar wvec wstk del idx dlen skip_lit)
    (hslots : ∀ j, idx ≤ j → j < dlen →
      let cr := (del[3 * j + 2]?.getD 0#32).toNat
      ar'[cr]? = ar[cr]? ∧ ar'[cr + 3]? = ar[cr + 3]? ∧ ar'[cr + 4]? = ar[cr + 4]?) :
    DelayedWatchesPairsOk cv al' ar' wvec wstk del idx dlen skip_lit := by
  refine ⟨hd.1, fun j hj0 hj => ?_⟩
  obtain ⟨hw, hne, hnin, hgarb⟩ := hd.2 j hj0 hj
  obtain ⟨h0, h3, h4⟩ := hslots j hj0 hj
  refine ⟨hw, hne, hnin, fun hng => ?_⟩
  have hng0 : arenaClauseGarb ar (del[3 * j + 2]?.getD 0#32).toNat = false := by
    dsimp only [arenaClauseGarb, arenaHdr] at hng ⊢; rwa [h0] at hng
  rcases hgarb hng0 with hs3 | hs4
  · left; rwa [h3]
  · right; rwa [h4]

/-! ## 3. `InnerNoLarge` Step & `SearchPropPost` Assembly Helpers -/

public theorem innerNoLarge_bin_keep {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {not_lit off q p end_v : Nat} {di : BitVec 64} {w0 : BitVec 32}
    (hnl : InnerNoLarge h vs not_lit off q p end_v di)
    (hsw : SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk not_lit off q p end_v)
    (hnot : not_lit < 2 * h.cur_vars.toNat) (hp_lt : p < end_v)
    (hw0 : vs.watch_stk[p]? = some w0) (hbin : (w0 &&& pwBinFlag) ≠ 0#32) :
    InnerNoLarge h (vs.set .watch_stk (vs.watch_stk.set q w0))
      not_lit off (q + 1) (p + 1) end_v di := by
  have hq_ge := hsw.q_ge
  have hqp := hsw.q_le_p
  have hp_end := hsw.p_le_end
  have hkept := hnl.1
  have hrem := hnl.2.1
  have hoth := hnl.2.2.1
  have hdi := hnl.2.2.2
  let wstk' := vs.watch_stk.set q w0
  have hp_len : p < vs.watch_stk.length := (List.getElem?_eq_some_iff.mp hw0).1
  have hpre : arenaWatchLargePairs wstk' off (q - off) =
      arenaWatchLargePairs vs.watch_stk off (q - off) :=
    Dense.arenaWatchLargePairs_congr_slice fun j hj => List.getElem?_set_ne (by omega)
  have hslice' : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk'
      not_lit off (q - off) :=
    Dense.watchSliceOk_relocate (fun j hj => List.getElem?_set_ne (by omega)) hsw.kept_slice
  have hkept' : arenaWatchLargePairs wstk' off (q + 1 - off) = [] := by
    rw [show q + 1 - off = (q - off) + 1 by omega,
      arenaWatchLargePairs_append_bin hslice'
        (by rw [show off + (q - off) = q by omega]; exact List.getElem?_set_self (by omega)) hbin,
      hpre, hkept]
  have hrem_step : arenaWatchLargePairs vs.watch_stk p (end_v - p) =
      arenaWatchLargePairs vs.watch_stk (p + 1) (end_v - (p + 1)) := by
    rw [show end_v - p = (end_v - (p + 1)) + 1 by omega,
      Proofs.Watch.arenaWatchLargePairs_succ]
    simp [hw0, show (w0 &&& 0x80000000#32) ≠ 0#32 from hbin]
  have hrem' : arenaWatchLargePairs wstk' (p + 1) (end_v - (p + 1)) = [] := by
    have hcong : arenaWatchLargePairs wstk' (p + 1) (end_v - (p + 1)) =
        arenaWatchLargePairs vs.watch_stk (p + 1) (end_v - (p + 1)) :=
      Dense.arenaWatchLargePairs_congr_slice fun j _ => List.getElem?_set_ne (by omega)
    rw [hcong, ← hrem_step, hrem]
  refine ⟨hkept', hrem', fun l hl hne => ?_, hdi⟩
  change arenaWatchLargePairs wstk' (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []
  by_cases hpos : watchSize vs.watch_vec l = 0
  · rw [hpos]; rfl
  · have hcong : arenaWatchLargePairs wstk'
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) =
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) := by
      apply Dense.arenaWatchLargePairs_congr_slice
      intro k hk
      apply List.getElem?_set_ne
      have hdis := hsw.layout.disjoint l not_lit hl hnot hne (Nat.pos_of_ne_zero hpos)
        (by rw [hsw.sz_eq]; exact hsw.sz_pos)
      rw [hsw.off_eq, hsw.sz_eq] at hdis
      omega
    rw [hcong]
    exact hoth l hl hne

public theorem searchPropPost_noop {canFlush isBeyond : Bool} {ignore_ref : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals}
    (hm6 : M6Geom hp ext) (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hge : h.trail_end.toNat ≤ h.propagated.toNat)
    (hno_flush : canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.unflushed = 0#64 ∨ h.probing ≠ 0#64) :
    SearchPropPost canFlush isBeyond ignore_ref F0 F_cur hp h h ext ext vs vs 0#64 := by
  have heq : h.propagated = h.trail_end := by
    have := hb.dense.propagated_le; exact BitVec.eq_of_toNat_eq (by omega)
  refine
    { m6 := hm6
      ext_step := M6ExtStep.refl h ext
      hdr := PropSearchHdrPres.refl h
      bounds := hb
      lens := hl
      unowned _ _ := rfl
      glue_used_23_eq := rfl
      core := hw
      watch_ok := hwat
      nodup := hnd
      arena_perm := arenaPermEq_refl h.arena_len.toNat vs.arena
      values_pres _ _ _ := rfl
      level_pres_vals _ _ _ := rfl
      trail_ext _ := propTrailExt_refl h vs
      rsns_pres _ := propTrailRsnsPres_refl h vs
      delayed_zero _ := rfl
      fuel_le := Nat.le_refl _
      ret_cases := by cases isBeyond <;> simp
      confl_beyond _ := ⟨rfl, rfl, rfl, rfl⟩
      on_0 _ :=
        ⟨heq, fun _ =>
          ⟨fun ⟨hcf, hcl, hpr⟩ =>
            have hun0 : h.unflushed = 0#64 := by
              rcases hno_flush with h1 | h2 | h3 | h4
              · exact absurd hcf (by simp [h1])
              · exact absurd hcl h2
              · exact h3
              · exact absurd hpr h4
            ⟨hun0, Or.inr ⟨rfl, propTrailExt_refl h vs, propTrailRsnsPres_refl h vs⟩⟩,
           fun _ => rfl⟩,
         id, fun hlt => by rw [heq] at hlt; exact absurd hlt (Nat.lt_irrefl _)⟩
      on_1 _ hr := by simp at hr
      on_2 hr := by simp at hr
      noop := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
      noop_flush := fun hcf hcl hpr _ hun => by
        rcases hno_flush with h1 | h2 | h3 | h4
        · exact absurd hcf (by simp [h1])
        · exact absurd hcl h2
        · exact absurd h3 hun
        · exact absurd hpr h4
      no_large_pres := fun hnol l hl => hnol l hl
      on_2_trail := fun hr => by simp at hr }

public theorem searchPropPost_noop_flush {ignore_ref : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals}
    (hm6 : M6Geom hp ext) (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hge : h.trail_end.toNat ≤ h.propagated.toNat)
    (hcl0 : h.cur_level = 0#64) (hun : h.unflushed ≠ 0#64) (hpr0 : h.probing = 0#64) :
    let h' :=
      (((((h.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64).set_confl_ref
        0xFFFFFFFF#64).set_confl_type 0#64)
    SearchPropPost true false ignore_ref F0 F_cur hp h h' ext ext vs vs 0#64 := by
  intro h'
  have hcfg : h.CfgEq h' := rfl
  have hpres : PropSearchHdrPres h h' := ⟨by cases h; rfl⟩
  have hb' : PropSearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := hb.dense.max_vars_lt
          arena_cap_lt := hb.dense.arena_cap_lt
          wcap_lt := hb.dense.wcap_lt
          cur_vars_le := hb.dense.cur_vars_le
          arena_len_le := hb.dense.arena_len_le
          wlen_le := hb.dense.wlen_le
          trail_end_le := by
            change (0#64 : BitVec 64).toNat ≤ h.cur_vars.toNat
            exact Nat.zero_le _
          propagated_le := Nat.le_refl _ }
      delayed_cap_lt := hb.delayed_cap_lt }
  have hl' : ArrLensOk h' propSearchArrs vs := arrLensOk_congr_hdr hcfg hl
  have hwat' : DenseWatchLargeOk h' vs := fun hdm l hl_lt =>
    hwat (by change h.dense_mode = 0#64 at hdm; exact hdm) l hl_lt
  have hno_c : ∀ hcf : Bool, hcf = false ∨ h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64 →
      hcf = true → False := by
    intro hcf hcond ht
    rcases hcond with hf | hc | hp0
    · exact absurd ht (by simp [hf])
    · exact absurd hcl0 hc
    · exact absurd hpr0 hp0
  refine
    { m6 := hm6
      ext_step := M6ExtStep.refl h ext
      hdr := hpres
      bounds := hb'
      lens := hl'
      unowned _ _ := rfl
      glue_used_23_eq := rfl
      core := coreWitnessInv_flush_trail_zero hw hcl0
      watch_ok := hwat'
      nodup := hnd
      arena_perm := arenaPermEq_refl h.arena_len.toNat vs.arena
      values_pres _ _ _ := rfl
      level_pres_vals _ _ _ := rfl
      trail_ext hcond := absurd rfl (fun hc => hno_c true hcond hc)
      rsns_pres hcond := absurd rfl (fun hc => hno_c true hcond hc)
      delayed_zero _ := rfl
      fuel_le := Nat.le_refl _
      ret_cases := by simp
      confl_beyond h := by cases h
      on_0 := fun _ =>
        ⟨rfl, fun _ =>
          ⟨fun _ => ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩, fun hneg => absurd ⟨rfl, hcl0, hpr0⟩ hneg⟩,
         id, fun hlt => absurd hlt (Nat.not_lt_of_ge hge)⟩
      on_1 _ hr := by simp at hr
      on_2 hr := by simp at hr
      noop _ hcond := by
        rcases hcond with h1 | h2 | h3 | h4
        · cases h1
        · exact absurd hcl0 h2
        · exact absurd h3 hun
        · exact absurd hpr0 h4
      noop_flush _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
      no_large_pres hnol l hl_lt := hnol l hl_lt
      on_2_trail hr := by simp at hr }

public theorem searchPropPost_entry_oom {canFlush isBeyond : Bool} {ignore_ref : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals}
    (hm6 : M6Geom hp ext) (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlt : h.propagated.toNat < h.trail_end.toNat) (hoom : h.oom ≠ 0#64) :
    SearchPropPost canFlush isBeyond ignore_ref F0 F_cur hp h h ext ext vs vs 2#64 :=
  { m6 := hm6
    ext_step := M6ExtStep.refl h ext
    hdr := PropSearchHdrPres.refl h
    bounds := hb
    lens := hl
    unowned _ _ := rfl
    glue_used_23_eq := rfl
    core := hw
    watch_ok := hwat
    nodup := hnd
    arena_perm := arenaPermEq_refl h.arena_len.toNat vs.arena
    values_pres _ _ _ := rfl
    level_pres_vals _ _ _ := rfl
    trail_ext _ := propTrailExt_refl h vs
    rsns_pres _ := propTrailRsnsPres_refl h vs
    delayed_zero _ := rfl
    fuel_le := Nat.le_refl _
    ret_cases := by cases isBeyond <;> simp
    confl_beyond _ := ⟨rfl, rfl, rfl, rfl⟩
    on_0 hr := by simp at hr
    on_1 _ hr := by simp at hr
    on_2 _ := Or.inl hoom
    noop heq := by rw [heq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    noop_flush _ _ _ heq := by rw [heq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    no_large_pres hnol l hl := hnol l hl
    on_2_trail _ := ⟨propTrailExt_refl h vs, propTrailRsnsPres_refl h vs⟩ }

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch