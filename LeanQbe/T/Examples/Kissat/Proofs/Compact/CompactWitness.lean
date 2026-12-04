/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

/-!
# Witness Reconstruction Helpers for `kissat_compact` (`Proofs.Compact.CompactWitness`)

Small-footprint `ArrVals` / `CoreWitnessInv` clause-database builders and root-level soundness
lemmas (`binClausesCore`, `arenaClausesCore`, `stateClausesCore`, `coreWitnessInv_compact_build`,
`coreWitnessInv_compact_unsat`, `coreWitnessInv_vals_false_entails`), containing `0` `FullMem`
and `0` `Kissat.Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact

/-! ## 1. Clause Extraction & Root-Level Entailment Helpers -/

/-- Extracts binary clauses `[lit, partner]` from slice `[p ..< p + rem)` of `wstk`. -/
@[expose] public def binSliceClauses (wstk : List (BitVec 32)) (lit : Nat) :
    Nat → Nat → List (List Nat)
  | _, 0 => []
  | p, rem + 1 =>
    let w0 := wstk[p]?.getD 0#32
    [lit, (w0 &&& 0x7FFFFFFF#32).toNat] :: binSliceClauses wstk lit (p + 1) rem

/-- All binary watch clauses stored across `0 ..< 2 * h.cur_vars.toNat`. -/
@[expose] public def binClausesCore (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  (List.range (2 * h.cur_vars.toNat)).flatMap fun l =>
    binSliceClauses vs.watch_stk l (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)

/-- All non-garbage arena clauses stored in `vs.arena` up to `h.arena_len.toNat`. -/
@[expose] public def arenaClausesCore (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  (arenaClauseRefs vs.arena h.arena_len.toNat).map fun r => arenaClauseLits vs.arena r

/-- Complete compacted CNF clause list reconstructed from `vs.watch_stk` and `vs.arena`. -/
@[expose] public def stateClausesCore (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  binClausesCore h vs ++ arenaClausesCore h vs

/-- Shrinking `cur_vars` (`cv' ≤ cv`) preserves `WatchStackLayout`. -/
public theorem watchStackLayout_shrink {cv cv' wlen : Nat} {wvec wstk : List (BitVec 32)}
    (hle : cv' ≤ cv) (h : WatchStackLayout cv wlen wvec wstk) :
    WatchStackLayout cv' wlen wvec wstk :=
  ⟨fun l hl => h.bounds l (by omega),
   fun l hl hp => h.pos_off l (by omega) hp,
   fun l1 l2 h1 h2 hn p1 p2 => h.disjoint l1 l2 (by omega) (by omega) hn p1 p2,
   fun l hl idx hi => h.no_sentinel l (by omega) idx hi⟩

/-- At level `0`, any literal with `values[l] = 0xFF` has `l ^^^ 1` on the level-`0` trail, so
`F_cur` entails `[l ^^^ 1]`. -/
public theorem coreWitnessInv_vals_false_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {l : Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hcl : h.cur_level = 0#64)
    (hl : l < 2 * h.cur_vars.toNat) (hf : vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  obtain ⟨i, hi, htr⟩ := (hw.vals_false_iff l hl).mp hf
  have hle0 := hw.lvl_le i hi
  rw [hcl] at hle0
  have hz0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [hz0] at hle0
  have hsound := hw.level0_sound i hi (by omega)
  rwa [htr] at hsound

private theorem entails_clause_of_cnfOfClauses_mem {F : List (List Nat)} {cl : List Nat}
    (hcl : cl ∈ F) : (cnfOfClauses F).EntailsClause (cnfClause cl) := by
  rw [CNF.entails_clause_def]
  intro α hα
  exact (cnf_sat_cnfOfClauses_iff α F).mp hα cl hcl

private theorem unsat_nil_clauses : (cnfOfClauses ([[]] : List (List Nat))).Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro α hα
  have h := (cnf_sat_cnfOfClauses_iff α [[]]).mp hα [] (by simp)
  obtain ⟨_, hm, _⟩ := (clause_sat_cnfClause_iff α []).mp h
  cases hm

private theorem entails_of_unsat {F : CNF Nat} (hu : F.Unsat) (cl : CNF.Clause Nat) :
    F.EntailsClause cl := by
  rw [CNF.entails_clause_def]
  intro α hα
  exact absurd ((CNF.unsat_iff_not_sat.mp hu) α hα) False.elim

private theorem binSliceClauses_props {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk : List (BitVec 32)} {lit p rem : Nat}
    (hlit : lit < 2 * ncv) (h : CompactUnmapBinSliceOk ncv inv F_cur wstk lit p rem) :
    ∀ cl ∈ binSliceClauses wstk lit p rem,
      (∀ x ∈ cl, x / 2 < ncv) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (cl.map (compactUnmapLit inv))) := by
  induction h with
  | empty => intro _ hm; simp [binSliceClauses] at hm
  | @bin p rem w0 hp _ _ hlt hent _ ih =>
    intro cl hmem
    unfold binSliceClauses at hmem
    rw [hp, Option.getD_some] at hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · refine ⟨fun x hx => ?_, by simpa using hent⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · exact ih cl htail

private theorem compactUnmapBinSliceOk_to_watch {ncv alen : Nat} {inv : List (BitVec 32)}
    {F_cur F' : List (List Nat)} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : CompactUnmapBinSliceOk ncv inv F_cur wstk lit p rem)
    (hent : ∀ cl ∈ binSliceClauses wstk lit p rem, (cnfOfClauses F').EntailsClause (cnfClause cl)) :
    WatchSliceOk F' ncv alen ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hfl hne hlt _ _ ih =>
    have hmem0 : [lit, (w0 &&& 0x7FFFFFFF#32).toNat] ∈ binSliceClauses wstk lit p (rem + 1) := by
      unfold binSliceClauses; rw [hp, Option.getD_some]; exact List.mem_cons_self
    exact .bin hp hfl hne hlt (hent _ hmem0)
      (ih fun cl hc => hent cl (by
        unfold binSliceClauses; rw [hp, Option.getD_some]; exact .tail _ hc))

private theorem compactArena_to_arenaInv {ncv alen : Nat} {inv : List (BitVec 32)}
    {F_cur F' : List (List Nat)} {ar : List (BitVec 32)}
    (har : CompactArenaOk ncv inv F_cur alen ar)
    (hent : ∀ r ∈ arenaClauseRefs ar alen,
      (cnfOfClauses F').EntailsClause (cnfClause (arenaClauseLits ar r))) :
    ArenaClausesInv F' ncv alen ar :=
  ⟨har.len_ok, har.refs_wf, fun r hr hsh => absurd (har.no_shrk r hr) hsh,
   fun r hr _ l hl => har.lits_lt r hr l hl, fun r hr _ => hent r hr⟩

/-! ## 2. Post-Compaction `CoreWitnessInv` Builders -/

/-- Builds a full post-compaction `CoreWitnessInv` for `stateClausesCore h vs` from
`CompactUnmapBinsOk` and `CompactArenaOk` at root level (`trail_end = 0`, `cur_level = 0`,
all `values = 0#8`). -/
public theorem coreWitnessInv_compact_build {F0 : CNF Nat} {F_cur : List (List Nat)}
    {old_cv ncv : Nat} {inv : List (BitVec 32)} {h : FullHdr} {vs : ArrVals}
    (hext : ExtUnsatSound F0 old_cv F_cur)
    (hbin : CompactUnmapBinsOk ncv inv F_cur old_cv h.wlen.toNat vs.watch_vec vs.watch_stk)
    (har : CompactArenaOk ncv inv F_cur h.arena_len.toNat vs.arena)
    (hcv : h.cur_vars.toNat = ncv) (hncv_le : ncv ≤ old_cv)
    (hinc : h.inconsistent = 0#64) (hdm : h.dense_mode = 0#64)
    (hte : h.trail_end = 0#64) (hcl : h.cur_level = 0#64)
    (hft0 : (vs.frame_trail[0]?.getD 0#32).toNat = 0)
    (hvals : ∀ l < 2 * ncv, vs.values[l]?.getD 0#8 = 0#8) :
    CoreWitnessInv F0 (stateClausesCore h vs) h vs := by
  let F' := stateClausesCore h vs
  have hte0 : h.trail_end.toNat = 0 := by rw [hte]; rfl
  have hcl0 : h.cur_level.toNat = 0 := by rw [hcl]; rfl
  have hbin_ent : ∀ cl ∈ binClausesCore h vs,
      (∀ x ∈ cl, x / 2 < ncv) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (cl.map (compactUnmapLit inv))) := by
    intro cl hcl_mem
    unfold binClausesCore at hcl_mem
    rw [List.mem_flatMap] at hcl_mem
    obtain ⟨l, hl_rng, hcl_sl⟩ := hcl_mem
    rw [List.mem_range] at hl_rng
    have hl_lt : l < 2 * ncv := hcv ▸ hl_rng
    exact binSliceClauses_props hl_lt (hbin.slices l hl_lt) cl hcl_sl
  have har_ent : ∀ cl ∈ arenaClausesCore h vs,
      (∀ x ∈ cl, x / 2 < ncv) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (cl.map (compactUnmapLit inv))) := by
    intro cl hcl_mem
    unfold arenaClausesCore at hcl_mem
    rw [List.mem_map] at hcl_mem
    obtain ⟨r, hr, rfl⟩ := hcl_mem
    exact ⟨fun x hx => Nat.div_lt_of_lt_mul (har.lits_lt r hr x hx), har.entails r hr⟩
  have hvars_b : VarsBounded h.cur_vars.toNat F' := by
    intro cl hcl_mem l hl
    unfold F' stateClausesCore at hcl_mem
    rcases List.mem_append.mp hcl_mem with hb | ha
    · exact hcv ▸ (hbin_ent cl hb).1 l hl
    · exact hcv ▸ (har_ent cl ha).1 l hl
  have hunsat : (cnfOfClauses F').Unsat → F0.Unsat := by
    intro hu
    apply hext.2
    rw [CNF.unsat_iff_not_sat]
    intro α hα
    apply (CNF.unsat_iff_not_sat.mp hu) (fun v => α (inv[v]?.getD 0#32).toNat)
    rw [cnf_sat_cnfOfClauses_iff]
    intro cl hcl_mem
    have hent_un :
        (cnfOfClauses F_cur).EntailsClause (cnfClause (cl.map (compactUnmapLit inv))) := by
      unfold F' stateClausesCore at hcl_mem
      rcases List.mem_append.mp hcl_mem with hb | ha
      · exact (hbin_ent cl hb).2
      · exact (har_ent cl ha).2
    have hsat_un := CNF.entails_clause_def.mp hent_un α hα
    rw [clause_sat_cnfClause_iff] at hsat_un ⊢
    obtain ⟨l', hl', hev⟩ := hsat_un
    rw [List.mem_map] at hl'
    obtain ⟨l, hl, rfl⟩ := hl'
    refine ⟨l, hl, ?_⟩
    simpa [litVar, litSign, compactUnmapLit_div2, compactUnmapLit_mod2] using hev
  have hwat : ModeWatchesInv F' h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk := by
    simp only [ModeWatchesInv, hdm, ↓reduceIte]
    refine ⟨watchStackLayout_shrink (hcv ▸ hncv_le) hbin.layout, fun l hl => ?_⟩
    have hl' : l < 2 * ncv := hcv ▸ hl
    have hs := compactUnmapBinSliceOk_to_watch (F' := F') (alen := h.arena_len.toNat)
      (ar := vs.arena) (hbin.slices l hl') fun cl hcl_sl => by
      refine entails_clause_of_cnfOfClauses_mem ?_
      change cl ∈ binClausesCore h vs ++ arenaClausesCore h vs
      refine List.mem_append_left _ ?_
      unfold binClausesCore; rw [List.mem_flatMap]; exact ⟨l, List.mem_range.mpr hl, hcl_sl⟩
    exact hcv ▸ hs
  have hfa : ArenaClausesInv F' h.cur_vars.toNat h.arena_len.toNat vs.arena :=
    hcv ▸ compactArena_to_arenaInv har fun r hr =>
      entails_clause_of_cnfOfClauses_mem
        (List.mem_append_right _ (by unfold arenaClausesCore; exact List.mem_map.mpr ⟨r, hr, rfl⟩))
  exact ⟨⟨hvars_b, hunsat⟩, fun hne => absurd hinc hne, hfa, hwat, by omega,
    fun _ hj => by omega, fun _ _ hj => by omega, fun l hl => Or.inl (hvals l (hcv ▸ hl)),
    fun l hl =>
      ⟨(fun h1 => by rw [hvals l (hcv ▸ hl)] at h1; cases h1),
       (fun hex => by obtain ⟨_, hi, _⟩ := hex; omega)⟩,
    fun l hl =>
      ⟨(fun h1 => by rw [hvals l (hcv ▸ hl)] at h1; cases h1),
       (fun hex => by obtain ⟨_, hi, _⟩ := hex; omega)⟩,
    fun _ hj => by omega, fun _ _ _ hj => by omega, fun _ _ hL2 => by omega,
    fun _ hj => by omega, fun _ hj => by omega, fun _ hj => by omega,
    fun L hL => by
      rw [hcl0] at hL
      have hL0 : L = 0 := by omega
      subst hL0; simp [hft0],
    fun L1 L2 h12 hL2 => by
      rw [hcl0] at hL2
      have h1 : L1 = 0 := by omega
      have h2 : L2 = 0 := by omega
      subst h1; subst h2; exact Nat.le_refl _,
    fun L hL1 hL2 _ _ => by omega, fun _ hj => by omega, fun _ hj => by omega,
    fun r hr _ => by
      have hwf := har.refs_wf r hr; have h2 := har.srch_2 r hr
      unfold arenaClauseSize at hwf; omega⟩

/-- Builds a post-compaction `CoreWitnessInv` for `[[]]` when `F0.Unsat` (root empty clause
discovered during `kissat_compact_arena`). -/
public theorem coreWitnessInv_compact_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {old_cv ncv : Nat} {inv : List (BitVec 32)} {h : FullHdr} {vs : ArrVals}
    (hu : F0.Unsat)
    (hbin : CompactUnmapBinsOk ncv inv F_cur old_cv h.wlen.toNat vs.watch_vec vs.watch_stk)
    (har : CompactArenaOk ncv inv F_cur h.arena_len.toNat vs.arena)
    (hcv : h.cur_vars.toNat = ncv) (hncv_le : ncv ≤ old_cv) (hdm : h.dense_mode = 0#64)
    (hte : h.trail_end = 0#64) (hcl : h.cur_level = 0#64)
    (hft0 : (vs.frame_trail[0]?.getD 0#32).toNat = 0)
    (hvals : ∀ l < 2 * ncv, vs.values[l]?.getD 0#8 = 0#8) :
    CoreWitnessInv F0 [[]] h vs := by
  have hte0 : h.trail_end.toNat = 0 := by rw [hte]; rfl
  have hcl0 : h.cur_level.toNat = 0 := by rw [hcl]; rfl
  have hwat : ModeWatchesInv [[]] h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk := by
    simp only [ModeWatchesInv, hdm, ↓reduceIte]
    refine ⟨watchStackLayout_shrink (hcv ▸ hncv_le) hbin.layout, fun l hl => ?_⟩
    exact hcv ▸ compactUnmapBinSliceOk_to_watch (alen := h.arena_len.toNat) (ar := vs.arena)
      (hbin.slices l (hcv ▸ hl)) fun _ _ => entails_of_unsat unsat_nil_clauses _
  have hfa : ArenaClausesInv [[]] h.cur_vars.toNat h.arena_len.toNat vs.arena :=
    hcv ▸ compactArena_to_arenaInv har fun _ _ => entails_of_unsat unsat_nil_clauses _
  exact ⟨⟨fun _ hc => by simp at hc; subst hc; exact fun _ h => by simp at h, fun _ => hu⟩,
    fun _ => unsat_nil_clauses, hfa, hwat, by omega,
    fun _ hj => by omega, fun _ _ hj => by omega, fun l hl => Or.inl (hvals l (hcv ▸ hl)),
    fun l hl =>
      ⟨(fun h1 => by rw [hvals l (hcv ▸ hl)] at h1; cases h1),
       (fun hex => by obtain ⟨_, hi, _⟩ := hex; omega)⟩,
    fun l hl =>
      ⟨(fun h1 => by rw [hvals l (hcv ▸ hl)] at h1; cases h1),
       (fun hex => by obtain ⟨_, hi, _⟩ := hex; omega)⟩,
    fun _ hj => by omega, fun _ _ _ hj => by omega, fun _ _ hL2 => by omega,
    fun _ hj => by omega, fun _ hj => by omega, fun _ hj => by omega,
    fun L hL => by
      rw [hcl0] at hL
      have hL0 : L = 0 := by omega
      subst hL0; simp [hft0],
    fun L1 L2 h12 hL2 => by
      rw [hcl0] at hL2
      have h1 : L1 = 0 := by omega
      have h2 : L2 = 0 := by omega
      subst h1; subst h2; exact Nat.le_refl _,
    fun L hL1 hL2 _ _ => by omega, fun _ hj => by omega, fun _ hj => by omega,
    fun r hr _ => by
      have hwf := har.refs_wf r hr; have h2 := har.srch_2 r hr
      unfold arenaClauseSize at hwf; omega⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact
