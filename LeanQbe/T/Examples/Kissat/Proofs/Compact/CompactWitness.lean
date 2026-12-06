/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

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

/-- Surviving level-`0` fixed unit clauses `[l]` for literals with `values[l] = 1#8`. -/
@[expose] public def fixedUnitClausesCore (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  (List.range (2 * h.cur_vars.toNat)).flatMap fun l =>
    if vs.values[l]?.getD 0#8 = 1#8 then [[l]] else []

/-- Complete compacted CNF clause list reconstructed from fixed units, `watch_stk`, and
`arena`. -/
@[expose] public def stateClausesCore (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  fixedUnitClausesCore h vs ++ binClausesCore h vs ++ arenaClausesCore h vs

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
  have h1 := (hw.vals_neg_iff l hl).mp hf
  have hlt1 := xor1_lt_two_mul hl
  have hle0 := hw.vals_lvl_le (l ^^^ 1) hlt1 h1
  rw [hcl] at hle0
  have hz0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [hz0] at hle0
  exact hw.vals_level0_sound (l ^^^ 1) hlt1 h1 (by omega)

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

private theorem two_mul_xor1 (k : Nat) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.testBit_succ]
    rw [Common.nat_xor1_div2, show (2 * k + 1) / 2 = (2 * k) / 2 from by omega]

private theorem two_mul_add1_xor1 (k : Nat) : (2 * k + 1) ^^^ 1 = 2 * k := by
  rw [← two_mul_xor1 k, Common.nat_xor1_xor1]

/-- Builds a full post-compaction `CoreWitnessInv` for `stateClausesCore h vs` from
`CompactUnmapBinsOk`, `CompactArenaOk`, and root-level fixed-unit invariants (`trail_end = 0`,
`cur_level = 0`, all assigned variables at level `0` with `reason = NONE`). -/
public theorem coreWitnessInv_compact_build {F0 : CNF Nat} {F_cur : List (List Nat)}
    {old_cv ncv : Nat} {inv : List (BitVec 32)} {h : FullHdr} {vs : ArrVals}
    (hext : ExtUnsatSound F0 old_cv F_cur)
    (hbin : CompactUnmapBinsOk ncv inv F_cur old_cv h.wlen.toNat vs.watch_vec vs.watch_stk)
    (har : CompactArenaOk ncv inv F_cur h.arena_len.toNat vs.arena)
    (hcv : h.cur_vars.toNat = ncv) (hncv_le : ncv ≤ old_cv)
    (hinc : h.inconsistent = 0#64) (hdm : h.dense_mode = 0#64)
    (hte : h.trail_end = 0#64) (hcl : h.cur_level = 0#64)
    (_hft0 : (vs.frame_trail[0]?.getD 0#32).toNat = 0)
    (hdom : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hneg : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 0xFF#8 ↔ vs.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl0 : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 1#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0)
    (hrsn0 : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 1#8 → vs.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 1#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv l])) :
    CoreWitnessInv F0 (stateClausesCore h vs) h vs := by
  let F' := stateClausesCore h vs
  have hte0 : h.trail_end.toNat = 0 := by rw [hte]; rfl
  have hcl0 : h.cur_level.toNat = 0 := by rw [hcl]; rfl
  have hfix_ent : ∀ cl ∈ fixedUnitClausesCore h vs,
      (∀ x ∈ cl, x / 2 < ncv) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (cl.map (compactUnmapLit inv))) := by
    intro cl hcl_mem
    unfold fixedUnitClausesCore at hcl_mem
    rw [List.mem_flatMap] at hcl_mem
    obtain ⟨l, hl_rng, hcl_eq⟩ := hcl_mem
    rw [List.mem_range] at hl_rng
    have hl_lt : l < 2 * ncv := hcv ▸ hl_rng
    by_cases h1 : vs.values[l]?.getD 0#8 = 1#8
    · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcl_eq
      subst hcl_eq
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; omega
      · simpa using hsound l hl_lt h1
    · simp [h1] at hcl_eq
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
    rcases List.mem_append.mp hcl_mem with hfb | ha
    · rcases List.mem_append.mp hfb with hf | hb
      · exact hcv ▸ (hfix_ent cl hf).1 l hl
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
      rcases List.mem_append.mp hcl_mem with hfb | ha
      · rcases List.mem_append.mp hfb with hf | hb
        · exact (hfix_ent cl hf).2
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
      change cl ∈ fixedUnitClausesCore h vs ++ binClausesCore h vs ++ arenaClausesCore h vs
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      unfold binClausesCore; rw [List.mem_flatMap]; exact ⟨l, List.mem_range.mpr hl, hcl_sl⟩
    exact hcv ▸ hs
  have hfa : ArenaClausesInv F' h.cur_vars.toNat h.arena_len.toNat vs.arena :=
    hcv ▸ compactArena_to_arenaInv har fun r hr =>
      entails_clause_of_cnfOfClauses_mem
        (List.mem_append_right _ (by unfold arenaClausesCore; exact List.mem_map.mpr ⟨r, hr, rfl⟩))
  exact
    { ext_sound := ⟨hvars_b, hunsat⟩
      inconsistent_sound := fun hne => absurd hinc hne
      arena := hfa
      watches := hwat
      cur_level_le := by omega
      trail_lits_lt := fun _ hj => by omega
      trail_vars_nodup := fun _ _ hj => by omega
      vals_domain := fun l hl => hdom l (hcv ▸ hl)
      vals_neg_iff := fun l hl => hneg l (hcv ▸ hl)
      trail_vals_true := fun _ hj => by omega
      vals_pos_on_trail := fun l hl h1 hpos => by
        have := hlvl0 l (hcv ▸ hl) h1
        omega
      vals_lvl_le := fun l hl h1 => by
        rw [hlvl0 l (hcv ▸ hl) h1]
        omega
      dec_earliest := fun _ hj => by omega
      levels_inhabited := fun _ _ hL2 => by omega
      vals_level0_sound := fun l hl h1 _ =>
        entails_clause_of_cnfOfClauses_mem (by
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          unfold fixedUnitClausesCore
          rw [List.mem_flatMap]
          exact ⟨l, List.mem_range.mpr hl, by simp [h1]⟩)
      trail_pos_inv := fun _ hj => by omega
      vals_level0_rsn_none := fun l hl h1 _ => hrsn0 l (hcv ▸ hl) h1
      frame_trail_lt := fun L hL => by
        rw [hcl0] at hL
        have hL0 : L = 0 := by omega
        subst hL0; simp
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        rw [hcl0] at hL2
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1; subst h2; exact Nat.le_refl _
      frame_trail_before_lt := fun L hL1 hL2 _ _ => by omega
      reason_inv := fun _ hj => by omega
      reason_lit_mem := fun _ hj => by omega
      srch_ok := fun r hr _ => by
        have hwf := har.refs_wf r hr; have h2 := har.srch_2 r hr
        unfold arenaClauseSize at hwf; omega }

/-- Builds a post-compaction `CoreWitnessInv` for `[[]]` when `F0.Unsat` (root empty clause
discovered during `kissat_compact_arena`). -/
public theorem coreWitnessInv_compact_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {old_cv ncv : Nat} {inv : List (BitVec 32)} {h : FullHdr} {vs : ArrVals}
    (hu : F0.Unsat)
    (hbin : CompactUnmapBinsOk ncv inv F_cur old_cv h.wlen.toNat vs.watch_vec vs.watch_stk)
    (har : CompactArenaOk ncv inv F_cur h.arena_len.toNat vs.arena)
    (hcv : h.cur_vars.toNat = ncv) (hncv_le : ncv ≤ old_cv) (hdm : h.dense_mode = 0#64)
    (hte : h.trail_end = 0#64) (hcl : h.cur_level = 0#64)
    (_hft0 : (vs.frame_trail[0]?.getD 0#32).toNat = 0)
    (hdom : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hneg : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 0xFF#8 ↔ vs.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl0 : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 1#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0)
    (hrsn0 : ∀ l < 2 * ncv,
      vs.values[l]?.getD 0#8 = 1#8 → vs.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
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
  exact
    { ext_sound := ⟨fun _ hc => by simp at hc; subst hc; exact fun _ h => by simp at h, fun _ => hu⟩
      inconsistent_sound := fun _ => unsat_nil_clauses
      arena := hfa
      watches := hwat
      cur_level_le := by omega
      trail_lits_lt := fun _ hj => by omega
      trail_vars_nodup := fun _ _ hj => by omega
      vals_domain := fun l hl => hdom l (hcv ▸ hl)
      vals_neg_iff := fun l hl => hneg l (hcv ▸ hl)
      trail_vals_true := fun _ hj => by omega
      vals_pos_on_trail := fun l hl h1 _ => by
        have := hlvl0 l (hcv ▸ hl) h1
        omega
      vals_lvl_le := fun l hl h1 => by
        rw [hlvl0 l (hcv ▸ hl) h1]
        omega
      dec_earliest := fun _ hj => by omega
      levels_inhabited := fun _ _ hL2 => by omega
      vals_level0_sound := fun _ _ _ _ => entails_of_unsat unsat_nil_clauses _
      trail_pos_inv := fun _ hj => by omega
      vals_level0_rsn_none := fun l hl h1 _ => hrsn0 l (hcv ▸ hl) h1
      frame_trail_lt := fun L hL => by
        rw [hcl0] at hL
        have hL0 : L = 0 := by omega
        subst hL0; simp
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        rw [hcl0] at hL2
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1; subst h2; exact Nat.le_refl _
      frame_trail_before_lt := fun L hL1 hL2 _ _ => by omega
      reason_inv := fun _ hj => by omega
      reason_lit_mem := fun _ hj => by omega
      srch_ok := fun r hr _ => by
        have hwf := har.refs_wf r hr; have h2 := har.srch_2 r hr
        unfold arenaClauseSize at hwf; omega }

/-- Derives the post-compaction level-`0` `values`/`level`/`reason` invariants needed by
`coreWitnessInv_compact_build` and `coreWitnessInv_compact_unsat` from a root-level pre-state
`CoreWitnessInv` (`h1`) and the `compactVarsSpec` postconditions (`vs5` → `vs6`). -/
public theorem compactVars_witness_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {old_cv ncv : Nat} {h1 : FullHdr} {vs1 vs5 vs6 : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h1 vs1)
    (hcv1 : h1.cur_vars.toNat = old_cv) (hcl1 : h1.cur_level = 0#64)
    (hvals_eq : vs5.values = vs1.values) (hlvl_eq : vs5.level = vs1.level)
    (hinv : ∀ nv < ncv, (vs5.work_stk2[nv]?.getD 0#32).toNat < old_cv)
    (hlvl_post : ∀ nv < ncv,
      let ov := (vs5.work_stk2[nv]?.getD 0#32).toNat
      vs6.level[nv]? = vs5.level[ov]? ∧
      vs6.values[2 * nv]? = vs5.values[2 * ov]? ∧
      (vs6.values[2 * nv + 1]? = vs5.values[2 * ov + 1]? ∨
        (vs5.level[ov]? = some 0#32 ∧ vs5.values[2 * ov]?.getD 0#8 ≠ 0#8 ∧
          vs6.values[2 * nv + 1]? = some (-vs5.values[2 * ov]?.getD 0#8))))
    (hrsn_post : ∀ nv < ncv,
      let ov := (vs5.work_stk2[nv]?.getD 0#32).toNat
      vs5.values[2 * ov]?.getD 0#8 = 0#8 ∨ vs5.level[ov]?.getD 0#32 = 0#32 →
      vs6.reason[nv]? = some 0xFFFFFFFF#32) :
    (∀ l < 2 * ncv,
      vs6.values[l]?.getD 0#8 = 0#8 ∨ vs6.values[l]?.getD 0#8 = 1#8 ∨
      vs6.values[l]?.getD 0#8 = 0xFF#8) ∧
    (∀ l < 2 * ncv,
      vs6.values[l]?.getD 0#8 = 0xFF#8 ↔ vs6.values[l ^^^ 1]?.getD 0#8 = 1#8) ∧
    (∀ l < 2 * ncv,
      vs6.values[l]?.getD 0#8 = 1#8 → (vs6.level[l / 2]?.getD 0#32).toNat = 0) ∧
    (∀ l < 2 * ncv,
      vs6.values[l]?.getD 0#8 = 1#8 → vs6.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
    (∀ l < 2 * ncv,
      vs6.values[l]?.getD 0#8 = 1#8 →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [compactUnmapLit vs5.work_stk2 l])) := by
  have hneg_pair : ∀ nv < ncv,
      let ov := (vs5.work_stk2[nv]?.getD 0#32).toNat
      vs6.values[2 * nv + 1]?.getD 0#8 = vs1.values[2 * ov + 1]?.getD 0#8 := by
    intro nv hnv
    dsimp only
    have hov : (vs5.work_stk2[nv]?.getD 0#32).toNat < old_cv := hinv nv hnv
    rcases (hlvl_post nv hnv).2.2 with hsame | ⟨_, hnz, hflip⟩
    · simp [hsame, hvals_eq]
    · have hfl : vs6.values[2 * nv + 1]?.getD 0#8 =
          -vs1.values[2 * (vs5.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#8 := by
        simp [hflip, hvals_eq]
      rw [hfl]
      have hdom0 := hw.vals_domain (2 * (vs5.work_stk2[nv]?.getD 0#32).toNat) (by omega)
      have hneg0 := hw.vals_neg_iff (2 * (vs5.work_stk2[nv]?.getD 0#32).toNat) (by omega)
      have hneg1 := hw.vals_neg_iff (2 * (vs5.work_stk2[nv]?.getD 0#32).toNat + 1) (by omega)
      rw [two_mul_xor1] at hneg0
      rw [two_mul_add1_xor1] at hneg1
      rcases hdom0 with hz | h1 | hff
      · exfalso; apply hnz; rw [hvals_eq]; exact hz
      · have hrev : vs1.values[2 * (vs5.work_stk2[nv]?.getD 0#32).toNat + 1]?.getD 0#8 = 0xFF#8 :=
          hneg1.mpr h1
        rw [h1, hrev]; rfl
      · have hfwd : vs1.values[2 * (vs5.work_stk2[nv]?.getD 0#32).toNat + 1]?.getD 0#8 = 1#8 :=
          hneg0.mp hff
        rw [hff, hfwd]; rfl
  have hval_lit : ∀ l < 2 * ncv,
      vs6.values[l]?.getD 0#8 = vs1.values[compactUnmapLit vs5.work_stk2 l]?.getD 0#8 := by
    intro l hl
    let nv := l / 2
    have hnv : nv < ncv := by omega
    have hpos : vs6.values[2 * nv]?.getD 0#8 =
        vs1.values[2 * (vs5.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#8 := by
      simp [(hlvl_post nv hnv).2.1, hvals_eq]
    have hneg1 := hneg_pair nv hnv
    unfold compactUnmapLit
    rcases Nat.mod_two_eq_zero_or_one l with hm | hm
    · rw [show l = 2 * nv from by omega, show (2 * nv) / 2 = nv from by omega,
        show (2 * nv) % 2 = 0 from by omega, Nat.add_zero]
      exact hpos
    · rw [show l = 2 * nv + 1 from by omega, show (2 * nv + 1) / 2 = nv from by omega,
        show (2 * nv + 1) % 2 = 1 from by omega]
      exact hneg1
  have hu_lt : ∀ l < 2 * ncv, compactUnmapLit vs5.work_stk2 l < 2 * h1.cur_vars.toNat := by
    intro l hl
    have hov := hinv (l / 2) (by omega)
    unfold compactUnmapLit
    omega
  have hlvl_zero : ∀ l < 2 * ncv,
      vs6.values[l]?.getD 0#8 = 1#8 →
      (vs1.level[(vs5.work_stk2[l / 2]?.getD 0#32).toNat]?.getD 0#32).toNat = 0 := by
    intro l hl h1v
    rw [hval_lit l hl] at h1v
    have hle := hw.vals_lvl_le (compactUnmapLit vs5.work_stk2 l) (hu_lt l hl) h1v
    rw [compactUnmapLit_div2] at hle
    rw [hcl1] at hle
    have hz : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [hval_lit l hl]
    exact hw.vals_domain _ (hu_lt l hl)
  · intro l hl
    have hlt1 : l ^^^ 1 < 2 * ncv := xor1_lt_two_mul hl
    rw [hval_lit l hl, hval_lit (l ^^^ 1) hlt1]
    have hcu : compactUnmapLit vs5.work_stk2 (l ^^^ 1) =
        compactUnmapLit vs5.work_stk2 l ^^^ 1 := by
      let nv := l / 2
      unfold compactUnmapLit
      rw [Common.nat_xor1_div2]
      change 2 * (vs5.work_stk2[nv]?.getD 0#32).toNat + (l ^^^ 1) % 2 =
        (2 * (vs5.work_stk2[nv]?.getD 0#32).toNat + l % 2) ^^^ 1
      rcases Nat.mod_two_eq_zero_or_one l with hm | hm
      · have hxm : (l ^^^ 1) % 2 = 1 := by
          rw [show l = 2 * nv from by omega, two_mul_xor1]; omega
        simp only [hm, hxm, Nat.add_zero, two_mul_xor1]
      · have hxm : (l ^^^ 1) % 2 = 0 := by
          rw [show l = 2 * nv + 1 from by omega, two_mul_add1_xor1]; omega
        simp only [hm, hxm, Nat.add_zero, two_mul_add1_xor1]
    rw [hcu]
    exact hw.vals_neg_iff _ (hu_lt l hl)
  · intro l hl h1v
    have hnv : l / 2 < ncv := by omega
    have h0 := hlvl_zero l hl h1v
    simp [(hlvl_post (l / 2) hnv).1, hlvl_eq, h0]
  · intro l hl h1v
    have hnv : l / 2 < ncv := by omega
    have h0 := hlvl_zero l hl h1v
    have hbv : vs5.level[(vs5.work_stk2[l / 2]?.getD 0#32).toNat]?.getD 0#32 = 0#32 := by
      rw [hlvl_eq]
      exact BitVec.eq_of_toNat_eq (by simpa using h0)
    have hr := hrsn_post (l / 2) hnv (Or.inr hbv)
    simp [hr]
  · intro l hl h1v
    have h0 := hlvl_zero l hl h1v
    rw [hval_lit l hl] at h1v
    have hdiv : compactUnmapLit vs5.work_stk2 l / 2 =
        (vs5.work_stk2[l / 2]?.getD 0#32).toNat :=
      compactUnmapLit_div2 l
    exact hw.vals_level0_sound _ (hu_lt l hl) h1v (by rw [hdiv]; exact h0)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
