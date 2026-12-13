/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectFlushHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. `SweepReasonMapInv` Transitions & Witness Extraction -/
private theorem coreWitnessInv_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h' : FullHdr} {vs0 vs' : ArrVals}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hcv : h'.cur_vars = h0.cur_vars) (hte : h'.trail_end = h0.trail_end)
    (hcl : h'.cur_level = h0.cur_level) (hinc : h'.inconsistent = h0.inconsistent)
    (hv : vs'.values = vs0.values) (hlv : vs'.level = vs0.level)
    (htr : vs'.trail = vs0.trail) (htp : vs'.trail_pos = vs0.trail_pos)
    (hft : vs'.frame_trail = vs0.frame_trail)
    (ha' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena)
    (hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hdec : ∀ i j, i < h0.trail_end.toNat → j < h0.trail_end.toNat →
      (vs0.level[(vs0.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (vs0.level[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
      0 < (vs0.level[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
        vs'.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      j ≤ i)
    (hlv0 : ∀ l < 2 * h0.cur_vars.toNat, vs0.values[l]?.getD 0#8 = 1#8 →
      (vs0.level[l / 2]?.getD 0#32).toNat = 0 →
      vs'.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hrinv : ∀ idx < h0.trail_end.toNat,
      let p := (vs0.trail[idx]?.getD 0#32).toNat
      let rsn := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h0.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs0.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs0.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs0.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs0.level[ot / 2]?.getD 0#32).toNat ≤ (vs0.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
        arenaClauseGarb vs'.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs'.arena rsn.toNat,
          q = p ∨
          ((vs0.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs0.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs0.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs0.level[q / 2]?.getD 0#32).toNat ≤ (vs0.level[p / 2]?.getD 0#32).toNat)
    (hrmem : ∀ idx < h0.trail_end.toNat,
      let p := (vs0.trail[idx]?.getD 0#32).toNat
      let rsn := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs'.arena rsn.toNat) : CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := by rw [hcv]; exact hw0.ext_sound
    inconsistent_sound := fun hi => hw0.inconsistent_sound (hinc ▸ hi)
    arena := ha', srch_ok := hsrch', watches := hwat'
    cur_level_le := by rw [hcl, hte]; exact hw0.cur_level_le
    trail_lits_lt := fun i hi => by rw [htr, hcv]; exact hw0.trail_lits_lt i (hte ▸ hi)
    trail_vars_nodup := fun i j hi hj => by
      rw [htr]; exact hw0.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
    vals_domain := fun l hl => by rw [hv]; exact hw0.vals_domain l (hcv ▸ hl)
    vals_neg_iff := fun l hl => by rw [hv]; exact hw0.vals_neg_iff l (hcv ▸ hl)
    trail_vals_true := fun i hi => by rw [hv, htr]; exact hw0.trail_vals_true i (hte ▸ hi)
    vals_pos_on_trail := fun l hl hv1 hp0 => by
      obtain ⟨i, hi, hti⟩ := hw0.vals_pos_on_trail l (hcv ▸ hl) (hv ▸ hv1) (hlv ▸ hp0)
      exact ⟨i, hte.symm ▸ hi, htr.symm ▸ hti⟩
    vals_lvl_le := fun l hl hv1 => by
      rw [hlv, hcl]; exact hw0.vals_lvl_le l (hcv ▸ hl) (hv ▸ hv1)
    dec_earliest := fun i j hi hj hlv_eq hd => by
      rw [hlv, htr] at hlv_eq hd; exact hdec i j (hte ▸ hi) (hte ▸ hj) hlv_eq hd
    levels_inhabited := fun L h1 h2 => by
      rw [hte, hlv, htr]; exact hw0.levels_inhabited L h1 (hcl ▸ h2)
    vals_level0_sound := fun l hl hv1 hz =>
      hw0.vals_level0_sound l (hcv ▸ hl) (hv ▸ hv1) (hlv ▸ hz)
    trail_pos_inv := fun i hi => by rw [htp, htr]; exact hw0.trail_pos_inv i (hte ▸ hi)
    vals_level0_rsn_none := fun l hl hv1 hz => hlv0 l (hcv ▸ hl) (hv ▸ hv1) (hlv ▸ hz)
    frame_trail_lt := fun L hL => by rw [hft, hte]; exact hw0.frame_trail_lt L (hcl ▸ hL)
    frame_trail_mono := fun L1 L2 h1 h2 => by
      rw [hft]; exact hw0.frame_trail_mono L1 L2 h1 (hcl ▸ h2)
    frame_trail_before_lt := fun L h1 h2 i hi => by
      rw [hlv, htr]; exact hw0.frame_trail_before_lt L h1 (hcl ▸ h2) i (hft ▸ hi)
    reason_inv := fun idx hidx hne => by
      rw [htr] at hne; rw [htr, hv, hcv, hlv]; exact hrinv idx (hte ▸ hidx) hne
    reason_lit_mem := fun idx hidx hne hlg => by
      rw [htr] at hne hlg ⊢; exact hrmem idx (hte ▸ hidx) hne hlg }

public theorem SweepReasonMapInv.toCoreWitnessInvLt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {keep dst : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (ha' : ArenaClausesInv F_cur hL.cur_vars.toNat dst vsL.arena)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs vsL.arena dst) vsL.arena)
    (hdk : 0 < keep → hL.dense_mode = 0#64)
    (hlay : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hlt : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk keep F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hkeep : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < keep →
      r ∈ arenaClauseRefs vsL.arena dst)
    (hvals : vsL.values = vs0.values) (hlvl : vsL.level = vs0.level)
    (htrl : vsL.trail = vs0.trail) (htp : vsL.trail_pos = vs0.trail_pos)
    (hte : hL.trail_end = h0.trail_end) (hcl : hL.cur_level = h0.cur_level)
    (hcv : hL.cur_vars = h0.cur_vars) (hft : vsL.frame_trail = vs0.frame_trail)
    (hinc : hL.inconsistent = h0.inconsistent)
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h0.arena_len.toNat dst
      vs0.trail vs0.reason vs0.arena vsL.reason vsL.arena vs0.level vs0.values)
    (hdst_lt : dst < 2 ^ 64) :
    CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL := by
  have hdst_eq : (BitVec.ofNat 64 dst).toNat = dst := Nat.mod_eq_of_lt hdst_lt
  have hwat : ModeWatchesInv F_cur hL.cur_vars.toNat dst hL.wlen.toNat hL.dense_mode
      vsL.arena vsL.watch_vec vsL.watch_stk :=
    modeWatchesInv_of_watchSliceLtOk hdk hlt hlay hkeep
  have hmap_lt : ∀ idx (hidx : idx < h0.trail_end.toNat),
      let r0 := vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      ¬ (r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32) →
      r0.toNat < h0.arena_len.toNat ∧
      (let r := vsL.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
       if (r &&& 0x80000000#32) ≠ 0#32 then
         r ≠ 0xFFFFFFFF#32 ∧ (r &&& 0x7FFFFFFF#32).toNat < 2 * h0.cur_vars.toNat ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs0.trail[idx]?.getD 0#32).toNat,
           (r &&& 0x7FFFFFFF#32).toNat]) ∧
         (((vs0.level[(r &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat = 0 ∧
             vs0.values[(r &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 = 0xFF#8) ∨
           ∃ k < idx, (vs0.trail[k]?.getD 0#32).toNat = (r &&& 0x7FFFFFFF#32).toNat ^^^ 1 ∧
             (vs0.level[(r &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat ≤
               (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
       else r.toNat < dst ∧ r.toNat < 0x80000000 ∧ r ≠ 0xFFFFFFFF#32 ∧
         (r &&& 0x80000000#32) = 0#32 ∧ r.toNat ∈ arenaClauseRefs vsL.arena dst ∧
         arenaClauseGarb vsL.arena r.toNat = false ∧
         (∀ q ∈ arenaClauseLits vsL.arena r.toNat, q ∈ arenaClauseLits vs0.arena r0.toNat) ∧
         (vs0.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits vsL.arena r.toNat) :=
      fun idx hidx hc1 => by
    have hne : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        0xFFFFFFFF#32 := fun h => hc1 (Or.inl h)
    have hlg := Classical.byContradiction fun h => hc1 (Or.inr h)
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h => h hlg)] at hri
    have hlt' : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
        h0.arena_len.toNat := by have := (hw0.arena.refs_wf _ hri.1).1; omega
    have hm := hrm.map idx hidx; dsimp only at hm
    rw [ite_eq_right hc1, ite_eq_left hlt'] at hm
    exact ⟨hlt', hm⟩
  have hal_eq : (hL.set_arena_len (BitVec.ofNat 64 dst)).arena_len.toNat = dst := by
    cases hL; exact hdst_eq
  exact coreWitnessInv_upd hw0 (by cases hL; exact hcv) (by cases hL; exact hte)
    (by cases hL; exact hcl) (by cases hL; exact hinc) hvals hlvl htrl htp hft
    (by cases hL; exact hdst_eq.symm ▸ ha')
    (by cases hL; exact hdst_eq.symm ▸ hsrch)
    (by cases hL; exact hdst_eq.symm ▸ hwat)
    (fun i j hi hj hlv hdec => by
      have hr0_ff : vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 := by
        by_cases hc1 : vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
            0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · have hm := hrm.map j hj; dsimp only at hm; rw [ite_eq_left hc1] at hm
          exact hm.symm.trans hdec.2
        · have hm := (hmap_lt j hj hc1).2
          by_cases hbin : (vsL.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
          · rw [ite_eq_left hbin] at hm; exact absurd hdec.2 hm.1
          · rw [ite_eq_right hbin] at hm; exact absurd hdec.2 hm.2.2.1
      exact hw0.dec_earliest i j hi hj hlv ⟨hdec.1, hr0_ff⟩)
    (fun l hl hv hz => hrm.ff_pres (l / 2) (by omega) (hw0.vals_level0_rsn_none l hl hv hz))
    (fun idx hidx hne => by
      rw [hal_eq]
      by_cases hc1 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · have hm := hrm.map idx hidx; dsimp only at hm; rw [ite_eq_left hc1] at hm
        rw [hm] at hne ⊢
        rcases hc1 with hff | hhi
        · exact absurd hff hne
        · simpa [hhi] using hw0.reason_inv idx hidx hne
      · have hm := (hmap_lt idx hidx hc1).2
        by_cases hbin : (vsL.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at hm ⊢; exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩
        · rw [ite_eq_right hbin] at hm ⊢
          have hri := hw0.reason_inv idx hidx (fun h => hc1 (Or.inl h))
          rw [ite_eq_right (fun h => hc1 (Or.inr h))] at hri
          exact ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1, fun q hq => hri.2.2 q (hm.2.2.2.2.2.2.1 q hq)⟩)
    (fun idx hidx hne hlg => by
      by_cases hc1 : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 ∨ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · have hm := hrm.map idx hidx; dsimp only at hm; rw [ite_eq_left hc1] at hm
        rw [hm] at hne hlg; rcases hc1 with hff | hhi; exact absurd hff hne; exact absurd hlg hhi
      · have hm := (hmap_lt idx hidx hc1).2
        rw [ite_eq_right (fun h => h hlg)] at hm; exact hm.2.2.2.2.2.2.2)

public theorem SweepReasonMapInv.bin_fold {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {rsnsL arL rsns' : List (BitVec 32)} {start src nsrc dst : Nat}
    {l0 l1 : BitVec 32}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vs0.arena src = false)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hsrc_lt8 : src < 0x80000000) (hstart_src : start ≤ src) (hdst_src : dst ≤ src)
    (hrmk : ∀ idx < h0.trail_end.toNat,
      let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs0.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vs0.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vs0.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hl0_lt : l0.toNat < 2 * h0.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h0.cur_vars.toNat)
    (hcv_lt : h0.cur_vars.toNat < 2 ^ 30) (hrsL_len : h0.cur_vars.toNat ≤ rsnsL.length)
    (hsub01 : List.Sublist [l0.toNat, l1.toNat] (arenaClauseLits vs0.arena src))
    (hdrop : ∀ l ∈ arenaClauseLits vs0.arena src, l = l0.toNat ∨ l = l1.toNat ∨
      (l < 2 * h0.cur_vars.toNat ∧ (vs0.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs0.values[l]?.getD 0#8 = 0xFF#8))
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hrsns_eq : rsns' =
      (if (vs0.arena[src]?.getD 0#32 &&& 0x00200000#32) = 0#32 then rsnsL
       else if l0.toNat / 2 < h0.cur_vars.toNat ∧
           (rsnsL[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src then
         rsnsL.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
       else if l1.toNat / 2 < h0.cur_vars.toNat ∧
           (rsnsL[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src then
         rsnsL.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
       else rsnsL))
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values) :
    SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nsrc dst
      vs0.trail vs0.reason vs0.arena rsns' arL vs0.level vs0.values := by
  have hvar_ne : l0.toNat / 2 ≠ l1.toNat / 2 := by
    have hnd_sub := (hsub01.map (· / 2)).nodup (hnd0 src hsrc_ref hng_src)
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.nodup_nil] at hnd_sub
    exact hnd_sub.1
  have hb_src := (arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf src hsrc_ref).1).1
  have hff_notsrc : ∀ v < h0.cur_vars.toNat,
      vs0.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      (rsnsL[v]?.getD 0xFFFFFFFF#32).toNat ≠ src := fun v hv hff => by
    rw [hrm.ff_pres v hv hff]
    have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
  have hrs_same : ∀ v, (rsnsL[v]?.getD 0xFFFFFFFF#32).toNat ≠ src →
      rsns'[v]?.getD 0xFFFFFFFF#32 = rsnsL[v]?.getD 0xFFFFFFFF#32 := fun v hne => by
    rw [hrsns_eq]
    split
    · rfl
    · split
      · rename_i hc; rw [List.getElem?_set_ne (fun he => hne (by rw [← he]; exact hc.2))]
      · split
        · rename_i hc; rw [List.getElem?_set_ne (fun he => hne (by rw [← he]; exact hc.2))]
        · rfl
  refine ⟨fun idx hidx => ?_, fun v hv hff => (hrs_same v (hff_notsrc v hv hff)).trans
    (hrm.ff_pres v hv hff)⟩
  have h := hrm.map idx hidx; dsimp only at h ⊢
  let p := (vs0.trail[idx]?.getD 0#32).toNat
  let v := p / 2
  let r0 := vs0.reason[v]?.getD 0xFFFFFFFF#32
  have hv_lt : v < h0.cur_vars.toNat := by have := hw0.trail_lits_lt idx hidx; omega
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at h ⊢
  split at h
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    have hns : (rsnsL[v]?.getD 0xFFFFFFFF#32).toNat ≠ src := by
      dsimp only [r0, v, p] at h hc1 ⊢; rw [h]; rcases hc1 with hff | hhi
      · rw [hff]; have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
      · intro he; apply hhi; exact (bv32_lt_highbit_iff _).mp (by omega)
    rw [hrs_same v hns]; exact h
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    have hne : r0 ≠ 0xFFFFFFFF#32 := fun he => hc1 (Or.inl he)
    have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
      Classical.byContradiction fun h0 => hc1 (Or.inr h0)
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
    dsimp only [r0, v, p] at hc1 hne hlg h ⊢
    by_cases hlt : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32).toNat < src
    · rw [ite_eq_left hlt] at h
      have hlt_n : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat < nsrc := by rw [hnsrc]; omega
      rw [ite_eq_left hlt_n]
      have hns : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠
          src := by
        by_cases hbin : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) ≠ 0#32
        · intro he; apply hbin; exact (bv32_lt_highbit_iff _).mp (by omega)
        · rw [ite_eq_right hbin] at h; omega
      rw [hrs_same _ hns]; exact h
    · rw [ite_eq_right hlt] at h
      by_cases hreq : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat = src
      · have hlt_n : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat < nsrc := by rw [hnsrc, hreq]; omega
        rw [ite_eq_left hlt_n]
        have hlv : 0 < (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
          Classical.byContradiction fun h0_n => by
            have hz : (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 :=
              by omega
            exact hne (hw0.level0_rsn_none idx hidx hz)
        have hmk := hrmk idx hidx hlv hlg (by omega)
        have hm_ar : (vs0.arena[src]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 := by
          change (arenaHdr vs0.arena src &&& 0x00200000#32) ≠ 0#32; rw [← hreq]; exact hmk
        have hmem_p : (vs0.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits vs0.arena src := by
          rw [← hreq]; exact hw0.reason_lit_mem idx hidx hne hlg
        have hp_01 : (vs0.trail[idx]?.getD 0#32).toNat = l0.toNat ∨
            (vs0.trail[idx]?.getD 0#32).toNat = l1.toNat := by
          rcases hdrop _ hmem_p with h0p | h1p | ⟨_, hlv0, _⟩
          · exact Or.inl h0p
          · exact Or.inr h1p
          · exact absurd hlv0 (by omega)
        have hL_src : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat =
            src := by rw [h, hreq]
        have hfold_props : ∀ (b : BitVec 32), b.toNat < 2 * h0.cur_vars.toNat →
            b.toNat ∈ arenaClauseLits vs0.arena src →
            b.toNat / 2 ≠ (vs0.trail[idx]?.getD 0#32).toNat / 2 →
            let rv := (b &&& 0x7FFFFFFF#32) ||| 0x80000000#32
            (rv &&& 0x80000000#32) ≠ 0#32 ∧ rv ≠ 0xFFFFFFFF#32 ∧
            (rv &&& 0x7FFFFFFF#32).toNat = b.toNat ∧
            (((vs0.level[b.toNat / 2]?.getD 0#32).toNat = 0 ∧
                vs0.values[b.toNat]?.getD 0#8 = 0xFF#8) ∨
              ∃ k < idx, (vs0.trail[k]?.getD 0#32).toNat = b.toNat ^^^ 1 ∧
                (vs0.level[b.toNat / 2]?.getD 0#32).toNat ≤
                  (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) := by
          intro b hb_lt hb_mem hbv
          have hb_31 : b.toNat < 2 ^ 31 := by omega
          have h1 : (((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := by
            rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
              show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl,
              show (0x80000000#32 &&& 0x80000000#32 : BitVec 32) = 0x80000000#32 from rfl,
              BitVec.and_zero, BitVec.zero_or]
            decide
          have h3_bv : ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32 = b := by
            rw [BitVec.and_or_distrib_right,
              show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl,
              BitVec.or_zero, BitVec.and_assoc,
              show (0x7FFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0x7FFFFFFF#32 from rfl]
            refine BitVec.eq_of_toNat_eq ?_
            rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb_31]
          have h3 : (((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat =
              b.toNat := congrArg BitVec.toNat h3_bv
          have h2 : ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 := fun hf => by
            have h4 := congrArg (fun x => (x &&& 0x7FFFFFFF#32).toNat) hf
            rw [h3, show (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl] at h4
            omega
          have hri' := hri; rw [hreq] at hri'
          rcases hri'.2.2 b.toNat hb_mem with hbp | h4a | h4b
          · exact absurd (by rw [hbp]) hbv
          · exact ⟨h1, h2, h3, Or.inl ⟨h4a.1, h4a.2⟩⟩
          · exact ⟨h1, h2, h3, Or.inr h4b⟩
        rcases hp_01 with hp0 | hp1
        · have hv0 : (vs0.trail[idx]?.getD 0#32).toNat / 2 = l0.toNat / 2 := by rw [← hp0]
          have hrs'_v : rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
            rw [hrsns_eq, ite_eq_right hm_ar, ite_eq_left ⟨by omega, by rw [← hv0]; exact hL_src⟩]
            rw [hv0, List.getElem?_set_self (by omega), Option.getD_some]
          rw [hrs'_v]
          have hfp := hfold_props l1 hl1_lt (hsub01.mem (by simp)) (by rw [hv0]; exact hvar_ne.symm)
          rw [ite_eq_left hfp.1]
          exact ⟨hfp.2.1, by rw [hfp.2.2.1]; exact hl1_lt,
            by rw [hfp.2.2.1, hp0]; exact hent,
            by rw [hfp.2.2.1]; exact hfp.2.2.2⟩
        · have hv1 : (vs0.trail[idx]?.getD 0#32).toNat / 2 = l1.toNat / 2 := by rw [← hp1]
          have hl0_not_src : (rsnsL[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src := by
            intro hl0_src
            have hri' := hri; rw [hreq] at hri'
            rcases hri'.2.2 l0.toNat (hsub01.mem (by simp)) with h0p | ⟨hl0_z, hl0_f⟩ |
                ⟨k, hk, hkeq, _⟩
            · exact hvar_ne (by rw [h0p, ← hp1])
            · have hl0_t : vs0.values[l0.toNat ^^^ 1]?.getD 0#8 = 1#8 :=
                (hw0.vals_neg_iff l0.toNat hl0_lt).mp hl0_f
              have hxd := nat_xor1_div2 l0.toNat
              have hl0_ff := hw0.vals_level0_rsn_none (l0.toNat ^^^ 1) (by omega) hl0_t
                (by rw [hxd]; exact hl0_z)
              rw [hxd] at hl0_ff
              exact hff_notsrc (l0.toNat / 2) (by omega) hl0_ff hl0_src
            · have hk_lt : k < h0.trail_end.toNat := by omega
              have hvk : (vs0.trail[k]?.getD 0#32).toNat / 2 = l0.toNat / 2 := by
                rw [hkeq, nat_xor1_div2]
              have hm_k := hrm.map k hk_lt; dsimp only at hm_k; rw [hvk] at hm_k
              let rk := vs0.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32
              by_cases hck : rk = 0xFFFFFFFF#32 ∨ (rk &&& 0x80000000#32) ≠ 0#32
              · rw [ite_eq_left hck] at hm_k
                dsimp only [rk] at hck hm_k; rw [hm_k] at hl0_src
                rcases hck with hff | hhi
                · rw [hff] at hl0_src
                  have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
                · exact hhi ((bv32_lt_highbit_iff _).mp (by omega))
              · rw [ite_eq_right hck] at hm_k
                dsimp only [rk] at hck hm_k
                by_cases hltk : (vs0.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat < src
                · rw [ite_eq_left hltk] at hm_k
                  by_cases hbin : (rsnsL[l0.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
                  · exact hbin ((bv32_lt_highbit_iff _).mp (by omega))
                  · rw [ite_eq_right hbin] at hm_k; omega
                · rw [ite_eq_right hltk] at hm_k
                  have hrk_s : vs0.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src :=
                    BitVec.eq_of_toNat_eq (by rw [← hm_k, hl0_src, bv32_ofNat_toNat (by omega)])
                  have hr0_s : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
                      0xFFFFFFFF#32 = BitVec.ofNat 32 src := BitVec.eq_of_toNat_eq (by
                    rw [hreq, bv32_ofNat_toNat (by omega)])
                  have heq_ki := coreWitnessInv_reason_unique hw0 hk_lt hidx hsrc_lt8
                    (by rw [hvk]; exact hrk_s) hr0_s
                  omega
          have hrs'_v : rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
            rw [hrsns_eq, ite_eq_right hm_ar, ite_eq_right (fun h0 => hl0_not_src h0.2),
              ite_eq_left ⟨by omega, by rw [← hv1]; exact hL_src⟩]
            rw [hv1, List.getElem?_set_self (by omega), Option.getD_some]
          rw [hrs'_v]
          have hfp := hfold_props l0 hl0_lt (hsub01.mem (by simp)) (by rw [hv1]; exact hvar_ne)
          rw [ite_eq_left hfp.1]
          exact ⟨hfp.2.1, by rw [hfp.2.2.1]; exact hl0_lt,
            by rw [hfp.2.2.1, hp1]; exact sc_entails_swap2 hent,
            by rw [hfp.2.2.1]; exact hfp.2.2.2⟩
      · have hdisj := arenaScanRefs_disjoint hsrc_ref hri.1 (by omega)
        have hb_r0 := (arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf _ hri.1).1).1
        rw [ite_eq_right (by omega : ¬ (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat < nsrc)]
        rw [hrs_same _ (by rw [h]; exact hreq)]; exact h

public theorem SweepReasonMapInv.keep_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {rsnsL arL ar' rsns' : List (BitVec 32)}
    {src nsrc dst new_sz : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hdst_le_src : dst ≤ src) (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values)
    (hdrop : ∀ l ∈ arenaClauseLits vs0.arena src,
      l ∈ arenaClauseLits ar' dst ∨
      (l < 2 * h0.cur_vars.toNat ∧ (vs0.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs0.values[l]?.getD 0#8 = 0xFF#8))
    (happend :
      arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs arL dst ++ [dst] ∧
      (∀ r ∈ arenaClauseRefs arL dst,
        arenaClauseGarb ar' r = arenaClauseGarb arL r ∧
        arenaClauseLits ar' r = arenaClauseLits arL r) ∧
      arenaClauseGarb ar' dst = false ∧
      List.Sublist (arenaClauseLits ar' dst) (arenaClauseLits vs0.arena src))
    (hrsns_other : ∀ idx < h0.trail_end.toNat,
      vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src →
      rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsns_ff : ∀ v < h0.cur_vars.toNat,
      rsnsL[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      rsns'[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hrsns_src : ∀ idx < h0.trail_end.toNat,
      vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src →
      rsns'[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 dst) :
    SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nsrc (dst + 3 + new_sz)
      vs0.trail vs0.reason vs0.arena rsns' ar' vs0.level vs0.values := by
  refine ⟨fun idx hidx => ?_, fun v hv hff => hrsns_ff v hv (hrm.ff_pres v hv hff)⟩
  have h := hrm.map idx hidx; dsimp only at h ⊢
  have ho := hrsns_other idx hidx
  have hs := hrsns_src idx hidx
  generalize hr0_def : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r0
    at h ho hs ⊢
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h ⊢
    have hne_s : r0 ≠ BitVec.ofNat 32 src := fun heq => by
      rcases hc1 with hff | hhi
      · rw [hff] at heq; have := congrArg BitVec.toNat heq
        rw [bv32_ofNat_toNat (by omega)] at this; simp at this; omega
      · rw [heq] at hhi
        exact hhi ((bv32_lt_highbit_iff _).mp (by rw [bv32_ofNat_toNat (by omega)]; exact hsrc_lt8))
    rw [ho hne_s]; exact h
  · rw [ite_eq_right hc1] at h ⊢
    have hne : r0 ≠ 0xFFFFFFFF#32 := fun he => hc1 (Or.inl he)
    have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
      Classical.byContradiction fun h0 => hc1 (Or.inr h0)
    have hri := hw0.reason_inv idx hidx (by rwa [hr0_def])
    rw [ite_eq_right (fun h0 => h0 (by rwa [hr0_def])), hr0_def] at hri
    have hb := arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf src hsrc_ref).1
    by_cases hlt_src : r0.toNat < src
    · rw [ite_eq_left hlt_src] at h
      rw [ite_eq_left (by rw [hnsrc]; omega : r0.toNat < nsrc)]
      have hne_s : r0 ≠ BitVec.ofNat 32 src := fun heq => by
        have := congrArg BitVec.toNat heq; rw [bv32_ofNat_toNat (by omega)] at this; omega
      rw [ho hne_s]
      by_cases hbin : (rsnsL[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin] at h ⊢; exact h
      · rw [ite_eq_right hbin] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
        obtain ⟨hrefs', hhold', _, _⟩ := happend
        exact ⟨by omega, h2, h3, h4, by rw [hrefs', List.mem_append]; exact Or.inl h5,
          (hhold' _ h5).1.trans h6, fun q hq => h7 q ((hhold' _ h5).2 ▸ hq),
          (hhold' _ h5).2 ▸ h8⟩
    · by_cases hreq : r0.toNat = src
      · have hr_bv : r0 = BitVec.ofNat 32 src :=
          BitVec.eq_of_toNat_eq (by rw [hreq, bv32_ofNat_toNat (by omega)])
        rw [ite_eq_left (by rw [hnsrc, hreq]; omega : r0.toNat < nsrc), hs hr_bv]
        have hdst_bv : (BitVec.ofNat 32 dst).toNat = dst := bv32_ofNat_toNat (by omega)
        have hdst_lt8 : (BitVec.ofNat 32 dst &&& 0x80000000#32) = 0#32 :=
          (bv32_lt_highbit_iff _).mp (by rw [hdst_bv]; omega)
        rw [ite_eq_right (fun h0 => h0 hdst_lt8)]
        have hdst_ne : BitVec.ofNat 32 dst ≠ 0xFFFFFFFF#32 := fun he => by
          have := congrArg BitVec.toNat he; rw [hdst_bv] at this; simp at this; omega
        obtain ⟨hrefs', _, hng_d, hsub_d⟩ := happend
        have hmem_p : (vs0.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits vs0.arena src := by
          have hm := hw0.reason_lit_mem idx hidx (by rwa [hr0_def]) (by rwa [hr0_def])
          rwa [hr0_def, hreq] at hm
        have hmem_dst : (vs0.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits ar' dst := by
          rcases hdrop _ hmem_p with hkeep | ⟨_, _, hff⟩
          · exact hkeep
          · have htr := hw0.trail_vals_true idx hidx; rw [htr] at hff; cases hff
        exact ⟨by omega, by omega, hdst_ne, hdst_lt8,
          by rw [hdst_bv, hrefs', List.mem_append, List.mem_singleton]; exact Or.inr rfl,
          by rw [hdst_bv]; exact hng_d,
          fun q hq => by rw [hdst_bv] at hq; rw [hreq]; exact hsub_d.mem hq,
          by rw [hdst_bv]; exact hmem_dst⟩
      · have hdisj := arenaScanRefs_disjoint hsrc_ref hri.1 (by omega)
        rw [ite_eq_right hlt_src] at h; rw [ite_eq_right (by rw [hnsrc]; omega)]
        have hne_s : r0 ≠ BitVec.ofNat 32 src := fun heq => hreq (by
          have := congrArg BitVec.toNat heq; rwa [bv32_ofNat_toNat (by omega)] at this)
        rw [ho hne_s]; exact h

public theorem SweepReasonMapInv.skip {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {rsnsL arL : List (BitVec 32)} {src nsrc dst : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hskip : arenaClauseGarb vs0.arena src = true ∨ arenaClauseSize vs0.arena src < 3 ∨
      h0.arena_len.toNat < src + 3 + arenaClauseSize vs0.arena src)
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values) :
    SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nsrc dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values := by
  refine ⟨fun idx hidx => ?_, hrm.ff_pres⟩
  have h := hrm.map idx hidx; dsimp only at h ⊢
  let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
  let r0 := vs0.reason[v]?.getD 0xFFFFFFFF#32
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at h ⊢
  split at h
  · rename_i hc1; simp only [hc1, ↓reduceIte]; exact h
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    have hne : r0 ≠ 0xFFFFFFFF#32 := fun he => hc1 (Or.inl he)
    have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
      Classical.byContradiction fun h0 => hc1 (Or.inr h0)
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
    have hwf := hw0.arena.refs_wf r0.toNat hri.1
    split at h
    · have hb := arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf src hsrc_ref).1
      split; · exact h
      · dsimp only [r0, v] at *; omega
    · rename_i hge
      have hne_src : r0.toNat ≠ src := fun heq => by
        rw [heq] at hri hwf; rcases hskip with hg | h3 | hgt
        · rw [hri.2.1] at hg; cases hg
        · have := hwf.2.1; omega
        · have := hwf.2.2.1; have := hwf.2.2.2.1; omega
      have hdisj := arenaScanRefs_disjoint hsrc_ref hri.1
        (by change ¬ r0.toNat < src at hge; dsimp only [r0, v] at *; omega)
      split; · dsimp only [r0, v] at *; omega
      · exact h

private theorem rsn_ne_src_of_sat {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {start src old_sz : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hrmk : ∀ idx < h0.trail_end.toNat,
      let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs0.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vs0.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vs0.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hstart_src : start ≤ src) (hsrc_sz : arenaClauseSize vs0.arena src = old_sz)
    (hsrc_fit : src + 3 + old_sz ≤ h0.arena_len.toNat)
    (har_len : h0.arena_len.toNat ≤ vs0.arena.length)
    (hsat : (vs0.arena[src]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
      ∃ j < old_sz,
        let lit := vs0.arena[src + 3 + j]?.getD 0#32
        lit.toNat / 2 < h0.cur_vars.toNat ∧
        (vs0.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
        vs0.values[lit.toNat]?.getD 0#8 = 1#8)
    {idx : Nat} (hidx : idx < h0.trail_end.toNat)
    (hne : vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hlg : (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) = 0#32) :
    (vs0.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ src := by
  intro heq
  have hlv : 0 < (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
    Classical.byContradiction fun h0_not => by
      have hz : (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by omega
      exact hne (hw0.level0_rsn_none idx hidx hz)
  have hmk := hrmk idx hidx hlv hlg (by omega)
  rw [heq] at hmk
  rcases hsat with hm0 | ⟨j, hj, hl_cv, hl_lvl, hl_val⟩
  · exact hmk hm0
  · let lit := vs0.arena[src + 3 + j]?.getD 0#32
    have hmem : lit.toNat ∈ arenaClauseLits vs0.arena src := by
      unfold arenaClauseLits; rw [hsrc_sz, List.mem_map]
      refine ⟨lit, List.mem_take_iff_getElem.mpr ⟨j, by rw [List.length_drop]; omega, ?_⟩, rfl⟩
      simp only [List.getElem_drop, lit]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h => h hlg), heq] at hri
    dsimp only [lit] at *
    rcases hri.2.2 _ hmem with hp_eq | ⟨_, hff⟩ | ⟨k, hk, hkeq, _⟩
    · have hveq := congrArg (· / 2) hp_eq; rw [hveq] at hl_lvl; omega
    · rw [hl_val] at hff; cases hff
    · have htr_neg : vs0.values[(vs0.arena[src + 3 + j]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 :=
        (hw0.vals_neg_iff (vs0.arena[src + 3 + j]?.getD 0#32).toNat (by omega)).mpr
          (hkeq ▸ hw0.trail_vals_true k (by omega))
      rw [hl_val] at htr_neg; cases htr_neg

public theorem SweepReasonMapInv.skip_sat {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {rsnsL arL : List (BitVec 32)} {start src nsrc dst old_sz : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hsrc_ref : src ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsrc : nsrc = arenaNextOff vs0.arena h0.arena_len.toNat src)
    (hrmk : ∀ idx < h0.trail_end.toNat,
      let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs0.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vs0.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vs0.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hstart_src : start ≤ src) (hsrc_sz : arenaClauseSize vs0.arena src = old_sz)
    (hsrc_fit : src + 3 + old_sz ≤ h0.arena_len.toNat)
    (har_len : h0.arena_len.toNat ≤ vs0.arena.length)
    (hsat : (vs0.arena[src]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
      ∃ j < old_sz,
        let lit := vs0.arena[src + 3 + j]?.getD 0#32
        lit.toNat / 2 < h0.cur_vars.toNat ∧
        (vs0.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
        vs0.values[lit.toNat]?.getD 0#8 = 1#8)
    (hrm : SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat src dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values) :
    SweepReasonMapInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nsrc dst
      vs0.trail vs0.reason vs0.arena rsnsL arL vs0.level vs0.values := by
  refine ⟨fun idx hidx => ?_, hrm.ff_pres⟩
  have h := hrm.map idx hidx; dsimp only at h ⊢
  let v := (vs0.trail[idx]?.getD 0#32).toNat / 2
  let r0 := vs0.reason[v]?.getD 0xFFFFFFFF#32
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at h ⊢
  split at h
  · rename_i hc1; simp only [hc1, ↓reduceIte]; exact h
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    have hne : r0 ≠ 0xFFFFFFFF#32 := fun he => hc1 (Or.inl he)
    have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
      Classical.byContradiction fun h0 => hc1 (Or.inr h0)
    have hri := hw0.reason_inv idx hidx hne; rw [ite_eq_right (fun h0 => h0 hlg)] at hri
    split at h
    · have hb := arenaNextOff_bounds (ar := vs0.arena) (hw0.arena.refs_wf src hsrc_ref).1
      split; · exact h
      · dsimp only [r0, v] at *; omega
    · rename_i hge
      have hne_src :=
          rsn_ne_src_of_sat hw0 hrmk hstart_src hsrc_sz hsrc_fit har_len hsat hidx hne hlg
      have hdisj := arenaScanRefs_disjoint hsrc_ref hri.1
        (by change ¬ r0.toNat < src at hge; dsimp only [r0, v] at *; omega)
      split; · dsimp only [r0, v] at *; omega
      · exact h

public theorem sweep_rsn_unmarked_pos {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {rsnsL : List (BitVec 32)} {src dst start : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hstart : start ≤ src) (_hdst_src : dst ≤ src)
    (hrmk : ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv F_cur hPre.cur_vars.toNat hPre.trail_end.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL vsPre.arena vsPre.level vsPre.values)
    (hunm : (arenaHdr vsPre.arena src &&& 0x00200000#32) = 0#32)
    (idx : Nat) (hidx : idx < hPre.trail_end.toNat) :
    rsnsL[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src := by
  intro heq
  have h := hrm.map idx hidx; dsimp only at h
  generalize hr0_def : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
    r0 at h
  have hsrc_tn : (BitVec.ofNat 32 src).toNat = src := bv32_ofNat_toNat (by omega)
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h; rw [h] at heq
    rcases hc1 with hff | hhi
    · rw [hff] at heq; have h1 := congrArg BitVec.toNat heq; rw [hsrc_tn] at h1
      have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
    · rw [heq] at hhi
      exact hhi ((bv32_lt_highbit_iff _).mp (by rw [hsrc_tn]; exact hsrc_lt8))
  · rw [ite_eq_right hc1] at h
    by_cases hlt : r0.toNat < src
    · rw [ite_eq_left hlt] at h
      by_cases hbin :
          (rsnsL[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) ≠ 0#32
      · rw [heq] at hbin
        exact hbin ((bv32_lt_highbit_iff _).mp (by rw [hsrc_tn]; exact hsrc_lt8))
      · rw [ite_eq_right hbin] at h; rw [heq, hsrc_tn] at h; exact absurd h.1 (by omega)
    · rw [ite_eq_right hlt] at h; rw [h] at heq
      have hne : r0 ≠ 0xFFFFFFFF#32 := fun hf => hc1 (Or.inl hf)
      have hlg : (r0 &&& 0x80000000#32) = 0#32 :=
        Classical.byContradiction fun h0 => hc1 (Or.inr h0)
      have hr0_src : r0.toNat = src := by
        have h1 := congrArg BitVec.toNat heq; rwa [hsrc_tn] at h1
      have hlv : 0 < (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
        Classical.byContradiction fun h0 => by
          have hz : (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0#32).toNat = 0 := by omega
          exact hne (hr0_def ▸ hwPre.level0_rsn_none idx hidx hz)
      have hmk := hrmk idx hidx (by simpa [hr0_def] using hlv) (by rwa [hr0_def])
        (by rw [hr0_def, hr0_src]; exact hstart)
      rw [hr0_def, hr0_src] at hmk; exact hmk hunm

public theorem sweep_rsn_not_src_of_miss {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {rsnsL arH : List (BitVec 32)}
    {valsC : List (BitVec 8)} {src dst st : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hrm : SweepReasonMapInv F_cur hPre.cur_vars.toNat hPre.trail_end.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL arH vsPre.level vsPre.values)
    (hvC : valsC = vsPre.values)
    (hszH : (arH[dst + 2]?.getD 0#32).toNat = st)
    (harH_bd : dst + 3 + st ≤ arH.length) (hsrc_lt8 : src < 0x80000000)
    (hdrop : ∀ l ∈ arenaClauseLits vsPre.arena src,
      l ∈ arenaClauseLits arH dst ∨
      (l < 2 * hPre.cur_vars.toNat ∧ (vsPre.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vsPre.values[l]?.getD 0#8 = 0xFF#8))
    (hmiss : ∀ j < st,
      let lit := arH[dst + 3 + j]?.getD 0#32
      ¬ (lit.toNat / 2 < hPre.cur_vars.toNat ∧
        (0#32).slt ((valsC[lit.toNat]?.getD 0#8).signExtend 32) = true ∧
        rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src))
    {idx : Nat} (hidx : idx < hPre.trail_end.toNat) :
    vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
      BitVec.ofNat 32 src := by
  intro hrs0
  have hsrc_tn : (BitVec.ofNat 32 src).toNat = src := bv32_ofNat_toNat (by omega)
  have hne : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
      0xFFFFFFFF#32 := by
    rw [hrs0]; intro hf; have h1 := congrArg BitVec.toNat hf; rw [hsrc_tn] at h1
    have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
  have hlg : (vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) = 0#32 := by
    rw [hrs0]; exact (bv32_lt_highbit_iff _).mp (by rw [hsrc_tn]; exact hsrc_lt8)
  have hmem0 := hwPre.reason_lit_mem idx hidx hne hlg
  rw [hrs0, hsrc_tn] at hmem0
  have hmem : (vsPre.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits arH dst := by
    rcases hdrop _ hmem0 with hkeep | ⟨_, _, hff⟩
    · exact hkeep
    · have htr := hwPre.trail_vals_true idx hidx; rw [htr] at hff; cases hff
  unfold arenaClauseLits at hmem
  rw [show arenaClauseSize arH dst = st from hszH, List.mem_map] at hmem
  rcases hmem with ⟨lit, hlit_in, hlit_eq⟩
  rw [List.mem_take_iff_getElem] at hlit_in
  rcases hlit_in with ⟨j, hj1, hj2⟩
  have hj : j < st := by simp only [List.length_drop] at hj1; omega
  have hget : arH[dst + 3 + j]?.getD 0#32 = lit := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa [List.getElem_drop] using hj2
  have hrm_i := hrm.map idx hidx; dsimp only at hrm_i
  rw [ite_eq_right (fun hc => by rcases hc with h | h; exact hne h; exact h hlg),
    ite_eq_right (by rw [hrs0, hsrc_tn]; exact Nat.lt_irrefl _)] at hrm_i
  have hlt_cv : lit.toNat / 2 < hPre.cur_vars.toNat := by
    rw [hlit_eq]; have := hwPre.trail_lits_lt idx hidx; omega
  have hvt : valsC[lit.toNat]?.getD 0#8 = 1#8 := by
    rw [hvC, hlit_eq]; exact hwPre.trail_vals_true idx hidx
  have hslt : (0#32).slt ((valsC[lit.toNat]?.getD 0#8).signExtend 32) = true := by
    rw [hvt]; decide
  have hrs_eq : rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src := by
    rw [hlit_eq, hrm_i, hrs0]
  have hm := hmiss j hj; dsimp only at hm; rw [hget] at hm
  exact hm ⟨hlt_cv, hslt, hrs_eq⟩

public theorem sweep_rsn_eq_lit_of_hit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {rsnsL arH : List (BitVec 32)}
    {valsC : List (BitVec 8)} {src dst : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (_hdst_le_src : dst ≤ src)
    (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv F_cur hPre.cur_vars.toNat hPre.trail_end.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL arH vsPre.level vsPre.values)
    (hvC : valsC = vsPre.values) (hr_len : rsnsL.length = hPre.max_vars.toNat)
    (hcv_le : hPre.cur_vars.toNat ≤ hPre.max_vars.toNat)
    {lit : BitVec 32} (hcv : lit.toNat / 2 < hPre.cur_vars.toNat)
    (hlt_vals : lit.toNat < valsC.length)
    (hvg : (0#32).slt ((valsC[lit.toNat]'hlt_vals).signExtend 32) = true)
    (hrsn : (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src)
    {idx : Nat} (hidx : idx < hPre.trail_end.toNat) :
    let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
    let rsnsR := rsnsL.set (lit.toNat / 2) (BitVec.ofNat 32 dst)
    (vsPre.reason[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src →
      v = lit.toNat / 2 ∧
      rsnsR[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 dst) ∧
    (vsPre.reason[v]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src →
      rsnsR[v]?.getD 0xFFFFFFFF#32 = rsnsL[v]?.getD 0xFFFFFFFF#32) := by
  have hsrc_tn : (BitVec.ofNat 32 src).toNat = src := bv32_ofNat_toNat (by omega)
  have hdom := hwPre.vals_domain lit.toNat (by omega)
  rw [← hvC, List.getElem?_eq_getElem hlt_vals, Option.getD_some] at hdom
  have hval_1 : valsC[lit.toNat]'hlt_vals = 1#8 := (sc_bv8_dom_gt0 hdom).mp hvg
  have hv1_pre : vsPre.values[lit.toNat]?.getD 0#8 = 1#8 := by
    rw [← hvC, List.getElem?_eq_getElem hlt_vals, Option.getD_some, hval_1]
  have hlv_pos : 0 < (vsPre.level[lit.toNat / 2]?.getD 0#32).toNat :=
    Classical.byContradiction fun h0 => by
      have hz : (vsPre.level[lit.toNat / 2]?.getD 0#32).toNat = 0 := by omega
      have hff := hrm.ff_pres (lit.toNat / 2) hcv
        (hwPre.vals_level0_rsn_none lit.toNat (by omega) hv1_pre hz)
      rw [hff] at hrsn
      have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
  obtain ⟨k, hk, htrl_k⟩ := hwPre.vals_pos_on_trail lit.toNat (by omega) hv1_pre hlv_pos
  have hvk : (vsPre.trail[k]?.getD 0#32).toNat / 2 = lit.toNat / 2 := by rw [htrl_k]
  have hrm_k := hrm.map k hk; dsimp only at hrm_k; rw [hvk] at hrm_k
  have hr0_k : vsPre.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src := by
    by_cases hc1 : vsPre.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (vsPre.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hc1] at hrm_k
      have h1 := congrArg BitVec.toNat hrm_k; rw [hrsn] at h1
      rcases hc1 with hff | hhi
      · rw [hff] at h1; have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
      · exfalso; apply hhi; exact (bv32_lt_highbit_iff _).mp (by omega)
    · rw [ite_eq_right hc1] at hrm_k
      by_cases hlt_s : (vsPre.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat < src
      · rw [ite_eq_left hlt_s] at hrm_k
        by_cases hbin : (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · exfalso; apply hbin; exact (bv32_lt_highbit_iff _).mp (by omega)
        · rw [ite_eq_right hbin] at hrm_k; omega
      · rw [ite_eq_right hlt_s] at hrm_k
        exact BitVec.eq_of_toNat_eq (by rw [← hrm_k, hrsn, hsrc_tn])
  refine ⟨fun hrs => ?_, fun hne => ?_⟩
  · have heq_ik :=
      coreWitnessInv_reason_unique hwPre hidx hk hsrc_lt8 hrs (by rw [hvk]; exact hr0_k)
    subst heq_ik
    exact ⟨hvk, by rw [hvk, List.getElem?_set_self (by omega), Option.getD_some]⟩
  · by_cases hve : (vsPre.trail[idx]?.getD 0#32).toNat / 2 = lit.toNat / 2
    · exact absurd (by rw [hve, hr0_k]) hne
    · rw [List.getElem?_set_ne (Ne.symm hve)]

public theorem sweep_rsn_ne_dst_of_not_src {F_cur : List (List Nat)}
    {hPre : FullHdr} {vsPre : ArrVals} {rsnsL arL : List (BitVec 32)} {src dst idx : Nat}
    (hdst_src : dst ≤ src) (hsrc_lt8 : src < 0x80000000)
    (hrm : SweepReasonMapInv F_cur hPre.cur_vars.toNat hPre.trail_end.toNat src dst
      vsPre.trail vsPre.reason vsPre.arena rsnsL arL vsPre.level vsPre.values)
    (hnot : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
      BitVec.ofNat 32 src)
    (hidx : idx < hPre.trail_end.toNat) :
    (rsnsL[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ dst := by
  intro heq
  have h := hrm.map idx hidx; dsimp only at h
  generalize hr0_def : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
    r0 at h
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at h; rw [h] at heq
    rcases hc1 with hff | hhi
    · rw [hff] at heq; have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
    · exact hhi ((bv32_lt_highbit_iff _).mp (by omega))
  · rw [ite_eq_right hc1] at h
    by_cases hlt : r0.toNat < src
    · rw [ite_eq_left hlt] at h
      by_cases hbin : (rsnsL[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin] at h
        exact hbin ((bv32_lt_highbit_iff _).mp (by omega))
      · rw [ite_eq_right hbin] at h; omega
    · rw [ite_eq_right hlt] at h; rw [h] at heq
      apply hnot; rw [hr0_def]; apply BitVec.eq_of_toNat_eq
      rw [bv32_ofNat_toNat (by omega)]; omega

/-- Header & untouched-array framing shared by sweep loop states. -/
public structure SweepHdrRel (h0 hL : FullHdr) (vs0 vsL : ArrVals) : Prop where
  cf : CollectSweepHdrFrame h0 hL
  cl_le : hL.cur_level.toNat ≤ h0.cur_level.toNat
  ft_pos : 0 < hL.cur_level.toNat → vsL.frame_trail = vs0.frame_trail
  ll : vsL.last_learned = vs0.last_learned
  unw : ∀ a, a ∉ sparseCollectArrs → vsL a = vs0 a
  te_le : h0.cur_level = 0#64 → h0.trail_end.toNat ≤ hL.trail_end.toNat
  vals_mono0 : h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
    vs0.values[l]?.getD 0#8 ≠ 0#8 → vsL.values[l]? = vs0.values[l]?
  oom_eq : hL.oom = h0.oom

public theorem sweepHdrRel_of_sweep {h0 hL hC : FullHdr} {vs0 vsL vsC : ArrVals}
    (hrel : SweepHdrRel h0 hL vs0 vsL) (hcfC : CollectSweepHdrFrame hL hC)
    (hunwC : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a)
    (hftC : 0 < hC.cur_level.toNat → vsC.frame_trail = vsL.frame_trail)
    (hllC : vsC.last_learned = vsL.last_learned)
    (hclC : hC.cur_level.toNat ≤ hL.cur_level.toNat)
    (hteC : hL.cur_level = 0#64 → hL.trail_end.toNat ≤ hC.trail_end.toNat)
    (hvalC : hL.cur_level = 0#64 → ∀ l < 2 * hL.cur_vars.toNat,
      vsL.values[l]?.getD 0#8 ≠ 0#8 → vsC.values[l]? = vsL.values[l]?)
    (hoomC : hC.oom = hL.oom) :
    SweepHdrRel h0 hC vs0 vsC := by
  refine ⟨collectSweepHdrFrame_trans hrel.cf hcfC, Nat.le_trans hclC hrel.cl_le,
    fun hpos => (hftC hpos).trans (hrel.ft_pos (Nat.lt_of_lt_of_le hpos hclC)),
    hllC.trans hrel.ll, fun a ha => (hunwC a ha).trans (hrel.unw a ha),
    fun h0c => ?_, fun h0c l hl hne => ?_, hoomC.trans hrel.oom_eq⟩
  · have hLc : hL.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by
      have hle := hrel.cl_le; rw [h0c] at hle; simp at hle; exact hle)
    exact Nat.le_trans (hrel.te_le h0c) (hteC hLc)
  · have hLc : hL.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by
      have hle := hrel.cl_le; rw [h0c] at hle; simp at hle; exact hle)
    have h1 := hrel.vals_mono0 h0c l hl hne
    have hneL : vsL.values[l]?.getD 0#8 ≠ 0#8 := by rwa [h1]
    have hlL : l < 2 * hL.cur_vars.toNat := by rw [hrel.cf.cur_vars]; exact hl
    exact (hvalC hLc l hlL hneL).trans h1

/-- Reason-clause marking over `MoveRangeChain` `[first_red, dst)`. -/
@[expose] public def ReasonMarkRange (te0 : Nat) (trl0 : List (BitVec 32))
    (ar rsns : List (BitVec 32)) (vals : List (BitVec 8)) (first_red dst : Nat) : Prop :=
  ∀ r, RefInChain ar first_red dst r →
    ∀ idx < te0,
      (rsns[(trl0[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = r →
      (ar[r]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
      ∃ j < (ar[r + 2]?.getD 0#32).toNat,
        let lit := (ar[r + 3 + j]?.getD 0#32).toNat
        lit / 2 = (trl0[idx]?.getD 0#32).toNat / 2 ∧ vals[lit]?.getD 0#8 = 1#8

/-- First-reducible & redundant-chain tracking during sweep compaction. -/
public inductive SweepFirstRedOk (F_cur : List (List Nat)) (cv start dst rwL : Nat)
    (tePre : Nat) (trlPre rsnsL arL : List (BitVec 32)) (valsL : List (BitVec 8))
    (cur_level : Nat) : BitVec 64 → Prop where
  | none (fr : BitVec 64) (heq : fr = 0xFFFFFFFF#64) :
      SweepFirstRedOk F_cur cv start dst rwL tePre trlPre rsnsL arL valsL cur_level fr
  | some (fr : BitVec 64)
      (h : start ≤ fr.toNat ∧ fr.toNat < dst ∧
        CompactRangeOk F_cur cv start fr.toNat arL ∧
        0 < rwL ∧ MoveRangeChain arL fr.toNat dst rwL ∧
        fr.toNat ∈ arenaClauseRefs arL dst ∧
        (0 < cur_level → ReasonMarkRange tePre trlPre arL rsnsL valsL fr.toNat dst)) :
      SweepFirstRedOk F_cur cv start dst rwL tePre trlPre rsnsL arL valsL cur_level fr

/-- Main `while (src < alen)` sweep loop invariant. -/
@[expose] public def SweepLoopInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 hPre : FullHdr) (vs0 vsPre : ArrVals) (R : Mem 64 → Prop) (start : Nat)
    (src dst first_red : BitVec 64) (has_iar unsat new_unit : Bool) (mL : Mem 64) : Prop :=
  start ≤ dst.toNat ∧ dst.toNat ≤ src.toNat ∧ src.toNat ≤ h0.arena_len.toNat ∧
  (has_iar = true → first_red ≠ 0xFFFFFFFF#64) ∧
  (unsat = true → F0.Unsat) ∧
  (unsat = false →
    src.toNat = h0.arena_len.toNat ∨ src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat) ∧
  ∃ (hL : FullHdr) (vsL : ArrVals) (rwL : Nat),
    DenseHdrBounds hL ∧ ArrLensOk hL sparseCollectArrs vsL ∧
    SweepHdrRel h0 hL vs0 vsL ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena ∧
    WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk ∧
    (∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l)) ∧
    (∀ l < 2 * h0.cur_vars.toNat, Arena.arenaWatchLargePairsOk
      (arenaClauseRefs vsL.arena start) vsL.arena h0.oom h0.cur_vars.toNat l
      (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
        (watchSize vsL.watch_vec l))) ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat) ∧
    (∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?) ∧
    SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red ∧
    (unsat = true → hL.cur_level = 0#64) ∧
    (hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))) ∧
    (new_unit = true → hL.cur_level = 0#64) ∧
    (0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧
      hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values) ∧
    (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL

/-- Post-sweep witness assembly before moving redundant clauses or rewinding. -/
public theorem move_red_end_compact_and_rsn {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hE : FullHdr} {_vs0 vsPre vsE : ArrVals} {arM rsnsM : List (BitVec 32)}
    {start first_red dst rwE rwM : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hcmpE : CompactRangeOk F_cur h0.cur_vars.toNat start dst vsE.arena)
    (hcmpE_fr : CompactRangeOk F_cur h0.cur_vars.toNat start first_red vsE.arena)
    (hcap_lt : h0.arena_cap.toNat < 2 ^ 29)
    (harE_len : vsE.arena.length = h0.arena_cap.toNat) (harM_len : arM.length = h0.arena_cap.toNat)
    (hst_fr : start ≤ first_red) (hfr_dst : first_red < dst) (hdst_cap : dst ≤ h0.arena_cap.toNat)
    (hfr_inE : first_red ∈ arenaClauseRefs vsE.arena dst)
    (hmvE : MoveRangeChain vsE.arena first_red dst rwE)
    (hmvM : MoveRangeChain arM first_red dst rwM)
    (hpreM : ∀ i < first_red, arM[i]? = vsE.arena[i]?)
    (hblkM : ∀ r, RefInChain arM first_red dst r →
      (arM[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
      ∃ src, RefInChain vsE.arena first_red dst src ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = vsE.arena[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (vsE.arena[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = vsE.arena[src + 3 + j]?)
    (hrmE : 0 < hE.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsE.reason vsE.arena vsPre.level vsPre.values)
    (hrs_mk : 0 < hE.cur_level.toNat →
      ReasonMarkRange hPre.trail_end.toNat vsPre.trail vsE.arena vsE.reason vsE.values
        first_red dst)
    (hcv_eq : hE.cur_vars = hPre.cur_vars)
    (hrsnsM : ∀ v < hE.cur_vars.toNat,
      let r0 := vsE.reason[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v then
        let r' := (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < dst ∧ r' < 0x80000000 ∧ RefInChain arM first_red dst r' ∧
        (arM[r' + 2]?.getD 0#32).toNat = (vsE.arena[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[r0.toNat + 2]?.getD 0#32).toNat,
          arM[r' + 3 + j]? = vsE.arena[r0.toNat + 3 + j]?
      else rsnsM[v]?.getD 0xFFFFFFFF#32 = r0) :
    CompactRangeOk F_cur h0.cur_vars.toNat start dst arM ∧
    first_red ∈ arenaClauseRefs arM dst ∧
    (0 < hE.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena rsnsM arM vsPre.level vsPre.values) := by
  have ⟨hcmpM_fr, hcongr_fr⟩ := compactRange_of_prefix_agree hcmpE_fr
    (by rw [harE_len]; omega) (by rw [harM_len]; omega) hpreM
  have hmap : ∀ r, RefInChain arM first_red dst r →
      ∃ src ∈ arenaClauseRefs vsE.arena dst, arenaClauseGarb vsE.arena src = false ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = vsE.arena[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (vsE.arena[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (vsE.arena[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = vsE.arena[src + 3 + j]? := by
    intro r hr; obtain ⟨_, src, hsrc_ch, hsrch_p1, hsz_e, hlits_e⟩ := hblkM r hr
    have hsrc_bd := refInChain_bounds hsrc_ch
    have hsrc_mem := refInChain_in_refs hcmpE.arena hfr_inE hsrc_ch
    exact ⟨src, hsrc_mem, (hcmpE.no_shrk_garb src hsrc_mem (by omega)).2,
      hsrch_p1, hsz_e, hlits_e⟩
  obtain ⟨hcmpM_dst, hchain_mem⟩ := compactRange_extend_move_chain hcmpE hcmpM_fr
    hst_fr (by rw [harE_len]; exact hdst_cap) (by rw [harM_len]; exact hdst_cap) hmvM hmap
  have hfr_inM : first_red ∈ arenaClauseRefs arM dst :=
    (hchain_mem first_red (match hmvM with
      | .empty => False.elim (by omega)
      | .step h3 hfl hsz hfit _ => .head h3 hfl hsz hfit)).1
  refine ⟨hcmpM_dst, hfr_inM, fun hpos => ?_⟩
  have hrmE' := hrmE hpos; have hmk' := hrs_mk hpos
  have hpart := moveRangeChain_partition_refs hcmpE_fr.arena hmvE
  refine ⟨fun idx hidx => ?_, fun w hw_lt hff_pre => ?_⟩
  · have h := hrmE'.map idx hidx; dsimp only at h ⊢
    let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
    have hv_lt : v < hE.cur_vars.toNat := by
      have := hwPre.trail_lits_lt idx hidx; rw [hcv_eq]; omega
    have hspec := hrsnsM v hv_lt
    generalize hrs0_def : vsPre.reason[v]?.getD 0xFFFFFFFF#32 = rs0 at h
    by_cases hc1 : rs0 = 0xFFFFFFFF#32 ∨ (rs0 &&& 0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hc1] at h ⊢
      have hrsE_val : vsE.reason[v]?.getD 0xFFFFFFFF#32 = rs0 := by rw [← h]
      have hlive_f : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v := by
        intro hlv; have h1 := hlv.1; have h2 := hlv.2.1; rw [hrsE_val] at h1 h2
        rcases hc1 with hff | hhi
        · rw [hff] at h2; have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl
          rw [hff_tn] at h2; omega
        · exact hhi ((bv32_lt_highbit_iff _).mp (by omega))
      rw [ite_eq_right hlive_f] at hspec; exact hspec.trans h
    · rw [ite_eq_right hc1] at h ⊢
      by_cases hlt : rs0.toNat < hPre.arena_len.toNat
      · rw [ite_eq_left hlt] at h ⊢
        by_cases hbin : (vsE.reason[v]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at h
          have hlive_f : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v := by
            intro hlv; have _ := hlv.2.1
            exact hbin ((bv32_lt_highbit_iff _).mp (by omega))
          rw [ite_eq_right hlive_f] at hspec
          rw [hspec, ite_eq_left hbin]; exact h
        · rw [ite_eq_right hbin] at h
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
          rcases hpart _ h5 with ⟨hr_lt, hr_in⟩ | ⟨_, hr_ch⟩
          · have hlive_f : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v :=
              fun hlv => absurd hlv.1 (Nat.not_le_of_lt hr_lt)
            rw [ite_eq_right hlive_f] at hspec; rw [hspec, ite_eq_right hbin]
            have hr_inM : (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat ∈
                arenaClauseRefs arM first_red := by rw [hcongr_fr.1]; exact hr_in
            have href_m := (arenaClauseRefs_mono_prefix (Nat.le_of_lt hfr_dst) hcmpM_fr.arena _
              hr_inM).1
            have hcon := hcongr_fr.2 _ hr_in
            exact ⟨h1, h2, h3, h4, href_m, (hcon.1.symm ▸ h6), (hcon.2.symm ▸ h7),
              (hcon.2.symm ▸ h8)⟩
          · obtain ⟨hmk_fl, j, hj, hlit_v, hval_1⟩ :=
              hmk' (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat hr_ch idx hidx rfl
            have hch_bd := refInChain_bounds hr_ch
            have hlive_t : MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v :=
              ⟨hch_bd.1, by omega, hr_ch, hmk_fl, j, hj, hlit_v, hval_1⟩
            rw [ite_eq_left hlive_t] at hspec
            obtain ⟨_, hr'2, hr'3, hr'_ch, hsz_e, hlits_e⟩ := hspec
            obtain ⟨href_m, hng_m, _, _, _⟩ := hchain_mem _ hr'_ch
            have hne_ff : rsnsM[v]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun hf => by
              have := congrArg BitVec.toNat hf
              have hff_tn : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; rw [hff_tn] at this; omega
            have hlg_m : (rsnsM[v]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 :=
              (bv32_lt_highbit_iff _).mp hr'3
            have hbdE := hcmpE.arena.refs_wf (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat h5
            have hbdM := hcmpM_dst.arena.refs_wf (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat href_m
            have hlits_eq : arenaClauseLits arM (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat =
                arenaClauseLits vsE.arena (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat := by
              unfold arenaClauseLits arenaClauseSize at hbdE hbdM ⊢
              have _ : (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 3 +
                  (vsE.arena[(vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat ≤
                  dst := by have := hbdE.2.2.1; have := hbdE.2.2.2.1; omega
              have _ : (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat + 3 +
                  (arM[(rsnsM[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat ≤ dst := by
                have := hbdM.2.2.1; have := hbdM.2.2.2.1; omega
              rw [hsz_e]; congr 1
              refine List.ext_getElem (by
                simp only [List.length_take, List.length_drop, harM_len, harE_len]
                rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]) fun k hk1 _ => by
                have hk : k < (vsE.arena[(vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD
                    0#32).toNat := by
                  simp only [List.length_take, List.length_drop, harM_len] at hk1
                  exact Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
                simp only [List.getElem_take, List.getElem_drop]
                have h1' := hlits_e k hk
                have hl_m : (rsnsM[v]?.getD 0xFFFFFFFF#32).toNat + 3 + k < arM.length := by omega
                have hl_e : (vsE.reason[v]?.getD 0xFFFFFFFF#32).toNat + 3 + k < vsE.arena.length :=
                  by omega
                rw [List.getElem?_eq_getElem hl_m, List.getElem?_eq_getElem hl_e] at h1'
                exact Option.some.inj h1'
            rw [ite_eq_right (fun hc => hc hlg_m)]
            exact ⟨hr'2, hr'3, hne_ff, hlg_m, href_m, hng_m, fun q hq => h7 q (hlits_eq ▸ hq),
              hlits_eq.symm ▸ h8⟩
      · rw [ite_eq_right hlt] at h ⊢
        have hlive_f : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst v := by
          intro hlv; have h1 := hlv.1; have h2 := hlv.2.1; rw [h] at h1 h2
          have _ := hwPre.arena.refs_wf rs0.toNat
            (by have hri := hwPre.reason_inv idx hidx (fun hf => hc1 (Or.inl (hrs0_def ▸ hf)))
                rw [ite_eq_right (fun h0 => hc1 (Or.inr (hrs0_def ▸ h0))), hrs0_def] at hri
                exact hri.1)
          omega
        rw [ite_eq_right hlive_f] at hspec; exact hspec.trans h
  · have hff_E := hrmE'.ff_pres w hw_lt hff_pre
    have hspec := hrsnsM w (by rw [hcv_eq, hpre_cv]; exact hw_lt)
    have hlive_f : ¬ MoveLiveRsn vsE.arena vsE.values vsE.reason first_red dst w := by
      intro hlv; have h2 := hlv.2.1
      rw [hff_E] at h2; have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
      omega
    rw [ite_eq_right hlive_f] at hspec
    exact hspec.trans hff_E

public theorem nonroot_clear_rsn_step {F_cur : List (List Nat)} {h0 hPre hE : FullHdr}
    {vsPre vsE : ArrVals} {arL ar' : List (BitVec 32)} {start first_red dst cp rwRem : Nat}
    (hst_fr : start ≤ first_red) (hfr_cp : first_red ≤ cp) (hcp_lt : cp < dst)
    (hdst_cap : dst ≤ h0.arena_cap.toNat)
    (harL_l : arL.length = h0.arena_cap.toNat) (_harE_l : vsE.arena.length = h0.arena_cap.toNat)
    (hpreL : ∀ i < first_red, arL[i]? = vsE.arena[i]?)
    (htailL : ∀ i, cp ≤ i → i < dst → arL[i]? = vsE.arena[i]?)
    (hmvRem : MoveRangeChain vsE.arena cp dst rwRem)
    (hcmpL : CompactRangeOk F_cur h0.cur_vars.toNat start dst arL)
    (hrmL : 0 < hE.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsE.reason arL vsPre.level vsPre.values)
    (hrefsL : arenaClauseRefs arL dst = arenaClauseRefs vsE.arena dst)
    (hcp_in : cp ∈ arenaClauseRefs arL dst)
    (har' : ar' = arL.set cp (arL[cp]'(by omega) &&& ~~~0x00200000#32)) :
    let sz := (arL[cp + 2]'(by
      have := moveRangeChain_three_le hmvRem hcp_lt; omega)).toNat
    let cp' := cp + 3 + sz
    first_red ≤ cp' ∧ cp' ≤ dst ∧ ar'.length = h0.arena_cap.toNat ∧
    (∀ i < first_red, ar'[i]? = vsE.arena[i]?) ∧
    (∀ i, cp' ≤ i → i < dst → ar'[i]? = vsE.arena[i]?) ∧
    (∃ rwRem', MoveRangeChain vsE.arena cp' dst rwRem') ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst ar' ∧
    (0 < hE.cur_level.toNat →
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsE.reason ar' vsPre.level vsPre.values) ∧
    arenaClauseRefs ar' dst = arenaClauseRefs vsE.arena dst ∧
    (cp' < dst → cp' ∈ arenaClauseRefs ar' dst) := by
  cases hmvRem with
  | empty => omega
  | @step _ _ _ h3 hfl _ hfit htl =>
    have hcp_lt_al : cp < arL.length := by omega
    have hsz_eq : (arL[cp + 2]'(by omega)).toNat = (vsE.arena[cp + 2]?.getD 0#32).toNat := by
      have h1 := htailL (cp + 2) (by omega) (by omega)
      have hg : arL[cp + 2]?.getD 0#32 = arL[cp + 2]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega : cp + 2 < arL.length), Option.getD_some]
      rw [← hg, h1]
    have hfl_l : (arL[cp]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by
      rw [htailL cp (Nat.le_refl _) hcp_lt]; exact hfl
    have hbits := bv32_bit21_clear_pres (arL[cp]'hcp_lt_al)
    have hsh0 : ((arL[cp]'hcp_lt_al &&& ~~~0x00200000#32) &&& 0x00800000#32) = 0#32 := by
      rw [hbits.2.1]; exact (bv32_mask_00880000_props _ (by
        rw [List.getElem?_eq_getElem hcp_lt_al, Option.getD_some] at hfl_l; exact hfl_l)).1
    have hgb0 : ((arL[cp]'hcp_lt_al &&& ~~~0x00200000#32) &&& 0x00080000#32) = 0#32 := by
      rw [hbits.1]; exact (bv32_mask_00880000_props _ (by
        rw [List.getElem?_eq_getElem hcp_lt_al, Option.getD_some] at hfl_l; exact hfl_l)).2
    obtain ⟨hcmp', hrefs', hcl'⟩ :=
      compactRange_set_hdr_at_ref hcmpL (by omega) (by omega) hcp_in hsh0 hgb0
    have hrefs_eq' : arenaClauseRefs ar' dst = arenaClauseRefs vsE.arena dst := by
      rw [har', hrefs', hrefsL]
    have hrm' : 0 < hE.cur_level.toNat →
        SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst
          vsPre.trail vsPre.reason vsPre.arena vsE.reason ar' vsPre.level vsPre.values :=
      fun hp0 =>
        (hrmL hp0).congr_prefix (har'.symm ▸ hrefs') (fun r hr => by
          rw [har']; exact ⟨(hcl' r hr).2.1, (hcl' r hr).2.2⟩)
    have hcmp'' : CompactRangeOk F_cur h0.cur_vars.toNat start dst ar' := har'.symm ▸ hcmp'
    refine ⟨by omega, by rw [hsz_eq]; exact hfit, by simp [har', harL_l],
      fun i hi => by rw [har', List.getElem?_set_ne (by omega)]; exact hpreL i hi,
      fun i _ hi2 => by
        rw [har', List.getElem?_set_ne (by omega)]; exact htailL i (by omega) hi2,
      ⟨_, by rw [hsz_eq]; exact htl⟩, hcmp'', hrm', hrefs_eq', fun _ => ?_⟩
    have hcp_in' : cp ∈ arenaClauseRefs ar' dst := by rw [hrefs_eq']; exact hrefsL ▸ hcp_in
    have hor := arenaClauseRefs_next_mem hcmp''.arena hcp_in'
    have hnx_e : arenaNextOff ar' dst cp = cp + 3 + (arL[cp + 2]'(by omega)).toNat := by
      have hsz' : (ar'[cp + 2]?.getD 0#32).toNat = (arL[cp + 2]'(by omega)).toNat := by
        rw [har', List.getElem?_set_ne (by omega), List.getElem?_eq_getElem (by omega),
          Option.getD_some]
      have hsh' : (ar'[cp]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
        rw [har', List.getElem?_set_self hcp_lt_al, Option.getD_some]; exact hsh0
      unfold arenaNextOff
      simp [show ¬ (cp + 3 > dst) by omega, hsz',
        show ¬ (cp + 3 + (arL[cp + 2]'(by omega)).toNat > dst) by omega, hsh']
    rw [hnx_e] at hor; exact hor.resolve_left (by omega)

private theorem list_trail_vars_nodup {te : Nat} {trl : List (BitVec 32)} (hte : te ≤ trl.length)
    (hnd : ∀ i j, i < te → j < te →
      (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 → i = j) :
    ((trl.take te).map (fun l => l.toNat / 2)).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt heq
  have hi' : i < te := by simp at hi; omega
  have hj' : j < te := by simp at hj; omega
  simp only [List.getElem_map, List.getElem_take] at heq
  have heq' : (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some]; exact heq
  have hij := hnd i j hi' hj' heq'; omega

public theorem sweepLoop_to_sweepClauseCoreInv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {start : Nat} {dst src : BitVec 64}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_cl : hPre.cur_level = h0.cur_level) (hpre_ft : vsPre.frame_trail = vs0.frame_trail)
    (hpre_inc : hPre.inconsistent = h0.inconsistent)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hpre_trl : hPre.trail_end.toNat ≤ vsPre.trail.length)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hrootL_trl : hL.cur_level = 0#64 → hL.trail_end.toNat ≤ vsL.trail.length)
    (hst_dst : start ≤ dst.toNat) (hst_al : start ≤ h0.arena_len.toNat)
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hrootL : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL)
    (hposL : 0 < hL.cur_level.toNat → hL.cur_level = h0.cur_level ∧ vsL.values = vs0.values ∧
      vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧ vsL.trail_pos = vs0.trail_pos ∧
      hL.trail_end = h0.trail_end ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values) :
    SweepClauseCoreInv F0 F_cur dst.toNat hL vsL := by
  have hwsl_dst : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk dst.toNat F_cur hL.cur_vars.toNat dst.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l) := fun l hl =>
    watchSliceLtOk_mono_keep hst_dst (watchSliceLtOk_relocate (fun r hr hrlt =>
      (arenaClauseRefs_mono_prefix hst_dst hcmpS.arena r
        (compactRange_refs_lt hcmpS (by rw [hrelL.cf.arena_len]; exact hst_al) r hr hrlt)).1)
      (fun _ _ => rfl) (hltL l hl))
  by_cases hcl0 : hL.cur_level = 0#64
  · have hw0 := hrootL hcl0
    exact
      { ext_sound := hw0.ext_sound, inconsistent_sound := hw0.inconsistent_sound
        trail_inv :=
          { trail_lits_lt := hw0.trail_lits_lt
            trail_vars_nodup := list_trail_vars_nodup (hrootL_trl hcl0) hw0.trail_vars_nodup
            vals_domain := hw0.vals_domain, vals_neg_iff := hw0.vals_neg_iff
            trail_vals_true := hw0.trail_vals_true, vals_pos_on_trail := hw0.vals_pos_on_trail
            vals_lvl_le := hw0.vals_lvl_le, trail_pos_inv := hw0.trail_pos_inv
            frame_trail_lt := hw0.frame_trail_lt, frame_trail_mono := hw0.frame_trail_mono
            frame_trail_before_lt := hw0.frame_trail_before_lt }
        cur_level_le := hw0.cur_level_le, dec_earliest := hw0.dec_earliest
        levels_inhabited := hw0.levels_inhabited, vals_level0_sound := hw0.vals_level0_sound
        vals_level0_rsn_none := hw0.vals_level0_rsn_none
        arena := by
          have ha : ArenaClausesInv F_cur hL.cur_vars.toNat (BitVec.ofNat 64 dst.toNat).toNat
            vsL.arena := hw0.arena
          simpa [BitVec.ofNat_toNat] using ha
        srch_ok := by
          have hs : Arena.arenaLargeSrchOk
            (arenaClauseRefs vsL.arena (BitVec.ofNat 64 dst.toNat).toNat) vsL.arena := hw0.srch_ok
          simpa [BitVec.ofNat_toNat] using hs
        watch_layout := hlayL, watch_slices := hwsl_dst }
  · have hpL : 0 < hL.cur_level.toNat :=
      Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
    obtain ⟨hclL, hv, hl, ht, htp, hte, hrm⟩ := hposL hpL
    obtain ⟨hpv, hpl, hpt, hptp, hpte⟩ := hpre_pos (Nat.lt_of_lt_of_le hpL hrelL.cl_le)
    have hcv_e := hrelL.cf.cur_vars.trans hpre_cv.symm; have hcl_e := hclL.trans hpre_cl.symm
    have hte_e := hte.trans hpte.symm; have hft_e := (hrelL.ft_pos hpL).trans hpre_ft.symm
    have hinc_e := hrelL.cf.inconsistent.trans hpre_inc.symm; have hv_e := hv.trans hpv.symm
    have hl_e := hl.trans hpl.symm; have ht_e := ht.trans hpt.symm
    have htp_e := htp.trans hptp.symm
    exact
      { ext_sound := by rw [hcv_e]; exact hwPre.ext_sound
        inconsistent_sound := fun hi => hwPre.inconsistent_sound (by rwa [← hinc_e])
        trail_inv :=
          { trail_lits_lt := fun i hi => by
              rw [hte_e] at hi; rw [ht_e, hcv_e]; exact hwPre.trail_lits_lt i hi
            trail_vars_nodup := by
              rw [hte_e, ht_e]; exact list_trail_vars_nodup hpre_trl hwPre.trail_vars_nodup
            vals_domain := fun l hl => by rw [hcv_e] at hl; rw [hv_e]; exact hwPre.vals_domain l hl
            vals_neg_iff := fun l hl => by
              rw [hcv_e] at hl; rw [hv_e]; exact hwPre.vals_neg_iff l hl
            trail_vals_true := fun i hi => by
              rw [hte_e] at hi; rw [hv_e, ht_e]; exact hwPre.trail_vals_true i hi
            vals_pos_on_trail := fun l hl h1 hp => by
              rw [hcv_e] at hl; rw [hv_e] at h1; rw [hl_e] at hp; rw [hte_e, ht_e]
              exact hwPre.vals_pos_on_trail l hl h1 hp
            vals_lvl_le := fun l hl h1 => by
              rw [hcv_e] at hl; rw [hv_e] at h1; rw [hl_e, hcl_e]; exact hwPre.vals_lvl_le l hl h1
            trail_pos_inv := fun i hi => by
              rw [hte_e] at hi; rw [htp_e, ht_e]; exact hwPre.trail_pos_inv i hi
            frame_trail_lt := fun L hL' => by
              rw [hcl_e] at hL'; rw [hft_e, hte_e]; exact hwPre.frame_trail_lt L hL'
            frame_trail_mono := fun L1 L2 h1 h2 => by
              rw [hcl_e] at h2; rw [hft_e]; exact hwPre.frame_trail_mono L1 L2 h1 h2
            frame_trail_before_lt := fun L h1 h2 i hi => by
              rw [hcl_e] at h2; rw [hft_e] at hi; rw [hl_e, ht_e]
              exact hwPre.frame_trail_before_lt L h1 h2 i hi }
        cur_level_le := by rw [hcl_e, hte_e]; exact hwPre.cur_level_le
        dec_earliest := fun i j hi hj hlv ⟨hpos, hr_ff⟩ => by
          rw [hte_e] at hi hj; rw [hl_e, ht_e] at hlv hpos; rw [ht_e] at hr_ff
          have h_map := hrm.map j hj; dsimp only at h_map
          have hr0_ff : vsPre.reason[(vsPre.trail[j]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
            by_cases hc1 : vsPre.reason[(vsPre.trail[j]?.getD 0#32).toNat / 2]?.getD
                0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
                (vsPre.reason[(vsPre.trail[j]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
            · rw [ite_eq_left hc1] at h_map; exact h_map.symm.trans hr_ff
            · by_cases hlt : (vsPre.reason[(vsPre.trail[j]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32).toNat < src.toNat
              · rw [ite_eq_right hc1, ite_eq_left hlt] at h_map
                by_cases hbin : (vsL.reason[(vsPre.trail[j]?.getD 0#32).toNat / 2]?.getD
                    0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
                · rw [ite_eq_left hbin] at h_map; exact absurd hr_ff h_map.1
                · rw [ite_eq_right hbin] at h_map; exact absurd hr_ff h_map.2.2.1
              · rw [ite_eq_right hc1, ite_eq_right hlt] at h_map
                exact absurd (h_map.symm.trans hr_ff) (fun h => hc1 (Or.inl h))
          exact hwPre.dec_earliest i j hi hj hlv ⟨hpos, hr0_ff⟩
        levels_inhabited := fun L h1 h2 => by
          rw [hcl_e] at h2; rw [hte_e, hl_e, ht_e]; exact hwPre.levels_inhabited L h1 h2
        vals_level0_sound := fun l hl h1 hz =>
          hwPre.vals_level0_sound l (hcv_e ▸ hl) (hv_e ▸ h1) (hl_e ▸ hz)
        vals_level0_rsn_none := fun l hl h1 hz =>
          hrm.ff_pres (l / 2) (by rw [← hpre_cv, ← hcv_e]; omega)
            (hwPre.vals_level0_rsn_none l (hcv_e ▸ hl) (hv_e ▸ h1) (hl_e ▸ hz))
        arena := by rw [hrelL.cf.cur_vars]; exact hcmpD.arena, srch_ok := hcmpD.srch_ok
        watch_layout := hlayL, watch_slices := hwsl_dst }

@[expose] public def PreSweepJoinInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (use_first_red : Bool)
    (st : Nat × Nat × Nat) (mP : Mem 64) : Prop :=
  st.1 ≤ h.arena_len.toNat ∧ st.2.2 ≤ st.1 ∧
  (0 < st.1 → (use_first_red = true ∨ 0 < h.cur_level.toNat) ∧ st.1 < h.arena_len.toNat) ∧
  ∃ arPre : List (BitVec 32),
    arPre.length = h.arena_cap.toNat ∧
    (st.1 < h.arena_len.toNat → st.1 ∈ arenaClauseRefs arPre h.arena_len.toNat) ∧
    CompactRangeOk F_cur h.cur_vars.toNat st.1 st.1 arPre ∧
    SweepReasonMapInv F_cur h.cur_vars.toNat h.trail_end.toNat st.1 st.1
      vs.trail vs.reason arPre vs.reason arPre vs.level vs.values ∧
    CoreWitnessInv F0 F_cur h (vs.set .arena arPre) ∧
    ArenaVarsNodup h.arena_len.toNat arPre ∧
    (0 < st.1 → DenseWatchLargeOk h (vs.set .arena arPre)) ∧
    (0 < h.cur_level.toNat → CollectReasonsMarked h vs →
      ∀ idx < h.trail_end.toNat,
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
        0 < (vs.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
        st.1 ≤ rsn.toNat → (arenaHdr arPre rsn.toNat &&& 0x00200000#32) ≠ 0#32) ∧
    (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arPre) ⋆ R) mP

public theorem preSweep_zero_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {use_first_red : Bool} {m : Mem 64}
    (_hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (_hrmk0 : 0 < h.cur_level.toNat → CollectReasonsMarked h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m) :
    PreSweepJoinInv hp F0 F_cur h vs R use_first_red (0, 0, 0) m := by
  have hvs_ar : vs.set .arena vs.arena = vs := by cases vs; rfl
  exact ⟨Nat.zero_le _, Nat.le_refl _, fun h0 => absurd h0 (Nat.lt_irrefl _), vs.arena,
    hlen .arena (by decide), fun h0 => arenaClauseRefs_zero_mem hw.arena h0, compactRange_zero,
    SweepReasonMapInv.init, by rwa [hvs_ar], hnd, fun h0 => absurd h0 (Nat.lt_irrefl _),
    fun _ hmk idx hidx hlv hlg _ => hmk idx hidx hlv hlg, by rwa [hvs_ar]⟩

/-- Loop invariant for clearing `PH_RSN` across `[0, fp)` in pre-sweep. -/
@[expose] public def PreSweepClrInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (fp : Nat) (cp : BitVec 64) (mL : Mem 64) : Prop :=
  cp.toNat ≤ fp ∧
  (∃ gw1, PreIrredChain vs.arena h.arena_len.toNat 0 cp.toNat gw1) ∧
  (∃ gw2, PreIrredChain vs.arena h.arena_len.toNat cp.toNat fp gw2) ∧
  (cp.toNat < fp → cp.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
  ∃ arL : List (BitVec 32), arL.length = h.arena_cap.toNat ∧
    (∀ i, cp.toNat ≤ i → i < h.arena_len.toNat → arL[i]? = vs.arena[i]?) ∧
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < cp.toNat →
      arL[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → arL[j]? = vs.arena[j]?) ∧
    (∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
      arL[t]? = some 0xFFFFFFFF#32) ∧
    (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arL) ⋆ R) mL

public theorem preSweep_clr_step {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {fp : Nat} {cp np0 : BitVec 64} {arL : List (BitVec 32)} {m' : Mem 64}
    (hb : DenseHdrBounds h) (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hfp_lt : fp < h.arena_len.toNat) (hcp_lt : cp.toNat < fp)
    {gw1 gw2 : Nat}
    (hc_done : PreIrredChain vs.arena h.arena_len.toNat 0 cp.toNat gw1)
    (hc_rem : PreIrredChain vs.arena h.arena_len.toNat cp.toNat fp gw2)
    (hcp_in : cp.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (harL_l : arL.length = h.arena_cap.toNat)
    (htailL : ∀ i, cp.toNat ≤ i → i < h.arena_len.toNat → arL[i]? = vs.arena[i]?)
    (hmatchL : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < cp.toNat →
      arL[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → arL[j]? = vs.arena[j]?)
    (hsentL : ∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
      arL[t]? = some 0xFFFFFFFF#32)
    {hdr : BitVec 32} (hhdr : hdr = arL[cp.toNat]'(by have := hb.arena_len_le; omega))
    (hnp0 : np0.toNat = arenaNextOff arL h.arena_len.toNat cp.toNat)
    (ar' : List (BitVec 32))
    (har' : ar' = if (hdr &&& 0x00200000#32) ≠ 0#32 then arL.set cp.toNat (hdr &&& ~~~0x00200000#32)
      else arL)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena ar') ⋆ R) m') :
    PreSweepClrInv hp h vs R fp np0 m' := by
  cases hc_rem with
  | empty => omega
  | @step _ _ _ hcp3 hfl hsz _ _ htl =>
    have hcp_lt_al : cp.toNat < h.arena_len.toNat := by omega
    have hhdr_v : vs.arena[cp.toNat]? = some hdr := by
      rw [← htailL _ (Nat.le_refl _) hcp_lt_al, hhdr, List.getElem?_eq_getElem]
    have hprops := pre_arenaNextOff_lt_props (ar := vs.arena) (p := cp.toNat) (hi := fp)
      (alen := h.arena_len.toNat) hcp3 (Nat.le_of_lt hfp_lt) (by omega)
    have hnx_e : arenaNextOff arL h.arena_len.toNat cp.toNat =
        arenaNextOff vs.arena h.arena_len.toNat cp.toNat :=
      arenaNextOff_congr_block (htailL cp.toNat (Nat.le_refl _) hcp_lt_al)
        (htailL (cp.toNat + 2) (by omega) (by omega))
        (fun i _ _ => htailL i (by omega) (by omega))
    have hnp_eq : np0.toNat = arenaNextOff vs.arena h.arena_len.toNat cp.toNat := hnp0.trans hnx_e
    have hc_done' : PreIrredChain vs.arena h.arena_len.toNat 0 np0.toNat
        (gw1 + if (vs.arena[cp.toNat]?.getD 0#32 &&& 0x00080000#32) ≠ 0#32 then
          3 + (vs.arena[cp.toNat + 2]?.getD 0#32).toNat else 0) :=
      hc_done.snoc_gw (by have := hprops.1; omega) hfl hsz (by omega) hnp_eq.symm rfl
    have har'_len : ar'.length = h.arena_cap.toNat := by rw [har']; split <;> simp [harL_l]
    have htail' : ∀ i, np0.toNat ≤ i → i < h.arena_len.toNat → ar'[i]? = vs.arena[i]? :=
      fun i _ hi2 => by
        rw [har']; split
        · rw [List.getElem?_set_ne (by omega)]; exact htailL i (by omega) hi2
        · exact htailL i (by omega) hi2
    have hsent' : ∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
        ar'[t]? = some 0xFFFFFFFF#32 := fun t ht hsome => by
      rw [har']; split
      · have hne : cp.toNat ≠ t := fun heq => by
          subst heq; rw [hsome, Option.getD_some] at hfl; simp at hfl
        rw [List.getElem?_set_ne hne]; exact hsentL t ht hsome
      · exact hsentL t ht hsome
    have hmatch' : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < np0.toNat →
        ar'[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
        ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → ar'[j]? = vs.arena[j]? := by
      intro r hr hr_lt
      rcases Nat.lt_trichotomy r cp.toNat with hlt | rfl | hgt
      · have _ := arenaScanRefs_disjoint hr hcp_in hlt
        obtain ⟨hm_r, hm_j⟩ := hmatchL r hr hlt
        refine ⟨?_, fun j hj1 hj2 => ?_⟩
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact hm_r
          · exact hm_r
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact hm_j j hj1 hj2
          · exact hm_j j hj1 hj2
      · refine ⟨?_, fun j hj1 hj2 => ?_⟩
        · rw [har']; split
          · rw [List.getElem?_set_self (by rw [harL_l]; have := hb.arena_len_le; omega)]
            rw [hhdr_v, Option.getD_some]
          · rename_i h0
            have h0' : (hdr &&& 0x00200000#32) = 0#32 := Classical.byContradiction h0
            have hid : hdr &&& ~~~0x00200000#32 = hdr := by
              calc hdr &&& ~~~0x00200000#32
                  = (hdr &&& ~~~0x00200000#32) ||| (hdr &&& 0x00200000#32) := by
                      rw [h0', BitVec.or_zero]
                _ = hdr &&& (~~~0x00200000#32 ||| 0x00200000#32) :=
                      (BitVec.and_or_distrib_left ..).symm
                _ = hdr := by
                      rw [show (~~~0x00200000#32 ||| 0x00200000#32 : BitVec 32) = 0xFFFFFFFF#32 by
                        decide]
                      exact BitVec.and_allOnes
            rw [htailL _ (Nat.le_refl _) hcp_lt_al, hhdr_v, Option.getD_some, hid]
        · rw [har']; split
          · rw [List.getElem?_set_ne (by omega)]; exact htailL j (by omega) (by omega)
          · exact htailL j (by omega) (by omega)
      · have _ := arenaScanRefs_disjoint hcp_in hr hgt; omega
    refine ⟨by omega, ⟨_, hc_done'⟩, ⟨_, by rw [hnp_eq]; exact htl⟩, fun hlt' => ?_,
      ar', har'_len, htail', hmatch', hsent', hm'⟩
    rw [hnp_eq] at hlt' ⊢
    exact (arenaClauseRefs_next_mem ha hcp_in).resolve_left (by omega)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
