/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Backtrack.WitnessLemmas
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_assign_at_level
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_assign
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_update_target_and_best_phases
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack_without_updating_phases
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.kissat_backtrack_after_conflict
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy `FullMem` Bridge & Certificate Shim for `Proof.Backtrack.Cert` (`Proof.Backtrack.Shim`)

Bridges the legacy `FullMem` contracts in `Proof.Backtrack.Spec` onto the canonical `FrameCalc`
WP proofs in `Proofs.Backtrack.*`, retiring `Proof/Backtrack/{Wp0,Wp1,Wp2}.lean`
(`0` `*_wp` public exports, `0` raw `FullWitnessInv`/`FullOtfsWitnessInv` constructions).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proof.Backtrack.Shim

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proofs.Backtrack

/-! ## 1. Pure Scalar & `FullMem` <-> `ArrSet` Helpers -/

private theorem bv64_ofNat_toNat {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem full_hdr_scalars {c : FullCfg} {s : FullState} (hl : s.LengthsOk c)
    (hcl64 : s.core.cur_level < 2 ^ 64) :
    (toFullHdr c s).max_vars.toNat = c.max_vars ∧
    (toFullHdr c s).cur_vars.toNat = s.core.cur_vars ∧
    (toFullHdr c s).trail_end.toNat = s.core.trail_end ∧
    (toFullHdr c s).propagated.toNat = s.core.propagated ∧
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hmv := c.hmaxv; unfold dimacsBound at hmv
  have hcv := hl.core_ok.cur_vars_le
  have hte := hl.core_ok.trail_end_le
  have hpr := hl.core_ok.propagated_le
  exact ⟨bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by omega),
    bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by omega), bv64_ofNat_toNat hcl64⟩

private theorem backtrackTrailInv_of_otfs {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hl : s.LengthsOk c)
    (hcl64 : s.core.cur_level < 2 ^ 64) (hw : FullOtfsWitnessInv c F0 F_cur s.core) :
    BacktrackTrailInv (toFullHdr c s) s.core.vals s.core.lvl s.core.trl
      s.core.trail_pos s.core.frame_trail := by
  obtain ⟨_, hcv, hte, _, hcl⟩ := full_hdr_scalars hl hcl64
  have := hl.core_ok.trail_end_le; have := hl.core_ok.trl_len; have := hl.core_ok.cur_vars_le
  have hte_trl : s.core.trail_end ≤ s.core.trl.length := by omega
  have hnd : ((s.core.trl.take s.core.trail_end).map (fun l => l.toNat / 2)).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij hbad
    have hlen : (List.map (fun l => l.toNat / 2)
        (s.core.trl.take s.core.trail_end)).length = s.core.trail_end := by
      rw [List.length_map, List.length_take, Nat.min_eq_left hte_trl]
    simp only [List.getElem_map, List.getElem_take] at hbad
    have hit : i < s.core.trail_end := hlen ▸ hi
    have hjt : j < s.core.trail_end := hlen ▸ hj
    have heq' : (s.core.trl[i]?.getD 0#32).toNat / 2 =
        (s.core.trl[j]?.getD 0#32).toNat / 2 := by
      simp only [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hit hte_trl),
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hjt hte_trl), Option.getD_some]
      exact hbad
    have := hw.trail_vars_nodup i j hit hjt heq'
    omega
  refine ⟨by rw [hte, hcv]; exact hw.trail_lits_lt, by rw [hte]; exact hnd,
    by rw [hcv]; exact hw.vals_domain, by rw [hcv, hte]; exact hw.vals_true_iff,
    by rw [hcv, hte]; exact hw.vals_false_iff, by rw [hte, hcl]; exact hw.lvl_le,
    by rw [hte]; exact hw.trail_pos_inv, by rw [hcl, hte]; exact hw.frame_trail_lt,
    by rw [hcl]; exact hw.frame_trail_mono, by rw [hcl]; exact hw.frame_trail_before_lt⟩

private theorem fullMem_close_of_arrSet {c : FullCfg} {s s' : FullState}
    {sub : List ArrayFieldTag} {hnd : sub.Nodup} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : (toFullHdr c s').cfg = (toFullHdr c s).cfg)
    (hrest : ∀ t, t ∈ ArrayFieldTag.all.filter (· ∉ sub) → toArrVals s' t = toArrVals s t)
    (hm : (Eq ((toFullHdr c s').At c.hdr) ⋆ ArrSet (toFullHdr c s') sub (toArrVals s') ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆
        c.pad ⋆ R)) m) :
    (FullMem c s' ⋆ R) m := by
  have h1 : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) =
      ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s') := by
    rw [ArrSet.congr_hdr hcfg.symm]
    exact ArrSet.congr_vals (fun t ht => (hrest t ht).symm)
  rw [h1] at hm
  rw [fullMem_carve_arrSet c s' sub hnd]
  exact sep_ac hm

/-! ## 2. `kissat_assign_at_level` & `kissat_assign` Bridges -/

private def assignTags : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos]

private theorem assignTags_nodup : assignTags.Nodup := by decide

private def assignExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ assignTags)

private theorem assignMem_open {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (AssignMem c.hdr (toFullHdr c s) s.core.vals s.scratch.phases s.core.flags s.core.lvl
      s.core.rsns s.core.trl s.core.trail_pos ⋆
      (ArrSet (toFullHdr c s) assignExtraTags (toArrVals s) ⋆ c.pad ⋆ R)) m := by
  rw [fullMem_carve_arrSet c s assignTags assignTags_nodup] at hm
  let h := toFullHdr c s
  have ha : ArrSet h assignTags (toArrVals s) =
      (array (t := i8) h.values s.core.vals ⋆ array (t := i8) h.phases s.scratch.phases ⋆
       array (t := i32) h.flags s.core.flags ⋆ array (t := i32) h.level s.core.lvl ⋆
       array (t := i32) h.reason s.core.rsns ⋆ array (t := i32) h.trail s.core.trl ⋆
       array (t := i32) h.trail_pos s.core.trail_pos) := by
    simp only [ArrSet, assignTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc]
  rw [ha] at hm
  simpa only [AssignMem, assignExtraTags, sep_assoc] using hm

private theorem assignOk_of_legacy {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    AssignOk (toFullHdr c s) s.core.vals s.scratch.phases s.core.flags s.core.lvl
      s.core.rsns s.core.trl s.core.trail_pos := by
  have hmv := c.hmaxv; unfold dimacsBound at hmv
  have hcv_le := hl.core_ok.cur_vars_le
  have hcv := bv64_ofNat_toNat (n := s.core.cur_vars) (by omega)
  have hmvh := bv64_ofNat_toNat (n := c.max_vars) (by omega)
  have := hl.core_ok.vals_len; have := hl.scratch_ok.phases_len; have := hl.core_ok.flags_len
  have := hl.core_ok.lvl_len; have := hl.core_ok.rsns_len; have := hl.core_ok.trail_pos_len
  have := hl.core_ok.trl_len
  dsimp only [toFullHdr]
  refine ⟨by rw [hcv, hmvh]; exact hcv_le, by rw [hmvh]; omega,
    by rw [hcv]; omega, by rw [hcv]; omega, by rw [hcv]; omega,
    by rw [hcv]; omega, by rw [hcv]; omega, by rw [hcv]; omega,
    by rw [hmvh]; omega⟩

private theorem toFullHdr_assignSet (c : FullCfg) (s : FullState) (hl : s.LengthsOk c)
    (lit alvl : BitVec 32)
    (hlen_lt : ¬(s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
      s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8))
    (fl' : List (BitVec 32)) (unass' : BitVec 64)
    (hfl' : fl' = if alvl = 0#32 then s.core.flags.set (lit.toNat / 2)
      (s.core.flags[lit.toNat / 2]?.getD 0#32 &&& ~~~1#32) else s.core.flags)
    (hunass' : unass' = (assignHdrSet (toFullHdr c s) lit s.core.flags alvl).unassigned) :
    let v := lit.toNat / 2
    let rsn' := if alvl = 0#32 then 0xFFFFFFFF#32 else 0#32
    let unfl' := if alvl = 0#32 then s.core.unflushed + 1#64 else s.core.unflushed
    let _ := (v, rsn')
    toFullHdr c
      { s with core := { s.core with
          trail_end := s.core.trail_end + 1
          unassigned := unass'
          unflushed := unfl'
          flags := fl' } } =
      assignHdrSet (toFullHdr c s) lit s.core.flags alvl := by
  have hmv := c.hmaxv; unfold dimacsBound at hmv
  have hte_lt : s.core.trail_end < c.max_vars := by omega
  have hte1 : BitVec.ofNat 64 (s.core.trail_end + 1) = BitVec.ofNat 64 s.core.trail_end + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_ofNat_toNat (by omega), BitVec.toNat_add, bv64_ofNat_toNat (by omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  cases s with | mk kc sc =>
  subst hunass'
  by_cases ha : alvl = 0#32 <;>
    simp only [toFullHdr, assignHdrSet, FullHdr.set_trail_end, FullHdr.set_unassigned,
      FullHdr.set_unflushed, ha, ↓reduceIte, hte1]

/-- Legacy entailment for `kissat_assign_at_level`: `fullAssignLvlSpec.Le assignAtLevelSpec`. -/
public theorem fullAssignLvlSpec_le : fullAssignLvlSpec.Le assignAtLevelSpec := by
  rintro ⟨p, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hl, hm, hPost⟩
  have hmv := c.hmaxv; unfold dimacsBound at hmv
  have hcv_le := hl.core_ok.cur_vars_le
  have hte_le := hl.core_ok.trail_end_le
  have hcv_eq := bv64_ofNat_toNat (n := s.core.cur_vars) (by omega)
  have hmv_eq := bv64_ofNat_toNat (n := c.max_vars) (by omega)
  have hte_eq := bv64_ofNat_toNat (n := s.core.trail_end) (by omega)
  refine ⟨toFullHdr c s, s.core.vals, s.scratch.phases, s.core.flags, s.core.lvl,
    s.core.rsns, s.core.trl, s.core.trail_pos,
    (ArrSet (toFullHdr c s) assignExtraTags (toArrVals s) ⋆ c.pad ⋆ R),
    assignOk_of_legacy hl, assignMem_open hm, ?_⟩
  have hcond :
      ((toFullHdr c s).cur_vars.toNat ≤ lit.toNat / 2 ∨
        (toFullHdr c s).max_vars.toNat ≤ (toFullHdr c s).trail_end.toNat ∨
        s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) ↔
      (s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
        s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    dsimp only [toFullHdr]; rw [hcv_eq, hmv_eq, hte_eq]
  by_cases hc : s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
      s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8
  · have hc' := hcond.mpr hc
    simp only [hc, hc', ↓reduceIte] at hPost ⊢
    exact hPost
  · have hc' : ¬((toFullHdr c s).cur_vars.toNat ≤ lit.toNat / 2 ∨
        (toFullHdr c s).max_vars.toNat ≤ (toFullHdr c s).trail_end.toNat ∨
        s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) := fun h => hc (hcond.mp h)
    simp only [hc, hc', ↓reduceIte] at hPost ⊢
    intro m' hm'
    unfold assignPostMem at hm'
    let h' := assignHdrSet (toFullHdr c s) lit s.core.flags alvl
    let fl' := if alvl = 0#32 then s.core.flags.set (lit.toNat / 2)
      (s.core.flags[lit.toNat / 2]?.getD 0#32 &&& ~~~1#32) else s.core.flags
    let ph' := if (toFullHdr c s).probing = 0#64 then s.scratch.phases.set (lit.toNat / 2)
      (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else s.scratch.phases
    have hfl'_len : fl'.length = c.max_vars := by
      dsimp only [fl']
      split
      · rw [List.length_set]; exact hl.core_ok.flags_len
      · exact hl.core_ok.flags_len
    have hph'_len : ph'.length = c.max_vars := by
      dsimp only [ph']
      split
      · rw [List.length_set]; exact hl.scratch_ok.phases_len
      · exact hl.scratch_ok.phases_len
    let s' : FullState :=
      { s with
        core :=
          { s.core with
            vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := fl'
            lvl := s.core.lvl.set (lit.toNat / 2) alvl
            rsns := s.core.rsns.set (lit.toNat / 2) (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn)
            trl := s.core.trl.set s.core.trail_end lit
            trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
            trail_end := s.core.trail_end + 1
            unassigned := h'.unassigned
            unflushed := if alvl = 0#32 then s.core.unflushed + 1#64 else s.core.unflushed }
        scratch := { s.scratch with phases := ph' } }
    have hhdr_eq : toFullHdr c s' = h' := by
      have hh := toFullHdr_assignSet c s hl lit alvl hc fl' h'.unassigned rfl rfl
      cases s; exact hh
    have hcfg_eq : (toFullHdr c s').cfg = (toFullHdr c s).cfg := by
      rw [hhdr_eq]; dsimp only [h']
      generalize toFullHdr c s = h0; cases h0
      by_cases ha : alvl = 0#32 <;> simp [assignHdrSet, ha, FullHdr.cfg,
        FullHdr.set_trail_end, FullHdr.set_unassigned, FullHdr.set_unflushed]
    have hm_sub : (Eq ((toFullHdr c s').At c.hdr) ⋆
        ArrSet (toFullHdr c s') assignTags (toArrVals s') ⋆
        (ArrSet (toFullHdr c s) assignExtraTags (toArrVals s) ⋆ c.pad ⋆ R)) m' := by
      rw [hhdr_eq]
      have ha : ArrSet h' assignTags (toArrVals s') =
          (array (t := i8) h'.values s'.core.vals ⋆ array (t := i8) h'.phases s'.scratch.phases ⋆
           array (t := i32) h'.flags s'.core.flags ⋆ array (t := i32) h'.level s'.core.lvl ⋆
           array (t := i32) h'.reason s'.core.rsns ⋆ array (t := i32) h'.trail s'.core.trl ⋆
           array (t := i32) h'.trail_pos s'.core.trail_pos) := by
        simp only [ArrSet, assignTags, List.map, ArrSet.sepL, arrAtom, toArrVals,
          sep_emp, sep_assoc]
      rw [ha]
      have hte_s : s.core.trail_end = (toFullHdr c s).trail_end.toNat := hte_eq.symm
      simpa only [AssignMem, s', h', ph', fl', hte_s, sep_assoc] using hm'
    have hm_full : (FullMem c s' ⋆ R) m' :=
      fullMem_close_of_arrSet hcfg_eq (sub := assignTags) (hnd := assignTags_nodup)
        (fun t ht => by cases t <;> first | exact absurd ht (by decide) | rfl) hm_sub
    exact hPost fl' h'.unassigned ph' m' hfl'_len hph'_len hm_full

private theorem fullAssign_wp {Γ : Env}
    (hAssignLvl : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec) :
    fullAssignSpec.Le (Func.wp Γ Src.Backtrack.kissat_assign_body) := by
  rintro ⟨p, lit, rsn, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hl, hcl32, hm, hPost⟩
  have hm0 : (Eq ((toFullHdr c s).At c.hdr) ⋆ (FullArrs c s ⋆ R)) m := by
    rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm
  refine kissat_assign_wp_at Γ hm0 ?_
  have hcl64 : s.core.cur_level < 2 ^ 64 := Nat.lt_trans hcl32 (by decide)
  have hcl_eq : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
    dsimp only [toFullHdr]; exact bv64_ofNat_toNat hcl64
  rw [hcl_eq]
  refine hAssignLvl (c.hdr, lit, rsn, BitVec.ofNat 32 s.core.cur_level, ()) m _ X
    ⟨c, s, R, rfl, hl, hm, ?_⟩
  have hzero : (BitVec.ofNat 32 s.core.cur_level = 0#32) ↔ s.core.cur_level = 0 := by
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl32] at h'
      exact h'
    · intro h; rw [h]
  by_cases hc : s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
      s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8
  · simp only [hc, ↓reduceIte] at hPost ⊢; exact hPost
  · simp only [hc, ↓reduceIte, hzero] at hPost ⊢; exact hPost

/-! ## 3. `kissat_update_target_and_best_phases` Bridge -/

private def saveTags : List ArrayFieldTag := [.values, .phases_target, .phases_best]

private theorem saveTags_nodup : saveTags.Nodup := by decide

private def saveExtraTags : List ArrayFieldTag := ArrayFieldTag.all.filter (· ∉ saveTags)

private theorem saveMem_open {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (SavePhasesMem c.hdr (toFullHdr c s) s.core.vals s.scratch.phases_target
      s.scratch.phases_best ⋆
      (ArrSet (toFullHdr c s) saveExtraTags (toArrVals s) ⋆ c.pad ⋆ R)) m := by
  rw [fullMem_carve_arrSet c s saveTags saveTags_nodup] at hm
  have ha : ArrSet (toFullHdr c s) saveTags (toArrVals s) =
      (array (t := i8) (toFullHdr c s).values s.core.vals ⋆
       array (t := i8) (toFullHdr c s).phases_target s.scratch.phases_target ⋆
       array (t := i8) (toFullHdr c s).phases_best s.scratch.phases_best) := by
    simp only [ArrSet, saveTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc]
  rw [ha] at hm
  simpa only [SavePhasesMem, saveExtraTags, sep_assoc] using hm

private theorem savePhasesOk_of_legacy {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    SavePhasesOk (toFullHdr c s) s.core.vals s.scratch.phases_target s.scratch.phases_best := by
  have hmv := c.hmaxv; unfold dimacsBound at hmv
  have hcv_le := hl.core_ok.cur_vars_le
  have hcv := bv64_ofNat_toNat (n := s.core.cur_vars) (by omega)
  have := hl.core_ok.vals_len; have := hl.scratch_ok.phases_target_len
  have := hl.scratch_ok.phases_best_len; dsimp only [toFullHdr]
  refine ⟨by rw [hcv]; omega, by rw [hcv]; omega, by rw [hcv]; omega, by rw [hcv]; omega⟩

private theorem toFullHdr_savePhases (c : FullCfg) (s : FullState)
    (ptgt' pbst' : List (BitVec 8)) :
    let h' := savePhasesHdrSet (toFullHdr c s)
    toFullHdr c
      { s with scratch := { s.scratch with
          target_assigned := h'.target_assigned, best_assigned := h'.best_assigned,
          phases_target := ptgt', phases_best := pbst' } } = h' := by
  cases s with | mk kc sc =>
  dsimp only
  let h0 := toFullHdr c ⟨kc, sc⟩
  by_cases h1 : h0.probing ≠ 0#64 ∨ h0.stable = 0#64
  · have hsp : savePhasesHdrSet h0 = h0 := by simp only [savePhasesHdrSet, h1, ↓reduceIte]
    rw [hsp]; rfl
  · have hsp : savePhasesHdrSet h0 =
        let ass := savePhasesAssigned h0
        let h1' := if h0.target_assigned.toNat < ass.toNat then
          h0.set_target_assigned ass else h0
        if h0.best_assigned.toNat < ass.toNat then h1'.set_best_assigned ass else h1' := by
      simp only [savePhasesHdrSet, h1, ↓reduceIte]
    rw [hsp]; dsimp only
    by_cases h2 : h0.target_assigned.toNat < (savePhasesAssigned h0).toNat <;>
      by_cases h3 : h0.best_assigned.toNat < (savePhasesAssigned h0).toNat <;>
      simp only [h2, h3, ↓reduceIte, FullHdr.set_target_assigned, FullHdr.set_best_assigned] <;>
      rfl

/-- Legacy entailment for `kissat_update_target_and_best_phases`:
`fullSaveTargetBestSpec.Le updateTargetAndBestPhasesSpec`. -/
public theorem fullSaveTargetBestSpec_le :
    fullSaveTargetBestSpec.Le updateTargetAndBestPhasesSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  refine ⟨toFullHdr c s, s.core.vals, s.scratch.phases_target, s.scratch.phases_best,
    (ArrSet (toFullHdr c s) saveExtraTags (toArrVals s) ⋆ c.pad ⋆ R),
    savePhasesOk_of_legacy hlen, saveMem_open hm, fun ptgt' pbst' m' hpt hpb hm' => ?_⟩
  let h' := savePhasesHdrSet (toFullHdr c s)
  let s' : FullState :=
    { s with scratch := { s.scratch with
        target_assigned := h'.target_assigned, best_assigned := h'.best_assigned,
        phases_target := ptgt', phases_best := pbst' } }
  have hl' : s'.LengthsOk c := LengthsOk.of_set hlen fun a => by
    cases a <;> first | exact hpt.1 | exact hpb.1 | rfl
  have hhdr' : toFullHdr c s' = h' := toFullHdr_savePhases c s ptgt' pbst'
  have hcfg' : (toFullHdr c s').cfg = (toFullHdr c s).cfg := by
    rw [hhdr']; exact FullHdr.cfg_savePhasesHdrSet (toFullHdr c s)
  have hm_sub : (Eq ((toFullHdr c s').At c.hdr) ⋆
      ArrSet (toFullHdr c s') saveTags (toArrVals s') ⋆
      (ArrSet (toFullHdr c s) saveExtraTags (toArrVals s) ⋆ c.pad ⋆ R)) m' := by
    rw [hhdr']
    have ha : ArrSet h' saveTags (toArrVals s') =
        (array (t := i8) h'.values s'.core.vals ⋆
         array (t := i8) h'.phases_target s'.scratch.phases_target ⋆
         array (t := i8) h'.phases_best s'.scratch.phases_best) := by
      simp only [ArrSet, saveTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc]
    rw [ha]
    simpa only [SavePhasesMem, s', sep_assoc] using hm'
  have hm_full : (FullMem c s' ⋆ R) m' :=
    fullMem_close_of_arrSet hcfg' (sub := saveTags) (hnd := saveTags_nodup) (fun t ht => by
      cases t <;> first | exact absurd ht (by decide) | rfl) hm_sub
  exact hQ () s' m' rfl hl' ⟨bt_fullProbeScratchPres_refl s, h'.target_assigned,
    h'.best_assigned, ptgt', pbst', rfl⟩ hm_full

/-! ## 4. Shared Backtrack Raw & Full Legacy Post Bridge -/

private def btRawTags : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .q_stamp, .frame_trail,
   .heap, .pos, .score]

private theorem btRawTags_nodup : btRawTags.Nodup := by decide

private def btRawExtraTags : List ArrayFieldTag := ArrayFieldTag.all.filter (· ∉ btRawTags)

private theorem btRawMem_open {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (BacktrackRawMem c.hdr (toFullHdr c s) s.core.vals s.core.flags s.core.lvl s.core.rsns
      s.core.trl s.core.trail_pos s.scratch.q_stamp s.core.frame_trail s.scratch.heap
      s.scratch.pos s.scratch.score ⋆
      (ArrSet (toFullHdr c s) btRawExtraTags (toArrVals s) ⋆ c.pad ⋆ R)) m := by
  rw [fullMem_carve_arrSet c s btRawTags btRawTags_nodup] at hm
  let h := toFullHdr c s
  have ha : ArrSet h btRawTags (toArrVals s) =
      (array (t := i8) h.values s.core.vals ⋆ array (t := i32) h.flags s.core.flags ⋆
       array (t := i32) h.level s.core.lvl ⋆ array (t := i32) h.reason s.core.rsns ⋆
       array (t := i32) h.trail s.core.trl ⋆ array (t := i32) h.trail_pos s.core.trail_pos ⋆
       array (t := i32) h.q_stamp s.scratch.q_stamp ⋆
       array (t := i32) h.frame_trail s.core.frame_trail ⋆
       array (t := i32) h.heap s.scratch.heap ⋆ array (t := i32) h.pos s.scratch.pos ⋆
       array64 h.score s.scratch.score) := by
    simp only [ArrSet, btRawTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc]
  rw [ha] at hm
  simpa only [BacktrackRawMem, btRawExtraTags, sep_assoc] using hm

private def btTags : List ArrayFieldTag :=
  [.values, .phases_target, .phases_best, .flags, .level, .reason, .trail, .trail_pos,
   .q_stamp, .frame_trail, .heap, .pos, .score]

private theorem btTags_nodup : btTags.Nodup := by decide

private def btExtraTags : List ArrayFieldTag := ArrayFieldTag.all.filter (· ∉ btTags)

private theorem btMem_open {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (BacktrackMem c.hdr (toFullHdr c s) s.core.vals s.scratch.phases_target
      s.scratch.phases_best s.core.flags s.core.lvl s.core.rsns s.core.trl s.core.trail_pos
      s.scratch.q_stamp s.core.frame_trail s.scratch.heap s.scratch.pos s.scratch.score ⋆
      ((ArrSet (toFullHdr c s) btExtraTags (toArrVals s) ⋆ c.pad) ⋆ R)) m := by
  rw [fullMem_carve_arrSet c s btTags btTags_nodup] at hm
  let h := toFullHdr c s
  have ha : ArrSet h btTags (toArrVals s) =
      (array (t := i8) h.values s.core.vals ⋆
       array (t := i8) h.phases_target s.scratch.phases_target ⋆
       array (t := i8) h.phases_best s.scratch.phases_best ⋆
       array (t := i32) h.flags s.core.flags ⋆ array (t := i32) h.level s.core.lvl ⋆
       array (t := i32) h.reason s.core.rsns ⋆ array (t := i32) h.trail s.core.trl ⋆
       array (t := i32) h.trail_pos s.core.trail_pos ⋆
       array (t := i32) h.q_stamp s.scratch.q_stamp ⋆
       array (t := i32) h.frame_trail s.core.frame_trail ⋆
       array (t := i32) h.heap s.scratch.heap ⋆ array (t := i32) h.pos s.scratch.pos ⋆
       array64 h.score s.scratch.score) := by
    simp only [ArrSet, btTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc]
  rw [ha] at hm
  simpa only [BacktrackMem, btExtraTags, sep_assoc] using hm

private theorem btRawOk_of_legacy {c : FullCfg} {s : FullState} {target_lvl : BitVec 64}
    (hl : s.LengthsOk c) (hcl64 : s.core.cur_level < 2 ^ 64)
    (htv : target_lvl.toNat < s.core.cur_level → target_lvl.toNat < c.max_vars) :
    BacktrackRawOk (toFullHdr c s) s.core.vals s.core.flags s.core.lvl s.core.rsns
      s.core.trl s.core.trail_pos s.scratch.q_stamp s.core.frame_trail s.scratch.heap
      s.scratch.pos s.scratch.score target_lvl := by
  have hmv := c.hmaxv; unfold dimacsBound at hmv
  obtain ⟨hmv_eq, hcv_eq, hte_eq, _, hcl_eq⟩ := full_hdr_scalars hl hcl64
  have := hl.core_ok.vals_len; have := hl.core_ok.flags_len; have := hl.core_ok.lvl_len
  have := hl.core_ok.rsns_len; have := hl.core_ok.trl_len; have := hl.core_ok.trail_pos_len
  have := hl.scratch_ok.q_stamp_len; have := hl.scratch_ok.heap_len_arr
  have := hl.scratch_ok.pos_len; have := hl.scratch_ok.score_len; have := hl.core_ok.cur_vars_le
  refine ⟨by rw [hcv_eq, hmv_eq]; exact hl.core_ok.cur_vars_le, by rw [hmv_eq]; omega,
    by rw [hte_eq, hcv_eq]; exact hl.core_ok.trail_end_le, fun hlt => ?_,
    by rw [hcv_eq]; omega, by rw [hcv_eq]; omega, by rw [hcv_eq]; omega,
    by rw [hcv_eq]; omega, by rw [hcv_eq]; omega, by rw [hcv_eq]; omega,
    by rw [hcv_eq]; omega, by rw [hcv_eq]; omega, by rw [hcv_eq]; omega, by rw [hcv_eq]; omega⟩
  rw [hcl_eq] at hlt
  have hmax := htv hlt
  refine ⟨by rw [hmv_eq]; exact hmax, ?_⟩
  rw [hl.core_ok.frame_trail_len]; omega

private theorem btOk_of_legacy {c : FullCfg} {s : FullState} {target_lvl : BitVec 64}
    (hl : s.LengthsOk c) (hcl64 : s.core.cur_level < 2 ^ 64)
    (htv : target_lvl.toNat < s.core.cur_level → target_lvl.toNat < c.max_vars) :
    BacktrackOk (toFullHdr c s) s.core.vals s.scratch.phases_target s.scratch.phases_best
      s.core.flags s.core.lvl s.core.rsns s.core.trl s.core.trail_pos s.scratch.q_stamp
      s.core.frame_trail s.scratch.heap s.scratch.pos s.scratch.score target_lvl := by
  have hraw := btRawOk_of_legacy hl hcl64 htv
  obtain ⟨hmv_eq, hcv_eq, _, _, _⟩ := full_hdr_scalars hl hcl64
  have := hl.core_ok.cur_vars_le
  have := hl.scratch_ok.phases_target_len
  have := hl.scratch_ok.phases_best_len
  exact ⟨hraw.cur_vars_le, hraw.max_vars_lt, hraw.trail_end_le,
    fun hlt => (hraw.target_lvl_lt hlt).1,
    hraw.vals_len, by rw [hcv_eq]; omega, by rw [hcv_eq]; omega,
    hraw.fl_len, hraw.lvl_len, hraw.rsns_len, hraw.trl_len, hraw.tpos_len, hraw.qs_len,
    by rw [hmv_eq, hl.core_ok.frame_trail_len]; exact Nat.le_refl _,
    hraw.hp_len, hraw.ps_len, hraw.sc_len⟩

private theorem toFullHdr_btRawHdrSet (c : FullCfg) (s : FullState)
    (hl' unass' qsi' qss' te' prop' target_lvl : BitVec 64)
    (vals' : List (BitVec 8)) (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) :
    toFullHdr c
      { s with
        core := { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                              trail_pos := tpos', trail_end := te'.toNat,
                              propagated := prop'.toNat, cur_level := target_lvl.toNat,
                              unassigned := unass' }
        scratch := { s.scratch with heap := hp', pos := ps', heap_len := hl'.toNat,
                                    q_search_idx := qsi', q_search_stamp := qss' } } =
      backtrackRawHdrSet (toFullHdr c s) hl' unass' qsi' qss' te' prop' target_lvl := by
  cases s
  simp only [toFullHdr, backtrackRawHdrSet, FullHdr.set_heap_len, FullHdr.set_unassigned,
    FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp, FullHdr.set_trail_end,
    FullHdr.set_propagated, FullHdr.set_cur_level, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem btRawPost_noop_witness {c : FullCfg} {s : FullState} {target_lvl : BitVec 64}
    (hle : s.core.cur_level ≤ target_lvl.toNat) :
    ((∃ F0 F_cur, FullWitnessInv c F0 F_cur s.core ∨ FullOtfsWitnessInv c F0 F_cur s.core) →
      (∀ l < 2 * s.core.cur_vars, s.core.vals[l]?.getD 0#8 =
        if (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then
          s.core.vals[l]?.getD 0#8 else 0#8) ∧
      (∀ i < s.core.trail_end, let v := (s.core.trl[i]?.getD 0#32).toNat / 2
        s.core.lvl[v]?.getD 0#32 =
          if (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat then
            s.core.lvl[v]?.getD 0#32 else 0#32)) ∧
    (∀ F0 F_cur, FullWitnessInv c F0 F_cur s.core → target_lvl.toNat ≤ s.core.cur_level →
      FullWitnessInv c F0 F_cur s.core) ∧
    (∀ F0 F_cur, FullOtfsWitnessInv c F0 F_cur s.core → target_lvl.toNat < s.core.cur_level →
      FullWitnessInv c F0 F_cur s.core) := by
  refine ⟨?_, fun _ _ hw _ => hw, fun _ _ _ hlt => by omega⟩
  rintro ⟨F0, F_cur, hw | hw⟩
  · refine ⟨fun l hl => ?_, fun i hi => ?_⟩
    · by_cases hlv : (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat
      · simp only [hlv, ↓reduceIte]
      · simp only [hlv, ↓reduceIte]
        exact bt_witness_nochange_vals_zero hw hle hl (Nat.lt_of_not_le hlv)
    · have hlv := Nat.le_trans (hw.lvl_le i hi) hle; simp only [hlv, ↓reduceIte]
  · refine ⟨fun l hl => ?_, fun i hi => ?_⟩
    · by_cases hlv : (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat
      · simp only [hlv, ↓reduceIte]
      · simp only [hlv, ↓reduceIte]; exact bt_nochange_vals_zero hw hle hl (Nat.lt_of_not_le hlv)
    · have hlv := Nat.le_trans (hw.lvl_le i hi) hle; simp only [hlv, ↓reduceIte]

private theorem btRawPost_active_bridge {c : FullCfg} {s s' : FullState}
    {target_lvl hl' unass' qsi' qss' te' prop' : BitVec 64}
    {vals' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hl : s.LengthsOk c) (hcl64 : s.core.cur_level < 2 ^ 64)
    (hcl_lt : target_lvl.toNat < s.core.cur_level)
    (htrl_bd : ∀ i < s.core.trail_end, (s.core.trl[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hs'_core : s'.core =
      { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                    trail_pos := tpos', trail_end := te'.toNat, propagated := prop'.toNat,
                    cur_level := target_lvl.toNat, unassigned := unass' })
    (hl'_ok : s'.LengthsOk c)
    (hpost : BacktrackRawPost (toFullHdr c s) s.core.vals s.core.lvl s.core.rsns s.core.trl
      s.core.trail_pos s.core.frame_trail s.scratch.heap s.scratch.pos target_lvl
      hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps') :
    te'.toNat ≤ s.core.trail_end ∧ prop'.toNat ≤ te'.toNat ∧
    target_lvl.toNat = min s.core.cur_level target_lvl.toNat ∧
    (∀ i < te'.toNat, (trl'[i]?.getD 0#32).toNat < 2 * s.core.cur_vars) ∧
    (∀ v < s.core.cur_vars, (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat →
      lvl'[v]?.getD 0#32 = s.core.lvl[v]?.getD 0#32) ∧
    ((∃ F0 F_cur, FullWitnessInv c F0 F_cur s.core ∨ FullOtfsWitnessInv c F0 F_cur s.core) →
      (∀ l < 2 * s.core.cur_vars, vals'[l]?.getD 0#8 =
        if (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then
          s.core.vals[l]?.getD 0#8 else 0#8) ∧
      (∀ i < s.core.trail_end, let v := (s.core.trl[i]?.getD 0#32).toNat / 2
        lvl'[v]?.getD 0#32 =
          if (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat then
            s.core.lvl[v]?.getD 0#32 else 0#32)) ∧
    (∀ F0 F_cur, FullWitnessInv c F0 F_cur s.core → target_lvl.toNat ≤ s.core.cur_level →
      FullWitnessInv c F0 F_cur s'.core) ∧
    (∀ F0 F_cur, FullOtfsWitnessInv c F0 F_cur s.core → target_lvl.toNat < s.core.cur_level →
      FullWitnessInv c F0 F_cur s'.core) := by
  obtain ⟨_, hcv_eq, hte_eq, _, _⟩ := full_hdr_scalars hl hcl64
  rcases hpost with ⟨_, _, _, _, _, _, _, hte_le, hpr_le, _, _, hbd', hk_lvl, _, hinv⟩
  rw [hte_eq] at hte_le
  rw [hte_eq, hcv_eq] at hbd'
  rw [hcv_eq] at hk_lvl
  have htr'_bd : ∀ i < te'.toNat, (trl'[i]?.getD 0#32).toNat < 2 * s.core.cur_vars :=
    hbd' htrl_bd
  have hw_otfs_step :
      ∀ F0 F_cur, FullOtfsWitnessInv c F0 F_cur s.core → FullWitnessInv c F0 F_cur s'.core := by
    intro F0 F_cur hw
    obtain ⟨hw_inv, hw_te, hw_trl, hw_vals, hw_lvl, hw_rsns⟩ :=
      hinv (backtrackTrailInv_of_otfs hl hcl64 hw)
    rw [hte_eq] at hw_te hw_trl hw_lvl hw_rsns
    rw [hcv_eq] at hw_vals
    have hw' := bt_otfs_preserves_fullWitness (s := s) (s' := s') hw hcl_lt
      (by rw [hs'_core]) (by rw [hs'_core]) (by rw [hs'_core]) (by rw [hs'_core])
      (by rw [hs'_core]) (by rw [hs'_core]) (by rw [hs'_core]) (by rw [hs'_core])
      (by rw [hs'_core]) (by rw [hs'_core]) (by rw [hs'_core]) hl hl'_ok
      (fun i hi => by rw [hs'_core]; exact hw_trl i (by rw [hs'_core] at hi; exact hi))
      (by rw [hs'_core]; exact hw_te)
      (fun l hll => by rw [hs'_core]; exact hw_vals l hll)
      (fun i hii => by rw [hs'_core]; exact hw_lvl i hii)
      (fun i hii => by rw [hs'_core]; exact hw_rsns i hii)
      (fun i hii => by
        rw [hs'_core] at hii ⊢
        have htp := hw_inv.trail_pos_inv i hii
        simpa only [backtrackRawHdrSet, FullHdr.set_heap_len, FullHdr.set_unassigned,
          FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp, FullHdr.set_trail_end,
          FullHdr.set_propagated, FullHdr.set_cur_level] using htp)
      (fun _ h => by rw [hs'_core] at h; exact h)
    exact hw'
  refine ⟨hte_le, hpr_le, (Nat.min_eq_right (Nat.le_of_lt hcl_lt)).symm, htr'_bd, hk_lvl, ?_,
    fun F0 F_cur hw _ => hw_otfs_step F0 F_cur hw.toOtfs,
    fun F0 F_cur hw _ => hw_otfs_step F0 F_cur hw⟩
  rintro ⟨F0, F_cur, hw | hw⟩
  · have ⟨_, _, _, hw_vals, hw_lvl, _⟩ := hinv (backtrackTrailInv_of_otfs hl hcl64 hw.toOtfs)
    rw [hcv_eq] at hw_vals; rw [hte_eq] at hw_lvl
    exact ⟨hw_vals, hw_lvl⟩
  · have ⟨_, _, _, hw_vals, hw_lvl, _⟩ := hinv (backtrackTrailInv_of_otfs hl hcl64 hw)
    rw [hcv_eq] at hw_vals; rw [hte_eq] at hw_lvl
    exact ⟨hw_vals, hw_lvl⟩

/-- Legacy entailment for `kissat_backtrack_without_updating_phases`:
`fullBacktrackRawSpec.Le backtrackWithoutUpdatingPhasesSpec`. -/
public theorem fullBacktrackRawSpec_le :
    fullBacktrackRawSpec.Le backtrackWithoutUpdatingPhasesSpec := by
  rintro ⟨p, target_lvl, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hcl64, htv, htrl_bd, hm, hPost⟩
  obtain ⟨_, hcv_eq, hte_eq, _, hcl_eq⟩ := full_hdr_scalars hlen hcl64
  refine ⟨toFullHdr c s, s.core.vals, s.core.flags, s.core.lvl, s.core.rsns, s.core.trl,
    s.core.trail_pos, s.scratch.q_stamp, s.core.frame_trail, s.scratch.heap, s.scratch.pos,
    s.scratch.score, (ArrSet (toFullHdr c s) btRawExtraTags (toArrVals s) ⋆ c.pad ⋆ R),
    btRawOk_of_legacy hlen hcl64 htv, btRawMem_open hm, ?_⟩
  by_cases hle : s.core.cur_level ≤ target_lvl.toNat
  · have hle' : (toFullHdr c s).cur_level.toNat ≤ target_lvl.toNat := by rwa [hcl_eq]
    simp only [hle', ↓reduceIte]
    have hnoop := btRawPost_noop_witness (c := c) (s := s) (target_lvl := target_lvl) hle
    exact hPost s.core.vals s.core.lvl s.core.rsns s.core.trl s.core.trail_pos
      s.core.trail_end s.core.propagated s.core.cur_level s.core.unassigned s.scratch m
      hlen (Nat.le_refl _) hlen.core_ok.propagated_le (Nat.min_eq_left hle).symm
      (bt_fullProbeScratchPres_refl s)
      ⟨s.scratch.target_assigned, s.scratch.best_assigned, s.scratch.phases_target,
        s.scratch.phases_best, s.scratch.heap, s.scratch.pos, s.scratch.heap_len,
        s.scratch.q_search_idx, s.scratch.q_search_stamp, rfl⟩
      htrl_bd (fun _ _ _ => rfl) hnoop.1 hnoop.2.1 hnoop.2.2 hm
  · have hlt' : ¬(toFullHdr c s).cur_level.toNat ≤ target_lvl.toNat := by
      rwa [hcl_eq]
    have hcl_lt : target_lvl.toNat < s.core.cur_level := Nat.lt_of_not_le hle
    simp only [hlt', ↓reduceIte]
    intro hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' m' hpost hm'
    let h' := backtrackRawHdrSet (toFullHdr c s) hl' unass' qsi' qss' te' prop' target_lvl
    let sc' : FullScratch :=
      { s.scratch with heap := hp', pos := ps', heap_len := hl'.toNat,
                       q_search_idx := qsi', q_search_stamp := qss' }
    let s' : FullState :=
      { core := { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                              trail_pos := tpos', trail_end := te'.toNat,
                              propagated := prop'.toNat, cur_level := target_lvl.toNat,
                              unassigned := unass' }
        scratch := sc' }
    have ⟨hv_l, hlvl_l, hrs_l, htr_l, htp_l, hhp_l, hps_l, hte_le_h, hpr_le, _⟩ := hpost
    have hte_le : te'.toNat ≤ s.core.trail_end := by rwa [hte_eq] at hte_le_h
    have hl'_ok : s'.LengthsOk c := LengthsOk.of_set hlen
      (fun a => by
        cases a <;> first
          | exact hv_l | exact hlvl_l | exact hrs_l | exact htr_l
          | exact htp_l | exact hhp_l | exact hps_l | rfl)
      (hte_le := Nat.le_trans hte_le hlen.core_ok.trail_end_le) (hpr_le := hpr_le)
    have hhdr' : toFullHdr c s' = h' :=
      toFullHdr_btRawHdrSet c s hl' unass' qsi' qss' te' prop' target_lvl
        vals' lvl' rsns' trl' tpos' hp' ps'
    have hcfg' : (toFullHdr c s').cfg = (toFullHdr c s).cfg := by
      rw [hhdr']; exact FullHdr.cfg_backtrackRawHdrSet (toFullHdr c s) _ _ _ _ _ _ _
    have hm_sub : (Eq ((toFullHdr c s').At c.hdr) ⋆
        ArrSet (toFullHdr c s') btRawTags (toArrVals s') ⋆
        (ArrSet (toFullHdr c s) btRawExtraTags (toArrVals s) ⋆ c.pad ⋆ R)) m' := by
      rw [hhdr']
      have ha : ArrSet h' btRawTags (toArrVals s') =
          (array (t := i8) h'.values s'.core.vals ⋆ array (t := i32) h'.flags s'.core.flags ⋆
           array (t := i32) h'.level s'.core.lvl ⋆ array (t := i32) h'.reason s'.core.rsns ⋆
           array (t := i32) h'.trail s'.core.trl ⋆
           array (t := i32) h'.trail_pos s'.core.trail_pos ⋆
           array (t := i32) h'.q_stamp s'.scratch.q_stamp ⋆
           array (t := i32) h'.frame_trail s'.core.frame_trail ⋆
           array (t := i32) h'.heap s'.scratch.heap ⋆ array (t := i32) h'.pos s'.scratch.pos ⋆
           array64 h'.score s'.scratch.score) := by
        simp only [ArrSet, btRawTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc]
      rw [ha]
      simpa only [BacktrackRawMem, s', h', sep_assoc] using hm'
    have hm_full : (FullMem c s' ⋆ R) m' :=
      fullMem_close_of_arrSet hcfg' (sub := btRawTags) (hnd := btRawTags_nodup)
        (fun t ht => by cases t <;> first | exact absurd ht (by decide) | rfl) hm_sub
    have hbr := btRawPost_active_bridge (s' := s') hlen hcl64 hcl_lt htrl_bd rfl hl'_ok hpost
    exact hPost vals' lvl' rsns' trl' tpos' te'.toNat prop'.toNat target_lvl.toNat unass' sc' m'
      hl'_ok hbr.1 hbr.2.1 hbr.2.2.1 (bt_fullProbeScratchPres_refl s)
      ⟨s.scratch.target_assigned, s.scratch.best_assigned, s.scratch.phases_target,
        s.scratch.phases_best, hp', ps', hl'.toNat, qsi', qss', rfl⟩
      hbr.2.2.2.1 hbr.2.2.2.2.1 hbr.2.2.2.2.2.1 hbr.2.2.2.2.2.2.1 hbr.2.2.2.2.2.2.2 hm_full

/-! ## 5. Framed `BtSaveCall` / `BtRawCall` Adapters & `kissat_backtrack*` Bridges -/

private def mkBtState (s0 : FullState) (sn : BtSnap) : FullState :=
  { core :=
      { s0.core with
        vals := sn.vals, lvl := sn.lvl, rsns := sn.rsns, trl := sn.trl,
        trail_pos := sn.tpos, trail_end := sn.h.trail_end.toNat,
        propagated := sn.h.propagated.toNat, cur_level := sn.h.cur_level.toNat,
        unassigned := sn.h.unassigned, probing := sn.h.probing }
    scratch :=
      { s0.scratch with
        phases_target := sn.ptgt, phases_best := sn.pbst,
        heap := sn.hp, pos := sn.ps,
        target_assigned := sn.h.target_assigned, best_assigned := sn.h.best_assigned,
        heap_len := sn.h.heap_len.toNat, q_search_idx := sn.h.q_search_idx,
        q_search_stamp := sn.h.q_search_stamp } }

private def btHdrSet (h0 : FullHdr)
    (te pr cl un pb ta ba hl qsi qss : BitVec 64) : FullHdr :=
  { h0 with
    trail_end := te, propagated := pr, cur_level := cl, unassigned := un,
    probing := pb, target_assigned := ta, best_assigned := ba, heap_len := hl,
    q_search_idx := qsi, q_search_stamp := qss }

private theorem btHdrSet_self (h : FullHdr) :
    h = btHdrSet h h.trail_end h.propagated h.cur_level h.unassigned h.probing
      h.target_assigned h.best_assigned h.heap_len h.q_search_idx h.q_search_stamp := by
  cases h; rfl

private theorem btSetProbing_proj (h : FullHdr) (p' : BitVec 64) :
    let h' := h.set_probing p'
    h'.cfg = h.cfg ∧ h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧
    h'.trail_end = h.trail_end ∧ h'.propagated = h.propagated := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def BtHdrEq (c : FullCfg) (s0 : FullState) (h : FullHdr) : Prop :=
  ∃ te pr cl un pb ta ba hl qsi qss,
    h = btHdrSet (toFullHdr c s0) te pr cl un pb ta ba hl qsi qss

private theorem btHdrEq_init (c : FullCfg) (s0 : FullState) :
    BtHdrEq c s0 (toFullHdr c s0) :=
  ⟨_, _, _, _, _, _, _, _, _, _, btHdrSet_self _⟩

private theorem btHdrEq_ta_ba {c : FullCfg} {s0 : FullState} {h : FullHdr} (ta' ba' : BitVec 64)
    (heq : BtHdrEq c s0 h) : BtHdrEq c s0 ((h.set_target_assigned ta').set_best_assigned ba') := by
  rcases heq with ⟨te, pr, cl, un, pb, _, _, hl, qsi, qss, rfl⟩
  exact ⟨te, pr, cl, un, pb, ta', ba', hl, qsi, qss, rfl⟩

private theorem btHdrEq_setProbing {c : FullCfg} {s0 : FullState} {h : FullHdr} (p' : BitVec 64)
    (heq : BtHdrEq c s0 h) : BtHdrEq c s0 (h.set_probing p') := by
  rcases heq with ⟨te, pr, cl, un, _, ta, ba, hl, qsi, qss, rfl⟩
  exact ⟨te, pr, cl, un, p', ta, ba, hl, qsi, qss, rfl⟩

private theorem btHdrEq_rawTaBa {c : FullCfg} {s0 : FullState} {h : FullHdr}
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64)
    (heq : BtHdrEq c s0 h) :
    BtHdrEq c s0 (((backtrackRawHdrSet h hl' unass' qsi' qss' te' prop'
      cl').set_target_assigned ta').set_best_assigned ba') := by
  rcases heq with ⟨_, _, _, _, pb, _, _, _, _, _, rfl⟩
  exact ⟨te', prop', cl', unass', pb, ta', ba', hl', qsi', qss', rfl⟩

private theorem toFullHdr_mkBtState_btHdrSet (c : FullCfg) (s0 : FullState)
    (vals ptgt pbst : List (BitVec 8)) (lvl rsns trl tpos hp ps : List (BitVec 32))
    (te pr cl un pb ta ba hl qsi qss : BitVec 64) :
    toFullHdr c (mkBtState s0 ⟨btHdrSet (toFullHdr c s0) te pr cl un pb ta ba hl qsi qss,
      vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩) =
      btHdrSet (toFullHdr c s0) te pr cl un pb ta ba hl qsi qss := by
  cases s0 with | mk kc sc =>
  simp only [mkBtState, toFullHdr, btHdrSet, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem toFullHdr_mkBtState {c : FullCfg} {s0 : FullState} {sn : BtSnap}
    (heq : BtHdrEq c s0 sn.h) : toFullHdr c (mkBtState s0 sn) = sn.h := by
  rcases heq with ⟨te, pr, cl, un, pb, ta, ba, hl, qsi, qss, h_eq⟩
  rcases sn with ⟨h, vals, ptgt, pbst, lvl, rsns, trl, tpos, hp, ps⟩
  dsimp only at h_eq
  rw [h_eq]
  exact toFullHdr_mkBtState_btHdrSet c s0 vals ptgt pbst lvl rsns trl tpos hp ps
    te pr cl un pb ta ba hl qsi qss

private def BtInv (c : FullCfg) (s0 : FullState) (sn : BtSnap) : Prop :=
  BtHdrEq c s0 sn.h ∧
  sn.vals.length = s0.core.vals.length ∧ sn.ptgt.length = s0.scratch.phases_target.length ∧
  sn.pbst.length = s0.scratch.phases_best.length ∧ sn.lvl.length = s0.core.lvl.length ∧
  sn.rsns.length = s0.core.rsns.length ∧ sn.trl.length = s0.core.trl.length ∧
  sn.tpos.length = s0.core.trail_pos.length ∧ sn.hp.length = s0.scratch.heap.length ∧
  sn.ps.length = s0.scratch.pos.length ∧ sn.h.cfg = (toFullHdr c s0).cfg ∧
  sn.h.cur_vars.toNat = s0.core.cur_vars ∧ sn.h.max_vars.toNat = c.max_vars ∧
  sn.h.trail_end.toNat ≤ s0.core.cur_vars ∧ sn.h.propagated.toNat ≤ sn.h.trail_end.toNat ∧
  (∀ i < sn.h.trail_end.toNat, (sn.trl[i]?.getD 0#32).toNat < 2 * s0.core.cur_vars)

private theorem btInv_init {c : FullCfg} {s0 : FullState} (hl : s0.LengthsOk c)
    (hcl64 : s0.core.cur_level < 2 ^ 64)
    (htrl : ∀ i < s0.core.trail_end, (s0.core.trl[i]?.getD 0#32).toNat < 2 * s0.core.cur_vars) :
    BtInv c s0 ⟨toFullHdr c s0, s0.core.vals, s0.scratch.phases_target, s0.scratch.phases_best,
      s0.core.lvl, s0.core.rsns, s0.core.trl, s0.core.trail_pos,
      s0.scratch.heap, s0.scratch.pos⟩ := by
  obtain ⟨hmv_eq, hcv_eq, hte_eq, hpr_eq, _⟩ := full_hdr_scalars hl hcl64
  refine ⟨btHdrEq_init c s0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hcv_eq, hmv_eq, ?_, ?_, ?_⟩
  · rw [hte_eq]; exact hl.core_ok.trail_end_le
  · rw [hpr_eq, hte_eq]; exact hl.core_ok.propagated_le
  · rw [hte_eq]; exact htrl

private theorem btInv_setProbing {c : FullCfg} {s0 : FullState}
    {sn : BtSnap} (p' : BitVec 64) (hinv : BtInv c s0 sn) :
    BtInv c s0 { sn with h := sn.h.set_probing p' } := by
  rcases hinv with ⟨heq, l1, l2, l3, l4, l5, l6, l7, l8, l9, hcfg, hcv, hmv, hte, hpr, htr⟩
  have hp := btSetProbing_proj sn.h p'
  exact ⟨btHdrEq_setProbing p' heq, l1, l2, l3, l4, l5, l6, l7, l8, l9,
    hp.1.trans hcfg, hp.2.1 ▸ hcv, hp.2.2.1 ▸ hmv, hp.2.2.2.1 ▸ hte,
    hp.2.2.2.2 ▸ hp.2.2.2.1 ▸ hpr, hp.2.2.2.1 ▸ htr⟩

private theorem mkBtState_lengthsOk {c : FullCfg} {s0 : FullState}
    (hlen : s0.LengthsOk c) {sn : BtSnap} (hinv : BtInv c s0 sn) :
    (mkBtState s0 sn).LengthsOk c := by
  rcases hinv with ⟨_, l1, l2, l3, l4, l5, l6, l7, l8, l9, _, _, _, hte, hpr, _⟩
  exact LengthsOk.of_set hlen
    (fun a => by
      cases a <;> first
        | exact l1 | exact l2 | exact l3 | exact l4 | exact l5
        | exact l6 | exact l7 | exact l8 | exact l9 | rfl)
    (hte_le := hte) (hpr_le := hpr)

private theorem btMem_open_mkBt {c : FullCfg} {s0 : FullState} {sn : BtSnap}
    {R : Mem 64 → Prop} {m : Mem 64} (hinv : BtInv c s0 sn)
    (hm : (BacktrackMem c.hdr sn.h sn.vals sn.ptgt sn.pbst s0.core.flags sn.lvl sn.rsns
      sn.trl sn.tpos s0.scratch.q_stamp s0.core.frame_trail sn.hp sn.ps s0.scratch.score ⋆
      ((ArrSet (toFullHdr c s0) btExtraTags (toArrVals s0) ⋆ c.pad) ⋆ R)) m) :
    (FullMem c (mkBtState s0 sn) ⋆ R) m := by
  have hhdr := toFullHdr_mkBtState hinv.1
  have hcfg : (toFullHdr c (mkBtState s0 sn)).cfg = (toFullHdr c s0).cfg := by
    rw [hhdr]; exact hinv.2.2.2.2.2.2.2.2.2.2.1
  refine fullMem_close_of_arrSet hcfg (sub := btTags) (hnd := btTags_nodup)
    (fun t ht => by cases t <;> first | exact absurd ht (by decide) | rfl) ?_
  let h := toFullHdr c (mkBtState s0 sn)
  have ha : ArrSet h btTags (toArrVals (mkBtState s0 sn)) =
      (array (t := i8) h.values sn.vals ⋆ array (t := i8) h.phases_target sn.ptgt ⋆
       array (t := i8) h.phases_best sn.pbst ⋆ array (t := i32) h.flags s0.core.flags ⋆
       array (t := i32) h.level sn.lvl ⋆ array (t := i32) h.reason sn.rsns ⋆
       array (t := i32) h.trail sn.trl ⋆ array (t := i32) h.trail_pos sn.tpos ⋆
       array (t := i32) h.q_stamp s0.scratch.q_stamp ⋆
       array (t := i32) h.frame_trail s0.core.frame_trail ⋆
       array (t := i32) h.heap sn.hp ⋆ array (t := i32) h.pos sn.ps ⋆
       array64 h.score s0.scratch.score) := by
    simp only [ArrSet, btTags, List.map, ArrSet.sepL, arrAtom, toArrVals, mkBtState, sep_emp,
      sep_assoc]
  rw [ha]; dsimp only [h]; rw [hhdr]
  simpa only [BacktrackMem, btExtraTags, sep_assoc] using hm

private theorem btMem_close_mkBt {c : FullCfg} {s0 : FullState} {sn : BtSnap}
    {s' : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hs' : s' = mkBtState s0 sn) (hinv : BtInv c s0 sn)
    (hm : (FullMem c s' ⋆ R) m) :
    (BacktrackMem c.hdr sn.h sn.vals sn.ptgt sn.pbst s0.core.flags sn.lvl sn.rsns sn.trl sn.tpos
      s0.scratch.q_stamp s0.core.frame_trail sn.hp sn.ps s0.scratch.score ⋆
      ((ArrSet (toFullHdr c s0) btExtraTags (toArrVals s0) ⋆ c.pad) ⋆ R)) m := by
  subst hs'
  have hm_open := btMem_open (c := c) (s := mkBtState s0 sn) (R := R) hm
  have hhdr := toFullHdr_mkBtState hinv.1
  have hcfg : (toFullHdr c (mkBtState s0 sn)).cfg = (toFullHdr c s0).cfg := by
    rw [hhdr]; exact hinv.2.2.2.2.2.2.2.2.2.2.1
  have hrest : ArrSet (toFullHdr c (mkBtState s0 sn)) btExtraTags (toArrVals (mkBtState s0 sn)) =
      ArrSet (toFullHdr c s0) btExtraTags (toArrVals s0) := by
    rw [hhdr, ArrSet.congr_hdr (hcfg.symm.trans (by rw [hhdr]))]
    exact ArrSet.congr_vals (fun t ht => by cases t <;> first | exact absurd ht (by decide) | rfl)
  rw [hrest, hhdr] at hm_open; exact hm_open

private theorem fullMem_eq_of_hdr_arr (c : FullCfg) {s₁ s₂ : FullState}
    (hh : toFullHdr c s₁ = toFullHdr c s₂) (ha : toArrVals s₁ = toArrVals s₂) :
    FullMem c s₁ = FullMem c s₂ := by
  rw [fullMem_eq_arrSet, fullMem_eq_arrSet, hh, ha]

private theorem toFullHdr_heap_mod (c : FullCfg) (k : FullCoreState) (sc : FullScratch)
    (n : Nat) :
    toFullHdr c ⟨k, { sc with heap_len := (BitVec.ofNat 64 n).toNat }⟩ =
      toFullHdr c ⟨k, { sc with heap_len := n }⟩ := by
  simp only [toFullHdr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem toArrVals_heap_mod (k : FullCoreState) (sc : FullScratch) (n : Nat) :
    toArrVals ⟨k, { sc with heap_len := (BitVec.ofNat 64 n).toNat }⟩ =
      toArrVals ⟨k, { sc with heap_len := n }⟩ := rfl

private theorem btSaveTaBa_proj (h : FullHdr) (ta' ba' : BitVec 64) :
    let h' := (h.set_target_assigned ta').set_best_assigned ba'
    h'.cfg = h.cfg ∧ h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧
    h'.trail_end = h.trail_end ∧ h'.propagated = h.propagated ∧
    h'.cur_level = h.cur_level ∧ h'.unassigned = h.unassigned ∧
    h'.probing = h.probing ∧ h'.target_assigned = ta' ∧
    h'.best_assigned = ba' := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem btRawTaBa_proj (h : FullHdr)
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    let h' := ((backtrackRawHdrSet h hl' unass' qsi' qss' te' prop'
      cl').set_target_assigned ta').set_best_assigned ba'
    h'.cfg = h.cfg ∧ h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧
    h'.trail_end = te' ∧ h'.propagated = prop' ∧ h'.cur_level = cl' ∧
    h'.unassigned = unass' ∧ h'.probing = h.probing ∧
    h'.target_assigned = ta' ∧ h'.best_assigned = ba' ∧
    h'.heap_len = hl' ∧ h'.q_search_idx = qsi' ∧ h'.q_search_stamp = qss' := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem btHdrSet_proj (h0 : FullHdr)
    (ta ba hl un qsi qss te prop cl : BitVec 64) :
    let h' := backtrackHdrSet h0 ta ba hl un qsi qss te prop cl
    h'.trail_end = te ∧ h'.propagated = prop ∧ h'.cur_level = cl ∧
    h'.unassigned = un ∧ h'.probing = h0.probing ∧
    h'.target_assigned = ta ∧ h'.best_assigned = ba ∧
    h'.heap_len = hl ∧ h'.q_search_idx = qsi ∧ h'.q_search_stamp = qss := by
  cases h0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bt_mkBtState_save_core (s0 : FullState) {sn sn' : BtSnap}
    (hsh : BtSaveShape sn sn') (hhdr : BtSaveHdrEq sn.h sn'.h) :
    (mkBtState s0 sn').core = (mkBtState s0 sn).core := by
  have ht : sn'.h.trail_end = sn.h.trail_end ∧ sn'.h.propagated = sn.h.propagated ∧
      sn'.h.cur_level = sn.h.cur_level ∧ sn'.h.unassigned = sn.h.unassigned ∧
      sn'.h.probing = sn.h.probing := by
    rw [hhdr]; cases sn.h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases hsh with ⟨hv, _, _, hl, hr, htr, htp, _, _⟩
  dsimp only [mkBtState]
  rw [hv, hl, hr, htr, htp, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]

private theorem bt_mkBtState_init_core {c : FullCfg} {s : FullState}
    (hl : s.LengthsOk c) (hcl64 : s.core.cur_level < 2 ^ 64) :
    let sn0 : BtSnap :=
      ⟨toFullHdr c s, s.core.vals, s.scratch.phases_target, s.scratch.phases_best,
       s.core.lvl, s.core.rsns, s.core.trl, s.core.trail_pos,
       s.scratch.heap, s.scratch.pos⟩
    (mkBtState s sn0).core = s.core := by
  obtain ⟨_, _, hte, hpr, hcl⟩ := full_hdr_scalars hl hcl64
  cases s with | mk kc sc =>
  dsimp only [mkBtState]
  rw [hte, hpr, hcl]
  cases kc; rfl

private theorem bt_mkBtState_setProbing_core (s0 : FullState) (sn : BtSnap) (p : BitVec 64) :
    (mkBtState s0 { sn with h := sn.h.set_probing p }).core =
      { (mkBtState s0 sn).core with probing := p } := by
  rcases sn with ⟨h, _⟩; cases h; rfl

private theorem bt_probePres_mkBt (s0 : FullState) (sn : BtSnap) :
    FullProbeScratchPres s0 (mkBtState s0 sn) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def FullRawStep (c : FullCfg) (s0 : FullState) (target_lvl : BitVec 64)
    (sn sn' : BtSnap) : Prop :=
  let s := mkBtState s0 sn
  let s' := mkBtState s0 sn'
  s'.core.trail_end ≤ s.core.trail_end ∧
  (∀ v < s.core.cur_vars, (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat →
    s'.core.lvl[v]?.getD 0#32 = s.core.lvl[v]?.getD 0#32) ∧
  ((∃ F0 F_cur, FullWitnessInv c F0 F_cur s.core ∨ FullOtfsWitnessInv c F0 F_cur s.core) →
    (∀ l < 2 * s.core.cur_vars, s'.core.vals[l]?.getD 0#8 =
      if (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then
        s.core.vals[l]?.getD 0#8 else 0#8) ∧
    (∀ i < s.core.trail_end, let v := (s.core.trl[i]?.getD 0#32).toNat / 2
      s'.core.lvl[v]?.getD 0#32 =
        if (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat then
          s.core.lvl[v]?.getD 0#32 else 0#32)) ∧
  (∀ F0 F_cur, FullWitnessInv c F0 F_cur s.core → target_lvl.toNat ≤ s.core.cur_level →
    FullWitnessInv c F0 F_cur s'.core) ∧
  (∀ F0 F_cur, FullOtfsWitnessInv c F0 F_cur s.core → target_lvl.toNat < s.core.cur_level →
    FullWitnessInv c F0 F_cur s'.core)

private theorem scratch_mkBt_override (s0 : FullState) (sn : BtSnap)
    (ta ba : BitVec 64) (pt pb : List (BitVec 8)) (hp ps : List (BitVec 32))
    (hl : Nat) (qsi qss : BitVec 64) :
    { (mkBtState s0 sn).scratch with
      target_assigned := ta, best_assigned := ba, phases_target := pt, phases_best := pb,
      heap := hp, pos := ps, heap_len := hl, q_search_idx := qsi, q_search_stamp := qss } =
      { s0.scratch with
        target_assigned := ta, best_assigned := ba, phases_target := pt, phases_best := pb,
        heap := hp, pos := ps, heap_len := hl, q_search_idx := qsi, q_search_stamp := qss } := by
  cases s0 with | mk _ sc => cases sc; rfl

private theorem btSaveTaBa_sc (h : FullHdr) (ta' ba' : BitVec 64) :
    let h' := (h.set_target_assigned ta').set_best_assigned ba'
    h'.target_assigned = ta' ∧ h'.best_assigned = ba' ∧ h'.heap_len = h.heap_len ∧
    h'.q_search_idx = h.q_search_idx ∧ h'.q_search_stamp = h.q_search_stamp := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem btSaveCall_legacy {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hl : s0.LengthsOk c)
    (hSave : Γ.Has "kissat_update_target_and_best_phases" fullSaveTargetBestSpec) :
    BtSaveCall c.hdr s0.core.flags s0.scratch.q_stamp s0.core.frame_trail s0.scratch.score
      (ArrSet (toFullHdr c s0) btExtraTags (toArrVals s0) ⋆ c.pad) (BtInv c s0)
      (fun _ _ => True) Γ := by
  intro sn R m Q X _ hinv hm hPost
  let s := mkBtState s0 sn
  have hl_s : s.LengthsOk c := mkBtState_lengthsOk hl hinv
  have hm_s : (FullMem c s ⋆ R) m := btMem_open_mkBt hinv hm
  refine hSave (c.hdr, ()) m Q X ⟨c, s, R, rfl, hl_s, hm_s, fun () s' m' hcore hl' hsp hm' => ?_⟩
  rcases hsp with ⟨_, ta', ba', pt', pb', hsc'⟩
  let h' := (sn.h.set_target_assigned ta').set_best_assigned ba'
  let sn' : BtSnap := { sn with h := h', ptgt := pt', pbst := pb' }
  have hp := btSaveTaBa_proj sn.h ta' ba'
  have hl_pt : pt'.length = c.max_vars := by
    have h1 := hl'.scratch_ok.phases_target_len; rw [hsc'] at h1; exact h1
  have hl_pb : pb'.length = c.max_vars := by
    have h1 := hl'.scratch_ok.phases_best_len; rw [hsc'] at h1; exact h1
  have hpt'_eq : pt'.length = sn.ptgt.length := by
    rw [hl_pt, ← hl.scratch_ok.phases_target_len, ← hinv.2.2.1]
  have hpb'_eq : pb'.length = sn.pbst.length := by
    rw [hl_pb, ← hl.scratch_ok.phases_best_len, ← hinv.2.2.2.1]
  have hinv' : BtInv c s0 sn' := by
    rcases hinv with ⟨heq, l1, _, _, l4, l5, l6, l7, l8, l9, hcfg, hcv, hmv, hte, hpr, htr⟩
    refine ⟨btHdrEq_ta_ba ta' ba' heq, l1, hl_pt.trans hl.scratch_ok.phases_target_len.symm,
      hl_pb.trans hl.scratch_ok.phases_best_len.symm, l4, l5, l6, l7, l8, l9,
      hp.1.trans hcfg, hp.2.1 ▸ hcv, hp.2.2.1 ▸ hmv, hp.2.2.2.1 ▸ hte,
      hp.2.2.2.2.1 ▸ hp.2.2.2.1 ▸ hpr, hp.2.2.2.1 ▸ htr⟩
  have hs'_eq : s' = mkBtState s0 sn' := by
    have hc' : s'.core = (mkBtState s0 sn').core := by
      dsimp only [fullSafetySlice, PreservesCoreSlice] at hcore
      rw [hcore]; dsimp only [s, mkBtState, sn']
      rw [hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1]
    have hsc_bt : s'.scratch = (mkBtState s0 sn').scratch := by
      have hsc_f := btSaveTaBa_sc sn.h ta' ba'
      rw [hsc']; dsimp only [s, mkBtState, sn']
      rw [hsc_f.1, hsc_f.2.1, hsc_f.2.2.1, hsc_f.2.2.2.1, hsc_f.2.2.2.2]
    cases s'; exact congr (congrArg FullState.mk hc') hsc_bt
  have hm_mk : (FullMem c (mkBtState s0 sn') ⋆ R) m' := hs'_eq ▸ hm'
  have hm_close := btMem_close_mkBt rfl hinv' hm_mk
  dsimp only [sn'] at hm_close
  exact hPost ta' ba' pt' pb' m' ⟨rfl, hpt'_eq, hpb'_eq, rfl, rfl, rfl, rfl, rfl, rfl⟩
    trivial hinv' hm_close

private theorem btRawCall_legacy {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hl : s0.LengthsOk c)
    (hBtRaw : Γ.Has "kissat_backtrack_without_updating_phases" fullBacktrackRawSpec) :
    BtRawCall c.hdr s0.core.flags s0.scratch.q_stamp s0.core.frame_trail s0.scratch.score
      (ArrSet (toFullHdr c s0) btExtraTags (toArrVals s0) ⋆ c.pad) (BtInv c s0)
      (FullRawStep c s0) Γ := by
  intro target_lvl sn R m Q X hok hlt hinv hm hPost
  let s := mkBtState s0 sn
  have hl_s : s.LengthsOk c := mkBtState_lengthsOk hl hinv
  have hm_s : (FullMem c s ⋆ R) m := btMem_open_mkBt hinv hm
  have hcl64 : s.core.cur_level < 2 ^ 64 := sn.h.cur_level.isLt
  have htv : target_lvl.toNat < s.core.cur_level → target_lvl.toNat < c.max_vars := fun hlt' => by
    have h1 := (hok.target_lvl_lt hlt').1; rw [← hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1
  have htrl_bd : ∀ i < s.core.trail_end, (s.core.trl[i]?.getD 0#32).toNat < 2 * s.core.cur_vars :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine hBtRaw (c.hdr, target_lvl, ()) m Q X ⟨c, s, R, rfl, hl_s, hcl64, htv, htrl_bd, hm_s, ?_⟩
  have hcl_lt : target_lvl.toNat < s.core.cur_level := hlt
  dsimp only
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m'
    hl'_ok hte_le hpr_le hcl_eq _ hsp htrl'_bd hk_lvl' hinv_val_lvl hw_pres hotfs_pres hm'
  rcases hsp with ⟨ta', ba', pt', pb', hp', ps', hl'_sc, qsi', qss', hsc'⟩
  have hmv := c.hmaxv; unfold dimacsBound at hmv
  have hte_s := hl_s.core_ok.trail_end_le; have hcv_s := hl_s.core_ok.cur_vars_le
  let te_bv := BitVec.ofNat 64 te'; let prop_bv := BitVec.ofNat 64 prop'
  let hl_bv := BitVec.ofNat 64 hl'_sc
  have hte_toNat : te_bv.toNat = te' := bv64_ofNat_toNat (by omega)
  have hpr_toNat : prop_bv.toNat = prop' := bv64_ofNat_toNat (by omega)
  have hcl_toNat : target_lvl.toNat = cl' := by
    rw [hcl_eq]; exact (Nat.min_eq_right (Nat.le_of_lt hcl_lt)).symm
  let s' : FullState :=
    { s with
      core := { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                            trail_pos := tp', trail_end := te', propagated := prop',
                            cur_level := cl', unassigned := unass' }
      scratch := sc' }
  let h' := ((backtrackRawHdrSet sn.h hl_bv unass' qsi' qss' te_bv prop_bv
    target_lvl).set_target_assigned ta').set_best_assigned ba'
  let sn' : BtSnap :=
    { h := h', vals := vals', ptgt := pt', pbst := pb', lvl := lvl', rsns := rsns',
      trl := trl', tpos := tp', hp := hp', ps := ps' }
  have hproj := btRawTaBa_proj sn.h ta' ba' hl_bv unass' qsi' qss' te_bv prop_bv target_lvl
  have hinv' : BtInv c s0 sn' := by
    rcases hinv with ⟨heq, _, _, _, _, _, _, _, _, _, hcfg, hcv, hmv_h, hte_h, _, _⟩
    have hsc_len : sc'.heap.length = c.max_vars ∧ sc'.pos.length = c.max_vars ∧
        sc'.phases_target.length = c.max_vars ∧ sc'.phases_best.length = c.max_vars :=
      ⟨hl'_ok.scratch_ok.heap_len_arr, hl'_ok.scratch_ok.pos_len,
       hl'_ok.scratch_ok.phases_target_len, hl'_ok.scratch_ok.phases_best_len⟩
    rw [hsc'] at hsc_len
    refine ⟨btHdrEq_rawTaBa ta' ba' hl_bv unass' qsi' qss' te_bv prop_bv target_lvl heq,
      hl'_ok.core_ok.vals_len.trans hl.core_ok.vals_len.symm,
      hsc_len.2.2.1.trans hl.scratch_ok.phases_target_len.symm,
      hsc_len.2.2.2.trans hl.scratch_ok.phases_best_len.symm,
      hl'_ok.core_ok.lvl_len.trans hl.core_ok.lvl_len.symm,
      hl'_ok.core_ok.rsns_len.trans hl.core_ok.rsns_len.symm,
      hl'_ok.core_ok.trl_len.trans hl.core_ok.trl_len.symm,
      hl'_ok.core_ok.trail_pos_len.trans hl.core_ok.trail_pos_len.symm,
      hsc_len.1.trans hl.scratch_ok.heap_len_arr.symm,
      hsc_len.2.1.trans hl.scratch_ok.pos_len.symm,
      hproj.1.trans hcfg, hproj.2.1 ▸ hcv, hproj.2.2.1 ▸ hmv_h,
      by rw [hproj.2.2.2.1, hte_toNat]; exact Nat.le_trans hte_le hte_h,
      by rw [hproj.2.2.2.2.1, hpr_toNat, hproj.2.2.2.1, hte_toNat]; exact hpr_le,
      by rw [hproj.2.2.2.1, hte_toNat]; exact htrl'_bd⟩
  have hshape : BtRawShape sn sn' :=
    ⟨hinv'.2.1.trans hinv.2.1.symm, hinv'.2.2.1.trans hinv.2.2.1.symm,
     hinv'.2.2.2.1.trans hinv.2.2.2.1.symm, hinv'.2.2.2.2.1.trans hinv.2.2.2.2.1.symm,
     hinv'.2.2.2.2.2.1.trans hinv.2.2.2.2.2.1.symm,
     hinv'.2.2.2.2.2.2.1.trans hinv.2.2.2.2.2.2.1.symm,
     hinv'.2.2.2.2.2.2.2.1.trans hinv.2.2.2.2.2.2.2.1.symm,
     hinv'.2.2.2.2.2.2.2.2.1.trans hinv.2.2.2.2.2.2.2.2.1.symm,
     hinv'.2.2.2.2.2.2.2.2.2.1.trans hinv.2.2.2.2.2.2.2.2.2.1.symm,
     by rw [hproj.2.2.2.1, hte_toNat]; exact hte_le, hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hcore_eq : (mkBtState s0 sn').core = s'.core := by
    dsimp only [s', s, mkBtState, sn']
    rw [hproj.2.2.2.1, hte_toNat, hproj.2.2.2.2.1, hpr_toNat, hproj.2.2.2.2.2.1, hcl_toNat,
      hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.1]
  have hraw_step : FullRawStep c s0 target_lvl sn sn' := by
    dsimp only [FullRawStep]; rw [hcore_eq]
    exact ⟨hte_le, hk_lvl', hinv_val_lvl, hw_pres, hotfs_pres⟩
  have hm_bt : (FullMem c (mkBtState s0 sn') ⋆ R) m' := by
    let sc_base : FullScratch :=
      { s0.scratch with
        target_assigned := ta', best_assigned := ba', phases_target := pt', phases_best := pb',
        heap := hp', pos := ps', q_search_idx := qsi', q_search_stamp := qss' }
    have hsc_bt : (mkBtState s0 sn').scratch = { sc_base with heap_len := hl_bv.toNat } := by
      dsimp only [mkBtState, sn', sc_base]
      rw [hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.1,
        hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2]
    have hsc_sp : s'.scratch = { sc_base with heap_len := hl'_sc } := by
      dsimp only [s', s, sc_base]; rw [hsc']
      exact scratch_mkBt_override s0 sn ta' ba' pt' pb' hp' ps' hl'_sc qsi' qss'
    have hhdr_eq : toFullHdr c s' = toFullHdr c (mkBtState s0 sn') := by
      rw [show s' = ⟨s'.core, s'.scratch⟩ from rfl, ← hcore_eq, hsc_sp,
        show mkBtState s0 sn' = ⟨(mkBtState s0 sn').core, (mkBtState s0 sn').scratch⟩ from rfl,
        hsc_bt, hcore_eq, toFullHdr_heap_mod]
    have harr_eq : toArrVals s' = toArrVals (mkBtState s0 sn') := by
      rw [show s' = ⟨s'.core, s'.scratch⟩ from rfl, ← hcore_eq, hsc_sp,
        show mkBtState s0 sn' = ⟨(mkBtState s0 sn').core, (mkBtState s0 sn').scratch⟩ from rfl,
        hsc_bt, hcore_eq, toArrVals_heap_mod]
    rwa [fullMem_eq_of_hdr_arr c hhdr_eq harr_eq] at hm'
  have hm_close := btMem_close_mkBt rfl hinv' hm_bt
  dsimp only [sn'] at hm_close
  exact hPost ta' ba' hl_bv unass' qsi' qss' te_bv prop_bv vals' pt' pb'
    lvl' rsns' trl' tp' hp' ps' m' hshape hraw_step hinv' hm_close

private def BtCorePost (c : FullCfg) (s : FullState) (target_lvl : BitVec 64)
    (k' : FullCoreState) : Prop :=
  k'.trail_end ≤ s.core.trail_end ∧
  ((∃ F0 F_cur, FullWitnessInv c F0 F_cur s.core ∨ FullOtfsWitnessInv c F0 F_cur s.core) →
    (∀ l < 2 * s.core.cur_vars, k'.vals[l]?.getD 0#8 =
      if (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then
        s.core.vals[l]?.getD 0#8 else 0#8) ∧
    (∀ i < s.core.trail_end, let v := (s.core.trl[i]?.getD 0#32).toNat / 2
      k'.lvl[v]?.getD 0#32 =
        if (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat then
          s.core.lvl[v]?.getD 0#32 else 0#32)) ∧
  (∀ F0 F_cur, FullWitnessInv c F0 F_cur s.core → target_lvl.toNat ≤ s.core.cur_level →
    FullWitnessInv c F0 F_cur k') ∧
  (∀ F0 F_cur, FullOtfsWitnessInv c F0 F_cur s.core → target_lvl.toNat < s.core.cur_level →
    FullWitnessInv c F0 F_cur k')

private theorem btRaw_probing_bridge {c : FullCfg} {s : FullState} {target_lvl : BitVec 64}
    {sn_p sn_r sn_fin : BtSnap}
    (h_p : (mkBtState s sn_p).core = { s.core with probing := 1#64 })
    (h_fin : (mkBtState s sn_fin).core =
      { (mkBtState s sn_r).core with probing := s.core.probing })
    (hraw : FullRawStep c s target_lvl sn_p sn_r) :
    BtCorePost c s target_lvl (mkBtState s sn_fin).core := by
  rcases hraw with ⟨hte, _, hvl, hw_raw, hotfs_raw⟩
  refine ⟨by rw [h_fin]; exact Nat.le_trans hte (by rw [h_p]; exact Nat.le_refl _), ?_, ?_, ?_⟩
  · rintro ⟨F0, F_cur, hw | hw⟩
    · have h1 := hvl ⟨F0, F_cur, Or.inl (by rw [h_p]; exact bt_witness_with_probing 1#64 hw)⟩
      rw [h_p] at h1; simpa only [h_fin] using h1
    · have h1 := hvl
        ⟨F0, F_cur, Or.inr (by rw [h_p]; exact bt_otfsWitness_with_probing 1#64 hw)⟩
      rw [h_p] at h1; simpa only [h_fin] using h1
  · intro F0 F_cur hw hle
    have h1 := hw_raw F0 F_cur (by rw [h_p]; exact bt_witness_with_probing 1#64 hw)
      (by rw [h_p]; exact hle)
    rw [h_fin]; exact bt_witness_with_probing s.core.probing h1
  · intro F0 F_cur hw hlt
    have h1 := hotfs_raw F0 F_cur (by rw [h_p]; exact bt_otfsWitness_with_probing 1#64 hw)
      (by rw [h_p]; exact hlt)
    rw [h_fin]; exact bt_witness_with_probing s.core.probing h1

private theorem btAcTrace_post {c : FullCfg} {s : FullState} {target_lvl : BitVec 64}
    {sn0 sn' : BtSnap}
    (hlt_cl : target_lvl.toNat < s.core.cur_level)
    (htrl_bd : ∀ i < s.core.trail_end, (s.core.trl[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hsn0_core : (mkBtState s sn0).core = s.core)
    (hprob0 : sn0.h.probing = s.core.probing)
    (hcl0 : sn0.h.cur_level.toNat = s.core.cur_level)
    (htr : BtAcTrace (fun _ _ => True) (FullRawStep c s) target_lvl sn0 sn') :
    BtCorePost c s target_lvl (mkBtState s sn').core := by
  cases htr with
  | @onePass sn1 sn3 hsh1 _ hhdr1 rest =>
    rcases rest with ⟨_, hraw, _, rfl⟩
    have h1 : (mkBtState s sn1).core = s.core :=
      (bt_mkBtState_save_core s hsh1 hhdr1).trans hsn0_core
    have h2 : (mkBtState s { sn1 with h := sn1.h.set_probing 1#64 }).core =
        { s.core with probing := 1#64 } := by
      rw [bt_mkBtState_setProbing_core, h1]
    have h3 : (mkBtState s { sn3 with h := sn3.h.set_probing sn0.h.probing }).core =
        { (mkBtState s sn3).core with probing := s.core.probing } := by
      rw [bt_mkBtState_setProbing_core, hprob0]
    exact btRaw_probing_bridge h2 h3 hraw
  | @oneStep sn1r hp0 _ hback_eq rest =>
    rcases rest with ⟨_, hraw, _, hsh2, _, hhdr2⟩
    have h1p : (mkBtState s { sn0 with h := sn0.h.set_probing 1#64 }).core =
        { s.core with probing := 1#64 } := by
      rw [bt_mkBtState_setProbing_core, hsn0_core]
    have hfin : (mkBtState s sn').core =
        { (mkBtState s sn1r).core with probing := s.core.probing } := by
      rw [bt_mkBtState_save_core s hsh2 hhdr2, bt_mkBtState_setProbing_core, ← hprob0, hp0]
    rw [hback_eq] at hraw
    exact btRaw_probing_bridge h1p hfin hraw
  | @twoStep sn1r sn3s sn5r hp0 _ hlt_back rest =>
    rcases rest with ⟨_, hraw1, hraw1_hdr, hsh2, _, hhdr2, _, hraw2, _, rfl⟩
    let back := sn0.h.cur_level - 1#64
    have h1_bv : (1#64 : BitVec 64).toNat = 1 := rfl
    have hback_nat : back.toNat = s.core.cur_level - 1 := by
      have h1 : (1#64 : BitVec 64).toNat ≤ sn0.h.cur_level.toNat := by
        rw [hcl0, h1_bv]; omega
      simpa only [back, hcl0, h1_bv] using BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)
    have hlt_b : target_lvl.toNat < back.toNat := hlt_back
    have hcl_gt1 : 1 < s.core.cur_level := by rw [hback_nat] at hlt_b; omega
    have h1p : (mkBtState s { sn0 with h := sn0.h.set_probing 1#64 }).core =
        { s.core with probing := 1#64 } := by
      rw [bt_mkBtState_setProbing_core, hsn0_core]
    have h3s_core : (mkBtState s sn3s).core =
        { (mkBtState s sn1r).core with probing := 0#64 } := by
      rw [bt_mkBtState_save_core s hsh2 hhdr2, bt_mkBtState_setProbing_core]
    have h4p : (mkBtState s { sn3s with h := sn3s.h.set_probing 1#64 }).core =
        { (mkBtState s sn1r).core with probing := 1#64 } := by
      rw [bt_mkBtState_setProbing_core, h3s_core]
    have hfin : (mkBtState s { sn5r with h := sn5r.h.set_probing 0#64 }).core =
        { (mkBtState s sn5r).core with probing := 0#64 } :=
      bt_mkBtState_setProbing_core s sn5r 0#64
    have hs1_vars : (mkBtState s sn1r).core.cur_vars = s.core.cur_vars := rfl
    have hs1_cl : (mkBtState s sn1r).core.cur_level = back.toNat := by
      dsimp only [mkBtState]
      have hproj := btRawTaBa_proj (sn0.h.set_probing 1#64) sn1r.h.target_assigned
        sn1r.h.best_assigned sn1r.h.heap_len sn1r.h.unassigned sn1r.h.q_search_idx
        sn1r.h.q_search_stamp sn1r.h.trail_end sn1r.h.propagated back
      rw [hraw1_hdr, hproj.2.2.2.2.2.1]
    rcases hraw1 with ⟨hte1, hk1, hvl1, hw1, hotfs1⟩
    rcases hraw2 with ⟨hte2, hk2, hvl2, hw2, _⟩
    have hstep1_w : ∀ F0 F_cur,
        (FullWitnessInv c F0 F_cur s.core ∨ FullOtfsWitnessInv c F0 F_cur s.core) →
        FullWitnessInv c F0 F_cur (mkBtState s sn1r).core := by
      intro F0 F_cur h
      rcases h with h | h
      · exact hw1 F0 F_cur (by rw [h1p]; exact bt_witness_with_probing 1#64 h)
          (by rw [h1p, hback_nat]; exact Nat.sub_le _ _)
      · exact hotfs1 F0 F_cur (by rw [h1p]; exact bt_otfsWitness_with_probing 1#64 h)
          (by rw [h1p, hback_nat]; exact Nat.sub_lt (by omega) Nat.zero_lt_one)
    have hstep2_w : ∀ F0 F_cur,
        (FullWitnessInv c F0 F_cur s.core ∨ FullOtfsWitnessInv c F0 F_cur s.core) →
        FullWitnessInv c F0 F_cur { (mkBtState s sn5r).core with probing := 0#64 } := by
      intro F0 F_cur h
      exact bt_witness_with_probing 0#64 (hw2 F0 F_cur
        (by rw [h4p]; exact bt_witness_with_probing 1#64 (hstep1_w F0 F_cur h))
        (by rw [h4p, hs1_cl]; exact Nat.le_of_lt hlt_b))
    refine ⟨?_, ?_, fun F0 F_cur hw _ => by rw [hfin]; exact hstep2_w F0 F_cur (Or.inl hw),
        fun F0 F_cur hw _ => by rw [hfin]; exact hstep2_w F0 F_cur (Or.inr hw)⟩
    · rw [hfin]
      exact Nat.le_trans hte2
        (by rw [h4p]; exact Nat.le_trans hte1 (by rw [h1p]; exact Nat.le_refl _))
    · rintro ⟨F0, F_cur, hw0⟩
      have h1 := hvl1 (match hw0 with
        | Or.inl h => ⟨F0, F_cur, Or.inl (by rw [h1p]; exact bt_witness_with_probing 1#64 h)⟩
        | Or.inr h => ⟨F0, F_cur, Or.inr (by rw [h1p]; exact bt_otfsWitness_with_probing 1#64 h)⟩)
      have hw1_f := hstep1_w F0 F_cur hw0
      have h2 := hvl2 ⟨F0, F_cur, Or.inl (by rw [h4p]; exact bt_witness_with_probing 1#64 hw1_f)⟩
      rw [h1p] at h1 hk1
      rw [h4p, hs1_vars] at h2 hk2
      rw [hfin]
      refine ⟨fun l hl_lt => ?_, fun i hi => ?_⟩
      · dsimp only
        rw [h2.1 l hl_lt]
        have hv_lt : l / 2 < s.core.cur_vars := by omega
        by_cases hb : (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ (sn0.h.cur_level - 1#64).toNat
        · have hk1_l := hk1 (l / 2) hv_lt hb
          have hv1 := h1.1 l hl_lt
          dsimp only at hk1_l hv1
          simp only [hb, ↓reduceIte] at hv1
          rw [hk1_l, hv1]
        · have hnot_t : ¬ (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
            rw [hback_nat] at hlt_b hb; omega
          have hv1 := h1.1 l hl_lt
          dsimp only at hv1
          simp only [hb, ↓reduceIte] at hv1
          rw [hv1]
          simp only [hnot_t, ↓reduceIte]
          split <;> rfl
      · dsimp only
        let v := (s.core.trl[i]?.getD 0#32).toNat / 2
        have hv_lt : v < s.core.cur_vars := by
          have := htrl_bd i hi; dsimp only [v]; omega
        by_cases hb : (s.core.lvl[v]?.getD 0#32).toNat ≤ (sn0.h.cur_level - 1#64).toNat
        · have hk1_v := hk1 v hv_lt hb
          dsimp only at hk1_v
          have hl_true : s.core.vals[(s.core.trl[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8 := by
            rcases hw0 with hw | hw
            · exact (hw.vals_true_iff _ (htrl_bd i hi)).mpr ⟨i, hi, rfl⟩
            · exact (hw.vals_true_iff _ (htrl_bd i hi)).mpr ⟨i, hi, rfl⟩
          have hs1_true : (mkBtState s sn1r).core.vals[(s.core.trl[i]?.getD 0#32).toNat]?.getD 0#8 =
              1#8 := by
            have hv1 := h1.1 _ (htrl_bd i hi)
            dsimp only at hv1
            have hb' : (s.core.lvl[(s.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                (sn0.h.cur_level - 1#64).toNat := hb
            simp only [hb', ↓reduceIte] at hv1
            rw [hv1, hl_true]
          obtain ⟨j, hj, hj_eq⟩ := (hw1_f.vals_true_iff _ (by
            rw [hs1_vars]; exact htrl_bd i hi)).mp hs1_true
          have hj_lvl := h2.2 j hj
          dsimp only at hj_lvl
          have hjv : ((mkBtState s sn1r).core.trl[j]?.getD 0#32).toNat / 2 = v :=
            congrArg (· / 2) hj_eq
          rw [hjv, hk1_v] at hj_lvl
          exact hj_lvl
        · have hnot_t : ¬ (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat := by
            rw [hback_nat] at hlt_b hb; omega
          have hl1 := h1.2 i hi
          dsimp only at hl1
          have hb' : ¬(s.core.lvl[(s.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
              (sn0.h.cur_level - 1#64).toNat := hb
          simp only [hb', ↓reduceIte] at hl1
          have hk2_v := hk2 v hv_lt (by rw [hl1]; exact Nat.zero_le _)
          dsimp only at hk2_v
          rw [hk2_v, hl1]
          change (0#32 : BitVec 32) = if (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat then
            s.core.lvl[v]?.getD 0#32 else 0#32
          simp only [hnot_t, ↓reduceIte]

private abbrev BtLegacyPost (c : FullCfg) (s : FullState) (R : Mem 64 → Prop) (Q : Post [])
    (target_lvl : BitVec 64) : Prop :=
  ∀ vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m',
    let s' : FullState :=
      { s with
        core := { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                              trail_pos := tp', trail_end := te', propagated := prop',
                              cur_level := cl', unassigned := unass' }
        scratch := sc' }
    s'.LengthsOk c → te' ≤ s.core.trail_end → prop' ≤ te' →
    cl' = min s.core.cur_level target_lvl.toNat → FullProbeScratchPres s s' →
    (∃ ta' ba' pt' pb' hp' ps' hl' qsi' qss', sc' = { s.scratch with
      target_assigned := ta', best_assigned := ba', phases_target := pt', phases_best := pb',
      heap := hp', pos := ps', heap_len := hl',
      q_search_idx := qsi', q_search_stamp := qss' }) →
    (∀ i < te', (trl'[i]?.getD 0#32).toNat < 2 * s.core.cur_vars) →
    ((∃ F0 F_cur, FullWitnessInv c F0 F_cur s.core ∨ FullOtfsWitnessInv c F0 F_cur s.core) →
      (∀ l < 2 * s.core.cur_vars, vals'[l]?.getD 0#8 =
        if (s.core.lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then
          s.core.vals[l]?.getD 0#8 else 0#8) ∧
      (∀ i < s.core.trail_end, let v := (s.core.trl[i]?.getD 0#32).toNat / 2
        lvl'[v]?.getD 0#32 = if (s.core.lvl[v]?.getD 0#32).toNat ≤ target_lvl.toNat then
          s.core.lvl[v]?.getD 0#32 else 0#32)) →
    (∀ F0 F_cur, FullWitnessInv c F0 F_cur s.core → target_lvl.toNat ≤ s.core.cur_level →
      FullWitnessInv c F0 F_cur s'.core) →
    (∀ F0 F_cur, FullOtfsWitnessInv c F0 F_cur s.core → target_lvl.toNat < s.core.cur_level →
      FullWitnessInv c F0 F_cur s'.core) →
    (FullMem c s' ⋆ R) m' → Q () m'

private theorem bt_noop_post {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {Q : Post []}
    {target_lvl : BitVec 64} {m : Mem 64}
    (hlen : s.LengthsOk c) (hle : s.core.cur_level ≤ target_lvl.toNat)
    (htrl_bd : ∀ i < s.core.trail_end, (s.core.trl[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hm : (FullMem c s ⋆ R) m) (hPost : BtLegacyPost c s R Q target_lvl) : Q () m := by
  have hnp := btRawPost_noop_witness (c := c) hle
  have hcl_eq : s.core.cur_level = min s.core.cur_level target_lvl.toNat :=
    (Nat.min_eq_left hle).symm
  exact hPost s.core.vals s.core.lvl s.core.rsns s.core.trl s.core.trail_pos
    s.core.trail_end s.core.propagated s.core.cur_level s.core.unassigned s.scratch m
    hlen (Nat.le_refl _) hlen.core_ok.propagated_le hcl_eq (bt_fullProbeScratchPres_refl s)
    ⟨s.scratch.target_assigned, s.scratch.best_assigned, s.scratch.phases_target,
     s.scratch.phases_best, s.scratch.heap, s.scratch.pos, s.scratch.heap_len,
     s.scratch.q_search_idx, s.scratch.q_search_stamp, rfl⟩
    htrl_bd hnp.1 hnp.2.1 hnp.2.2 hm

private theorem bt_active_post {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {Q : Post []}
    {target_lvl : BitVec 64} {sn_fin : BtSnap} {m' : Mem 64}
    (hlen : s.LengthsOk c) (hcl_lt : target_lvl.toNat < s.core.cur_level)
    (hInv' : BtInv c s sn_fin) (hcl_h : sn_fin.h.cur_level = target_lvl)
    (hprob : sn_fin.h.probing = s.core.probing)
    (hcp : BtCorePost c s target_lvl (mkBtState s sn_fin).core)
    (hm' : (BacktrackMem c.hdr sn_fin.h sn_fin.vals sn_fin.ptgt sn_fin.pbst s.core.flags sn_fin.lvl
      sn_fin.rsns sn_fin.trl sn_fin.tpos s.scratch.q_stamp s.core.frame_trail sn_fin.hp sn_fin.ps
      s.scratch.score ⋆ ((ArrSet (toFullHdr c s) btExtraTags (toArrVals s) ⋆ c.pad) ⋆ R)) m')
    (hPost : BtLegacyPost c s R Q target_lvl) : Q () m' := by
  let s_fin : FullState :=
    { s with
      core := { s.core with vals := sn_fin.vals, lvl := sn_fin.lvl, rsns := sn_fin.rsns,
                            trl := sn_fin.trl, trail_pos := sn_fin.tpos,
                            trail_end := sn_fin.h.trail_end.toNat,
                            propagated := sn_fin.h.propagated.toNat,
                            cur_level := sn_fin.h.cur_level.toNat,
                            unassigned := sn_fin.h.unassigned }
      scratch := (mkBtState s sn_fin).scratch }
  have hmk_eq : mkBtState s sn_fin = s_fin := by
    cases s with | mk kc sc =>
    cases kc; dsimp only [mkBtState, s_fin]; simp only [hprob]
  have hcl_fin : s_fin.core.cur_level = min s.core.cur_level target_lvl.toNat := by
    dsimp only [s_fin]; rw [hcl_h, Nat.min_eq_right (Nat.le_of_lt hcl_lt)]
  have hcore_eq := congrArg FullState.core hmk_eq
  exact hPost sn_fin.vals sn_fin.lvl sn_fin.rsns sn_fin.trl sn_fin.tpos
    sn_fin.h.trail_end.toNat sn_fin.h.propagated.toNat sn_fin.h.cur_level.toNat
    sn_fin.h.unassigned (mkBtState s sn_fin).scratch m'
    (hmk_eq ▸ mkBtState_lengthsOk hlen hInv') hcp.1 hInv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hcl_fin (hmk_eq ▸ bt_probePres_mkBt s sn_fin)
    ⟨sn_fin.h.target_assigned, sn_fin.h.best_assigned, sn_fin.ptgt, sn_fin.pbst, sn_fin.hp,
      sn_fin.ps, sn_fin.h.heap_len.toNat, sn_fin.h.q_search_idx, sn_fin.h.q_search_stamp, rfl⟩
    hInv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hcp.2.1 (hcore_eq ▸ hcp.2.2.1) (hcore_eq ▸ hcp.2.2.2)
    (hmk_eq ▸ btMem_open_mkBt hInv' hm')

private theorem fullBacktrack_wp {Γ : Env}
    (hSave : Γ.Has "kissat_update_target_and_best_phases" fullSaveTargetBestSpec)
    (hBtRaw : Γ.Has "kissat_backtrack_without_updating_phases" fullBacktrackRawSpec) :
    fullBacktrackSpec.Le (Func.wp Γ Src.Backtrack.kissat_backtrack_body) := by
  rintro ⟨p, target_lvl, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hcl64, htv_max, htrl_bd, hm, hPost⟩
  let sn0 : BtSnap :=
    ⟨toFullHdr c s, s.core.vals, s.scratch.phases_target, s.scratch.phases_best,
     s.core.lvl, s.core.rsns, s.core.trl, s.core.trail_pos, s.scratch.heap, s.scratch.pos⟩
  have hinv0 := btInv_init hlen hcl64 htrl_bd
  have hsn0_core := bt_mkBtState_init_core hlen hcl64
  dsimp only at hsn0_core
  have hcl_sn0 : (toFullHdr c s).cur_level.toNat = s.core.cur_level :=
    (full_hdr_scalars hlen hcl64).2.2.2.2
  refine kissat_backtrack_wp_framed Γ (ArrSet (toFullHdr c s) btExtraTags (toArrVals s) ⋆ c.pad)
    (BtInv c s) (fun _ _ => True) (FullRawStep c s)
    (btSaveCall_legacy hlen hSave) (btRawCall_legacy hlen hBtRaw)
    (fun _ p' hinv => btInv_setProbing p' hinv) (btOk_of_legacy hlen hcl64 htv_max) hinv0
    (btMem_open hm) ?_
  by_cases hle : s.core.cur_level ≤ target_lvl.toNat
  · have hle' : (toFullHdr c s).cur_level.toNat ≤ target_lvl.toNat := by rw [hcl_sn0]; exact hle
    simp only [hle', ↓reduceIte]; exact bt_noop_post hlen hle htrl_bd hm hPost
  · have hlt' : ¬(toFullHdr c s).cur_level.toNat ≤ target_lvl.toNat := by rw [hcl_sn0]; exact hle
    have hcl_lt : target_lvl.toNat < s.core.cur_level := Nat.lt_of_not_le hle
    simp only [hlt', ↓reduceIte]
    intro sn1 sn3 m' hsh1 _ hhdr1 _ hraw3 hhdr3 hInv' hm'
    let sn2 := { sn1 with h := sn1.h.set_probing 1#64 }
    let h' := backtrackHdrSet sn0.h sn3.h.target_assigned sn3.h.best_assigned
      sn3.h.heap_len sn3.h.unassigned sn3.h.q_search_idx sn3.h.q_search_stamp
      sn3.h.trail_end sn3.h.propagated target_lvl
    let sn' := { sn3 with h := h' }
    have h1 := (bt_mkBtState_save_core s hsh1 hhdr1).trans hsn0_core
    have h2 : (mkBtState s sn2).core = { s.core with probing := 1#64 } := by
      dsimp only [sn2]; rw [bt_mkBtState_setProbing_core, h1]
    have hp := btHdrSet_proj sn0.h sn3.h.target_assigned sn3.h.best_assigned
      sn3.h.heap_len sn3.h.unassigned sn3.h.q_search_idx sn3.h.q_search_stamp
      sn3.h.trail_end sn3.h.propagated target_lvl
    have hfin_core : (mkBtState s sn').core =
        { (mkBtState s sn3).core with probing := s.core.probing } := by
      have hr : sn3.h.cur_level = target_lvl := by
        rw [hhdr3]; exact (btRawTaBa_proj sn2.h _ _ _ _ _ _ _ _ target_lvl).2.2.2.2.2.1
      dsimp only [mkBtState, sn']
      rw [hp.1, hp.2.1, hp.2.2.1, ← hr, hp.2.2.2.1, hp.2.2.2.2.1]; rfl
    have hprob' : sn'.h.probing = s.core.probing := by dsimp only [sn']; rw [hp.2.2.2.2.1]; rfl
    exact bt_active_post hlen hcl_lt hInv' hp.2.2.1 hprob'
      (btRaw_probing_bridge h2 hfin_core hraw3) hm' hPost

private theorem fullBacktrackAfterConflict_wp {Γ : Env}
    (hSave : Γ.Has "kissat_update_target_and_best_phases" fullSaveTargetBestSpec)
    (hBtRaw : Γ.Has "kissat_backtrack_without_updating_phases" fullBacktrackRawSpec) :
    fullBacktrackSpec.Le (Func.wp Γ Src.Backtrack.kissat_backtrack_after_conflict_body) := by
  rintro ⟨p, target_lvl, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hcl64, htv_max, htrl_bd, hm, hPost⟩
  let sn0 : BtSnap :=
    ⟨toFullHdr c s, s.core.vals, s.scratch.phases_target, s.scratch.phases_best,
     s.core.lvl, s.core.rsns, s.core.trl, s.core.trail_pos, s.scratch.heap, s.scratch.pos⟩
  have hinv0 := btInv_init hlen hcl64 htrl_bd
  have hsn0_core := bt_mkBtState_init_core hlen hcl64
  dsimp only at hsn0_core
  have hcl_sn0 : (toFullHdr c s).cur_level.toNat = s.core.cur_level :=
    (full_hdr_scalars hlen hcl64).2.2.2.2
  refine kissat_backtrack_after_conflict_wp_framed Γ
    (ArrSet (toFullHdr c s) btExtraTags (toArrVals s) ⋆ c.pad) (BtInv c s)
    (fun _ _ => True) (FullRawStep c s)
    (btSaveCall_legacy hlen hSave) (btRawCall_legacy hlen hBtRaw)
    (fun _ p' hinv => btInv_setProbing p' hinv) (fun _ _ => trivial)
    (btOk_of_legacy hlen hcl64 htv_max) hinv0 (btMem_open hm) ?_
  by_cases hle : s.core.cur_level ≤ target_lvl.toNat
  · have hle' : (toFullHdr c s).cur_level.toNat ≤ target_lvl.toNat := by rw [hcl_sn0]; exact hle
    simp only [hle', ↓reduceIte]; exact bt_noop_post hlen hle htrl_bd hm hPost
  · have hlt' : ¬(toFullHdr c s).cur_level.toNat ≤ target_lvl.toNat := by rw [hcl_sn0]; exact hle
    have hcl_lt : target_lvl.toNat < s.core.cur_level := Nat.lt_of_not_le hle
    simp only [hlt', ↓reduceIte]
    intro sn' m' hhdr' htr hInv' hm'
    have hbr := btAcTrace_post hcl_lt htrl_bd hsn0_core rfl hcl_sn0 htr
    have hp := btHdrSet_proj sn0.h sn'.h.target_assigned sn'.h.best_assigned
      sn'.h.heap_len sn'.h.unassigned sn'.h.q_search_idx sn'.h.q_search_stamp
      sn'.h.trail_end sn'.h.propagated target_lvl
    have hcl_h : sn'.h.cur_level = target_lvl := by rw [hhdr', hp.2.2.1]
    have hprob' : sn'.h.probing = s.core.probing := by rw [hhdr', hp.2.2.2.2.1]; rfl
    exact bt_active_post hlen hcl_lt hInv' hcl_h hprob' hbr
      (by rw [← hhdr'] at hm'; exact hm') hPost

/-- Legacy segment certificate for `Kissat.Src.Backtrack.fns` against
`Proof.Backtrack.Spec.specs`, backed entirely by canonical `Proofs.Backtrack.*` proofs. -/
public theorem cert : SegCert Spec.deps Src.Backtrack.fns Spec.specs := by
  intro Γ hdeps hrows
  have hAssignLvl := Spec.has_kissat_assign_at_level hrows
  have hPush := Spec.Heap.has_kissat_push_heap hdeps
  have hSave := Spec.has_kissat_update_target_and_best_phases hrows
  have hBtRaw := Spec.has_kissat_backtrack_without_updating_phases hrows
  unfold Src.Backtrack.fns Spec.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (fun a m Q X hs =>
      kissat_assign_at_level_wp Γ a m Q X (fullAssignLvlSpec_le a m Q X hs))
  · exact SpecEntry.Impl.of (fullAssign_wp hAssignLvl)
  · exact SpecEntry.Impl.of (fun a m Q X hs =>
      kissat_update_target_and_best_phases_wp Γ a m Q X (fullSaveTargetBestSpec_le a m Q X hs))
  · exact SpecEntry.Impl.of (fun a m Q X hs =>
      kissat_backtrack_without_updating_phases_wp Γ hPush a m Q X
        (fullBacktrackRawSpec_le a m Q X hs))
  · exact SpecEntry.Impl.of (fullBacktrack_wp hSave hBtRaw)
  · exact SpecEntry.Impl.of (fullBacktrackAfterConflict_wp hSave hBtRaw)

end LeanQbe.T.Examples.Kissat.Proof.Backtrack.Shim
