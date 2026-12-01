/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_update_target_and_best_phases
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack_without_updating_phases
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Frame Packing & Loop Invariants for `Proofs.Backtrack`

Defines spatial framing helpers (`btRawMem_eq_heap`, `btMem_eq_savePhases`, `btMem_eq_raw`),
`FullHdr` setter/cfg helpers, and the loop invariant (`BtRawLoopInv`) for
`kissat_backtrack_without_updating_phases` (`set_option framecalc.check true`, `0` `Src.*`
imports, `0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Backtrack

/-! ## 1. `FullHdr` Config Preservation & Backtrack Setter Identities -/

public theorem FullHdr.cfg_set_probing (h : FullHdr) (x : BitVec 64) :
    (h.set_probing x).cfg = h.cfg := by cases h; rfl

public theorem FullHdr.cfg_set_target_assigned (h : FullHdr) (x : BitVec 64) :
    (h.set_target_assigned x).cfg = h.cfg := by cases h; rfl

public theorem FullHdr.cfg_set_best_assigned (h : FullHdr) (x : BitVec 64) :
    (h.set_best_assigned x).cfg = h.cfg := by cases h; rfl

public theorem FullHdr.cfg_set_heap_len (h : FullHdr) (x : BitVec 64) :
    (h.set_heap_len x).cfg = h.cfg := by cases h; rfl

public theorem FullHdr.cfg_assignHdrSet (h : FullHdr) (lit : BitVec 32)
    (fl : List (BitVec 32)) (alvl : BitVec 32) :
    (assignHdrSet h lit fl alvl).cfg = h.cfg := by cases h; rfl

public theorem FullHdr.cfg_savePhasesHdrSet (h : FullHdr) :
    (savePhasesHdrSet h).cfg = h.cfg := by
  by_cases h1 : h.probing ≠ 0#64 ∨ h.stable = 0#64
  · simp only [savePhasesHdrSet, h1, ↓reduceIte]
  · simp only [savePhasesHdrSet, h1, ↓reduceIte]
    by_cases h2 : h.target_assigned.toNat < (savePhasesAssigned h).toNat <;>
      by_cases h3 : h.best_assigned.toNat < (savePhasesAssigned h).toNat <;>
      simp [h2, h3, FullHdr.cfg_set_best_assigned, FullHdr.cfg_set_target_assigned]

public theorem FullHdr.cfg_backtrackRawHdrSet (h : FullHdr)
    (hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    (backtrackRawHdrSet h hl' unass' qsi' qss' te' prop' cl').cfg = h.cfg := by
  cases h; rfl

public theorem FullHdr.cfg_backtrackHdrSet (h : FullHdr)
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    (backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' cl').cfg = h.cfg := by
  cases h; rfl

private theorem bt_repack_ta_ba (h : FullHdr) (ta ba hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet (((h.set_target_assigned ta).set_best_assigned ba).set_probing 1#64)
      hl unass qsi qss te prop cl).set_probing h.probing =
      backtrackHdrSet h ta ba hl unass qsi qss te prop cl := by
  cases h; rfl

private theorem bt_repack_ta (h : FullHdr) (ta hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet ((h.set_target_assigned ta).set_probing 1#64)
      hl unass qsi qss te prop cl).set_probing h.probing =
      backtrackHdrSet h ta h.best_assigned hl unass qsi qss te prop cl := by
  cases h; rfl

private theorem bt_repack_ba (h : FullHdr) (ba hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet ((h.set_best_assigned ba).set_probing 1#64)
      hl unass qsi qss te prop cl).set_probing h.probing =
      backtrackHdrSet h h.target_assigned ba hl unass qsi qss te prop cl := by
  cases h; rfl

public theorem hdr_backtrack_raw_probing (h : FullHdr)
    (hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    ((backtrackRawHdrSet (h.set_probing 1#64)
      hl' unass' qsi' qss' te' prop' cl').set_probing h.probing) =
      backtrackHdrSet h h.target_assigned h.best_assigned
        hl' unass' qsi' qss' te' prop' cl' := by
  cases h; rfl

public theorem hdr_backtrack_repack (h : FullHdr)
    (hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    ((backtrackRawHdrSet ((savePhasesHdrSet h).set_probing 1#64)
      hl' unass' qsi' qss' te' prop' cl').set_probing h.probing) =
      backtrackHdrSet h (savePhasesHdrSet h).target_assigned
        (savePhasesHdrSet h).best_assigned hl' unass' qsi' qss' te' prop' cl' := by
  by_cases h1 : h.probing ≠ 0#64 ∨ h.stable = 0#64
  · simp only [savePhasesHdrSet, h1, ↓reduceIte, hdr_backtrack_raw_probing]
  · simp only [savePhasesHdrSet, h1, ↓reduceIte]
    by_cases h2 : h.target_assigned.toNat < (savePhasesAssigned h).toNat <;>
      by_cases h3 : h.best_assigned.toNat < (savePhasesAssigned h).toNat
    · simp only [h2, h3, ↓reduceIte]
      have hta : (((h.set_target_assigned (savePhasesAssigned h)).set_best_assigned
          (savePhasesAssigned h)).target_assigned) = savePhasesAssigned h := by cases h; rfl
      have hba : (((h.set_target_assigned (savePhasesAssigned h)).set_best_assigned
          (savePhasesAssigned h)).best_assigned) = savePhasesAssigned h := by cases h; rfl
      rw [hta, hba, bt_repack_ta_ba]
    · simp only [h2, h3, ↓reduceIte]
      have hta : (h.set_target_assigned (savePhasesAssigned h)).target_assigned =
          savePhasesAssigned h := by cases h; rfl
      have hba : (h.set_target_assigned (savePhasesAssigned h)).best_assigned =
          h.best_assigned := by cases h; rfl
      rw [hta, hba, bt_repack_ta]
    · simp only [h2, h3, ↓reduceIte]
      have hta : (h.set_best_assigned (savePhasesAssigned h)).target_assigned =
          h.target_assigned := by cases h; rfl
      have hba : (h.set_best_assigned (savePhasesAssigned h)).best_assigned =
          savePhasesAssigned h := by cases h; rfl
      rw [hta, hba, bt_repack_ba]
    · simp only [h2, h3, ↓reduceIte, hdr_backtrack_raw_probing]

private theorem bt_comm_ta_ba_prob0 (h : FullHdr) (hprob : h.probing = 0#64)
    (ta ba hl unass qsi qss te prop cl : BitVec 64) :
    (((backtrackRawHdrSet (h.set_probing 1#64) hl unass qsi qss te prop cl).set_probing
      0#64).set_target_assigned ta).set_best_assigned ba =
      backtrackHdrSet h ta ba hl unass qsi qss te prop cl := by
  cases h; cases hprob; rfl

private theorem bt_comm_ta_prob0 (h : FullHdr) (hprob : h.probing = 0#64)
    (ta hl unass qsi qss te prop cl : BitVec 64) :
    ((backtrackRawHdrSet (h.set_probing 1#64) hl unass qsi qss te prop cl).set_probing
      0#64).set_target_assigned ta =
      backtrackHdrSet h ta h.best_assigned hl unass qsi qss te prop cl := by
  cases h; cases hprob; rfl

private theorem bt_comm_ba_prob0 (h : FullHdr) (hprob : h.probing = 0#64)
    (ba hl unass qsi qss te prop cl : BitVec 64) :
    ((backtrackRawHdrSet (h.set_probing 1#64) hl unass qsi qss te prop cl).set_probing
      0#64).set_best_assigned ba =
      backtrackHdrSet h h.target_assigned ba hl unass qsi qss te prop cl := by
  cases h; cases hprob; rfl

private theorem bt_comm_prob0 (h : FullHdr) (hprob : h.probing = 0#64)
    (hl unass qsi qss te prop cl : BitVec 64) :
    (backtrackRawHdrSet (h.set_probing 1#64) hl unass qsi qss te prop cl).set_probing 0#64 =
      backtrackHdrSet h h.target_assigned h.best_assigned hl unass qsi qss te prop cl := by
  cases h; cases hprob; rfl

private theorem hdr_after_confl_one_aux (h h1 : FullHdr) (hprob : h.probing = 0#64)
    (hl1 unass1 qsi1 qss1 te1 prop1 back : BitVec 64)
    (hh1 : h1 = (backtrackRawHdrSet (h.set_probing 1#64)
      hl1 unass1 qsi1 qss1 te1 prop1 back).set_probing 0#64) :
    savePhasesHdrSet h1 = backtrackHdrSet h (savePhasesHdrSet h1).target_assigned
      (savePhasesHdrSet h1).best_assigned hl1 unass1 qsi1 qss1 te1 prop1 back := by
  have h1_eq : h1 = backtrackHdrSet h h.target_assigned h.best_assigned
      hl1 unass1 qsi1 qss1 te1 prop1 back := by
    rw [hh1]; exact bt_comm_prob0 h hprob hl1 unass1 qsi1 qss1 te1 prop1 back
  have hta1 : h1.target_assigned = h.target_assigned := by rw [h1_eq]; cases h; rfl
  have hba1 : h1.best_assigned = h.best_assigned := by rw [h1_eq]; cases h; rfl
  by_cases hc1 : h1.probing ≠ 0#64 ∨ h1.stable = 0#64
  · simp only [savePhasesHdrSet, hc1, ↓reduceIte]; rw [hta1, hba1, h1_eq]
  · simp only [savePhasesHdrSet, hc1, ↓reduceIte]
    by_cases hc2 : h1.target_assigned.toNat < (savePhasesAssigned h1).toNat <;>
      by_cases hc3 : h1.best_assigned.toNat < (savePhasesAssigned h1).toNat <;>
      simp only [hc2, hc3, ↓reduceIte]
    · have hta : ((h1.set_target_assigned (savePhasesAssigned h1)).set_best_assigned
          (savePhasesAssigned h1)).target_assigned = savePhasesAssigned h1 := by cases h1; rfl
      have hba : ((h1.set_target_assigned (savePhasesAssigned h1)).set_best_assigned
          (savePhasesAssigned h1)).best_assigned = savePhasesAssigned h1 := by cases h1; rfl
      rw [hta, hba, hh1]; exact bt_comm_ta_ba_prob0 h hprob _ _ _ _ _ _ _ _ _
    · have hta : (h1.set_target_assigned (savePhasesAssigned h1)).target_assigned =
          savePhasesAssigned h1 := by cases h1; rfl
      have hba : (h1.set_target_assigned (savePhasesAssigned h1)).best_assigned =
          h.best_assigned := by rw [h1_eq]; cases h; rfl
      rw [hta, hba, hh1]; exact bt_comm_ta_prob0 h hprob _ _ _ _ _ _ _ _
    · have hta : (h1.set_best_assigned (savePhasesAssigned h1)).target_assigned =
          h.target_assigned := by rw [h1_eq]; cases h; rfl
      have hba : (h1.set_best_assigned (savePhasesAssigned h1)).best_assigned =
          savePhasesAssigned h1 := by cases h1; rfl
      rw [hta, hba, hh1]; exact bt_comm_ba_prob0 h hprob _ _ _ _ _ _ _ _
    · rw [hta1, hba1, h1_eq]

public theorem hdr_after_confl_one_repack (h : FullHdr) (hprob : h.probing = 0#64)
    (hl1 unass1 qsi1 qss1 te1 prop1 back : BitVec 64) :
    let h1 := (backtrackRawHdrSet (h.set_probing 1#64)
      hl1 unass1 qsi1 qss1 te1 prop1 back).set_probing 0#64
    let h2 := savePhasesHdrSet h1
    h2 = backtrackHdrSet h h2.target_assigned h2.best_assigned
      hl1 unass1 qsi1 qss1 te1 prop1 back :=
  hdr_after_confl_one_aux h _ hprob _ _ _ _ _ _ _ rfl

private theorem bt_two_aux (h : FullHdr) (hprob : h.probing = 0#64)
    (ta ba hl1 unass1 qsi1 qss1 te1 prop1 back hl2 unass2 qsi2 qss2 te2 prop2 tlvl :
      BitVec 64) :
    let h1 := (backtrackRawHdrSet (h.set_probing 1#64)
      hl1 unass1 qsi1 qss1 te1 prop1 back).set_probing 0#64
    let h2 := (h1.set_target_assigned ta).set_best_assigned ba
    (backtrackRawHdrSet (h2.set_probing 1#64)
      hl2 unass2 qsi2 qss2 te2 prop2 tlvl).set_probing 0#64 =
      backtrackHdrSet h ta ba hl2 unass2 qsi2 qss2 te2 prop2 tlvl := by
  cases h; cases hprob; rfl

private theorem bt_two_step (h h1 h2 : FullHdr) (hprob : h.probing = 0#64)
    (hl1 unass1 qsi1 qss1 te1 prop1 back hl2 unass2 qsi2 qss2 te2 prop2 tlvl : BitVec 64)
    (hh1 : h1 = (backtrackRawHdrSet (h.set_probing 1#64)
      hl1 unass1 qsi1 qss1 te1 prop1 back).set_probing 0#64)
    (hh2 : h2 = (h1.set_target_assigned h2.target_assigned).set_best_assigned
      h2.best_assigned) :
    (backtrackRawHdrSet (h2.set_probing 1#64)
      hl2 unass2 qsi2 qss2 te2 prop2 tlvl).set_probing 0#64 =
      backtrackHdrSet h h2.target_assigned h2.best_assigned
        hl2 unass2 qsi2 qss2 te2 prop2 tlvl := by
  subst hh1; rw [hh2]
  exact bt_two_aux h hprob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem hdr_after_confl_two_aux (h h1 : FullHdr) (hprob : h.probing = 0#64)
    (hl1 unass1 qsi1 qss1 te1 prop1 back hl2 unass2 qsi2 qss2 te2 prop2 tlvl : BitVec 64)
    (hh1 : h1 = (backtrackRawHdrSet (h.set_probing 1#64)
      hl1 unass1 qsi1 qss1 te1 prop1 back).set_probing 0#64) :
    let h2 := savePhasesHdrSet h1
    (backtrackRawHdrSet (h2.set_probing 1#64)
      hl2 unass2 qsi2 qss2 te2 prop2 tlvl).set_probing 0#64 =
      backtrackHdrSet h h2.target_assigned h2.best_assigned
        hl2 unass2 qsi2 qss2 te2 prop2 tlvl := by
  dsimp only
  by_cases hc1 : h1.probing ≠ 0#64 ∨ h1.stable = 0#64
  · simp only [savePhasesHdrSet, hc1, ↓reduceIte]
    exact bt_two_step h h1 h1 hprob _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh1 (by cases h1; rfl)
  · simp only [savePhasesHdrSet, hc1, ↓reduceIte]
    by_cases hc2 : h1.target_assigned.toNat < (savePhasesAssigned h1).toNat <;>
      by_cases hc3 : h1.best_assigned.toNat < (savePhasesAssigned h1).toNat <;>
      simp only [hc2, hc3, ↓reduceIte]
    · exact bt_two_step h h1 _ hprob _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh1 (by cases h1; rfl)
    · exact bt_two_step h h1 _ hprob _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh1 (by cases h1; rfl)
    · exact bt_two_step h h1 _ hprob _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh1 (by cases h1; rfl)
    · exact bt_two_step h h1 _ hprob _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh1 (by cases h1; rfl)

public theorem hdr_after_confl_two_repack (h : FullHdr) (hprob : h.probing = 0#64)
    (hl1 unass1 qsi1 qss1 te1 prop1 back hl2 unass2 qsi2 qss2 te2 prop2 tlvl : BitVec 64) :
    let h1 := (backtrackRawHdrSet (h.set_probing 1#64)
      hl1 unass1 qsi1 qss1 te1 prop1 back).set_probing 0#64
    let h2 := savePhasesHdrSet h1
    let h3 := (backtrackRawHdrSet (h2.set_probing 1#64)
      hl2 unass2 qsi2 qss2 te2 prop2 tlvl).set_probing 0#64
    h3 = backtrackHdrSet h h2.target_assigned h2.best_assigned
      hl2 unass2 qsi2 qss2 te2 prop2 tlvl :=
  hdr_after_confl_two_aux h _ hprob _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl

public theorem FullHdr.set_heap_len_idem (h : FullHdr) (a b : BitVec 64) :
    (h.set_heap_len a).set_heap_len b = h.set_heap_len b := by
  cases h; rfl

public theorem FullHdr.set_probing_idem (h : FullHdr) (a b : BitVec 64) :
    (h.set_probing a).set_probing b = h.set_probing b := by
  cases h; rfl

/-! ## 3. Spatial Memory Carving & Re-framing Lemmas -/

/-- Arrays of `BacktrackRawMem` outside `HeapMem`. -/
@[expose] public def btRawFixedHeap (h : FullHdr) (vals : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
    array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
    array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.frame_trail ftrl

public theorem btRawFixedHeap_congr {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    (vals : List (BitVec 8)) (fl lvl rsns trl tpos qs ftrl : List (BitVec 32)) :
    btRawFixedHeap h1 vals fl lvl rsns trl tpos qs ftrl =
      btRawFixedHeap h2 vals fl lvl rsns trl tpos qs ftrl := by
  have hv := congrArg FullHdrCfg.values hcfg
  have hfl := congrArg FullHdrCfg.flags hcfg
  have hlv := congrArg FullHdrCfg.level hcfg
  have hrs := congrArg FullHdrCfg.reason hcfg
  have htr := congrArg FullHdrCfg.trail hcfg
  have htp := congrArg FullHdrCfg.trail_pos hcfg
  have hqs := congrArg FullHdrCfg.q_stamp hcfg
  have hft := congrArg FullHdrCfg.frame_trail hcfg
  simp only [btRawFixedHeap, FullHdr.cfg] at *
  rw [hv, hfl, hlv, hrs, htr, htp, hqs, hft]

public theorem btRawMem_eq_heap (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) :
    (BacktrackRawMem p h vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) =
      (HeapMem p h hp ps sc ⋆ (btRawFixedHeap h vals fl lvl rsns trl tpos qs ftrl ⋆ R)) := by
  funext m; apply propext
  unfold BacktrackRawMem HeapMem btRawFixedHeap
  constructor <;> intro hm <;> framecalc

public theorem btRawOk_to_heapOk {h : FullHdr} {vals : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl : BitVec 64}
    (hok : BacktrackRawOk h vals fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl) :
    HeapOk h hp ps sc :=
  ⟨Nat.lt_of_le_of_lt hok.cur_vars_le (Nat.lt_trans hok.max_vars_lt (by decide)),
    hok.hp_len, hok.ps_len, hok.sc_len⟩

/-- Arrays of `BacktrackMem` outside `SavePhasesMem`. -/
@[expose] public def btSaveFixed (h : FullHdr)
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    Mem 64 → Prop :=
  array (t := i32) h.flags fl ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
    array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.q_stamp qs ⋆
    array (t := i32) h.frame_trail ftrl ⋆ array (t := i32) h.heap hp ⋆
    array (t := i32) h.pos ps ⋆ array64 h.score sc

public theorem btSaveFixed_congr {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    btSaveFixed h1 fl lvl rsns trl tpos qs ftrl hp ps sc =
      btSaveFixed h2 fl lvl rsns trl tpos qs ftrl hp ps sc := by
  have hfl := congrArg FullHdrCfg.flags hcfg
  have hlv := congrArg FullHdrCfg.level hcfg
  have hrs := congrArg FullHdrCfg.reason hcfg
  have htr := congrArg FullHdrCfg.trail hcfg
  have htp := congrArg FullHdrCfg.trail_pos hcfg
  have hqs := congrArg FullHdrCfg.q_stamp hcfg
  have hft := congrArg FullHdrCfg.frame_trail hcfg
  have hhp := congrArg FullHdrCfg.heap hcfg
  have hps := congrArg FullHdrCfg.pos hcfg
  have hsc := congrArg FullHdrCfg.score hcfg
  simp only [btSaveFixed, FullHdr.cfg] at *
  rw [hfl, hlv, hrs, htr, htp, hqs, hft, hhp, hps, hsc]

public theorem btMem_eq_savePhases (p : BitVec 64) (h : FullHdr)
    (vals ptgt pbst : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) :
    (BacktrackMem p h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) =
      (SavePhasesMem p h vals ptgt pbst ⋆
        (btSaveFixed h fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R)) := by
  funext m; apply propext
  unfold BacktrackMem SavePhasesMem btSaveFixed
  constructor <;> intro hm <;> framecalc

public theorem btOk_to_savePhasesOk {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl : BitVec 64}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl) :
    SavePhasesOk h vals ptgt pbst :=
  ⟨Nat.lt_of_le_of_lt hok.cur_vars_le hok.max_vars_lt, hok.vals_len, hok.ptgt_len, hok.pbst_len⟩

/-- Phase arrays of `BacktrackMem` outside `BacktrackRawMem`. -/
@[expose] public def btPhaseFrame (h : FullHdr) (ptgt pbst : List (BitVec 8)) :
    Mem 64 → Prop :=
  array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst

public theorem btPhaseFrame_congr {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    (ptgt pbst : List (BitVec 8)) :
    btPhaseFrame h1 ptgt pbst = btPhaseFrame h2 ptgt pbst := by
  have ht := congrArg FullHdrCfg.phases_target hcfg
  have hb := congrArg FullHdrCfg.phases_best hcfg
  simp only [btPhaseFrame, FullHdr.cfg] at *
  rw [ht, hb]

public theorem btMem_eq_raw (p : BitVec 64) (h : FullHdr) (vals ptgt pbst : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) :
    (BacktrackMem p h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) =
      (BacktrackRawMem p h vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆
        (btPhaseFrame h ptgt pbst ⋆ R)) := by
  funext m; apply propext
  unfold BacktrackMem BacktrackRawMem btPhaseFrame
  constructor <;> intro hm <;> framecalc

public theorem btOk_to_rawOk {h : FullHdr} {vals ptgt pbst : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl : BitVec 64}
    (hok : BacktrackOk h vals ptgt pbst fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl) :
    BacktrackRawOk h vals fl lvl rsns trl tpos qs ftrl hp ps sc target_lvl :=
  ⟨hok.cur_vars_le, hok.max_vars_lt, hok.trail_end_le,
    fun hlt => ⟨hok.target_lvl_lt hlt,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right (hok.target_lvl_lt hlt) 1) hok.ftrl_len⟩,
    hok.vals_len, hok.fl_len, hok.lvl_len, hok.rsns_len, hok.trl_len, hok.tpos_len,
    hok.qs_len, hok.hp_len, hok.ps_len, hok.sc_len⟩

/-! ## 4. Loop Invariant & Step Lemmas for `kissat_backtrack_without_updating_phases` -/

/-- Trail-invariant state maintained across the `while (p < tend)` loop when
`BacktrackTrailInv` holds on entry. -/
public structure BtTrailLoopState (h0 : FullHdr) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) (q_start : Nat) (target_lvl : BitVec 64)
    (p q : Nat) (vals : List (BitVec 8)) (lvl rsns trl tpos : List (BitVec 32)) : Prop where
  q_eq : q = (btLoopKept q_start p target_lvl.toNat lvl0 trl0).length
  trl_kept : ∀ i < q, (trl[i]?.getD 0#32).toNat =
    ((btLoopKept q_start p target_lvl.toNat lvl0 trl0)[i]?.getD 0#32).toNat
  vals_loop : ∀ l < 2 * h0.cur_vars.toNat, vals[l]?.getD 0#8 =
    if ∃ j < p, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
        target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
    then 0#8 else vals0[l]?.getD 0#8
  lvl_loop : ∀ j < p, let v := (trl0[j]?.getD 0#32).toNat / 2
    lvl[v]?.getD 0#32 =
      if (lvl0[v]?.getD 0#32).toNat ≤ target_lvl.toNat then lvl0[v]?.getD 0#32 else 0#32
  rsns_loop : ∀ j < p, let v := (trl0[j]?.getD 0#32).toNat / 2
    rsns[v]?.getD 0xFFFFFFFF#32 =
      if (lvl0[v]?.getD 0#32).toNat ≤ target_lvl.toNat then rsns0[v]?.getD 0xFFFFFFFF#32
      else 0xFFFFFFFF#32
  tpos_loop : ∀ i < q,
    (tpos[((btLoopKept q_start p target_lvl.toNat lvl0 trl0)[i]?.getD 0#32).toNat / 2]?.getD
      0#32).toNat = i

/-- Combined loop invariant (holding with or without `BacktrackTrailInv`) for
`kissat_backtrack_without_updating_phases`. -/
public structure BtRawLoopInv (h0 : FullHdr) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 : List (BitVec 32)) (q_start : Nat)
    (target_lvl : BitVec 64) (hcur : FullHdr) (p q q_idx q_stamp : BitVec 64)
    (vals : List (BitVec 8)) (lvl rsns trl tpos hp ps : List (BitVec 32)) : Prop where
  q_start_le : q_start ≤ q.toNat
  qp : q.toNat ≤ p.toNat
  p_le : p.toNat ≤ h0.trail_end.toNat
  hcur_eq : ∃ hl, hcur = h0.set_heap_len hl
  stable_unch : h0.stable ≠ 0#64 → q_idx = h0.q_search_idx ∧ q_stamp = h0.q_search_stamp
  nstable_hl : h0.stable = 0#64 → hcur.heap_len = h0.heap_len
  vals_len : vals.length = vals0.length
  lvl_len : lvl.length = lvl0.length
  rsns_len : rsns.length = rsns0.length
  trl_len : trl.length = trl0.length
  tpos_len : tpos.length = tpos0.length
  hp_len : hp.length = hp0.length
  ps_len : ps.length = ps0.length
  trl_tail : ∀ i, p.toNat ≤ i → i < h0.trail_end.toNat → trl[i]? = trl0[i]?
  trl_bd : (∀ i < h0.trail_end.toNat, (trl0[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) →
    ∀ i < q.toNat, (trl[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat
  lvl_kept : ∀ v < h0.cur_vars.toNat,
    (lvl0[v]?.getD 0#32).toNat ≤ target_lvl.toNat → lvl[v]?.getD 0#32 = lvl0[v]?.getD 0#32
  rsns_kept : ∀ v < h0.cur_vars.toNat,
    (lvl0[v]?.getD 0#32).toNat ≤ target_lvl.toNat →
    rsns[v]?.getD 0xFFFFFFFF#32 = rsns0[v]?.getD 0xFFFFFFFF#32
  lvl_tail : ∀ v < h0.cur_vars.toNat,
    v ∉ (trl0.take p.toNat).map (fun l => l.toNat / 2) → lvl[v]? = lvl0[v]?
  rsns_tail : ∀ v < h0.cur_vars.toNat,
    v ∉ (trl0.take p.toNat).map (fun l => l.toNat / 2) → rsns[v]? = rsns0[v]?
  trail_inv : BacktrackTrailInv h0 vals0 lvl0 trl0 tpos0 ftrl →
    BtTrailLoopState h0 vals0 lvl0 rsns0 trl0 q_start target_lvl p.toNat q.toNat vals lvl rsns trl
      tpos

private theorem div2_eq_iff {l : Nat} {lit : BitVec 32} :
    l / 2 = lit.toNat / 2 ↔ l = lit.toNat ∨ l = lit.toNat ^^^ 1 := by
  constructor
  · intro h
    by_cases hpar : l % 2 = lit.toNat % 2
    · left; omega
    · right
      have hl : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := nat_xor1_div2 lit.toNat
      have hmod : (lit.toNat ^^^ 1) % 2 ≠ lit.toNat % 2 := by
        intro heq
        apply nat_ne_xor1 lit.toNat
        omega
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact nat_xor1_div2 _

private theorem mem_map_div2_take_succ {trl0 : List (BitVec 32)} {p v : Nat}
    (hp : p < trl0.length)
    (hv : v ∉ (trl0.take (p + 1)).map (fun l => l.toNat / 2)) :
    v ≠ trl0[p].toNat / 2 ∧ v ∉ (trl0.take p).map (fun l => l.toNat / 2) := by
  rw [list_take_succ_eq hp, List.map_append] at hv
  simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or] at hv
  exact ⟨hv.2, hv.1⟩

private theorem trl_nodup_cur_not_mem {h0 : FullHdr} {vals0 : List (BitVec 8)}
    {lvl0 trl0 tpos0 ftrl : List (BitVec 32)} {p : Nat}
    (inv : BacktrackTrailInv h0 vals0 lvl0 trl0 tpos0 ftrl)
    (hp : p < h0.trail_end.toNat) (htrl_len : h0.trail_end.toNat ≤ trl0.length) :
    trl0[p].toNat / 2 ∉ (trl0.take p).map (fun l => l.toNat / 2) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨x, hx, hdiv⟩ := hm
  rw [List.mem_iff_getElem] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hjp : j < p := by rw [List.length_take] at hj; omega
  have hjt : j < h0.trail_end.toNat := Nat.lt_trans hjp hp
  have hjlen : j < trl0.length := Nat.lt_of_lt_of_le hjt htrl_len
  have hplen : p < trl0.length := Nat.lt_of_lt_of_le hp htrl_len
  have hne := list_nodup_map_get_ne inv.trail_vars_nodup hjt hp (Nat.ne_of_lt hjp) hjlen hplen
  simp only [List.getElem_take] at hdiv
  exact hne hdiv

public theorem btRaw_inv_base {h0 : FullHdr} {vals0 : List (BitVec 8)}
    {fl lvl0 rsns0 trl0 tpos0 qs ftrl hp0 ps0 : List (BitVec 32)} {sc : List (BitVec 64)}
    {target_lvl q0 : BitVec 64}
    (hok : BacktrackRawOk h0 vals0 fl lvl0 rsns0 trl0 tpos0 qs ftrl hp0 ps0 sc target_lvl)
    (hq0_nat : q0.toNat = min (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat h0.trail_end.toNat)
    (hlt : target_lvl.toNat < h0.cur_level.toNat) :
    BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q0.toNat target_lvl
      h0 q0 q0 h0.q_search_idx h0.q_search_stamp vals0 lvl0 rsns0 trl0 tpos0 hp0 ps0 := by
  have hq0_le : q0.toNat ≤ h0.trail_end.toNat := by rw [hq0_nat]; exact Nat.min_le_right _ _
  have htrl_len : h0.trail_end.toNat ≤ trl0.length := Nat.le_trans hok.trail_end_le hok.trl_len
  refine
    { q_start_le := Nat.le_refl _
      qp := Nat.le_refl _
      p_le := hq0_le
      hcur_eq := ⟨h0.heap_len, by cases h0; rfl⟩
      stable_unch := fun _ => ⟨rfl, rfl⟩
      nstable_hl := fun _ => rfl
      vals_len := rfl
      lvl_len := rfl
      rsns_len := rfl
      trl_len := rfl
      tpos_len := rfl
      hp_len := rfl
      ps_len := rfl
      trl_tail := fun _ _ _ => rfl
      trl_bd := fun hbd i hi => hbd i (Nat.lt_of_lt_of_le hi hq0_le)
      lvl_kept := fun _ _ _ => rfl
      rsns_kept := fun _ _ _ => rfl
      lvl_tail := fun _ _ _ => rfl
      rsns_tail := fun _ _ _ => rfl
      trail_inv := fun inv => ?_ }
  have hq_eq : q0.toNat = (btLoopKept q0.toNat q0.toNat target_lvl.toNat lvl0 trl0).length := by
    rw [btLoopKept_base, List.length_take, Nat.min_eq_left (Nat.le_trans hq0_le htrl_len)]
  have hqs_lt : q0.toNat ≤ (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat := by
    rw [hq0_nat]; exact Nat.min_le_left _ _
  have hbef : ∀ j < q0.toNat,
      (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
    intro j hj
    have h := inv.frame_trail_before_lt (target_lvl.toNat + 1) (by omega) (by omega) j
      (Nat.lt_of_lt_of_le hj hqs_lt)
    omega
  refine
    { q_eq := hq_eq
      trl_kept := fun i hi => by
        rw [btLoopKept_base]
        have hil : i < trl0.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hq0_le) htrl_len
        have hit : i < (List.take q0.toNat trl0).length := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_trans hq0_le htrl_len)]; exact hi
        rw [list_getD_eq_getElem hil, list_getD_eq_getElem hit, List.getElem_take]
      vals_loop := fun l _ => by
        have hnex : ¬∃ j < q0.toNat, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
            target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
          rintro ⟨j, hj, _, hbad⟩
          have := hbef j hj; omega
        simp [hnex]
      lvl_loop := fun j hj => by dsimp only; simp [hbef j hj]
      rsns_loop := fun j hj => by dsimp only; simp [hbef j hj]
      tpos_loop := fun i hi => by
        rw [btLoopKept_base]
        have hil : i < trl0.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hq0_le) htrl_len
        have hit : i < (List.take q0.toNat trl0).length := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_trans hq0_le htrl_len)]; exact hi
        rw [list_getD_eq_getElem hit, List.getElem_take]
        have hte := Nat.lt_of_lt_of_le hi hq0_le
        simpa [list_getD_eq_getElem hil] using inv.trail_pos_inv i hte }

public theorem btRaw_inv_oob {h0 hcur : FullHdr} {vals0 vals : List (BitVec 8)}
    {fl lvl0 lvl rsns0 rsns trl0 trl tpos0 tpos qs ftrl hp0 ps0 hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {q_start : Nat} {target_lvl p q q_idx q_stamp : BitVec 64}
    (hok : BacktrackRawOk h0 vals0 fl lvl0 rsns0 trl0 tpos0 qs ftrl hp0 ps0 sc target_lvl)
    (hi : BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q_start target_lvl
      hcur p q q_idx q_stamp vals lvl rsns trl tpos hp ps)
    (hp_lt : p.toNat < h0.trail_end.toNat)
    (hoob : h0.cur_vars.toNat ≤ (trl[p.toNat]?.getD 0#32).toNat / 2) :
    BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q_start target_lvl
      hcur (p + 1#64) q q_idx q_stamp vals lvl rsns trl tpos hp ps := by
  have hp_add : p.toNat + 1 < 2 ^ 64 := by
    have := hok.trail_end_le; have := hok.cur_vars_le; have := hok.max_vars_lt; omega
  have hp1 : (p + 1#64).toNat = p.toNat + 1 := bv64_add1_toNat hp_add
  have htrl_len : h0.trail_end.toNat ≤ trl0.length := Nat.le_trans hok.trail_end_le hok.trl_len
  have hplen : p.toNat < trl0.length := Nat.lt_of_lt_of_le hp_lt htrl_len
  refine
    { q_start_le := hi.q_start_le
      qp := by rw [hp1]; exact Nat.le_trans hi.qp (Nat.le_succ _)
      p_le := by rw [hp1]; exact hp_lt
      hcur_eq := hi.hcur_eq
      stable_unch := hi.stable_unch
      nstable_hl := hi.nstable_hl
      vals_len := hi.vals_len
      lvl_len := hi.lvl_len
      rsns_len := hi.rsns_len
      trl_len := hi.trl_len
      tpos_len := hi.tpos_len
      hp_len := hi.hp_len
      ps_len := hi.ps_len
      trl_tail := fun i hip hit => hi.trl_tail i (by rw [hp1] at hip; omega) hit
      trl_bd := hi.trl_bd
      lvl_kept := hi.lvl_kept
      rsns_kept := hi.rsns_kept
      lvl_tail := fun v hv hnotin =>
        hi.lvl_tail v hv (mem_map_div2_take_succ hplen (by rw [← hp1]; exact hnotin)).2
      rsns_tail := fun v hv hnotin =>
        hi.rsns_tail v hv (mem_map_div2_take_succ hplen (by rw [← hp1]; exact hnotin)).2
      trail_inv := fun inv => by
        exfalso
        have htp : trl[p.toNat]? = trl0[p.toNat]? := hi.trl_tail p.toNat (Nat.le_refl _) hp_lt
        have hbd := inv.trail_lits_lt p.toNat hp_lt
        rw [← htp] at hbd; omega }

public theorem btRaw_inv_keep {h0 hcur : FullHdr} {vals0 vals : List (BitVec 8)}
    {fl lvl0 lvl rsns0 rsns trl0 trl tpos0 tpos qs ftrl hp0 ps0 hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {q_start : Nat} {target_lvl p q q_idx q_stamp : BitVec 64}
    (hok : BacktrackRawOk h0 vals0 fl lvl0 rsns0 trl0 tpos0 qs ftrl hp0 ps0 sc target_lvl)
    (hi : BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q_start target_lvl
      hcur p q q_idx q_stamp vals lvl rsns trl tpos hp ps)
    (hp_lt : p.toNat < h0.trail_end.toNat)
    (hv_lt : (trl[p.toNat]?.getD 0#32).toNat / 2 < h0.cur_vars.toNat)
    (hle : (lvl[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat) :
    BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q_start target_lvl
      hcur (p + 1#64) (q + 1#64) q_idx q_stamp vals lvl rsns
      (trl.set q.toNat (trl[p.toNat]?.getD 0#32))
      (tpos.set ((trl[p.toNat]?.getD 0#32).toNat / 2) (q.setWidth 32)) hp ps := by
  have hp_add : p.toNat + 1 < 2 ^ 64 := by
    have := hok.trail_end_le; have := hok.cur_vars_le; have := hok.max_vars_lt; omega
  have hq_lt_te : q.toNat < h0.trail_end.toNat := Nat.lt_of_le_of_lt hi.qp hp_lt
  have hq_add : q.toNat + 1 < 2 ^ 64 := by
    have := hok.trail_end_le; have := hok.cur_vars_le; have := hok.max_vars_lt; omega
  have hq_u32 : q.toNat < 2 ^ 32 := by
    have := hok.trail_end_le; have := hok.cur_vars_le; have := hok.max_vars_lt; omega
  have hp1 : (p + 1#64).toNat = p.toNat + 1 := bv64_add1_toNat hp_add
  have hq1 : (q + 1#64).toNat = q.toNat + 1 := bv64_add1_toNat hq_add
  have htrl_len : h0.trail_end.toNat ≤ trl0.length := Nat.le_trans hok.trail_end_le hok.trl_len
  have htrl_len_cur : h0.trail_end.toNat ≤ trl.length := by rw [hi.trl_len]; exact htrl_len
  have hq_trl : q.toNat < trl.length := Nat.lt_of_lt_of_le hq_lt_te htrl_len_cur
  have hv_tpos : (trl[p.toNat]?.getD 0#32).toNat / 2 < tpos.length := by
    rw [hi.tpos_len]; exact Nat.lt_of_lt_of_le hv_lt hok.tpos_len
  have hplen0 : p.toNat < trl0.length := Nat.lt_of_lt_of_le hp_lt htrl_len
  have htp_eq : trl[p.toNat]? = trl0[p.toNat]? := hi.trl_tail p.toNat (Nat.le_refl _) hp_lt
  have hlit_eq : trl[p.toNat]?.getD 0#32 = trl0[p.toNat] := by
    have : trl[p.toNat]?.getD 0#32 = trl0[p.toNat]?.getD 0#32 := by rw [htp_eq]
    rwa [list_getD_eq_getElem hplen0] at this
  refine
    { q_start_le := by rw [hq1]; exact Nat.le_trans hi.q_start_le (Nat.le_succ _)
      qp := by rw [hq1, hp1]; exact Nat.add_le_add_right hi.qp 1
      p_le := by rw [hp1]; exact hp_lt
      hcur_eq := hi.hcur_eq
      stable_unch := hi.stable_unch
      nstable_hl := hi.nstable_hl
      vals_len := hi.vals_len
      lvl_len := hi.lvl_len
      rsns_len := hi.rsns_len
      trl_len := by rw [List.length_set, hi.trl_len]
      tpos_len := by rw [List.length_set, hi.tpos_len]
      hp_len := hi.hp_len
      ps_len := hi.ps_len
      trl_tail := fun i hip hit => by
        rw [hp1] at hip
        rw [List.getElem?_set_ne (by have := hi.qp; omega)]
        exact hi.trl_tail i (by omega) hit
      trl_bd := fun hbd i hiq => by
        rw [hq1] at hiq
        by_cases heq : i = q.toNat
        · subst heq
          rw [List.getElem?_set_self hq_trl, Option.getD_some, hlit_eq]
          have hbdp := hbd p.toNat hp_lt
          rwa [list_getD_eq_getElem hplen0] at hbdp
        · rw [List.getElem?_set_ne (Ne.symm heq)]
          exact hi.trl_bd hbd i (by omega)
      lvl_kept := hi.lvl_kept
      rsns_kept := hi.rsns_kept
      lvl_tail := fun u hu hnotin =>
        hi.lvl_tail u hu (mem_map_div2_take_succ hplen0 (by rw [← hp1]; exact hnotin)).2
      rsns_tail := fun u hu hnotin =>
        hi.rsns_tail u hu (mem_map_div2_take_succ hplen0 (by rw [← hp1]; exact hnotin)).2
      trail_inv := fun inv => ?_ }
  have hst := hi.trail_inv inv
  have hnotin : trl0[p.toNat].toNat / 2 ∉ (trl0.take p.toNat).map (fun l => l.toNat / 2) :=
    trl_nodup_cur_not_mem inv hp_lt htrl_len
  have hveq : (trl[p.toNat]?.getD 0#32).toNat / 2 = trl0[p.toNat].toNat / 2 := by rw [hlit_eq]
  have hlvl_p : lvl[(trl[p.toNat]?.getD 0#32).toNat / 2]? =
      lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]? := by
    rw [hveq]; exact hi.lvl_tail _ (by rw [← hveq]; exact hv_lt) hnotin
  have hrsns_p : rsns[(trl[p.toNat]?.getD 0#32).toNat / 2]? =
      rsns0[(trl[p.toNat]?.getD 0#32).toNat / 2]? := by
    rw [hveq]; exact hi.rsns_tail _ (by rw [← hveq]; exact hv_lt) hnotin
  have hl0_le : (lvl0[trl0[p.toNat].toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
    rw [← hveq]; have : lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 =
      lvl[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 := by rw [hlvl_p]
    rw [this]; exact hle
  have hstep : btLoopKept q_start (p.toNat + 1) target_lvl.toNat lvl0 trl0 =
      btLoopKept q_start p.toNat target_lvl.toNat lvl0 trl0 ++ [trl0[p.toNat]] :=
    btLoopKept_step_true (Nat.le_trans hi.q_start_le hi.qp) hplen0 hl0_le
  refine
    { q_eq := by rw [hq1, hp1, hstep, List.length_append, List.length_singleton, hst.q_eq]
      trl_kept := fun i hiq => by
        rw [hq1] at hiq; rw [hp1, hstep]
        by_cases heq : i = q.toNat
        · subst heq
          rw [List.getElem?_set_self hq_trl, Option.getD_some, hlit_eq]
          have hget := List.getElem?_append_right (Nat.le_of_eq hst.q_eq.symm)
            (l₂ := [trl0[p.toNat]])
          simp [hst.q_eq] at hget ⊢
        · have hil : i < q.toNat := by omega
          rw [List.getElem?_set_ne (Ne.symm heq)]
          have hget := List.getElem?_append_left (by rw [← hst.q_eq]; exact hil)
            (l₂ := [trl0[p.toNat]])
          rw [hget]; exact hst.trl_kept i hil
      vals_loop := fun l hl => by
        rw [hp1, hst.vals_loop l hl]
        have hiff : (∃ j < p.toNat + 1, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
            target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) ↔
            (∃ j < p.toNat, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
            target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) := by
          constructor
          · rintro ⟨j, hj, hd, hbad⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
            · exact ⟨j, hj', hd, hbad⟩
            · rw [list_getD_eq_getElem hplen0] at hbad; omega
          · rintro ⟨j, hj, hd, hbad⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hd, hbad⟩
        simp [hiff]
      lvl_loop := fun j hj => by
        rw [hp1] at hj; dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
        · exact hst.lvl_loop j hj'
        · rw [list_getD_eq_getElem hplen0, ← hveq]
          have hget : lvl[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 =
              lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 := by rw [hlvl_p]
          have hl0v : (lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
              target_lvl.toNat := by rw [hveq]; exact hl0_le
          rw [hget]; simp [hl0v]
      rsns_loop := fun j hj => by
        rw [hp1] at hj; dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
        · exact hst.rsns_loop j hj'
        · rw [list_getD_eq_getElem hplen0, ← hveq]
          have hget : rsns[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              rsns0[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by rw [hrsns_p]
          have hl0v : (lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
              target_lvl.toNat := by rw [hveq]; exact hl0_le
          rw [hget]; simp [hl0v]
      tpos_loop := fun i hiq => by
        rw [hq1] at hiq; rw [hp1, hstep]
        by_cases heq : i = q.toNat
        · subst heq
          have hget := List.getElem?_append_right (Nat.le_of_eq hst.q_eq.symm)
            (l₂ := [trl0[p.toNat]])
          rw [← hst.q_eq] at hget
          have hset : (btLoopKept q_start p.toNat target_lvl.toNat lvl0 trl0 ++
              [trl0[p.toNat]])[q.toNat]? = some trl0[p.toNat] := by simp [hst.q_eq] at hget ⊢
          rw [hset, Option.getD_some, ← hlit_eq]
          rw [List.getElem?_set_self hv_tpos, Option.getD_some, bv32_trunc64_toNat hq_u32]
        · have hil : i < q.toNat := by omega
          have hget := List.getElem?_append_left (by rw [← hst.q_eq]; exact hil)
            (l₂ := [trl0[p.toNat]])
          rw [hget]
          let k := (btLoopKept q_start p.toNat target_lvl.toNat lvl0 trl0)[i]?.getD 0#32
          have hkmem : k ∈ btLoopKept q_start p.toNat target_lvl.toNat lvl0 trl0 := by
            have hlen_k : i < (btLoopKept q_start p.toNat target_lvl.toNat lvl0 trl0).length := by
              rw [← hst.q_eq]; exact hil
            dsimp only [k]; rw [list_getD_eq_getElem hlen_k]; exact List.getElem_mem hlen_k
          obtain ⟨j, hjp, hjget⟩ :=
            btLoopKept_mem_take_idx (Nat.le_trans hi.q_start_le hi.qp)
              (Nat.le_trans hi.p_le htrl_len) hkmem
          have hjlen : j < trl0.length := Nat.lt_of_lt_of_le (Nat.lt_trans hjp hp_lt) htrl_len
          have hne_div : (trl[p.toNat]?.getD 0#32).toNat / 2 ≠ k.toNat / 2 := by
            rw [hlit_eq, ← hjget, list_getD_eq_getElem hjlen]
            exact Ne.symm (list_nodup_map_get_ne inv.trail_vars_nodup
              (Nat.lt_trans hjp hp_lt) hp_lt (Nat.ne_of_lt hjp) hjlen hplen0)
          rw [List.getElem?_set_ne hne_div]
          exact hst.tpos_loop i hil }

public theorem btRaw_inv_unassign {h0 hcur hcur1 : FullHdr} {vals0 vals : List (BitVec 8)}
    {fl lvl0 lvl rsns0 rsns trl0 trl tpos0 tpos qs ftrl hp0 ps0 hp ps hp' ps' : List (BitVec 32)}
    {sc : List (BitVec 64)} {q_start : Nat}
    {target_lvl p q q_idx q_stamp q_idx' q_stamp' : BitVec 64}
    (hok : BacktrackRawOk h0 vals0 fl lvl0 rsns0 trl0 tpos0 qs ftrl hp0 ps0 sc target_lvl)
    (hi : BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q_start target_lvl
      hcur p q q_idx q_stamp vals lvl rsns trl tpos hp ps)
    (hp_lt : p.toNat < h0.trail_end.toNat)
    (hv_lt : (trl[p.toNat]?.getD 0#32).toNat / 2 < h0.cur_vars.toNat)
    (hgt : target_lvl.toNat < (lvl[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hcur1_eq : ∃ hl, hcur1 = h0.set_heap_len hl)
    (hstable1 : h0.stable ≠ 0#64 → q_idx' = h0.q_search_idx ∧ q_stamp' = h0.q_search_stamp)
    (hnstable1 : h0.stable = 0#64 → hcur1.heap_len = h0.heap_len)
    (hhp1 : hp'.length = hp.length) (hps1 : ps'.length = ps.length) :
    BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q_start target_lvl
      hcur1 (p + 1#64) q q_idx' q_stamp'
      ((vals.set (trl[p.toNat]?.getD 0#32).toNat 0#8).set
        ((trl[p.toNat]?.getD 0#32).toNat ^^^ 1) 0#8)
      (lvl.set ((trl[p.toNat]?.getD 0#32).toNat / 2) 0#32)
      (rsns.set ((trl[p.toNat]?.getD 0#32).toNat / 2) 0xFFFFFFFF#32) trl tpos hp' ps' := by
  have hp_add : p.toNat + 1 < 2 ^ 64 := by
    have := hok.trail_end_le; have := hok.cur_vars_le; have := hok.max_vars_lt; omega
  have hp1 : (p + 1#64).toNat = p.toNat + 1 := bv64_add1_toNat hp_add
  have htrl_len : h0.trail_end.toNat ≤ trl0.length := Nat.le_trans hok.trail_end_le hok.trl_len
  have hplen0 : p.toNat < trl0.length := Nat.lt_of_lt_of_le hp_lt htrl_len
  have htp_eq : trl[p.toNat]? = trl0[p.toNat]? := hi.trl_tail p.toNat (Nat.le_refl _) hp_lt
  have hlit_eq : trl[p.toNat]?.getD 0#32 = trl0[p.toNat] := by
    have : trl[p.toNat]?.getD 0#32 = trl0[p.toNat]?.getD 0#32 := by rw [htp_eq]
    rwa [list_getD_eq_getElem hplen0] at this
  have hlit_lt : (trl[p.toNat]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by omega
  have hlit_vals : (trl[p.toNat]?.getD 0#32).toNat < vals.length := by
    rw [hi.vals_len]; exact Nat.lt_of_lt_of_le hlit_lt hok.vals_len
  have hxor_lt : (trl[p.toNat]?.getD 0#32).toNat ^^^ 1 < 2 * h0.cur_vars.toNat :=
    nat_xor1_lt hlit_lt
  have hxor_vals :
      (trl[p.toNat]?.getD 0#32).toNat ^^^ 1 <
        (vals.set (trl[p.toNat]?.getD 0#32).toNat 0#8).length := by
    rw [List.length_set, hi.vals_len]; exact Nat.lt_of_lt_of_le hxor_lt hok.vals_len
  have hv_lvl : (trl[p.toNat]?.getD 0#32).toNat / 2 < lvl.length := by
    rw [hi.lvl_len]; exact Nat.lt_of_lt_of_le hv_lt hok.lvl_len
  have hv_rsns : (trl[p.toNat]?.getD 0#32).toNat / 2 < rsns.length := by
    rw [hi.rsns_len]; exact Nat.lt_of_lt_of_le hv_lt hok.rsns_len
  refine
    { q_start_le := hi.q_start_le
      qp := by rw [hp1]; exact Nat.le_trans hi.qp (Nat.le_succ _)
      p_le := by rw [hp1]; exact hp_lt
      hcur_eq := hcur1_eq
      stable_unch := hstable1
      nstable_hl := hnstable1
      vals_len := by rw [List.length_set, List.length_set, hi.vals_len]
      lvl_len := by rw [List.length_set, hi.lvl_len]
      rsns_len := by rw [List.length_set, hi.rsns_len]
      trl_len := hi.trl_len
      tpos_len := hi.tpos_len
      hp_len := hhp1.trans hi.hp_len
      ps_len := hps1.trans hi.ps_len
      trl_tail := fun i hip hit => hi.trl_tail i (by rw [hp1] at hip; omega) hit
      trl_bd := hi.trl_bd
      lvl_kept := fun u hu hle => by
        have hku := hi.lvl_kept u hu hle
        have hne : (trl[p.toNat]?.getD 0#32).toNat / 2 ≠ u := by
          intro heq; rw [heq, hku] at hgt; omega
        rw [List.getElem?_set_ne hne, hku]
      rsns_kept := fun u hu hle => by
        have hku := hi.lvl_kept u hu hle
        have hru := hi.rsns_kept u hu hle
        have hne : (trl[p.toNat]?.getD 0#32).toNat / 2 ≠ u := by
          intro heq; rw [heq, hku] at hgt; omega
        rw [List.getElem?_set_ne hne, hru]
      lvl_tail := fun u hu hnotin => by
        have hboth := mem_map_div2_take_succ hplen0 (by rw [← hp1]; exact hnotin)
        have hne : (trl[p.toNat]?.getD 0#32).toNat / 2 ≠ u := by
          rw [hlit_eq]; exact Ne.symm hboth.1
        rw [List.getElem?_set_ne hne]
        exact hi.lvl_tail u hu hboth.2
      rsns_tail := fun u hu hnotin => by
        have hboth := mem_map_div2_take_succ hplen0 (by rw [← hp1]; exact hnotin)
        have hne : (trl[p.toNat]?.getD 0#32).toNat / 2 ≠ u := by
          rw [hlit_eq]; exact Ne.symm hboth.1
        rw [List.getElem?_set_ne hne]
        exact hi.rsns_tail u hu hboth.2
      trail_inv := fun inv => ?_ }
  have hst := hi.trail_inv inv
  have hnotin : trl0[p.toNat].toNat / 2 ∉ (trl0.take p.toNat).map (fun l => l.toNat / 2) :=
    trl_nodup_cur_not_mem inv hp_lt htrl_len
  have hveq : (trl[p.toNat]?.getD 0#32).toNat / 2 = trl0[p.toNat].toNat / 2 := by rw [hlit_eq]
  have hlvl_p : lvl[(trl[p.toNat]?.getD 0#32).toNat / 2]? =
      lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]? := by
    rw [hveq]; exact hi.lvl_tail _ (by rw [← hveq]; exact hv_lt) hnotin
  have hl0_gt : target_lvl.toNat < (lvl0[trl0[p.toNat].toNat / 2]?.getD 0#32).toNat := by
    rw [← hveq]; have : lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 =
      lvl[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 := by rw [hlvl_p]
    rw [this]; exact hgt
  have hstep : btLoopKept q_start (p.toNat + 1) target_lvl.toNat lvl0 trl0 =
      btLoopKept q_start p.toNat target_lvl.toNat lvl0 trl0 :=
    btLoopKept_step_false (Nat.le_trans hi.q_start_le hi.qp) hplen0 hl0_gt
  refine
    { q_eq := by rw [hp1, hstep, hst.q_eq]
      trl_kept := fun i hiq => by rw [hp1, hstep]; exact hst.trl_kept i hiq
      vals_loop := fun l hl => by
        rw [hp1]
        by_cases h1 : l = (trl[p.toNat]?.getD 0#32).toNat ^^^ 1
        · rw [h1, List.getElem?_set_self hxor_vals, Option.getD_some]
          have hex : ∃ j < p.toNat + 1, (trl0[j]?.getD 0#32).toNat / 2 =
              ((trl[p.toNat]?.getD 0#32).toNat ^^^ 1) / 2 ∧
              target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
            refine ⟨p.toNat, Nat.lt_succ_self _, ?_, ?_⟩
            · rw [list_getD_eq_getElem hplen0, hlit_eq, nat_xor1_div2]
            · rw [list_getD_eq_getElem hplen0]; exact hl0_gt
          simp [hex]
        · rw [List.getElem?_set_ne (Ne.symm h1)]
          by_cases h2 : l = (trl[p.toNat]?.getD 0#32).toNat
          · rw [h2, List.getElem?_set_self hlit_vals, Option.getD_some]
            have hex : ∃ j < p.toNat + 1, (trl0[j]?.getD 0#32).toNat / 2 =
                (trl[p.toNat]?.getD 0#32).toNat / 2 ∧
                target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
              refine ⟨p.toNat, Nat.lt_succ_self _, ?_, ?_⟩
              · rw [list_getD_eq_getElem hplen0, hlit_eq]
              · rw [list_getD_eq_getElem hplen0]; exact hl0_gt
            simp [hex]
          · rw [List.getElem?_set_ne (Ne.symm h2), hst.vals_loop l hl]
            have hne_div : l / 2 ≠ (trl[p.toNat]?.getD 0#32).toNat / 2 := fun hd => by
              rcases div2_eq_iff.mp hd with hq | hq <;> contradiction
            have hiff : (∃ j < p.toNat + 1, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
                target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) ↔
                (∃ j < p.toNat, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
                target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) := by
              constructor
              · rintro ⟨j, hj, hd, hbad⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
                · exact ⟨j, hj', hd, hbad⟩
                · exfalso; apply hne_div
                  rw [list_getD_eq_getElem hplen0, ← hlit_eq] at hd; exact hd.symm
              · rintro ⟨j, hj, hd, hbad⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hd, hbad⟩
            simp [hiff]
      lvl_loop := fun j hj => by
        rw [hp1] at hj; dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
        · have hne : (trl[p.toNat]?.getD 0#32).toNat / 2 ≠ (trl0[j]?.getD 0#32).toNat / 2 := by
            have hjlen : j < trl0.length := Nat.lt_of_lt_of_le (Nat.lt_trans hj' hp_lt) htrl_len
            rw [hlit_eq, list_getD_eq_getElem hjlen]
            exact Ne.symm (list_nodup_map_get_ne inv.trail_vars_nodup
              (Nat.lt_trans hj' hp_lt) hp_lt (Nat.ne_of_lt hj') hjlen hplen0)
          rw [List.getElem?_set_ne hne]
          exact hst.lvl_loop j hj'
        · rw [list_getD_eq_getElem hplen0, ← hveq, List.getElem?_set_self hv_lvl, Option.getD_some]
          have hngt : ¬(lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
              target_lvl.toNat := by rw [hveq]; omega
          simp [hngt]
      rsns_loop := fun j hj => by
        rw [hp1] at hj; dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
        · have hne : (trl[p.toNat]?.getD 0#32).toNat / 2 ≠ (trl0[j]?.getD 0#32).toNat / 2 := by
            have hjlen : j < trl0.length := Nat.lt_of_lt_of_le (Nat.lt_trans hj' hp_lt) htrl_len
            rw [hlit_eq, list_getD_eq_getElem hjlen]
            exact Ne.symm (list_nodup_map_get_ne inv.trail_vars_nodup
              (Nat.lt_trans hj' hp_lt) hp_lt (Nat.ne_of_lt hj') hjlen hplen0)
          rw [List.getElem?_set_ne hne]
          exact hst.rsns_loop j hj'
        · rw [list_getD_eq_getElem hplen0, ← hveq, List.getElem?_set_self hv_rsns,
            Option.getD_some]
          have hngt : ¬(lvl0[(trl[p.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
              target_lvl.toNat := by rw [hveq]; omega
          simp [hngt]
      tpos_loop := fun i hiq => by rw [hp1, hstep]; exact hst.tpos_loop i hiq }

public theorem btRaw_inv_finish {h0 hcur : FullHdr} {vals0 vals : List (BitVec 8)}
    {fl lvl0 lvl rsns0 rsns trl0 trl tpos0 tpos qs ftrl hp0 ps0 hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {q_start_nat : Nat}
    {target_lvl p q q_idx q_stamp unass' prop' : BitVec 64}
    (hok : BacktrackRawOk h0 vals0 fl lvl0 rsns0 trl0 tpos0 qs ftrl hp0 ps0 sc target_lvl)
    (hlt : target_lvl.toNat < h0.cur_level.toNat)
    (hq_start : (min (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat h0.trail_end.toNat) =
      q_start_nat)
    (hi : BtRawLoopInv h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 q_start_nat target_lvl
      hcur p q q_idx q_stamp vals lvl rsns trl tpos hp ps)
    (hp_eq : p.toNat = h0.trail_end.toNat)
    (hprop : prop'.toNat ≤ q.toNat) :
    BacktrackRawPost h0 vals0 lvl0 rsns0 trl0 tpos0 ftrl hp0 ps0 target_lvl
      hcur.heap_len unass' q_idx q_stamp q prop' vals lvl rsns trl tpos hp ps := by
  have hte_le : q.toNat ≤ h0.trail_end.toNat := by rw [← hp_eq]; exact hi.qp
  have htrl_len : h0.trail_end.toNat ≤ trl0.length := Nat.le_trans hok.trail_end_le hok.trl_len
  have htrl'_len : q.toNat ≤ trl.length := by rw [hi.trl_len]; exact Nat.le_trans hte_le htrl_len
  have hcv_lt : h0.cur_vars.toNat < 2 ^ 31 := Nat.lt_of_le_of_lt hok.cur_vars_le hok.max_vars_lt
  refine ⟨hi.vals_len, hi.lvl_len, hi.rsns_len, hi.trl_len, hi.tpos_len, hi.hp_len, hi.ps_len,
    hte_le, hprop, hi.stable_unch, hi.nstable_hl, hi.trl_bd, hi.lvl_kept, hi.rsns_kept,
    fun inv => ?_⟩
  have hst := hi.trail_inv inv
  have hq_end : btLoopKept q_start_nat p.toNat target_lvl.toNat lvl0 trl0 =
      btKeptList target_lvl.toNat h0.trail_end.toNat lvl0 trl0 ftrl := by
    rw [hp_eq, ← hq_start, btLoopKept_end]
  have hte_eq : q.toNat = (btKeptList target_lvl.toNat h0.trail_end.toNat lvl0 trl0 ftrl).length :=
    hq_end ▸ hst.q_eq
  have htrl_eq : ∀ i < q.toNat, (trl[i]?.getD 0#32).toNat =
      ((btKeptList target_lvl.toNat h0.trail_end.toNat lvl0 trl0 ftrl)[i]?.getD 0#32).toNat := by
    intro i hiq; rw [← hq_end]; exact hst.trl_kept i hiq
  have hvals_eq : ∀ l < 2 * h0.cur_vars.toNat, vals[l]?.getD 0#8 =
      if (lvl0[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then vals0[l]?.getD 0#8 else 0#8 := by
    intro l hl
    rw [hst.vals_loop l hl, hp_eq]
    by_cases hlv : (lvl0[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat
    · have hnex : ¬∃ j < h0.trail_end.toNat, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
          target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
        rintro ⟨j, hj, hd, hbad⟩; rw [hd] at hbad; omega
      simp [hlv, hnex]
    · simp only [hlv, ↓reduceIte]
      rcases inv.vals_domain l hl with hz | h1 | hff
      · rw [hz]; split <;> rfl
      · obtain ⟨j, hj, heq⟩ := (inv.vals_true_iff l hl).mp h1
        have hex : ∃ j < h0.trail_end.toNat, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
            target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
          ⟨j, hj, by rw [heq], by rw [heq]; omega⟩
        simp [hex]
      · obtain ⟨j, hj, heq⟩ := (inv.vals_false_iff l hl).mp hff
        have hex : ∃ j < h0.trail_end.toNat, (trl0[j]?.getD 0#32).toNat / 2 = l / 2 ∧
            target_lvl.toNat < (lvl0[(trl0[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
          ⟨j, hj, by rw [heq, nat_xor1_div2], by rw [heq, nat_xor1_div2]; omega⟩
        simp [hex]
  have hlvl_eq : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      lvl[v]?.getD 0#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ target_lvl.toNat then lvl0[v]?.getD 0#32 else 0#32 := by
    intro i hii; exact hst.lvl_loop i (hp_eq ▸ hii)
  have hrsns_eq : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      rsns[v]?.getD 0xFFFFFFFF#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ target_lvl.toNat then rsns0[v]?.getD 0xFFFFFFFF#32
        else 0xFFFFFFFF#32 := by
    intro i hii; exact hst.rsns_loop i (hp_eq ▸ hii)
  have htp_inv : ∀ i < q.toNat, (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i := by
    intro i hiq
    have h1 := htrl_eq i hiq
    have h2 := hst.tpos_loop i hiq
    rw [hq_end] at h2
    have hveq : (trl[i]?.getD 0#32).toNat / 2 =
        ((btKeptList target_lvl.toNat h0.trail_end.toNat lvl0 trl0 ftrl)[i]?.getD 0#32).toNat / 2 :=
      congrArg (· / 2) h1
    rw [hveq]; exact h2
  have hbt := btKept_preserves_BacktrackTrailInv (h := h0)
    (h' := backtrackRawHdrSet h0 hcur.heap_len unass' q_idx q_stamp q prop' target_lvl)
    inv hlt hcv_lt htrl_len htrl'_len (by cases h0; rfl) (by cases h0; rfl)
    hte_eq htrl_eq hvals_eq hlvl_eq htp_inv
  exact ⟨hbt, hte_eq, htrl_eq, hvals_eq, hlvl_eq, hrsns_eq⟩

/-! ## 6. Frame-Parameterized Callee Adapters (`BtSnap`, `BtSaveCall`, `BtRawCall`) -/

/-- Mutable header + 9 array payloads tracked across `kissat_backtrack*` sub-calls. -/
public structure BtSnap where
  h : FullHdr
  vals : List (BitVec 8)
  ptgt : List (BitVec 8)
  pbst : List (BitVec 8)
  lvl : List (BitVec 32)
  rsns : List (BitVec 32)
  trl : List (BitVec 32)
  tpos : List (BitVec 32)
  hp : List (BitVec 32)
  ps : List (BitVec 32)

/-- Minimal array-length & trail-bound shape shared by canonical and legacy `BacktrackRaw` steps. -/
@[expose] public def BtRawShape (sn sn' : BtSnap) : Prop :=
  sn'.vals.length = sn.vals.length ∧ sn'.ptgt.length = sn.ptgt.length ∧
  sn'.pbst.length = sn.pbst.length ∧ sn'.lvl.length = sn.lvl.length ∧
  sn'.rsns.length = sn.rsns.length ∧ sn'.trl.length = sn.trl.length ∧
  sn'.tpos.length = sn.tpos.length ∧ sn'.hp.length = sn.hp.length ∧
  sn'.ps.length = sn.ps.length ∧
  sn'.h.trail_end.toNat ≤ sn.h.trail_end.toNat ∧
  sn'.h.propagated.toNat ≤ sn'.h.trail_end.toNat

/-- Minimal array-length shape shared by canonical and legacy `SavePhases` steps. -/
@[expose] public def BtSaveShape (sn sn' : BtSnap) : Prop :=
  sn'.vals = sn.vals ∧ sn'.ptgt.length = sn.ptgt.length ∧
  sn'.pbst.length = sn.pbst.length ∧ sn'.lvl = sn.lvl ∧
  sn'.rsns = sn.rsns ∧ sn'.trl = sn.trl ∧
  sn'.tpos = sn.tpos ∧ sn'.hp = sn.hp ∧ sn'.ps = sn.ps

/-- Header equality after `kissat_update_target_and_best_phases`. -/
@[expose] public def BtSaveHdrEq (h h' : FullHdr) : Prop :=
  h' = (h.set_target_assigned h'.target_assigned).set_best_assigned h'.best_assigned

/-- Header equality after `kissat_backtrack_without_updating_phases`. -/
@[expose] public def BtRawHdrEq (target_lvl : BitVec 64) (h h' : FullHdr) : Prop :=
  h' = (((backtrackRawHdrSet h h'.heap_len h'.unassigned h'.q_search_idx h'.q_search_stamp
    h'.trail_end h'.propagated target_lvl).set_target_assigned h'.target_assigned).set_best_assigned
    h'.best_assigned)

/-- Framed `kissat_update_target_and_best_phases` callee interface for
`BacktrackMem p ⋆ (F ⋆ R)`. -/
@[expose] public def BtSaveCall (p : BitVec 64) (fl qs ftrl : List (BitVec 32))
    (sc : List (BitVec 64)) (F : Mem 64 → Prop) (Inv : BtSnap → Prop)
    (SaveR : BtSnap → BtSnap → Prop) (Γ : Env) : Prop :=
  ∀ (sn : BtSnap) (R : Mem 64 → Prop) m Q X,
    SavePhasesOk sn.h sn.vals sn.ptgt sn.pbst →
    Inv sn →
    (BacktrackMem p sn.h sn.vals sn.ptgt sn.pbst fl sn.lvl sn.rsns sn.trl sn.tpos
      qs ftrl sn.hp sn.ps sc ⋆ (F ⋆ R)) m →
    (∀ ta' ba' ptgt' pbst' m',
      let h' := (sn.h.set_target_assigned ta').set_best_assigned ba'
      let sn' : BtSnap := { sn with h := h', ptgt := ptgt', pbst := pbst' }
      BtSaveShape sn sn' →
      SaveR sn sn' →
      Inv sn' →
      (BacktrackMem p h' sn.vals ptgt' pbst' fl sn.lvl sn.rsns sn.trl
        sn.tpos qs ftrl sn.hp sn.ps sc ⋆ (F ⋆ R)) m' →
      Q () m') →
    Γ "kissat_update_target_and_best_phases" [i64] [] (p, ()) m Q X

/-- Framed `kissat_backtrack_without_updating_phases` callee interface for
`BacktrackMem p ⋆ (F ⋆ R)`. -/
@[expose] public def BtRawCall (p : BitVec 64) (fl qs ftrl : List (BitVec 32))
    (sc : List (BitVec 64)) (F : Mem 64 → Prop) (Inv : BtSnap → Prop)
    (RawR : BitVec 64 → BtSnap → BtSnap → Prop) (Γ : Env) : Prop :=
  ∀ (target_lvl : BitVec 64) (sn : BtSnap) (R : Mem 64 → Prop) m Q X,
    BacktrackRawOk sn.h sn.vals fl sn.lvl sn.rsns sn.trl sn.tpos qs ftrl sn.hp sn.ps
      sc target_lvl →
    target_lvl.toNat < sn.h.cur_level.toNat →
    Inv sn →
    (BacktrackMem p sn.h sn.vals sn.ptgt sn.pbst fl sn.lvl sn.rsns sn.trl sn.tpos
      qs ftrl sn.hp sn.ps sc ⋆ (F ⋆ R)) m →
    (∀ ta' ba' hl' unass' qsi' qss' te' prop' (vals' ptgt' pbst' : List (BitVec 8))
        (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) m',
        let h' := ((backtrackRawHdrSet sn.h hl' unass' qsi' qss' te' prop'
          target_lvl).set_target_assigned ta').set_best_assigned ba'
        let sn' : BtSnap :=
          { h := h', vals := vals', ptgt := ptgt', pbst := pbst',
            lvl := lvl', rsns := rsns', trl := trl', tpos := tpos',
            hp := hp', ps := ps' }
        BtRawShape sn sn' →
        RawR target_lvl sn sn' →
        Inv sn' →
        (BacktrackMem p h' vals' ptgt' pbst' fl lvl' rsns' trl' tpos'
          qs ftrl hp' ps' sc ⋆ (F ⋆ R)) m' →
        Q () m') →
    Γ "kissat_backtrack_without_updating_phases" [i64, i64] [] (p, target_lvl, ()) m Q X

/-- Canonical `RawR` instantiation matching `BacktrackRawPost`. -/
@[expose] public def CanonBtRawR (ftrl : List (BitVec 32))
    (target_lvl : BitVec 64) (sn sn' : BtSnap) : Prop :=
  BacktrackRawPost sn.h sn.vals sn.lvl sn.rsns sn.trl sn.tpos ftrl sn.hp sn.ps target_lvl
    sn'.h.heap_len sn'.h.unassigned sn'.h.q_search_idx sn'.h.q_search_stamp
    sn'.h.trail_end sn'.h.propagated sn'.vals sn'.lvl sn'.rsns sn'.trl sn'.tpos sn'.hp sn'.ps

private theorem savePhasesHdrSet_eq_ta_ba (h : FullHdr) :
    savePhasesHdrSet h =
      (h.set_target_assigned (savePhasesHdrSet h).target_assigned).set_best_assigned
        (savePhasesHdrSet h).best_assigned := by
  by_cases h1 : h.probing ≠ 0#64 ∨ h.stable = 0#64
  · simp only [savePhasesHdrSet, h1, ↓reduceIte]; cases h; rfl
  · simp only [savePhasesHdrSet, h1, ↓reduceIte]
    by_cases h2 : h.target_assigned.toNat < (savePhasesAssigned h).toNat <;>
      by_cases h3 : h.best_assigned.toNat < (savePhasesAssigned h).toNat <;>
      simp only [h2, h3, ↓reduceIte, FullHdr.set_target_assigned, FullHdr.set_best_assigned] <;>
      cases h <;> rfl

public theorem btSaveCall_of_spec {Γ : Env} {p : BitVec 64}
    {fl qs ftrl : List (BitVec 32)} {sc : List (BitVec 64)}
    (hSave : Γ.Has "kissat_update_target_and_best_phases" updateTargetAndBestPhasesSpec) :
    BtSaveCall p fl qs ftrl sc Std.ExtHashMap.emp (fun _ => True) (fun _ _ => True) Γ := by
  intro sn R m Q X hok _ hm hPost
  rw [btMem_eq_savePhases] at hm
  refine hSave (p, ()) m Q X ⟨sn.h, sn.vals, sn.ptgt, sn.pbst,
    (btSaveFixed sn.h fl sn.lvl sn.rsns sn.trl sn.tpos qs ftrl sn.hp sn.ps sc ⋆
      (Std.ExtHashMap.emp ⋆ R)),
    hok, hm, fun ptgt' pbst' m' hpt hpb hm' => ?_⟩
  rw [btSaveFixed_congr (FullHdr.cfg_savePhasesHdrSet sn.h).symm, ← btMem_eq_savePhases] at hm'
  have hsp := savePhasesHdrSet_eq_ta_ba sn.h
  rw [hsp] at hm'
  exact hPost (savePhasesHdrSet sn.h).target_assigned (savePhasesHdrSet sn.h).best_assigned
    ptgt' pbst' m' ⟨rfl, hpt.1, hpb.1, rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial trivial hm'

public theorem btRawCall_of_spec {Γ : Env} {p : BitVec 64}
    {fl qs ftrl : List (BitVec 32)} {sc : List (BitVec 64)}
    (hBtRaw :
      Γ.Has "kissat_backtrack_without_updating_phases" backtrackWithoutUpdatingPhasesSpec) :
    BtRawCall p fl qs ftrl sc Std.ExtHashMap.emp (fun _ => True) (CanonBtRawR ftrl) Γ := by
  intro target_lvl sn R m Q X hok hlt _ hm hPost
  rw [btMem_eq_raw] at hm
  refine hBtRaw (p, target_lvl, ()) m Q X ⟨sn.h, sn.vals, fl, sn.lvl, sn.rsns, sn.trl, sn.tpos,
    qs, ftrl, sn.hp, sn.ps, sc,
    (btPhaseFrame sn.h sn.ptgt sn.pbst ⋆ (Std.ExtHashMap.emp ⋆ R)), hok, hm, ?_⟩
  have hc : ¬sn.h.cur_level.toNat ≤ target_lvl.toNat := Nat.not_le_of_lt hlt
  simp only [hc, ↓reduceIte]
  intro hl' unass' qsi' qss' te' prop' vals' lvl' rsns' trl' tpos' hp' ps' m' hpost hm'
  let h' := backtrackRawHdrSet sn.h hl' unass' qsi' qss' te' prop' target_lvl
  have hkeq : ((h'.set_target_assigned sn.h.target_assigned).set_best_assigned
      sn.h.best_assigned) = h' := by
    dsimp only [h']; cases sn.h; rfl
  rw [btPhaseFrame_congr (FullHdr.cfg_backtrackRawHdrSet sn.h _ _ _ _ _ _ _).symm,
    ← btMem_eq_raw] at hm'
  change (BacktrackMem p h' vals' sn.ptgt sn.pbst fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc ⋆
    (Std.ExtHashMap.emp ⋆ R)) m' at hm'
  rw [← hkeq] at hm'
  have hfields : ((((h'.set_target_assigned sn.h.target_assigned).set_best_assigned
      sn.h.best_assigned).heap_len = hl') ∧
      (((h'.set_target_assigned sn.h.target_assigned).set_best_assigned
        sn.h.best_assigned).unassigned = unass') ∧
      (((h'.set_target_assigned sn.h.target_assigned).set_best_assigned
        sn.h.best_assigned).q_search_idx = qsi') ∧
      (((h'.set_target_assigned sn.h.target_assigned).set_best_assigned
        sn.h.best_assigned).q_search_stamp = qss') ∧
      (((h'.set_target_assigned sn.h.target_assigned).set_best_assigned
        sn.h.best_assigned).trail_end = te') ∧
      (((h'.set_target_assigned sn.h.target_assigned).set_best_assigned
        sn.h.best_assigned).propagated = prop')) := by
    dsimp only [h']; cases sn.h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine hPost sn.h.target_assigned sn.h.best_assigned hl' unass' qsi' qss' te' prop'
    vals' sn.ptgt sn.pbst lvl' rsns' trl' tpos' hp' ps' m' ?_ ?_ trivial hm'
  · refine ⟨hpost.1, rfl, rfl, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1,
      hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1, ?_, ?_⟩
    · rw [hfields.2.2.2.2.1]; exact hpost.2.2.2.2.2.2.2.1
    · rw [hfields.2.2.2.2.1, hfields.2.2.2.2.2]; exact hpost.2.2.2.2.2.2.2.2.1
  · dsimp only [CanonBtRawR]
    rw [hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
      hfields.2.2.2.2.1, hfields.2.2.2.2.2]
    exact hpost

/-- Trace of framed steps returned by `kissat_backtrack_after_conflict_wp_framed` when
`¬sn0.h.cur_level.toNat ≤ target_lvl.toNat`. -/
public inductive BtAcTrace (SaveR : BtSnap → BtSnap → Prop)
    (RawR : BitVec 64 → BtSnap → BtSnap → Prop) (target_lvl : BitVec 64)
    (sn0 sn' : BtSnap) : Prop where
  | onePass {sn1 sn3 : BtSnap} :
      BtSaveShape sn0 sn1 → SaveR sn0 sn1 → BtSaveHdrEq sn0.h sn1.h →
      (let sn2 := { sn1 with h := sn1.h.set_probing 1#64 }
       BtRawShape sn2 sn3 ∧ RawR target_lvl sn2 sn3 ∧ BtRawHdrEq target_lvl sn2.h sn3.h ∧
       sn' = { sn3 with h := sn3.h.set_probing sn0.h.probing }) →
      BtAcTrace SaveR RawR target_lvl sn0 sn'
  | oneStep {sn1r : BtSnap} :
      sn0.h.probing = 0#64 → sn0.h.stable ≠ 0#64 →
      sn0.h.cur_level - 1#64 = target_lvl →
      (let sn1p := { sn0 with h := sn0.h.set_probing 1#64 }
       BtRawShape sn1p sn1r ∧ RawR (sn0.h.cur_level - 1#64) sn1p sn1r ∧
       BtRawHdrEq (sn0.h.cur_level - 1#64) sn1p.h sn1r.h ∧
       let sn2p := { sn1r with h := sn1r.h.set_probing 0#64 }
       BtSaveShape sn2p sn' ∧ SaveR sn2p sn' ∧ BtSaveHdrEq sn2p.h sn'.h) →
      BtAcTrace SaveR RawR target_lvl sn0 sn'
  | twoStep {sn1r sn3s sn5r : BtSnap} :
      sn0.h.probing = 0#64 → sn0.h.stable ≠ 0#64 →
      target_lvl.toNat < (sn0.h.cur_level - 1#64).toNat →
      (let sn1p := { sn0 with h := sn0.h.set_probing 1#64 }
       BtRawShape sn1p sn1r ∧ RawR (sn0.h.cur_level - 1#64) sn1p sn1r ∧
       BtRawHdrEq (sn0.h.cur_level - 1#64) sn1p.h sn1r.h ∧
       let sn2p := { sn1r with h := sn1r.h.set_probing 0#64 }
       BtSaveShape sn2p sn3s ∧ SaveR sn2p sn3s ∧ BtSaveHdrEq sn2p.h sn3s.h ∧
       let sn4p := { sn3s with h := sn3s.h.set_probing 1#64 }
       BtRawShape sn4p sn5r ∧ RawR target_lvl sn4p sn5r ∧
       BtRawHdrEq target_lvl sn4p.h sn5r.h ∧
       sn' = { sn5r with h := sn5r.h.set_probing 0#64 }) →
      BtAcTrace SaveR RawR target_lvl sn0 sn'

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
