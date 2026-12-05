/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Dependencies & Shared `ArrSet` / `FullHdr` Helpers for `Proofs.Compact` (`Proofs.Compact.Deps`)

`Compact-A` (`kissat_compact_variables`, `kissat_compact_queue_sift`, `kissat_compact_queue`,
`kissat_compact_heap_sift`, `kissat_compact_heap`) has `0` external callees (`deps := []`).
Provides shared `CompactVars` / `CompactQueue` / `CompactHeap` header-updater and `ArrSet` helpers
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact

/-! ## 1. Canonical Upstream Dependency Table (`Compact-A`: `0` External Callees) -/

/-- Canonical upstream dependency table for `Compact-A` (`[]`: only intra-`Compact-A` sifts). -/
@[expose] public def deps : List SpecEntry := []

/-! ## 2. `CompactVars` `ArrSet` Splitting & `FullHdr` Framing Helpers -/

public theorem arrLensOk_of_compactVarsUpdHdr {h : FullHdr}
    {ncv tgt_asg bst_asg n_unass qsi' : BitVec 64}
    {vs' : ArrVals} (hncv : ncv.toNat ≤ h.max_vars.toNat)
    (hl : ArrLensOk h compactVarsArrs vs') :
    ArrLensOk (compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi') compactVarsArrs vs' := by
  intro a ha
  have hcmp := compactVarsUpdHdr_compat (tgt_asg := tgt_asg) (bst_asg := bst_asg)
    (n_unass := n_unass) (qsi' := qsi') hncv
  rw [hcmp.expectedArrLen_eq a]
  exact hl a ha

public theorem compactVars_arrSet_eq {h : FullHdr} {vs : ArrVals} :
    ArrSet h compactVarsArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
       array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
       array (t := i32) h.frame_trail vs.frame_trail ⋆
       array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i8) h.phases vs.phases ⋆
       array (t := i8) h.phases_target vs.phases_target ⋆
       array (t := i8) h.phases_best vs.phases_best ⋆
       array (t := i8) h.walk_best vs.walk_best ⋆ array64 h.score vs.score ⋆
       array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.q_prev vs.q_prev ⋆
       array (t := i32) h.q_next vs.q_next ⋆ array (t := i32) h.pos vs.pos ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i32) h.work_stk2 vs.work_stk2 ⋆
       array (t := i32) h.glue_used vs.glue_used) := by
  simp only [compactVarsArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem compactVarsUpdHdr_eq_shrink {h : FullHdr}
    {ncv tgt_asg bst_asg n_unass qsi' : BitVec 64}
    (hlt : ncv.toNat < h.d.mv.toNat) :
    compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi' =
      { h with
        d := { h.d with mv := ncv }
        bva_cap := h.max_vars - ncv
        trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
        propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
        unflushed := 0#64
        confl_ref := 0xFFFFFFFF#64
        confl_type := 0#64
        q_search_idx := qsi'
        target_assigned := tgt_asg
        best_assigned := bst_asg
        cur_vars := ncv
        unassigned := n_unass } := by
  unfold compactVarsUpdHdr
  dsimp only
  rw [ite_eq_left hlt]

public theorem compactVarsUpdHdr_eq_keep {h : FullHdr}
    {ncv tgt_asg bst_asg n_unass qsi' : BitVec 64}
    (hge : ¬ ncv.toNat < h.d.mv.toNat) :
    compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi' =
      { h with
        trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
        propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
        unflushed := 0#64
        confl_ref := 0xFFFFFFFF#64
        confl_type := 0#64
        q_search_idx := qsi'
        target_assigned := tgt_asg
        best_assigned := bst_asg
        cur_vars := ncv
        unassigned := n_unass } := by
  unfold compactVarsUpdHdr
  dsimp only
  rw [ite_eq_right hge]

public theorem compactQueueUpdHdr_zero (h : FullHdr) :
    compactQueueUpdHdr h 0xFFFFFFFF#64 0xFFFFFFFF#64 0xFFFFFFFF#64 0#64 0#64 =
      ((((h.set_q_first 0xFFFFFFFF#64).set_q_last 0xFFFFFFFF#64).set_q_search_idx
        0xFFFFFFFF#64).set_q_search_stamp 0#64).set_q_cur_stamp 0#64 := by
  cases h; rfl

end LeanQbe.T.Examples.Kissat.Proofs.Compact
