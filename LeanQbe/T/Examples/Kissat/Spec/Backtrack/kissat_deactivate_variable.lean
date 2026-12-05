/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_deactivate_variable` (`Spec.Backtrack.kissat_deactivate_variable`)

Small-footprint contract for `kissat_deactivate_variable(h, v, flag)` (`0` `Proof.*` imports,
`0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Spatial footprint of `kissat_deactivate_variable(h, v, flag)`. -/
@[expose] def deactivateMem (p : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
  array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.heap hp ⋆
  array (t := i32) h.pos ps ⋆ array64 h.score sc

/-- Small-footprint contract for `kissat_deactivate_variable(h, v, flag)`:
no-op when `h.cur_vars ≤ v`, otherwise updates flags, unassigned count, VMTF queue links, and
VSIDS heap arrays while preserving array lengths and `FullHdr.cfg`. -/
@[expose] def kissatDeactivateVariableSpec : Spec [i64, i32, i32] [] :=
  fun (p, v, _flag, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl qp qn qs hp ps : List (BitVec 32))
      (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧
      2 * h.cur_vars.toNat ≤ vals.length ∧
      h.cur_vars.toNat ≤ fl.length ∧ h.cur_vars.toNat ≤ qp.length ∧
      h.cur_vars.toNat ≤ qn.length ∧ h.cur_vars.toNat ≤ qs.length ∧
      h.cur_vars.toNat ≤ hp.length ∧ h.cur_vars.toNat ≤ ps.length ∧
      h.cur_vars.toNat ≤ sc.length ∧
      (deactivateMem p h vals fl qp qn qs hp ps sc ⋆ R) m ∧
      if h.cur_vars.toNat ≤ v.toNat then
        Q () m
      else
        ∀ unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m',
          let h' :=
            (((((h.set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
              qss').set_q_first qf').set_q_last ql').set_heap_len hl'
          fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
          hp'.length = hp.length → ps'.length = ps.length →
          (deactivateMem p h' vals fl' qp' qn' qs hp' ps' sc ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Backtrack
