/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_zero_tables_part2` (`Spec.Internal.kissat_zero_tables_part2`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `FullHdr` contract for `kissat_zero_tables_part2(h)`. -/
@[expose] def kissatZeroTables2Spec : Spec [i64] [] := fun (hp, ()) m Q _ =>
  ∃ (h : FullHdr) (mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
    (sc sig : List (BitVec 64)) (R : Mem 64 → Prop),
    let mx := h.max_vars.toNat
    mx < 2 * dimacsBound ∧
    mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧
    wbst.length = mx ∧ fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧
    hpa.length = mx ∧ pos.length = mx ∧ qp.length = mx ∧ qn.length = mx ∧
    qs.length = mx ∧ ftrl.length = mx + 1 ∧ fdec.length = mx + 1 ∧
    sc.length = mx ∧ sig.length = mx ∧
    (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk ⋆ array (t := i8) h.phases ph ⋆
      array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst ⋆
      array (t := i8) h.walk_best wbst ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.heap hpa ⋆ array (t := i32) h.pos pos ⋆
      array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
      array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.frame_trail ftrl ⋆
      array (t := i32) h.frame_dec fdec ⋆ array64 h.score sc ⋆
      array64 h.sim_sig sig ⋆ R) m ∧
    ∀ m',
      (Eq (h.At hp) ⋆ array (t := i8) h.mark (List.replicate mx 0#8) ⋆
        array (t := i8) h.phases (List.replicate mx 0#8) ⋆
        array (t := i8) h.phases_target (List.replicate mx 0#8) ⋆
        array (t := i8) h.phases_best (List.replicate mx 0#8) ⋆
        array (t := i8) h.walk_best (List.replicate mx 1#8) ⋆
        array (t := i32) h.flags (List.replicate mx 0#32) ⋆
        array (t := i32) h.level (List.replicate mx 0#32) ⋆
        array (t := i32) h.reason (List.replicate mx 0xFFFFFFFF#32) ⋆
        array (t := i32) h.heap (List.replicate mx 0#32) ⋆
        array (t := i32) h.pos (List.replicate mx 0xFFFFFFFF#32) ⋆
        array (t := i32) h.q_prev (List.replicate mx 0xFFFFFFFF#32) ⋆
        array (t := i32) h.q_next (List.replicate mx 0xFFFFFFFF#32) ⋆
        array (t := i32) h.q_stamp (List.replicate mx 0#32) ⋆
        array (t := i32) h.frame_trail (List.replicate (mx + 1) 0#32) ⋆
        array (t := i32) h.frame_dec (List.replicate (mx + 1) 0xFFFFFFFF#32) ⋆
        array64 h.score (List.replicate mx 0#64) ⋆
        array64 h.sim_sig (List.replicate mx 0#64) ⋆ R) m' → Q () m'

theorem kissatZeroTables2Spec_xfree : Spec.XFree kissatZeroTables2Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Internal
