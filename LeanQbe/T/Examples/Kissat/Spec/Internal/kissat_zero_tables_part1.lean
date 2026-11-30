/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_zero_tables_part1` (`Spec.Internal.kissat_zero_tables_part1`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `FullHdr` contract for `kissat_zero_tables_part1(h)`. -/
@[expose] def kissatZeroTables1Spec : Spec [i64] [] := fun (hp, ()) m Q _ =>
  ∃ (h : FullHdr) (vals wvals lmrk : List (BitVec 8))
    (wvec repr tmk trc wstk mstk gu ll : List (BitVec 32)) (R : Mem 64 → Prop),
    let mx := h.max_vars.toNat
    let mdepth := h.min_depth.toNat
    let wcap := h.wcap.toNat
    mx < 2 * dimacsBound ∧ mdepth ≤ 1000 ∧ wcap < 2 * dimacsBound ∧
    vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
    wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ tmk.length = 2 * mx ∧ trc.length = 2 * mx ∧
    wstk.length = wcap ∧ mstk.length = 2 * mdepth ∧ gu.length = 64 ∧ ll.length = 16 ∧
    (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.walk_vals wvals ⋆
      array (t := i8) h.lit_mark lmrk ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.repr repr ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.tarjan_reach trc ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.min_stk mstk ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) h.last_learned ll ⋆ R) m ∧
    ∀ m',
      let wstk' := if 0 < wcap then wstk.set 0 0#32 else wstk
      (Eq (h.At hp) ⋆ array (t := i8) h.values (List.replicate (2 * mx) 0#8) ⋆
        array (t := i8) h.walk_vals (List.replicate (2 * mx) 0#8) ⋆
        array (t := i8) h.lit_mark (List.replicate (2 * mx) 0#8) ⋆
        array (t := i32) h.watch_vec (List.replicate (4 * mx) 0#32) ⋆
        array (t := i32) h.repr ((List.range (2 * mx)).map (BitVec.ofNat 32)) ⋆
        array (t := i32) h.tarjan_mark (List.replicate (2 * mx) 0#32) ⋆
        array (t := i32) h.tarjan_reach (List.replicate (2 * mx) 0#32) ⋆
        array (t := i32) h.watch_stk wstk' ⋆
        array (t := i32) h.min_stk (List.replicate (2 * mdepth) 0#32) ⋆
        array (t := i32) h.glue_used (List.replicate 64 0#32) ⋆
        array (t := i32) h.last_learned (List.replicate 16 0xFFFFFFFF#32) ⋆ R) m' →
      Q () m'

theorem kissatZeroTables1Spec_xfree : Spec.XFree kissatZeroTables1Spec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Internal
