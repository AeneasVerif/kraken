/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base

/-!
# Specification of `kissat_forward_dense_roundtrip` (`Spec.Forward.kissat_forward_dense_roundtrip`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `7`-array specification of `kissat_forward_dense_roundtrip(h)`: flushes large
watches, sweeps and sorts binary clauses, and rebuilds binary watches in both sparse (`Walk`) and
dense (`Probe`) modes, modifying only `oom`, `wlen`, `wusable`, `num_binary`, and
`(lit_mark, watch_vec, watch_stk, wsort, scratch_buf)` (`values` and `level` read-only). -/
@[expose] def forwardDenseRoundtripSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (lm : List (BitVec 8))
      (wvec wstk wsort scr : List (BitVec 32)) (R : Mem 64 → Prop),
      DenseRoundtripOk h vals lvl lm wvec wstk wsort scr ∧
      LitMarksClear h.max_vars.toNat lm ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (oom' wlen' wusable' nb' : BitVec 64) (lm' : List (BitVec 8))
        (wvec' wstk' wsort' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := (((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_num_binary nb'
        DenseRoundtripOk h' vals lvl lm' wvec' wstk' wsort' scr' →
        LitMarksClear h.max_vars.toNat lm' →
        ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = []) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
          array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q () m'

theorem forwardDenseRoundtripSpec_xfree : Spec.XFree forwardDenseRoundtripSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
