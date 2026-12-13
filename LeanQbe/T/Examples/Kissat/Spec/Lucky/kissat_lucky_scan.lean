/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.Base

/-!
# Specification of `kissat_lucky_scan` (`Spec.Lucky.kissat_lucky_scan`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lucky

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed, `37` arrays + `M6HdrExt`) specification of
`kissat_lucky_scan(h, pos_mode, fwd)`: single lucky-assignment trial scan from level `0`
(`0`/`2`: inconclusive at level `0`, `10`: candidate model ready for extend, `20`: `F0.Unsat`),
framing `min_stk`, `walk_vals`, `sim_sig`, and `glue_used`. -/
@[expose] def luckyScanSpec : Spec [i64, .bool, .bool] [i64] :=
  fun (hp, _pos_mode, _fwd, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      LuckySparseInv F0 hp h ext vs ∧
      h.cur_level = 0#64 ∧
      (LuckyMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LuckyScanPost F0 hp h h' ext' vs' r →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem luckyScanSpec_xfree : Spec.XFree luckyScanSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Lucky
