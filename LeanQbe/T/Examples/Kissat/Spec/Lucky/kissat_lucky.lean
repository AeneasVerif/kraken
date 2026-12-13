/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.Base

/-!
# Specification of `kissat_lucky` (`Spec.Lucky.kissat_lucky`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lucky

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed, `37` arrays + `M6HdrExt`) specification of top-level
`kissat_lucky(h)`: full lucky-assignment pass from any entry decision level (clears
`probing = 0#64`; `0`/`2`: level-`0` `LuckySparseInv`, `10`: extend-ready, `20`: `F0.Unsat`),
framing `min_stk`, `walk_vals`, `sim_sig`, and `glue_used`. -/
@[expose] def luckySpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      LuckySparseInv F0 hp h ext vs ∧
      (LuckyMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LuckyPost F0 hp h h' ext' vs' r →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem luckySpec_xfree : Spec.XFree luckySpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Lucky
