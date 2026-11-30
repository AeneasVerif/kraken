/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.Base

/-!
# Specification of `kissat_lucky_order` (`Spec.Lucky.kissat_lucky_order`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lucky

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `3`-array specification of `kissat_lucky_order(h)`: collects up to
`h.cur_vars` variable indices into `tarjan_reach` (replaying any `extend_stk` permutation and
compaction blocks using `tarjan_mark` as scratch), leaving `FullHdr` and `extend_stk` untouched. -/
@[expose] def luckyOrderSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ord tmk ext : List (BitVec 32)) (R : Mem 64 → Prop),
      LuckyOrderOk h ord tmk ext ∧
      (LuckyOrderMem hp h ord tmk ext ⋆ R) m ∧
      ∀ (n : BitVec 64) (ord' tmk' : List (BitVec 32)) (m' : Mem 64),
        ord'.length = ord.length →
        tmk'.length = tmk.length →
        n.toNat ≤ h.cur_vars.toNat →
        (LuckyOrderMem hp h ord' tmk' ext ⋆ R) m' →
        Q (n, ()) m'

theorem luckyOrderSpec_xfree : Spec.XFree luckyOrderSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Lucky
