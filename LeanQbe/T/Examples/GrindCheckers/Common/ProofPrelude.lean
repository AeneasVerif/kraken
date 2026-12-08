/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public import LeanQbe.T.Logic.FrameCalcExt.StateLens
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.LimbGrind
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit

/-!
# `GrindCheckers.Common.ProofPrelude`: Unified FrameCalc V2 + `C0Grind` + `StateLens` Prelude

Single import for `GrindCheckers` WP proof modules, bundling `FrameCalc`, `Std.C0`, `C0Stepper`,
`Std.{Index64, BytesU32, SliceCarve}`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp, StateLens}`,
`C0Grind` (`c0_grind`, `c0_bv_bit_grind`, `c0_bv_pack`), `LimbGrind`, and shared
`GrindCheckers.Common` helpers (`ProofKit`, `wp_join_tup`, `fjoin_tup`).

Recommended header for ported/new `GrindCheckers` proof modules:
```lean
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind LeanQbe.T.LimbGrind
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
```
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Common

open Std.ExtHashMap LeanQbe.T

public section

/-- Two-arm `wp_join` specialized to tuple-packed continuations `Tup Cont [ts]`. -/
theorem gc_wp_join_tup {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Val ts → Expr Val Cont rs) (entry : Tup Cont [ts] → Expr Val Cont rs)
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (xs : Tup Val ts) (m : Mem 64), P xs m → wp Γ Q X (body xs) m)
    (hentry : ∀ (Js : Tup Cont [ts]),
      (∀ (xs : Tup Val ts) (m : Mem 64), P xs m → Js.fst xs m) →
      wp Γ Q X (entry Js) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  LeanQbe.T.wp_join body (fun J => entry (J, ())) P hbody (fun J h => hentry (J, ()) h)

/-- One-line tactic applying `gc_wp_join_tup` with postcondition predicate `p`. -/
macro "fjoin_tup " p:term : tactic =>
  `(tactic| refine LeanQbe.T.Examples.GrindCheckers.Common.gc_wp_join_tup _ _ $p ?_ ?_)

theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem bv64_and_mask_le (x m : BitVec 64) : (x &&& m).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

theorem bv64_and_le (x m : BitVec 64) : (x &&& m).toNat ≤ m.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

theorem toNat_mod8_of_and7 (x : BitVec 64) (h : x &&& 7#64 = 0#64) : x.toNat % 8 = 0 := by
  have h1 : (x &&& 7#64).toNat = 0 := congrArg BitVec.toNat h
  rw [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 3)] at h1
  exact h1

theorem toNat_mod4_of_and3 (x : BitVec 64) (h : x &&& 3#64 = 0#64) : x.toNat % 4 = 0 := by
  have h1 : (x &&& 3#64).toNat = 0 := congrArg BitVec.toNat h
  rw [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 2)] at h1
  exact h1

end

end LeanQbe.T.Examples.GrindCheckers.Common
