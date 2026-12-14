/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.BoundaryKit
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `FrameCalc.C0Stepper`-Based Early-Return WP Automation (`LeanQbe.T.Det.BoundaryTactics`)

Split from `LeanQbe.T.Det.BoundaryKit` so `BoundaryKit`'s public import closure remains free of
`FrameCalc` and `C0Stepper`. Import privately (`import LeanQbe.T.Det.BoundaryTactics`) in boundary
proof modules that invoke `det_early_ret_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Det.BoundaryKit

public section

/-- Early-return `wp` recipe via `FrameCalc.C0Stepper` (`sym => fsteps_nogrp`). -/
fc_recipe! detEarlyRetWpR := "
  sym =>
    fsteps_nogrp
    all_goals ftactic => first | assumption | exact ⟨rfl, rfl⟩ | omega | decide"
/-- Early-return `wp` recipe applying `h` to every terminal return subgoal. -/
fc_recipe! detEarlyRetWpUsingR (h) := "
  sym =>
    fsteps_nogrp
    all_goals ftactic => first | exact $h | omega | decide"
macro "det_early_ret_wp" : tactic => `(tactic| frecipe detEarlyRetWpR)
macro "det_early_ret_wp" " using " h:fcRecipeArg : tactic =>
  `(tactic| frecipe detEarlyRetWpUsingR $h)

end

end LeanQbe.T.Det.BoundaryKit
