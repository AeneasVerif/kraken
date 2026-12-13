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

/-- Close straight-line / branch-guarded early-return `wp` goals using `FrameCalc.C0Stepper`
(`sym => fsteps_nogrp`), replacing legacy `C0HeadStep` `c0_hstraight`/`c0_hsplit` chains. -/
macro "det_early_ret_wp" : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp
    all_goals tactic => first | assumption | exact ⟨rfl, rfl⟩ | omega | decide))

/-- Close a single straight-line `wp` branch via `FrameCalc.C0Stepper` (`sym => fsteps_nogrp`)
applying `h` to every terminal return subgoal. -/
macro "det_early_ret_wp" " using " h:term : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp
    all_goals tactic => first | exact $h | omega | decide))

end

end LeanQbe.T.Det.BoundaryKit
