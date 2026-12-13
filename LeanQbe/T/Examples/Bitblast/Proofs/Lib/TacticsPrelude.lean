/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public import LeanQbe.T.Logic.TailrecLoop
public import LeanQbe.T.Logic.ControlComb
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.C0Switch
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import LeanQbe.T.Logic.TailrecLoop
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Switch

/-!
# Bitblast FrameCalc Tactic Prelude (`Proofs.Lib.TacticsPrelude`)

Private-import tactic stack for `Bitblast/Proofs/*` proof bodies activating `FrameCalc`, `Std.C0`,
`C0Stepper` (`fsteps`, `fsteps_nogrp`, `fcall`, `fcall!`), `WnfTactics` (`wnf`, `wnf_omega`),
`FrameCalcExt.{SubExpr, LoopTactic, ListSimp}`, `TailrecLoop`, `ControlComb`, `C0Grind`, and
`C0Switch` while keeping `Proofs.Lib.ProofPrelude`'s public import closure lightweight.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open LeanQbe.T

public theorem dep_cons {Γ : Env} {nm : Sym} {as bs : List Ty} {sp : Spec as bs}
    {es : List SpecEntry} (h : Γ.Sat (⟨nm, as, bs, sp, true⟩ :: es)) (hx : sp.XFree) :
    Γ.Has nm sp ∧ Γ.Sat es :=
  ⟨Env.Sat.has h List.mem_cons_self hx, fun x hx' => h x (.tail _ hx')⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
