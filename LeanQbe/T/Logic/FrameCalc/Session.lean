module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public meta import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public import LeanQbe.T.Logic.FrameCalc.AC
public meta import LeanQbe.T.Logic.FrameCalc.AC
public import LeanQbe.T.Logic.FrameCalc.Steps
public meta import LeanQbe.T.Logic.FrameCalc.Steps
public import LeanQbe.T.Logic.FrameCalc.Registry
public meta import LeanQbe.T.Logic.FrameCalc.Registry
public import LeanQbe.T.Logic.FrameCalc.FastProp
public meta import LeanQbe.T.Logic.FrameCalc.FastProp
public meta import LeanQbe.T.Logic.FrameCalc.SessionTactics

/-!
# `framecalc` session monad, E-graph and solver queries

Public re-export facade for `FC.GrindContextM`, `FrameState`, `Config`, `Binder`, `Search`,
`dischargeRuleHyps`, `closePures`, `checkStandIns`, `exit`, and `isHeapFact`.

The `meta` implementation lives in `LeanQbe.T.Logic.FrameCalc.SessionTactics` (imported via
`public meta import`) so non-`meta` proof modules importing `FrameCalc` do not deserialize
`SessionTactics`'s compiled IR (`Lean.IR.declMapExt`).
-/
