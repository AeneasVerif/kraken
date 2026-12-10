module

public import LeanQbe.T.Logic.FrameCalc.Std.Addr
public meta import LeanQbe.T.Logic.FrameCalc.Std.Addr
public import LeanQbe.T.Logic.FrameCalc.Std.List
public meta import LeanQbe.T.Logic.FrameCalc.Std.List
public import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public meta import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.FrameCalc.Std.RecordSupport
public import Kraken.SeparationMem
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
public import LeanQbe.T.Logic.FrameCalc.Std.BytesSyntax
public meta import LeanQbe.T.Logic.FrameCalc.Std.BytesTactics

/-!
# `framecalc` standard module: `Bytes`

Public re-export facade for pure byte-slice theorems (`BytesLemmas`), `@[frameproc]` /
`@[frametproc]` registrations (`BytesSyntax`), and `FC.Bytes.*` meta helpers (`BytesTactics`,
imported via `public meta import` so non-`meta` proof modules do not deserialize compiled IR).
-/
