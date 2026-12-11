module

import LeanQbe.T.Logic.Mem
public meta import LeanQbe.T.Logic.FrameCalc.Std.BytesTactics

/-!
# `framecalc` Standard Module: `Bytes` Procedure Registration (`FrameCalc.Std.BytesSyntax`)

Thin `@[frameproc]` / `@[frametproc]` registration entrypoints delegating to
`LeanQbe.T.Logic.FrameCalc.Std.BytesTactics` (imported via `public meta import`).
-/

set_option autoImplicit false

meta section

namespace FC.Bytes

@[frameproc LeanQbe.T.bytes] public def bytesSlice : FC.FrameProc := bytesSliceImpl
@[frametproc LeanQbe.T.bytes] public def bytesMerge : FC.TargetProc := bytesMergeImpl

end FC.Bytes

end
