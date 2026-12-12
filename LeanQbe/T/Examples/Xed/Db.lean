/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Db.Types
public import LeanQbe.T.Examples.Xed.Db.Lower
public import LeanQbe.T.Examples.Xed.Db.Semantics
public import LeanQbe.T.Examples.Xed.Db.Bridge
public import LeanQbe.T.Examples.Xed.Db.NormSlice

/-!
# Intel XED `v2026.08.23` Lowered Database & Semantics Barrel (`Db.lean`)

Upward-only barrel module publicly re-exporting all D1 lowered XED database
types, post-parse lowering, declarative decoding semantics (`XedDb.Decodes`,
`decodes_deterministic`, `decodes_append_tail`), and `NormSlice` reflection.
-/
