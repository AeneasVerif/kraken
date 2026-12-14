module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.BitVec
public import LeanQbe.T.Logic.C0GrindLemmas
public import LeanQbe.T.Logic.C0GrindSyntax
public import LeanQbe.T.Logic.LimbGrind
public import LeanQbe.T.Logic.LimbGrindSyntax

/-!
# `C0Grind`: Spatial-Pruning `grind` & Pure-Kernel Bitfield Automation for C0 WP Proofs

Public re-export facade for pure `List.getD` / `BitVec` `grind` bridges and bit-projection
theorems (`C0GrindLemmas`) and tactic syntax/entrypoints (`C0GrindSyntax`, delegating to
`C0GrindTactics` via `public meta import` so non-`meta` proof closures do not deserialize IR).
-/
