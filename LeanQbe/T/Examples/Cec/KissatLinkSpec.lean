/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Parse
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Spec.Reduce
public import LeanQbe.T.Examples.Kissat.Spec.Deduce
public import LeanQbe.T.Examples.Kissat.Spec.Minimize
public import LeanQbe.T.Examples.Kissat.Spec.Learn
public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Spec.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Restart
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Spec.Transitive
public import LeanQbe.T.Examples.Kissat.Spec.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Forward
public import LeanQbe.T.Examples.Kissat.Spec.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Spec.Reorder
public import LeanQbe.T.Examples.Kissat.Spec.Probe
public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Spec.Search

/-!
# Proof-Free Kissat `454`-Function Spec Table & Host Environment (`Cec.KissatLinkSpec`)

Constructs `kissatFullSpecs` and `kissatFullEnv` directly from `Kissat.Spec.*` (`0` `Proofs.*`
imports), definitionally equal (`rfl`) to `Kissat.Proofs.Full.{fullSpecs, fullEnv}`. Allows
`Cec.KissatLink` to privately `import Kissat.Proofs.Full` instead of `public import`ing it.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.KissatLink

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

/-- Specifications for the `11` pre-`PropSearch` leaf subsystems (with full `Internal` init). -/
@[expose] def kissatPrePropLeafSpecs : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Dimacs.specs ++ Spec.Limits.specs ++ Spec.Arena.specs ++
    Spec.Watch.specs ++ Spec.Heap.specs ++ Spec.Backtrack.specs ++ Spec.Clause.specs ++
    Spec.Tiers.specs ++ Spec.Bump.specs ++ Spec.Internal.fullSpecs

/-- Specifications for the `28` post-`PropSearch` leaf subsystems (with full `14`-row `Kitten`). -/
@[expose] def kissatPostPropLeafSpecs : List SpecEntry :=
  Spec.Parse.specs ++ Spec.Collect.specs ++ Spec.Compact.specs ++ Spec.Reduce.specs ++
    Spec.Deduce.specs ++ Spec.Minimize.specs ++ Spec.Learn.specs ++ Spec.Analyze.specs ++
    Spec.Decide.specs ++ Spec.Restart.specs ++ Spec.Extend.specs ++ Spec.Lucky.specs ++
    Spec.Vivify.specs ++ Spec.Backbone.specs ++ Spec.Transitive.specs ++ Spec.Substitute.specs ++
    Spec.Dense.specs ++ Spec.Congruence.specs ++ Spec.Kitten.allSpecs ++ Spec.Sweep.specs ++
    Spec.Forward.specs ++ Spec.Gates.specs ++ Spec.Definition.specs ++ Spec.Eliminate.specs ++
    Spec.Factor.specs ++ Spec.Reorder.specs ++ Spec.Probe.specs ++ Spec.Walk.specs

/-- Combined specification table for all `449` non-`Search` functions (`rfl` to `fullLeafSpecs`). -/
@[expose] def kissatFullLeafSpecs : List SpecEntry :=
  kissatPrePropLeafSpecs ++ Spec.PropSearch.specs ++ kissatPostPropLeafSpecs

/-- Complete `454`-row specification table (`rfl` to `Kissat.Proofs.Full.fullSpecs`). -/
@[expose] def kissatFullSpecs : List SpecEntry :=
  kissatFullLeafSpecs ++ Spec.Search.dualSpecs

/-- Canonical `454`-function host environment (`rfl` to `Kissat.Proofs.Full.fullEnv`). -/
@[expose] def kissatFullEnv : Env :=
  Env.ofTable kissatFullSpecs

end LeanQbe.T.Examples.Cec.KissatLink
