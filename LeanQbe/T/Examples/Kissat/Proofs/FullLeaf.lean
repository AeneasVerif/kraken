/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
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
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Search
import LeanQbe.T.Examples.Kissat.Proofs.Float64
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Limits
import LeanQbe.T.Examples.Kissat.Proofs.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Heap
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Clause
import LeanQbe.T.Examples.Kissat.Proofs.Tiers
import LeanQbe.T.Examples.Kissat.Proofs.Bump
import LeanQbe.T.Examples.Kissat.Proofs.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Parse
import LeanQbe.T.Examples.Kissat.Proofs.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Compact
import LeanQbe.T.Examples.Kissat.Proofs.Reduce
import LeanQbe.T.Examples.Kissat.Proofs.Deduce
import LeanQbe.T.Examples.Kissat.Proofs.Minimize
import LeanQbe.T.Examples.Kissat.Proofs.Learn
import LeanQbe.T.Examples.Kissat.Proofs.Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Decide
import LeanQbe.T.Examples.Kissat.Proofs.Restart
import LeanQbe.T.Examples.Kissat.Proofs.Extend
import LeanQbe.T.Examples.Kissat.Proofs.Lucky
import LeanQbe.T.Examples.Kissat.Proofs.Vivify
import LeanQbe.T.Examples.Kissat.Proofs.Backbone
import LeanQbe.T.Examples.Kissat.Proofs.Transitive
import LeanQbe.T.Examples.Kissat.Proofs.Substitute
import LeanQbe.T.Examples.Kissat.Proofs.Dense
import LeanQbe.T.Examples.Kissat.Proofs.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Kitten
import LeanQbe.T.Examples.Kissat.Proofs.Sweep
import LeanQbe.T.Examples.Kissat.Proofs.Forward
import LeanQbe.T.Examples.Kissat.Proofs.Gates
import LeanQbe.T.Examples.Kissat.Proofs.Definition
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate
import LeanQbe.T.Examples.Kissat.Proofs.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Reorder
import LeanQbe.T.Examples.Kissat.Proofs.Probe
import LeanQbe.T.Examples.Kissat.Proofs.Walk
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters1
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters2
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Part1
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Composed `39`-Subsystem Leaf Certificate Bundle (`Kissat.Proofs.FullLeaf`)

Composes all `39` non-`PropSearch`, non-`Search` FrameCalc leaf certificates
(`Float64 .. Internal` ++ `Parse .. Walk`, `441` functions) via `SubsystemCert.foldSat`,
closing every intra-leaf adapter obligation (`Adapters1`, `Adapters2`, `Adapters3Part1`,
`Adapters3`) and isolating only the `PropSearch`-producer edges in `propSearchBridgeDeps`.

Also exports `leafSat_searchDeps`, discharging all `Search.deps` edges from `fullLeafSpecs`
(up to `kissat_search_propagate`), ready for `PropSearch` + `Search` final assembly and
`Vibesat.Proofs.Full` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.FullLeaf

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. Function & Specification Tables (`39` Landed Leaf Subsystems, `441` Functions) -/

/-- The `11` landed leaf C0 subsystems strictly preceding `Src.PropSearch`. -/
@[expose] public def prePropLeafFns : List Fn :=
  Src.Float64.fns ++ Src.Dimacs.fns ++ Src.Limits.fns ++ Src.Arena.fns ++
    Src.Watch.fns ++ Src.Heap.fns ++ Src.Backtrack.fns ++ Src.Clause.fns ++
    Src.Tiers.fns ++ Src.Bump.fns ++ Src.Internal.fns

/-- The `28` landed leaf C0 subsystems following `Src.PropSearch` (`Parse .. Walk`). -/
@[expose] public def postPropLeafFns : List Fn :=
  Src.Parse.fns ++ Src.Collect.fns ++ Src.Compact.fns ++ Src.Reduce.fns ++
    Src.Deduce.fns ++ Src.Minimize.fns ++ Src.Learn.fns ++ Src.Analyze.fns ++
    Src.Decide.fns ++ Src.Restart.fns ++ Src.Extend.fns ++ Src.Lucky.fns ++
    Src.Vivify.fns ++ Src.Backbone.fns ++ Src.Transitive.fns ++ Src.Substitute.fns ++
    Src.Dense.fns ++ Src.Congruence.fns ++ Src.Kitten.fns ++ Src.Sweep.fns ++
    Src.Forward.fns ++ Src.Gates.fns ++ Src.Definition.fns ++ Src.Eliminate.fns ++
    Src.Factor.fns ++ Src.Reorder.fns ++ Src.Probe.fns ++ Src.Walk.fns

/-- All `39` landed leaf subsystems (`441` functions, excluding `PropSearch` and `Search`). -/
@[expose] public def fullLeafFns : List Fn :=
  prePropLeafFns ++ postPropLeafFns

public theorem kissatFns_split_parts :
    Src.Full.kissatModule.fns =
      prePropLeafFns ++ Src.PropSearch.fns ++ postPropLeafFns ++ Src.Search.fns := by
  simp only [Src.Full.kissatModule_fns, Src.Full.kissatFns, prePropLeafFns, postPropLeafFns,
    List.append_assoc]

/-- Specifications for the `11` pre-`PropSearch` leaf subsystems (with full `Internal` init). -/
@[expose] public def prePropLeafSpecs : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Dimacs.specs ++ Spec.Limits.specs ++ Spec.Arena.specs ++
    Spec.Watch.specs ++ Spec.Heap.specs ++ Spec.Backtrack.specs ++ Spec.Clause.specs ++
    Spec.Tiers.specs ++ Spec.Bump.specs ++ Spec.Internal.fullSpecs

/-- Specifications for the `28` post-`PropSearch` leaf subsystems (with full `14`-row `Kitten`). -/
@[expose] public def postPropLeafSpecs : List SpecEntry :=
  Spec.Parse.specs ++ Spec.Collect.specs ++ Spec.Compact.specs ++ Spec.Reduce.specs ++
    Spec.Deduce.specs ++ Spec.Minimize.specs ++ Spec.Learn.specs ++ Spec.Analyze.specs ++
    Spec.Decide.specs ++ Spec.Restart.specs ++ Spec.Extend.specs ++ Spec.Lucky.specs ++
    Spec.Vivify.specs ++ Spec.Backbone.specs ++ Spec.Transitive.specs ++ Spec.Substitute.specs ++
    Spec.Dense.specs ++ Spec.Congruence.specs ++ Spec.Kitten.allSpecs ++ Spec.Sweep.specs ++
    Spec.Forward.specs ++ Spec.Gates.specs ++ Spec.Definition.specs ++ Spec.Eliminate.specs ++
    Spec.Factor.specs ++ Spec.Reorder.specs ++ Spec.Probe.specs ++ Spec.Walk.specs

/-- Combined specification table for all `39` landed leaf subsystems (`441` rows). -/
@[expose] public def fullLeafSpecs : List SpecEntry :=
  prePropLeafSpecs ++ postPropLeafSpecs

/-- The exact `PropSearch`-producer edges required by the `39` landed leaf subsystems
(`Spec.PropSearch.specs` plus `11` consumer-side `SpecEntry` rows). -/
@[expose] public def propSearchBridgeDeps : List SpecEntry :=
  Spec.PropSearch.specs ++
    [ ⟨"kissat_search_propagate", [i64], [i64], Proofs.Parse.searchPropagateParseSpec, true⟩
    , ⟨"kissat_flush_trail", [i64], [i64], Spec.Compact.compactFlushSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], Proofs.Reduce.searchPropagateSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], Proofs.Lucky.luckyPropagateSpec, true⟩
    , ⟨"kissat_propagate_ignore", [i64, i64], [i64], Proofs.Vivify.vivPropIgnoreSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], Proofs.Vivify.vivSearchPropSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], Proofs.Backbone.bbSearchPropSpec, true⟩
    , ⟨"kissat_flush_trail", [i64], [i64], Proofs.Backbone.bbFlushTrailSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64],
        Proofs.Transitive.searchPropagateCtxSpec Proofs.Transitive.EmpCtx, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], Proofs.Dense.searchPropagateSpec, true⟩
    , ⟨"kissat_propagate_beyond_conflicts", [i64], [i64], Proofs.Walk.walkPropBeyondSpec, true⟩ ]

/-! ## 2. Leaf Subsystem Certificates & Shape Equalities -/

private def prePropLeafCerts : List SubsystemCert :=
  [ ⟨Src.Float64.fns, Spec.Float64.specs, [], Proofs.Float64.specs_sigs,
      Spec.Float64.specs_noExit, Proofs.Float64.cert⟩
  , ⟨Src.Dimacs.fns, Spec.Dimacs.specs, [], Proofs.Dimacs.specs_sigs,
      Spec.Dimacs.specs_noExit, Proofs.Dimacs.cert⟩
  , ⟨Src.Limits.fns, Spec.Limits.specs, Spec.Float64.specs, Proofs.Limits.specs_sigs,
      Proofs.Limits.specs_noExit, Proofs.Limits.cert⟩
  , ⟨Src.Arena.fns, Spec.Arena.specs, [], Proofs.Arena.specs_sigs,
      Spec.Arena.specs_noExit, Proofs.Arena.cert⟩
  , ⟨Src.Watch.fns, Spec.Watch.specs, [], Proofs.Watch.specs_sigs,
      Proofs.Watch.specs_noExit, Proofs.Watch.cert⟩
  , ⟨Src.Heap.fns, Spec.Heap.specs, [], Proofs.Heap.specs_sigs,
      Spec.Heap.specs_noExit, Proofs.Heap.cert⟩
  , ⟨Src.Backtrack.fns, Spec.Backtrack.specs, Proofs.Backtrack.deps,
      Proofs.Backtrack.specs_sigs, Proofs.Backtrack.specs_noExit, Proofs.Backtrack.cert⟩
  , ⟨Src.Clause.fns, Spec.Clause.specs, Proofs.Clause.deps, Proofs.Clause.specs_sigs,
      Proofs.Clause.specs_noExit, Proofs.Clause.cert⟩
  , ⟨Src.Tiers.fns, Spec.Tiers.specs, Spec.Float64.specs, Proofs.Tiers.sigs_eq,
      Spec.Tiers.specs_noExit, Proofs.Tiers.segCert⟩
  , ⟨Src.Bump.fns, Spec.Bump.specs, Proofs.Bump.deps, Proofs.Bump.specs_sigs,
      Proofs.Bump.specs_noExit, Proofs.Bump.cert⟩
  , ⟨Src.Internal.fns, Spec.Internal.fullSpecs, Spec.Internal.deps,
      Proofs.Internal.fullSpecs_sigs, Proofs.Internal.fullSpecs_noExit, Proofs.Internal.fullCert⟩ ]

private def postPropLeafCerts : List SubsystemCert :=
  [ ⟨Src.Parse.fns, Spec.Parse.specs, Proofs.Parse.deps, Proofs.Parse.specs_sigs,
      Proofs.Parse.specs_noExit, Proofs.Parse.cert⟩
  , ⟨Src.Collect.fns, Spec.Collect.specs, Proofs.Collect.deps, Proofs.Collect.specs_sigs,
      Proofs.Collect.specs_noExit, Proofs.Collect.cert⟩
  , ⟨Src.Compact.fns, Spec.Compact.specs, Proofs.Compact.compactDeps, Proofs.Compact.specs_sigs,
      Spec.Compact.specs_noExit, Proofs.Compact.cert⟩
  , ⟨Src.Reduce.fns, Spec.Reduce.specs, Proofs.Reduce.deps, Proofs.Reduce.specs_sigs,
      Proofs.Reduce.specs_noExit, Proofs.Reduce.cert⟩
  , ⟨Src.Deduce.fns, Spec.Deduce.specs, Proofs.Deduce.deps, Proofs.Deduce.specs_sigs,
      Spec.Deduce.specs_noExit, Proofs.Deduce.cert⟩
  , ⟨Src.Minimize.fns, Spec.Minimize.specs, Proofs.Minimize.deps, Proofs.Minimize.specs_sigs,
      Proofs.Minimize.specs_noExit, Proofs.Minimize.cert⟩
  , ⟨Src.Learn.fns, Spec.Learn.specs, Proofs.Learn.deps, Proofs.Learn.specs_sigs,
      Proofs.Learn.specs_noExit, Proofs.Learn.cert⟩
  , ⟨Src.Analyze.fns, Spec.Analyze.specs, Proofs.Analyze.deps, Proofs.Analyze.specs_sigs,
      Spec.Analyze.specs_noExit, Proofs.Analyze.cert⟩
  , ⟨Src.Decide.fns, Spec.Decide.specs, Proofs.Decide.deps, Proofs.Decide.specs_sigs,
      List.all_eq_true.mpr Proofs.Decide.specs_noExit, Proofs.Decide.cert⟩
  , ⟨Src.Restart.fns, Spec.Restart.specs, Proofs.Restart.deps, Proofs.Restart.specs_sigs,
      List.all_eq_true.mpr Proofs.Restart.specs_noExit, Proofs.Restart.cert⟩
  , ⟨Src.Extend.fns, Spec.Extend.specs, [], Proofs.Extend.specs_sigs,
      Spec.Extend.specs_noExit, Proofs.Extend.cert⟩
  , ⟨Src.Lucky.fns, Spec.Lucky.specs, Proofs.Lucky.deps, Proofs.Lucky.specs_sigs,
      Spec.Lucky.specs_noExit, Proofs.Lucky.cert⟩
  , ⟨Src.Vivify.fns, Spec.Vivify.specs, Proofs.Vivify.deps, Proofs.Vivify.specs_sigs,
      Proofs.Vivify.specs_noExit, Proofs.Vivify.cert⟩
  , ⟨Src.Backbone.fns, Spec.Backbone.specs, Proofs.Backbone.deps, Proofs.Backbone.specs_sigs,
      Proofs.Backbone.specs_noExit, Proofs.Backbone.cert⟩
  , ⟨Src.Transitive.fns, Spec.Transitive.specs, Proofs.Transitive.deps,
      Proofs.Transitive.specs_sigs, Proofs.Transitive.specs_noExit, Proofs.Transitive.cert⟩
  , ⟨Src.Substitute.fns, Spec.Substitute.specs, Proofs.Substitute.deps,
      Proofs.Substitute.specs_sigs, Proofs.Substitute.specs_noExit, Proofs.Substitute.cert⟩
  , ⟨Src.Dense.fns, Spec.Dense.specs, Proofs.Dense.deps, Proofs.Dense.specs_sigs,
      Spec.Dense.specs_noExit, Proofs.Dense.cert⟩
  , ⟨Src.Congruence.fns, Spec.Congruence.specs, Proofs.Congruence.deps,
      Proofs.Congruence.specs_sigs, Proofs.Congruence.specs_noExit, Proofs.Congruence.cert⟩
  , ⟨Src.Kitten.fns, Spec.Kitten.allSpecs, [], Proofs.Kitten.allSpecs_sigs,
      Proofs.Kitten.allSpecs_noExit, Proofs.Kitten.cert⟩
  , ⟨Src.Sweep.fns, Spec.Sweep.specs, Proofs.Sweep.deps, Proofs.Sweep.specs_sigs,
      Spec.Sweep.specs_noExit, Proofs.Sweep.cert⟩
  , ⟨Src.Forward.fns, Spec.Forward.specs, Proofs.Forward.deps, Proofs.Forward.specs_sigs,
      Spec.Forward.specs_noExit, Proofs.Forward.cert⟩
  , ⟨Src.Gates.fns, Spec.Gates.specs, Proofs.Gates.deps, Proofs.Gates.specs_sigs,
      Proofs.Gates.specs_noExit, Proofs.Gates.cert⟩
  , ⟨Src.Definition.fns, Spec.Definition.specs, Proofs.Definition.deps,
      Proofs.Definition.specs_sigs, Proofs.Definition.specs_noExit, Proofs.Definition.cert⟩
  , ⟨Src.Eliminate.fns, Spec.Eliminate.specs, Proofs.Eliminate.deps,
      Proofs.Eliminate.specs_sigs, Spec.Eliminate.specs_noExit, Proofs.Eliminate.cert⟩
  , ⟨Src.Factor.fns, Spec.Factor.specs, Proofs.Factor.deps, Proofs.Factor.specs_sigs,
      Proofs.Factor.specs_noExit, Proofs.Factor.cert⟩
  , ⟨Src.Reorder.fns, Spec.Reorder.specs, Proofs.Reorder.deps, Proofs.Reorder.specs_sigs,
      Proofs.Reorder.specs_noExit, Proofs.Reorder.cert⟩
  , ⟨Src.Probe.fns, Spec.Probe.specs, Proofs.Probe.deps, Proofs.Probe.specs_sigs,
      Proofs.Probe.specs_noExit, Proofs.Probe.cert⟩
  , ⟨Src.Walk.fns, Spec.Walk.specs, Proofs.Walk.deps, Proofs.Walk.specs_sigs,
      Proofs.Walk.specs_noExit, Proofs.Walk.cert⟩ ]

private def fullLeafCerts : List SubsystemCert :=
  prePropLeafCerts ++ postPropLeafCerts

private theorem preProp_allFns_eq :
    SubsystemCert.allFns prePropLeafCerts = prePropLeafFns := by
  simp only [SubsystemCert.allFns, prePropLeafCerts, prePropLeafFns, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem postProp_allFns_eq :
    SubsystemCert.allFns postPropLeafCerts = postPropLeafFns := by
  simp only [SubsystemCert.allFns, postPropLeafCerts, postPropLeafFns, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem fullLeaf_allFns_eq :
    SubsystemCert.allFns fullLeafCerts = fullLeafFns := by
  unfold fullLeafCerts SubsystemCert.allFns
  rw [List.flatMap_append]
  change SubsystemCert.allFns prePropLeafCerts ++
    SubsystemCert.allFns postPropLeafCerts = fullLeafFns
  rw [preProp_allFns_eq, postProp_allFns_eq]
  rfl

private theorem preProp_allSpecs_eq :
    SubsystemCert.allSpecs prePropLeafCerts = prePropLeafSpecs := by
  simp only [SubsystemCert.allSpecs, prePropLeafCerts, prePropLeafSpecs, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem postProp_allSpecs_eq :
    SubsystemCert.allSpecs postPropLeafCerts = postPropLeafSpecs := by
  simp only [SubsystemCert.allSpecs, postPropLeafCerts, postPropLeafSpecs, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem fullLeaf_allSpecs_eq :
    SubsystemCert.allSpecs fullLeafCerts = fullLeafSpecs := by
  unfold fullLeafCerts SubsystemCert.allSpecs
  rw [List.flatMap_append]
  change SubsystemCert.allSpecs prePropLeafCerts ++
    SubsystemCert.allSpecs postPropLeafCerts = fullLeafSpecs
  rw [preProp_allSpecs_eq, postProp_allSpecs_eq]
  rfl

public theorem fullLeafSpecs_sigs :
    fullLeafSpecs.map SpecEntry.sig = fullLeafFns.map Fn.sig := by
  rw [← fullLeaf_allSpecs_eq, ← fullLeaf_allFns_eq]
  exact SubsystemCert.allSpecs_sigs fullLeafCerts

public theorem fullLeafSpecs_noExit :
    fullLeafSpecs.all SpecEntry.noExit = true := by
  rw [← fullLeaf_allSpecs_eq]
  exact SubsystemCert.allSpecs_noExit fullLeafCerts

public theorem fullLeafSpecs_nodup :
    (fullLeafSpecs.map SpecEntry.name).Nodup := by
  let M_names : LeanQbe.T.Module :=
    { fns := fullLeafFns.map fun f =>
        { name := f.name, as := [], rs := [], body := fun _ _ _ => .hlt }
      externs := [], exits := [] }
  have hnd : (M_names.fns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclicTrie (by t_kernel_rfl)
  have hmap : M_names.fns.map Fn.name = fullLeafFns.map Fn.name := by
    simp only [M_names, List.map_map]
    rfl
  rw [names_eq_of_sigs_eq fullLeafSpecs_sigs, ← hmap]
  exact hnd

/-! ## 3. Per-Subsystem Capability Bundle & Internal Spec Weakening -/

private theorem internal_initWorkspace_le :
    Spec.Internal.kissatInitWorkspaceSpec.Le Spec.Internal.kissatInitWorkspaceFullSpec := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hFail, hOk⟩
  refine ⟨cnfBytes, R, hcend, hcfit, hwfit, hm, hFail, ?_⟩
  intro h0 ext0 a j rest m' hp hav3456 hext0 hsOk hm'
  have hh := hsOk.header_eq
  have hcur : h0.cur_vars = h0.d.mv := by rw [← hh]; cases h0; rfl
  have haren : h0.arena_len = 0#64 := by rw [← hh]; rfl
  have hwlen : h0.wlen = 1#64 := by rw [← hh]; rfl
  have htrl : h0.trail_end = 0#64 := by rw [← hh]; rfl
  have hprop : h0.propagated = 0#64 := by rw [← hh]; rfl
  have hclvl : h0.cur_level = 0#64 := by rw [← hh]; rfl
  have hfuel : h0.fuel = fuel := by rw [← hh]; rfl
  have hoom : h0.oom = 0#64 := by rw [← hh]; rfl
  have hinc : h0.inconsistent = 0#64 := by rw [← hh]; rfl
  have hprb : h0.probing = 0#64 := by rw [← hh]; rfl
  have htmp : h0.tmp_len = 0#64 := by rw [← hh]; rfl
  have hmclr : h0.min_clr_len = 0#64 := by rw [← hh]; rfl
  have hwOk : Spec.Internal.InitWorkspaceHdrOk h0 hp (avail.toNat - 2304)
      cnf_ptr cnfBytes j rest fuel :=
    { mv_lt := hsOk.mv_lt, max_vars_eq := hsOk.max_vars_eq, max_vars_lt := hsOk.max_vars_lt
      nc_lt := hsOk.nc_lt, arena_cap_lt := hsOk.arena_cap_lt, wcap_lt := hsOk.wcap_lt
      delayed_cap_lt := hsOk.delayed_cap_lt, red_cap_lt := hsOk.red_cap_lt
      extend_cap_lt := hsOk.extend_cap_lt, scratch_cap_lt := hsOk.scratch_cap_lt
      avail_ge := hsOk.avail_ge, hp_fit := hsOk.hp_fit, hsize := hsOk.hsize
      ptrs_eq := hsOk.ptrs_eq, watch_stk_eq := hsOk.watch_stk_eq
      delayed_eq := hsOk.delayed_eq, red_refs_eq := hsOk.red_refs_eq
      extend_stk_eq := hsOk.extend_stk_eq, scratch_buf_eq := hsOk.scratch_buf_eq
      cur_vars_le := by rw [hcur, hsOk.max_vars_eq]; omega
      arena_len_le := by rw [haren]; simp
      wlen_le := by rw [hwlen]; simpa using hsOk.wcap_pos
      trail_end_le := by rw [htrl]; simp, propagated_le := by rw [hprop]; simp
      tmp_len_le := by rw [htmp]; simp, min_clr_len_le := by rw [hmclr]; simp
      parse_ok := hsOk.parse_ok, j_le := hsOk.j_le, drop_eq := hsOk.drop_eq
      d_cur_eq := hsOk.d_cur_eq, cur_vars_eq := hcur, arena_len_eq := haren
      wlen_eq := hwlen, trail_end_eq := htrl, propagated_eq := hprop, cur_level_eq := hclvl
      fuel_eq := hfuel, oom_eq := hoom, incons_eq := hinc, probing_eq := hprb }
  have hg : Proofs.Internal.InitGeom h0 hp (avail.toNat - 2304) :=
    { mx_lt := hsOk.max_vars_lt, ac_lt := hsOk.arena_cap_lt, wc_lt := hsOk.wcap_lt
      dc_lt := hsOk.delayed_cap_lt, rc_lt := hsOk.red_cap_lt, ec_lt := hsOk.extend_cap_lt
      sc_lt := hsOk.scratch_cap_lt, avail_ge := hsOk.avail_ge, hp_fit := hsOk.hp_fit
      hsize := hsOk.hsize, ptrs_eq := hsOk.ptrs_eq, watch_stk_eq := hsOk.watch_stk_eq
      delayed_eq := hsOk.delayed_eq, red_refs_eq := hsOk.red_refs_eq
      extend_stk_eq := hsOk.extend_stk_eq, scratch_buf_eq := hsOk.scratch_buf_eq }
  have hm_out : (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
      region (hp + 1152#64) (avail.toNat - 3456) ⋆ R) m' := by
    rw [show avail.toNat - 3456 = avail.toNat - 2304 - 1152 by omega]
    exact sep_mono_mid (fun _ hx => Proofs.Internal.initStateArrsMem_to_region hg a hx) hm'
  exact hOk h0 ext0 j rest m' hav3456 hext0 hwOk hm_out

private theorem sat_internalBasic {Γ : Env} (h : Γ.Sat Spec.Internal.fullSpecs) :
    Γ.Sat Spec.Internal.specs := by
  intro e he
  simp only [Spec.Internal.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact Env.Sat.has_of_le h (by simp [Spec.Internal.fullSpecs]) internal_initWorkspace_le
  · exact h _ (by simp [Spec.Internal.fullSpecs])
  · exact h _ (by simp [Spec.Internal.fullSpecs])

private structure LeafSats (Γ : Env) : Prop where
  float64    : Γ.Sat Spec.Float64.specs
  dimacs     : Γ.Sat Spec.Dimacs.specs
  limits     : Γ.Sat Spec.Limits.specs
  arena      : Γ.Sat Spec.Arena.specs
  watch      : Γ.Sat Spec.Watch.specs
  heap       : Γ.Sat Spec.Heap.specs
  backtrack  : Γ.Sat Spec.Backtrack.specs
  clause     : Γ.Sat Spec.Clause.specs
  tiers      : Γ.Sat Spec.Tiers.specs
  bump       : Γ.Sat Spec.Bump.specs
  internal   : Γ.Sat Spec.Internal.fullSpecs
  internal0  : Γ.Sat Spec.Internal.specs
  parse      : Γ.Sat Spec.Parse.specs
  collect    : Γ.Sat Spec.Collect.specs
  compact    : Γ.Sat Spec.Compact.specs
  reduce     : Γ.Sat Spec.Reduce.specs
  deduce     : Γ.Sat Spec.Deduce.specs
  minimize   : Γ.Sat Spec.Minimize.specs
  learn      : Γ.Sat Spec.Learn.specs
  analyze    : Γ.Sat Spec.Analyze.specs
  decide     : Γ.Sat Spec.Decide.specs
  restart    : Γ.Sat Spec.Restart.specs
  extend     : Γ.Sat Spec.Extend.specs
  lucky      : Γ.Sat Spec.Lucky.specs
  vivify     : Γ.Sat Spec.Vivify.specs
  backbone   : Γ.Sat Spec.Backbone.specs
  transitive : Γ.Sat Spec.Transitive.specs
  substitute : Γ.Sat Spec.Substitute.specs
  dense      : Γ.Sat Spec.Dense.specs
  congruence : Γ.Sat Spec.Congruence.specs
  kitten     : Γ.Sat Spec.Kitten.allSpecs
  sweep      : Γ.Sat Spec.Sweep.specs
  forward    : Γ.Sat Spec.Forward.specs
  gates      : Γ.Sat Spec.Gates.specs
  definition : Γ.Sat Spec.Definition.specs
  eliminate  : Γ.Sat Spec.Eliminate.specs
  factor     : Γ.Sat Spec.Factor.specs
  reorder    : Γ.Sat Spec.Reorder.specs
  probe      : Γ.Sat Spec.Probe.specs
  walk       : Γ.Sat Spec.Walk.specs

private theorem leafSats_of_sat {Γ : Env} (hLeaf : Γ.Sat fullLeafSpecs) : LeafSats Γ := by
  have hPre : Γ.Sat prePropLeafSpecs := hLeaf.left
  have hPost : Γ.Sat postPropLeafSpecs := hLeaf.right
  dsimp only [prePropLeafSpecs] at hPre
  dsimp only [postPropLeafSpecs] at hPost
  rcases Env.Sat.append_iff.mp hPre with ⟨r1, sInt⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sBmp⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sTr⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sCl⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sBt⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sHp⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sWat⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sAr⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨r1, sLim⟩
  rcases Env.Sat.append_iff.mp r1 with ⟨sFloat, sDim⟩
  rcases Env.Sat.append_iff.mp hPost with ⟨r2, sWlk⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sPrb⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sReo⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sFac⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sElm⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sDef⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sGat⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sFwd⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sSwp⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sKit⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sCng⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sDns⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sSub⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sTrn⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sBb⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sViv⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sLck⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sExt⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sRst⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sDec⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sAna⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sLrn⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sMin⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sDed⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sRed⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨r2, sCmp⟩
  rcases Env.Sat.append_iff.mp r2 with ⟨sPar, sCol⟩
  exact
    { float64 := sFloat, dimacs := sDim, limits := sLim, arena := sAr, watch := sWat
      heap := sHp, backtrack := sBt, clause := sCl, tiers := sTr, bump := sBmp
      internal := sInt, internal0 := sat_internalBasic sInt
      parse := sPar, collect := sCol, compact := sCmp, reduce := sRed, deduce := sDed
      minimize := sMin, learn := sLrn, analyze := sAna, decide := sDec, restart := sRst
      extend := sExt, lucky := sLck, vivify := sViv, backbone := sBb, transitive := sTrn
      substitute := sSub, dense := sDns, congruence := sCng, kitten := sKit, sweep := sSwp
      forward := sFwd, gates := sGat, definition := sDef, eliminate := sElm, factor := sFac
      reorder := sReo, probe := sPrb, walk := sWlk }

/-! ## 4. Per-Subsystem Dependency Discharges (`leafSat_deps`) -/

private theorem clause_deps_sat {Γ : Env} (s : LeafSats Γ) : Γ.Sat Proofs.Clause.deps := by
  refine Env.Sat.append s.arena ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) clause_hasBin_le
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) clause_pushWatch_le
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) clause_popWatch_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) clause_backtrack_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) clause_assignAtLevel_le
  · exact s.limits _ (by simp [Spec.Limits.specs])

private theorem parse_deps_sat {Γ : Env} (s : LeafSats Γ) (hPS : Γ.Sat propSearchBridgeDeps) :
    Γ.Sat Proofs.Parse.deps := by
  refine ((s.dimacs.append s.float64).append s.heap).append ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact s.limits _ (by simp [Spec.Limits.specs])
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) parse_assignAtLevel_le
  · exact Env.Sat.has_of_le s.clause (by simp [Spec.Clause.specs]) parse_newClause_le
  · exact hPS _ (by simp [propSearchBridgeDeps])
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) parse_defragVectors_le

private theorem compact_deps_sat {Γ : Env} (s : LeafSats Γ)
    (hPS : Γ.Sat propSearchBridgeDeps) : Γ.Sat Proofs.Compact.compactDeps := by
  refine Env.Sat.append s.arena ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s.float64 _ (by simp [Spec.Float64.specs])
  · exact s.float64 _ (by simp [Spec.Float64.specs])
  · exact s.float64 _ (by simp [Spec.Float64.specs])
  · exact s.float64 _ (by simp [Spec.Float64.specs])
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) compact_pushWatch_le
  · exact s.heap _ (by simp [Spec.Heap.specs])
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) compact_defragVectors_le
  · exact hPS _ (by simp [propSearchBridgeDeps])
  · exact s.collect _ (by simp [Spec.Collect.specs])
  · exact s.collect _ (by simp [Spec.Collect.specs])

private theorem reduce_deps_sat {Γ : Env} (s : LeafSats Γ)
    (hPS : Γ.Sat propSearchBridgeDeps) : Γ.Sat Proofs.Reduce.deps := by
  refine (s.arena.append s.compact).append ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact s.collect _ (by simp [Spec.Collect.specs])
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) tiers_wmSet_le
  · exact Env.Sat.has_of_le s.limits (by simp [Spec.Limits.specs]) reduce_decClauseCount_le
  · exact Env.Sat.has_of_le s.limits (by simp [Spec.Limits.specs]) reduce_isqrt_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) reduce_backtrack_le
  · exact hPS _ (by simp [propSearchBridgeDeps])
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) reduce_tierLimits_le
  · exact Env.Sat.has_of_le s.float64 (by simp [Spec.Float64.specs]) reduce_log10_le
  · exact Env.Sat.has_of_le s.float64 (by simp [Spec.Float64.specs]) reduce_sub_le
  · exact Env.Sat.has_of_le s.float64 (by simp [Spec.Float64.specs]) reduce_div_le
  · exact Env.Sat.has_of_le s.float64 (by simp [Spec.Float64.specs]) reduce_toU64_le
  · exact Env.Sat.has_of_le s.float64 (by simp [Spec.Float64.specs]) reduce_mul_le
  · exact Env.Sat.has_of_le s.float64 (by simp [Spec.Float64.specs]) reduce_fromU64_le
  · exact Env.Sat.has_of_le s.collect (by simp [Spec.Collect.specs])
      reduce_sparseCollectReduce_le
  · exact Env.Sat.has_of_le s.collect (by simp [Spec.Collect.specs]) reduce_sparseCollect_le
  · exact Env.Sat.has_of_le s.internal (by simp [Spec.Internal.fullSpecs]) reduce_classify_le

private theorem deduce_deps_sat {Γ : Env} (s : LeafSats Γ) : Γ.Sat Proofs.Deduce.deps := by
  refine ((s.arena.append s.tiers).append ?_).append ?_
  · intro e he
    simp only [Proofs.Deduce.watchDeps, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) deduce_defragVectors_le
    · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) deduce_pushWatch_le
    · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) deduce_unwatchLarge_le
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact s.limits _ (by simp [Spec.Limits.specs])

private theorem learn_deps_sat {Γ : Env} (s : LeafSats Γ) : Γ.Sat Proofs.Learn.deps := by
  refine Env.Sat.append s.reduce ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs])
      learn_backtrackAfterConflict_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) learn_assignAtLevel_le
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) learn_defragVectors_le
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) learn_pushWatch_le
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) learn_unwatchLarge_le
  · exact Env.Sat.has_of_le s.clause (by simp [Spec.Clause.specs]) learn_newClause_le

private theorem analyze_deps_sat {Γ : Env} (s : LeafSats Γ) : Γ.Sat Proofs.Analyze.deps := by
  refine (s.learn.append s.minimize).append ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Env.Sat.has_of_le s.deduce (by simp [Spec.Deduce.specs]) analyze_resetAnalyzed_le
  · exact Env.Sat.has_of_le s.bump (by simp [Spec.Bump.specs]) analyze_bumpAnalyzed_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) analyze_btAfterConfl0_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) analyze_assignAtLevel0_le
  · exact Env.Sat.has_of_le s.limits (by simp [Spec.Limits.specs]) analyze_tickReluctant_le
  · exact Env.Sat.has_of_le s.limits (by simp [Spec.Limits.specs]) analyze_updateSmooth_le
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) analyze_delaying_le
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) analyze_decisionRateAllow_le
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) analyze_bumpDelay_le
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) analyze_reduceDelay_le
  · exact Env.Sat.has_of_le s.deduce (by simp [Spec.Deduce.specs]) analyze_deduce1uip_le
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) analyze_updateTierLimits_le
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) analyze_drUpdate_le

private theorem vivify_deps_sat {Γ : Env} (s : LeafSats Γ)
    (hPS : Γ.Sat propSearchBridgeDeps) : Γ.Sat Proofs.Vivify.deps := by
  refine ((((s.arena.append s.backtrack).append s.clause).append s.limits).append
    s.tiers).append ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) dense_pushWatch_le
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) viv_unwatchLarge_le
  · exact hPS _ (by simp [propSearchBridgeDeps])
  · exact hPS _ (by simp [propSearchBridgeDeps, Spec.PropSearch.specs])
  · exact s.collect _ (by simp [Spec.Collect.specs])
  · exact s.collect _ (by simp [Spec.Collect.specs])

private theorem backbone_deps_sat {Γ : Env} (s : LeafSats Γ)
    (hPS : Γ.Sat propSearchBridgeDeps) : Γ.Sat Proofs.Backbone.deps := by
  refine Env.Sat.append s.float64 ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) bb_backtrack_le
  · exact Env.Sat.has_of_le s.clause (by simp [Spec.Clause.specs]) bb_assignUnit_le
  · exact s.tiers _ (by simp [Spec.Tiers.specs])
  · exact hPS _ (by simp [propSearchBridgeDeps])
  · exact hPS _ (by simp [propSearchBridgeDeps])

private theorem transitive_deps_sat {Γ : Env} (s : LeafSats Γ)
    (hPS : Γ.Sat propSearchBridgeDeps) : Γ.Sat Proofs.Transitive.deps := by
  intro e he
  simp only [Proofs.Transitive.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s.tiers _ (by simp [Spec.Tiers.specs])
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) trans_removeBinWatch_le
  · exact Env.Sat.has_of_le s.clause (by simp [Spec.Clause.specs]) trans_assignUnit_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) trans_backtrack_le
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) trans_prioritizeBin_le
  · exact hPS _ (by simp [propSearchBridgeDeps])
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) trans_defragVectors_le
  · exact hPS _ (by simp [propSearchBridgeDeps, Spec.PropSearch.specs])

private theorem substitute_deps_sat {Γ : Env} (s : LeafSats Γ)
    (hPS : Γ.Sat propSearchBridgeDeps) : Γ.Sat Proofs.Substitute.deps := by
  have sPS : Γ.Sat Spec.PropSearch.specs :=
    fun e he => hPS e (by simp [propSearchBridgeDeps, he])
  refine (((((((s.arena.append s.extend).append s.clause).append s.watch).append s.collect).append
    sPS).append s.float64).append s.tiers).append ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact s.backtrack _ (by simp [Spec.Backtrack.specs])
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) subst_backtrack_le

private theorem dense_deps_sat {Γ : Env} (s : LeafSats Γ)
    (hPS : Γ.Sat propSearchBridgeDeps) : Γ.Sat Proofs.Dense.deps := by
  refine Env.Sat.append s.arena ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s.limits _ (by simp [Spec.Limits.specs])
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) dense_pushWatch_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) dense_assignAtLevel_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) dense_backtrack_le
  · exact Env.Sat.has_of_le s.clause (by simp [Spec.Clause.specs]) dense_assignUnit_le
  · exact hPS _ (by simp [propSearchBridgeDeps])
  · exact hPS _ (by simp [propSearchBridgeDeps, Spec.PropSearch.specs])
  · exact s.collect _ (by simp [Spec.Collect.specs])
  · exact s.collect _ (by simp [Spec.Collect.specs])
  · exact s.collect _ (by simp [Spec.Collect.specs])
  · exact s.collect _ (by simp [Spec.Collect.specs])
  · exact Env.Sat.has_of_le s.collect (by simp [Spec.Collect.specs]) dense_flushBinaryWatches_le
  · exact Env.Sat.has_of_le s.collect (by simp [Spec.Collect.specs]) dense_sparseCollect_le

private theorem sweep_deps_sat {Γ : Env} (s : LeafSats Γ) : Γ.Sat Proofs.Sweep.deps := by
  intro e he
  simp only [Proofs.Sweep.deps, Proofs.Sweep.sweepDeps, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact s.limits _ (by simp [Spec.Limits.specs])
  · exact s.arena _ (by simp [Spec.Arena.specs])
  · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) dense_pushWatch_le
  · exact s.clause _ (by simp [Spec.Clause.specs])
  · exact s.clause _ (by simp [Spec.Clause.specs])
  · exact s.dense _ (by simp [Spec.Dense.specs])
  · exact s.dense _ (by simp [Spec.Dense.specs])
  · exact Env.Sat.has_of_le s.congruence (by simp [Spec.Congruence.specs]) sweep_congFind_le
  · exact s.kitten _ (by simp [Spec.Kitten.allSpecs])
  · exact Env.Sat.has_of_le s.kitten (by simp [Spec.Kitten.allSpecs]) sweep_kitten_init_le
  · exact Env.Sat.has_of_le s.kitten (by simp [Spec.Kitten.allSpecs]) sweep_kitten_addClause_le
  · exact s.kitten _ (by simp [Spec.Kitten.allSpecs])
  · exact Env.Sat.has_of_le s.kitten (by simp [Spec.Kitten.allSpecs]) sweep_kitten_solve_le
  · exact s.kitten _ (by simp [Spec.Kitten.allSpecs])
  · exact s.dense _ (by simp [Spec.Dense.specs])

private theorem definition_deps_sat {Γ : Env} (s : LeafSats Γ) :
    Γ.Sat Proofs.Definition.deps := by
  intro e he
  simp only [Proofs.Definition.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Env.Sat.has_of_le s.gates (by simp [Spec.Gates.specs]) def_findEquivGateM7_le
  · exact Env.Sat.has_of_le s.gates (by simp [Spec.Gates.specs]) def_findAndGateM7_le
  · exact Env.Sat.has_of_le s.gates (by simp [Spec.Gates.specs]) def_findIteGateM7_le
  · exact Env.Sat.has_of_le s.gates (by simp [Spec.Gates.specs]) def_findXorGateM7_le
  · exact s.kitten _ (by simp [Spec.Kitten.allSpecs])
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) def_assignAtLevel0_le
  · exact Env.Sat.has_of_le s.kitten (by simp [Spec.Kitten.allSpecs]) def_kitten_init_le
  · exact Env.Sat.has_of_le s.kitten (by simp [Spec.Kitten.allSpecs]) def_kitten_addClause_le
  · exact Env.Sat.has_of_le s.kitten (by simp [Spec.Kitten.allSpecs]) def_kitten_solve_le
  · exact Env.Sat.has_of_le s.gates (by simp [Spec.Gates.specs]) def_findEquivGateDirM8_le
  · exact Env.Sat.has_of_le s.gates (by simp [Spec.Gates.specs]) def_findAndGateM8Bve_le
  · exact Env.Sat.has_of_le s.gates (by simp [Spec.Gates.specs]) def_findIteGateSideM8_le

private theorem gates_deps_sat {Γ : Env} (s : LeafSats Γ) : Γ.Sat Proofs.Gates.deps := by
  intro e he
  simp only [Proofs.Gates.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact s.backbone _ (by simp [Spec.Backbone.specs])
  · exact s.float64 _ (by simp [Spec.Float64.specs])
  · exact s.float64 _ (by simp [Spec.Float64.specs])
  · exact s.limits _ (by simp [Spec.Limits.specs])

private theorem probe_deps_sat {Γ : Env} (s : LeafSats Γ)
    (hPS : Γ.Sat propSearchBridgeDeps) : Γ.Sat Proofs.Probe.deps := by
  have sPS : Γ.Sat Spec.PropSearch.specs :=
    fun e he => hPS e (by simp [propSearchBridgeDeps, he])
  refine (((((s.tiers.append s.dense).append sPS).append s.transitive).append
    s.float64).append s.limits).append ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Env.Sat.has_of_le s.internal (by simp [Spec.Internal.fullSpecs]) probe_classify_le
  · exact Env.Sat.has_of_le s.congruence (by simp [Spec.Congruence.specs]) probe_congruence_le
  · exact Env.Sat.has_of_le s.substitute (by simp [Spec.Substitute.specs]) probe_substitute_le
  · exact Env.Sat.has_of_le s.backbone (by simp [Spec.Backbone.specs]) probe_backbone_le
  · exact Env.Sat.has_of_le s.vivify (by simp [Spec.Vivify.specs]) probe_vivify_le
  · exact Env.Sat.has_of_le s.sweep (by simp [Spec.Sweep.specs]) probe_sweep_le
  · exact Env.Sat.has_of_le s.factor (by simp [Spec.Factor.specs]) probe_factor_le

private theorem leafCerts_deps_sat {Γ : Env} (hLeaf : Γ.Sat fullLeafSpecs)
    (hPS : Γ.Sat propSearchBridgeDeps) : ∀ c ∈ fullLeafCerts, Γ.Sat c.deps := by
  have s := leafSats_of_sat hLeaf
  have sPS : Γ.Sat Spec.PropSearch.specs :=
    fun e he => hPS e (by simp [propSearchBridgeDeps, he])
  intro c hc
  unfold fullLeafCerts at hc
  rcases List.mem_append.mp hc with hc | hc
  · simp only [prePropLeafCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Env.Sat.nil Γ
    · exact Env.Sat.nil Γ
    · exact s.float64
    · exact Env.Sat.nil Γ
    · exact Env.Sat.nil Γ
    · exact Env.Sat.nil Γ
    · exact s.heap
    · exact clause_deps_sat s
    · exact s.float64
    · exact (s.float64.append s.heap).append s.tiers
    · exact (((s.dimacs.append s.float64).append s.heap).append s.limits).append s.tiers
  · simp only [postPropLeafCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact parse_deps_sat s hPS
    · exact (s.arena.append s.backtrack).append s.watch
    · exact compact_deps_sat s hPS
    · exact reduce_deps_sat s hPS
    · exact deduce_deps_sat s
    · exact Env.Sat.nil Γ
    · exact learn_deps_sat s
    · exact analyze_deps_sat s
    · refine (((s.float64.append s.limits).append s.heap).append s.tiers).append ?_
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) decide_assign_le
    · refine ((((s.float64.append s.limits).append s.heap).append s.tiers).append
        s.decide).append ?_
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) restart_backtrack_le
    · exact Env.Sat.nil Γ
    · refine (s.arena.append s.analyze).append ?_
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) lucky_assign_le
      · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) lucky_backtrack_le
      · exact hPS _ (by simp [propSearchBridgeDeps])
    · exact vivify_deps_sat s hPS
    · exact backbone_deps_sat s hPS
    · exact transitive_deps_sat s hPS
    · exact substitute_deps_sat s hPS
    · exact dense_deps_sat s hPS
    · exact ((((s.arena.append s.clause).append s.collect).append s.limits).append
        s.watch).append s.dense
    · exact Env.Sat.nil Γ
    · exact sweep_deps_sat s
    · refine ((((s.arena.append s.clause).append s.dense).append s.limits).append
        s.backbone).append ?_
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) forward_defragVectors_le
      · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) forward_pushWatch_le
      · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) forward_unwatchLarge_le
      · exact Env.Sat.has_of_le s.collect (by simp [Spec.Collect.specs])
          forward_flushBinaryWatches_le
    · exact gates_deps_sat s
    · exact definition_deps_sat s
    · refine (((((((((((((s.arena.append s.backtrack).append s.clause).append s.collect).append
        s.definition).append s.dense).append s.extend).append s.float64).append s.forward).append
        s.gates).append s.internal0).append s.limits).append s.tiers).append s.watch).append ?_
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) eliminate_defragVectors_le
      · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) eliminate_pushWatch_le
      · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs]) eliminate_deleteBinary_le
      · exact Env.Sat.has_of_le s.watch (by simp [Spec.Watch.specs])
          eliminate_removeBinaryWatch_le
    · exact (((s.arena.append s.watch).append s.limits).append s.internal0).append s.backtrack
    · refine ((s.float64.append s.arena).append ?_).append s.heap
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Env.Sat.has_of_le s.bump (by simp [Spec.Bump.specs]) reorder_rescaleScores_le
      · exact s.bump _ (by simp [Spec.Bump.specs])
    · exact probe_deps_sat s hPS
    · refine ((((((((s.arena.append s.backtrack).append s.collect).append s.decide).append
        s.float64).append s.forward).append sPS).append s.tiers).append s.watch).append ?_
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      exact hPS _ (by simp [propSearchBridgeDeps])

/-! ## 5. Public Leaf-Table & `Search.deps` Exports -/

/-- Closed-leaf `TableImpl` theorem over all `39` landed leaf subsystems (`441` functions),
parameterized by `PropSearch`-producer edges `propSearchBridgeDeps`. -/
public theorem leafTableImpl (Γ : Env) (hLeaf : Γ.Sat fullLeafSpecs)
    (hPS : Γ.Sat propSearchBridgeDeps) :
    TableImpl Γ fullLeafFns fullLeafSpecs := by
  rw [← fullLeaf_allFns_eq, ← fullLeaf_allSpecs_eq]
  refine SubsystemCert.foldSat_tableImpl_aux fullLeafCerts (leafCerts_deps_sat hLeaf hPS) ?_
  rwa [fullLeaf_allSpecs_eq]

/-- Leaf-to-`Search` dependency discharge: derives `Γ.Sat Proofs.Search.deps` from
`Γ.Sat fullLeafSpecs` plus the `PropSearch` capabilities `kissat_flush_trail` and
`kissat_search_propagate`. -/
public theorem leafSat_searchDeps {Γ : Env} (hLeaf : Γ.Sat fullLeafSpecs)
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec)
    (hSearchProp : Γ.Has "kissat_search_propagate" Proofs.Search.searchPropagateSpec) :
    Γ.Sat Proofs.Search.deps := by
  have s := leafSats_of_sat hLeaf
  refine (((s.lucky.append s.compact).append s.extend).append s.dimacs).append ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s.analyze _ (by simp [Spec.Analyze.specs])
  · exact s.reduce _ (by simp [Spec.Reduce.specs])
  · have hxf : Spec.XFree Spec.PropSearch.flushTrailSpec := Spec.PropSearch.flushTrailSpec_xfree
    intro xs m Q X h
    dsimp only [SpecEntry.eff] at h
    exact hFlush xs m Q X (hxf xs m Q _ X h)
  · exact s.eliminate _ (by simp [Spec.Eliminate.specs])
  · have hxf : Spec.XFree Proofs.Search.searchPropagateSpec := by
      unfold Proofs.Search.searchPropagateSpec; xfree
    intro xs m Q X h
    dsimp only [SpecEntry.eff] at h
    exact hSearchProp xs m Q X (hxf xs m Q _ X h)
  · exact Env.Sat.has_of_le s.collect (by simp [Spec.Collect.specs]) search_sparseCollect_le
  · exact Env.Sat.has_of_le s.limits (by simp [Spec.Limits.specs]) search_scaleDeltaProbe_le
  · exact Env.Sat.has_of_le s.probe (by simp [Spec.Probe.specs]) search_probe_le
  · exact Env.Sat.has_of_le s.backtrack (by simp [Spec.Backtrack.specs]) search_backtrack_le
  · exact Env.Sat.has_of_le s.eliminate (by simp [Spec.Eliminate.specs]) search_eliminate_le
  · exact Env.Sat.has_of_le s.internal (by simp [Spec.Internal.fullSpecs]) search_classify_le
  · exact Env.Sat.has_of_le s.tiers (by simp [Spec.Tiers.specs]) search_setWatermark_le
  · exact Env.Sat.has_of_le s.restart (by simp [Spec.Restart.specs]) search_switchMode_le
  · exact Env.Sat.has_of_le s.restart (by simp [Spec.Restart.specs]) search_restarting_le
  · exact Env.Sat.has_of_le s.restart (by simp [Spec.Restart.specs]) search_restart_le
  · exact Env.Sat.has_of_le s.reorder (by simp [Spec.Reorder.specs]) search_reorder_le
  · exact Env.Sat.has_of_le s.walk (by simp [Spec.Walk.specs]) search_rephase_le
  · exact Env.Sat.has_of_le s.decide (by simp [Spec.Decide.specs]) search_decide_le
  · exact Env.Sat.has_of_le s.internal (by simp [Spec.Internal.fullSpecs]) search_initWorkspace_le
  · exact Env.Sat.has_of_le s.parse (by simp [Spec.Parse.specs]) search_parseDimacsBody_le

end LeanQbe.T.Examples.Kissat.Proofs.FullLeaf
