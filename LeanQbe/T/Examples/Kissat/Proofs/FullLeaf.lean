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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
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

public theorem internal_initWorkspace_le :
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
  sat_deps [h] using [internal_initWorkspace_le]

/-! ## 4. Automated Leaf-Certificate Dependency Synthesis (`sat_cert_deps`) -/

private theorem leafCerts_deps_sat {Γ : Env} (hLeaf : Γ.Sat fullLeafSpecs)
    (hPS : Γ.Sat propSearchBridgeDeps) : ∀ c ∈ fullLeafCerts, Γ.Sat c.deps := by
  have sInt : Γ.Sat Spec.Internal.fullSpecs := by sat_proj hLeaf
  have sInt0 := sat_internalBasic sInt
  sat_cert_deps [hLeaf, sInt0, hPS] using [
    clause_hasBin_le, clause_pushWatch_le, clause_popWatch_le, clause_backtrack_le,
    clause_assignAtLevel_le, parse_assignAtLevel_le, parse_newClause_le,
    parse_defragVectors_le, compact_pushWatch_le, compact_defragVectors_le,
    tiers_wmSet_le, reduce_decClauseCount_le, reduce_isqrt_le, reduce_backtrack_le,
    reduce_tierLimits_le, reduce_log10_le, reduce_sub_le, reduce_div_le, reduce_toU64_le,
    reduce_mul_le, reduce_fromU64_le, reduce_sparseCollectReduce_le,
    reduce_sparseCollect_le, reduce_classify_le, deduce_defragVectors_le,
    deduce_pushWatch_le, deduce_unwatchLarge_le, learn_backtrackAfterConflict_le,
    learn_assignAtLevel_le, learn_defragVectors_le, learn_pushWatch_le,
    learn_unwatchLarge_le, learn_newClause_le, analyze_resetAnalyzed_le,
    analyze_bumpAnalyzed_le, analyze_btAfterConfl0_le, analyze_assignAtLevel0_le,
    analyze_tickReluctant_le, analyze_updateSmooth_le, analyze_delaying_le,
    analyze_decisionRateAllow_le, analyze_bumpDelay_le, analyze_reduceDelay_le,
    analyze_deduce1uip_le, analyze_updateTierLimits_le, analyze_drUpdate_le,
    decide_assign_le, restart_backtrack_le, lucky_assign_le, lucky_backtrack_le,
    dense_pushWatch_le, viv_unwatchLarge_le, bb_backtrack_le, bb_assignUnit_le,
    trans_removeBinWatch_le, trans_assignUnit_le, trans_backtrack_le,
    trans_prioritizeBin_le, trans_defragVectors_le, subst_backtrack_le,
    dense_assignAtLevel_le, dense_backtrack_le, dense_assignUnit_le,
    dense_flushBinaryWatches_le, dense_sparseCollect_le, sweep_congFind_le,
    sweep_kitten_init_le, sweep_kitten_addClause_le, sweep_kitten_solve_le,
    forward_pushWatch_le, forward_unwatchLarge_le, forward_flushBinaryWatches_le,
    def_findEquivGateM7_le, def_findAndGateM7_le,
    def_findIteGateM7_le, def_findXorGateM7_le, def_assignAtLevel0_le,
    def_kitten_init_le, def_kitten_addClause_le, def_kitten_solve_le,
    def_findEquivGateDirM8_le, def_findAndGateM8Bve_le, def_findIteGateSideM8_le,
    eliminate_defragVectors_le, eliminate_pushWatch_le, eliminate_deleteBinary_le,
    eliminate_removeBinaryWatch_le, reorder_rescaleScores_le, probe_classify_le,
    probe_congruence_le, probe_substitute_le, probe_backbone_le, probe_vivify_le,
    probe_sweep_le, probe_factor_le
  ]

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
  sat_deps [hLeaf, hFlush, hSearchProp] using [
    search_sparseCollect_le, search_scaleDeltaProbe_le, search_probe_le, search_backtrack_le,
    search_eliminate_le, search_classify_le, search_setWatermark_le, search_switchMode_le,
    search_restarting_le, search_restart_le, search_reorder_le, search_rephase_le,
    search_decide_le, search_initWorkspace_le, search_parseDimacsBody_le
  ]

end LeanQbe.T.Examples.Kissat.Proofs.FullLeaf
