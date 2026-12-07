/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Header
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Src.Reduce
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Transitive
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Src.Walk
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.Cardinality
public import LeanQbe.T.Examples.Vibesat.Src.Search
public import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes

/-!
# Flat Vibesat Host + Linked Wasm Solver Modules (`Vibesat.Src.Full`)

Combines the `40` upstream Kissat leaf `Src/*.lean` modules (`449` functions) with
`Vibesat.Src.XorGaussWasm` (`18` functions) and `Vibesat.Src.Search` (`5` functions):
- `vibesatHostModule`: open host module (`externs := [vibesat_wasm_extern]`, `exits := []`).
- `topoSortFns`: Kahn topological sort (callees before callers) for lowered Wasm `Mod.fns`.
- `linkGuestWithHost` / `vibesatAllModule`: closed combined module (`externs := []`, `exits := []`).
- Kernel-verified `vibesatHostModule_wf` and `linkGuestWithHost_wf` (`<= std3` axioms,
  `0` `@[expose]` on theorems).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Src.Full

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

/-- Flat concatenation of the `40` Kissat leaf modules + `XorGaussWasm` + `Vibesat.Src.Search`. -/
def vibesatHostFns : List Fn :=
  Float64.fns
  ++ Dimacs.fns
  ++ Limits.fns
  ++ Arena.fns
  ++ Watch.fns
  ++ Heap.fns
  ++ Backtrack.fns
  ++ Clause.fns
  ++ Tiers.fns
  ++ Bump.fns
  ++ Internal.fns
  ++ PropSearch.fns
  ++ Parse.fns
  ++ Collect.fns
  ++ Compact.fns
  ++ Reduce.fns
  ++ Deduce.fns
  ++ Minimize.fns
  ++ Learn.fns
  ++ Analyze.fns
  ++ Decide.fns
  ++ Restart.fns
  ++ Extend.fns
  ++ Lucky.fns
  ++ Vivify.fns
  ++ Backbone.fns
  ++ Transitive.fns
  ++ Substitute.fns
  ++ Dense.fns
  ++ Congruence.fns
  ++ Kitten.fns
  ++ Sweep.fns
  ++ Forward.fns
  ++ Gates.fns
  ++ Definition.fns
  ++ Eliminate.fns
  ++ Factor.fns
  ++ Reorder.fns
  ++ Probe.fns
  ++ Walk.fns
  ++ XorGaussWasm.fns
  ++ Cardinality.fns
  ++ LeanQbe.T.Examples.Vibesat.Src.Search.fns

/-- Open Vibesat host `Module` calling lowered Wasm via `vibesat_wasm_extern`. -/
def vibesatHostModule : LeanQbe.T.Module :=
  { fns := vibesatHostFns, externs := [XorGaussWasm.vibesat_wasm_extern], exits := [] }

def topoSortFnsAux (fuel : Nat) (allowed : List SigEntry)
    (acc rest : List Fn) : List Fn :=
  match fuel, rest with
  | 0, _ => acc ++ rest
  | _, [] => acc
  | k + 1, _ =>
    let ready := rest.filter (fun f => f.checkCallsOk allowed [])
    let later := rest.filter (fun f => !(f.checkCallsOk allowed []))
    if ready.isEmpty then
      acc ++ rest
    else
      let allowed' := allowed ++ ready.map Fn.sig
      topoSortFnsAux k allowed' (acc ++ ready) later

/-- Topological sort of an acyclic function list (callees before callers). -/
def topoSortFns (fns : List Fn) : List Fn :=
  topoSortFnsAux (fns.length + 1) [] [] fns

/-- Closed Vibesat `Module` linking lowered guest `guestFns` (callees-first) below host fns. -/
def linkGuestWithHost (guestFns : List Fn) : LeanQbe.T.Module :=
  { fns := topoSortFns guestFns ++ vibesatHostFns, externs := [], exits := [] }

/-- Closed Vibesat module linked against `GuestBytes.validLoweredRes`. -/
def vibesatAllModule? : Except String LeanQbe.T.Module := do
  let (_, wmod) ← LeanQbe.T.Examples.Vibesat.Wasm.validLoweredRes
  pure (linkGuestWithHost wmod.fns)

/-- Closed Vibesat module linked with valid Wasm guest (falls back to host if decode fails). -/
def vibesatAllModule : LeanQbe.T.Module :=
  match vibesatAllModule? with
  | .ok m => m
  | .error _ => vibesatHostModule

end

public section

theorem vibesatHostModule_fns : vibesatHostModule.fns = vibesatHostFns := rfl

theorem vibesatHostModule_externs :
    vibesatHostModule.externs = [XorGaussWasm.vibesat_wasm_extern] := rfl

theorem vibesatHostModule_noExit : vibesatHostModule.exits = [] := rfl

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

private theorem topoSortFnsAux_mem :
    ∀ fuel allowed acc rest (f : Fn),
      f ∈ topoSortFnsAux fuel allowed acc rest → f ∈ acc ∨ f ∈ rest
  | 0, _, acc, rest, _, hf => List.mem_append.mp hf
  | k + 1, allowed, acc, rest, f, hf => by
    cases hrest : rest with
    | nil =>
      rw [hrest] at hf
      simp only [topoSortFnsAux] at hf
      exact .inl hf
    | cons x xs =>
      rw [hrest] at hf
      dsimp only [topoSortFnsAux] at hf
      split at hf
      · simpa [hrest] using List.mem_append.mp hf
      · have ih := topoSortFnsAux_mem k (allowed ++ _) (acc ++ _) _ f hf
        rcases ih with hacc | hlater
        · rcases List.mem_append.mp hacc with ha | hr
          · exact .inl ha
          · exact .inr (by simpa [hrest] using (List.mem_filter.mp hr).1)
        · exact .inr (by simpa [hrest] using (List.mem_filter.mp hlater).1)

/-- Every function in `topoSortFns fns` comes from `fns`. -/
theorem topoSortFns_mem {fns : List Fn} {f : Fn} (hf : f ∈ topoSortFns fns) : f ∈ fns := by
  rcases topoSortFnsAux_mem (fns.length + 1) [] [] fns f hf with hacc | hrest
  · cases hacc
  · exact hrest

/-- Every function in `vibesatHostModule` is PHOAS well-formed (`Func.Wf`). -/
theorem vibesatHostModule_wf : ∀ f ∈ vibesatHostModule.fns, f.Wf := by
  have h := append_wf Float64.fns_wf Dimacs.fns_wf
  have h := append_wf h Limits.fns_wf
  have h := append_wf h Arena.fns_wf
  have h := append_wf h Watch.fns_wf
  have h := append_wf h Heap.fns_wf
  have h := append_wf h Backtrack.fns_wf
  have h := append_wf h Clause.fns_wf
  have h := append_wf h Tiers.fns_wf
  have h := append_wf h Bump.fns_wf
  have h := append_wf h Internal.fns_wf
  have h := append_wf h PropSearch.fns_wf
  have h := append_wf h Parse.fns_wf
  have h := append_wf h Collect.fns_wf
  have h := append_wf h Compact.fns_wf
  have h := append_wf h Reduce.fns_wf
  have h := append_wf h Deduce.fns_wf
  have h := append_wf h Minimize.fns_wf
  have h := append_wf h Learn.fns_wf
  have h := append_wf h Analyze.fns_wf
  have h := append_wf h Decide.fns_wf
  have h := append_wf h Restart.fns_wf
  have h := append_wf h Extend.fns_wf
  have h := append_wf h Lucky.fns_wf
  have h := append_wf h Vivify.fns_wf
  have h := append_wf h Backbone.fns_wf
  have h := append_wf h Transitive.fns_wf
  have h := append_wf h Substitute.fns_wf
  have h := append_wf h Dense.fns_wf
  have h := append_wf h Congruence.fns_wf
  have h := append_wf h Kitten.fns_wf
  have h := append_wf h Sweep.fns_wf
  have h := append_wf h Forward.fns_wf
  have h := append_wf h Gates.fns_wf
  have h := append_wf h Definition.fns_wf
  have h := append_wf h Eliminate.fns_wf
  have h := append_wf h Factor.fns_wf
  have h := append_wf h Reorder.fns_wf
  have h := append_wf h Probe.fns_wf
  have h := append_wf h Walk.fns_wf
  have h := append_wf h XorGaussWasm.fns_wf
  have h := append_wf h Cardinality.fns_wf
  exact append_wf h LeanQbe.T.Examples.Vibesat.Src.Search.fns_wf

/-- Every function in `linkGuestWithHost guestFns` is `Fn.Wf` when `guestFns` are `Fn.Wf`. -/
theorem linkGuestWithHost_wf {guestFns : List Fn} (hg : ∀ f ∈ guestFns, f.Wf) :
    ∀ f ∈ (linkGuestWithHost guestFns).fns, f.Wf :=
  append_wf (fun f hf => hg f (topoSortFns_mem hf)) vibesatHostModule_wf

end

end LeanQbe.T.Examples.Vibesat.Src.Full
