/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab

/-!
# CEC AIGER 1.9 Front-Door Acyclic Module Assembly (`Cec/FrontDoor19/Src/Module.lean`)

Assembles:
- `cecFd19ReducerFns` & `cecFd19ReducerModule`: standalone `27`-fn reducer
  (`cec_build_aiger19_step_miter` and callees, `externs := []`, `exits := []`, zero Kissat/Kitten).
- `cecFd19PairFns` & `cecFd19PairModule`: `28`-fn wrapper adding
  `cec_check_aiger19_pair` (`externs := [cec_check_bytes]`).

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset

@[expose] public section

/-- Reused AIGER 1.0/1.9 parser/emitter functions from `Cec.FrontDoor.Src`. -/
def fd19_reused_aig_fns : List Fn :=
  [ fd_remap_gold_lit, fd_remap_impl_lit, fd_parse_latches, fd_parse_outs, fd_emit_ands ]

/-- Reused RMAP1/layout/emitter step functions from `Cec.FrontDoor.Src`. -/
def fd19_reused_step_fns : List Fn :=
  [ fd_scan_rmap, fd_setup_layout, fd_fill_tables, fd_emit_po_pairs, fd_emit_latch_pairs ]

/-- Ordered `27` C0 functions of the standalone AIGER 1.9-to-`CEC2` step-miter reducer. -/
def cecFd19ReducerFns : List Fn :=
  fd_hdr_fns ++ fd19_parse_fns ++ fd19_reused_aig_fns ++ fd19_reused_step_fns ++ fd19_reset_fns

/-- Closed standalone AIGER 1.9 reducer module (`externs := []`, `exits := []`). -/
def cecFd19ReducerModule : Module where
  fns := cecFd19ReducerFns
  externs := []
  exits := []

/-- Ordered `28` C0 functions including `cec_check_aiger19_pair`. -/
def cecFd19PairFns : List Fn :=
  cecFd19ReducerFns ++ fd19_pair_fns

/-- External callee resolved against `Cec.Src.Module.cecCoreFns`. -/
def cecFd19PairExterns : List Extern :=
  [⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]

/-- AIGER 1.9 front-door module calling `cec_check_bytes`. -/
def cecFd19PairModule : Module where
  fns := cecFd19PairFns
  externs := cecFd19PairExterns
  exits := []

end

#guard cecFd19ReducerModule.fns.length == 27
#guard (cecFd19ReducerModule.fns.map Fn.name).eraseDups.length == 27
#guard cecFd19ReducerModule.externs.isEmpty
#guard cecFd19ReducerModule.exits.isEmpty
#guard cecFd19ReducerModule.checkAcyclic == true
#guard cecFd19ReducerModule.fns.all (fun f => f.as.length <= 6)

#guard cecFd19PairModule.fns.length == 28
#guard (cecFd19PairModule.fns.map Fn.name).eraseDups.length == 28
#guard cecFd19PairModule.exits.isEmpty
#guard cecFd19PairModule.checkAcyclic == true
#guard cecFd19PairModule.fns.all (fun f => f.as.length <= 6)

public section

private theorem fd19_reused_aig_fns_wf : ∀ f ∈ fd19_reused_aig_fns, Fn.Wf f := by
  intro f hf
  simp only [fd19_reused_aig_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact fd_remap_gold_lit_wf
  · exact fd_remap_impl_lit_wf
  · exact fd_parse_latches_wf
  · exact fd_parse_outs_wf
  · exact fd_emit_ands_wf

private theorem fd19_reused_step_fns_wf : ∀ f ∈ fd19_reused_step_fns, Fn.Wf f := by
  intro f hf
  simp only [fd19_reused_step_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact fd_scan_rmap_wf
  · exact fd_setup_layout_wf
  · exact fd_fill_tables_wf
  · exact fd_emit_po_pairs_wf
  · exact fd_emit_latch_pairs_wf

theorem cecFd19ReducerFns_wf : ∀ f ∈ cecFd19ReducerFns, Fn.Wf f := by
  intro f hf
  simp only [cecFd19ReducerFns, List.mem_append] at hf
  rcases hf with (((h | h) | h) | h) | h
  · exact LeanQbe.T.Examples.Cec.FrontDoor.Src.Header.fns_wf f h
  · exact Parse19.fns_wf f h
  · exact fd19_reused_aig_fns_wf f h
  · exact fd19_reused_step_fns_wf f h
  · exact CheckReset.fns_wf f h

theorem cecFd19PairFns_wf : ∀ f ∈ cecFd19PairFns, Fn.Wf f := by
  intro f hf
  simp only [cecFd19PairFns, List.mem_append] at hf
  rcases hf with hred | hpair
  · exact cecFd19ReducerFns_wf f hred
  · simp only [fd19_pair_fns, List.mem_cons, List.not_mem_nil, or_false] at hpair
    subst hpair
    exact cec_check_aiger19_pair_wf

theorem cecFd19ReducerModule_checkAcyclic : cecFd19ReducerModule.checkAcyclic = true := by
  fd_kernel_rfl

theorem cecFd19PairModule_checkAcyclic : cecFd19PairModule.checkAcyclic = true := by
  fd_kernel_rfl

end

end LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
