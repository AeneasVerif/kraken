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
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab

/-!
# CEC Front-Door Acyclic Module Assembly (`Cec/FrontDoor/Src/Module.lean`)

Assembles:
- `cecFrontDoorReducerFns` & `cecFrontDoorReducerModule`: standalone `20`-fn reducer
  (`cec_build_aiger_step_miter` and callees, `externs := []`, `exits := []`, zero Kissat/Kitten).
- `cecFrontDoorPairFns` & `cecFrontDoorPairModule`: `21`-fn wrapper adding
  `cec_check_aiger_pair` (`externs := [cec_check_bytes]`).

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Src.Module

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter

@[expose] public section

/-- Ordered `19` C0 functions of the standalone AIGER-to-`CEC2` step-miter reducer. -/
def cecFrontDoorReducerFns : List Fn :=
  fd_hdr_fns ++ fd_aig_fns ++ fd_step_fns

/-- Closed standalone reducer module (`externs := []`, `exits := []`). -/
def cecFrontDoorReducerModule : Module where
  fns := cecFrontDoorReducerFns
  externs := []
  exits := []

/-- Ordered `20` C0 functions including `cec_check_aiger_pair`. -/
def cecFrontDoorPairFns : List Fn :=
  cecFrontDoorReducerFns ++ fd_pair_fns

/-- External callee resolved against `Cec.Src.Module.cecCoreFns`. -/
def cecFrontDoorPairExterns : List Extern :=
  [⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]

/-- Front-door module calling `cec_check_bytes`. -/
def cecFrontDoorPairModule : Module where
  fns := cecFrontDoorPairFns
  externs := cecFrontDoorPairExterns
  exits := []

end

#guard cecFrontDoorReducerModule.fns.length == 19
#guard (cecFrontDoorReducerModule.fns.map Fn.name).eraseDups.length == 19
#guard cecFrontDoorReducerModule.externs.isEmpty
#guard cecFrontDoorReducerModule.exits.isEmpty
#guard cecFrontDoorReducerModule.checkAcyclic == true
#guard cecFrontDoorReducerModule.fns.all (fun f => f.as.length <= 6)

#guard cecFrontDoorPairModule.fns.length == 20
#guard (cecFrontDoorPairModule.fns.map Fn.name).eraseDups.length == 20
#guard cecFrontDoorPairModule.exits.isEmpty
#guard cecFrontDoorPairModule.checkAcyclic == true
#guard cecFrontDoorPairModule.fns.all (fun f => f.as.length <= 6)

public section

theorem cecFrontDoorReducerFns_wf : ∀ f ∈ cecFrontDoorReducerFns, Fn.Wf f := by
  intro f hf
  simp only [cecFrontDoorReducerFns, fd_hdr_fns, fd_aig_fns, fd_step_fns,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact fd_rd32_wf
  · exact fd_wr32_wf
  · exact fd_rd32_at_wf
  · exact fd_pch_wf
  · exact fd_pnum_wf
  · exact fd_pvarint_wf
  · exact fd_parse_aig_hdr_wf
  · exact fd_remap_gold_lit_wf
  · exact fd_remap_impl_lit_wf
  · exact fd_parse_latches_wf
  · exact fd_parse_outs_wf
  · exact fd_emit_ands_wf
  · exact fd_scan_rmap_wf
  · exact fd_setup_layout_wf
  · exact fd_fill_tables_wf
  · exact fd_emit_po_pairs_wf
  · exact fd_emit_latch_pairs_wf
  · exact fd_init_ctx_wf
  · exact cec_build_aiger_step_miter_wf

theorem cecFrontDoorPairFns_wf : ∀ f ∈ cecFrontDoorPairFns, Fn.Wf f := by
  intro f hf
  simp only [cecFrontDoorPairFns, List.mem_append] at hf
  rcases hf with hred | hpair
  · exact cecFrontDoorReducerFns_wf f hred
  · simp only [fd_pair_fns, List.mem_cons, List.not_mem_nil, or_false] at hpair
    subst hpair
    exact cec_check_aiger_pair_wf

theorem cecFrontDoorReducerModule_checkAcyclic : cecFrontDoorReducerModule.checkAcyclic = true := by
  fd_kernel_rfl

theorem cecFrontDoorPairModule_checkAcyclic : cecFrontDoorPairModule.checkAcyclic = true := by
  fd_kernel_rfl

end

end LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
