/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
public import LeanQbe.T.Examples.Cec.Witness.Src.Header
public import LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
public import LeanQbe.T.Examples.Cec.Witness.Src.Check
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
meta import LeanQbe.T.Examples.Cec.Witness.Src.Header
meta import LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
meta import LeanQbe.T.Examples.Cec.Witness.Src.Check
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab

/-!
# Standalone HWMCC Safety-Witness Checker Module (`Cec/Witness/Src/Module.lean`)

Assembles `aigWitnessFns` & `aigWitnessModule` (`23` C0 functions, `externs := []`, `exits := []`):
- Reuses `fd_pch`, `fd_pnum`, `fd_pvarint` (`FrontDoor.Src.Header`) and
  `fd19_hdr_tail`, `fd19_skip_lits`, `fd19_sum_sizes` (`FrontDoor19.Src.Parse19`).
- Adds `wc_aig_fns` (`8` fns) and `wc_chk_fns` (`9` fns).
- Zero Kissat, zero Kitten, zero `cec_check_bytes`, zero externs.

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Witness.Src.Module

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.Witness.Src.Check

@[expose] public section

/-- Reused byte/decimal/varint readers from `FrontDoor.Src.Header`. -/
def wc_reused_hdr_fns : List Fn :=
  [ fd_pch, fd_pnum, fd_pvarint ]

/-- Reused AIGER 1.9 header-tail and property-skipping helpers from `FrontDoor19.Src.Parse19`. -/
def wc_reused_fd19_fns : List Fn :=
  [ fd19_hdr_tail, fd19_skip_lits, fd19_sum_sizes ]

/-- Ordered `23` C0 functions of the standalone HWMCC safety-witness checker. -/
def aigWitnessFns : List Fn :=
  wc_reused_hdr_fns ++ wc_reused_fd19_fns ++ wc_aig_fns ++ wc_chk_fns

/-- Closed standalone safety-witness checker module (`externs := []`, `exits := []`). -/
def aigWitnessModule : Module where
  fns := aigWitnessFns
  externs := []
  exits := []

end

#guard aigWitnessModule.fns.length == 23
#guard (aigWitnessModule.fns.map Fn.name).eraseDups.length == 23
#guard aigWitnessModule.externs.isEmpty
#guard aigWitnessModule.exits.isEmpty
#guard aigWitnessModule.checkAcyclic == true
#guard aigWitnessModule.fns.all (fun f => f.as.length <= 6)

public section

private theorem wc_reused_hdr_fns_wf : ∀ f ∈ wc_reused_hdr_fns, Fn.Wf f := by
  intro f hf
  simp only [wc_reused_hdr_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fd_pch_wf
  · exact fd_pnum_wf
  · exact fd_pvarint_wf

private theorem wc_reused_fd19_fns_wf : ∀ f ∈ wc_reused_fd19_fns, Fn.Wf f := by
  intro f hf
  simp only [wc_reused_fd19_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fd19_hdr_tail_wf
  · exact fd19_skip_lits_wf
  · exact fd19_sum_sizes_wf

theorem aigWitnessFns_wf : ∀ f ∈ aigWitnessFns, Fn.Wf f := by
  intro f hf
  simp only [aigWitnessFns, List.mem_append] at hf
  rcases hf with ((h | h) | h) | h
  · exact wc_reused_hdr_fns_wf f h
  · exact wc_reused_fd19_fns_wf f h
  · exact ParseAig.fns_wf f h
  · exact Check.fns_wf f h

theorem aigWitnessModule_checkAcyclic : aigWitnessModule.checkAcyclic = true := by
  fd_kernel_rfl

theorem aigWitnessModule_fns_length : aigWitnessModule.fns.length = 23 := rfl

end

end LeanQbe.T.Examples.Cec.Witness.Src.Module
