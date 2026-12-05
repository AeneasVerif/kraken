/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
public import LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
public import LeanQbe.T.Examples.Cec.Bmc.Src.Header
public import LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
meta import LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
meta import LeanQbe.T.Examples.Cec.Bmc.Src.Header
meta import LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab

/-!
# AIGER 1.9 `k`-Step BMC Module Assembly (`Cec/Bmc/Src/Module.lean`)

Assembles `aigBmcFns` & `aigBmcModule` (`24` C0 functions, sole extern `cec_check_bytes`):
- Reuses `fd_pch`, `fd_pnum`, `fd_pvarint` (`FrontDoor.Src.Header`), `fd19_hdr_tail`,
  `fd19_skip_lits`, `fd19_sum_sizes` (`FrontDoor19.Src.Parse19`) and the `8` proven AIGER 1.9
  loaders `wc_aig_fns` (`Witness.Src.ParseAig`) by reference.
- Adds `bmc_core_fns` (`9` fns) and `aig_bmc` (`1` fn).

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Bmc.Src.Module

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc

@[expose] public section

/-- Reused byte/decimal/varint readers from `FrontDoor.Src.Header`. -/
def bmc_reused_hdr_fns : List Fn :=
  [ fd_pch, fd_pnum, fd_pvarint ]

/-- Reused AIGER 1.9 header-tail and property-skipping helpers from `FrontDoor19.Src.Parse19`. -/
def bmc_reused_fd19_fns : List Fn :=
  [ fd19_hdr_tail, fd19_skip_lits, fd19_sum_sizes ]

/-- Ordered `23` C0 functions of the standalone AIGER 1.9 `k`-step BMC unroller. -/
def aigBmcBuildFns : List Fn :=
  bmc_reused_hdr_fns ++ bmc_reused_fd19_fns ++ wc_aig_fns ++ bmc_core_fns

/-- Ordered `24` C0 functions including the top-level `aig_bmc`. -/
def aigBmcFns : List Fn :=
  aigBmcBuildFns ++ [aig_bmc]

/-- External callee resolved against `Cec.Src.Module.cecCoreFns`. -/
def aigBmcExterns : List Extern :=
  [⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]

/-- AIGER 1.9 `k`-step BMC module calling `cec_check_bytes`. -/
def aigBmcModule : Module where
  fns := aigBmcFns
  externs := aigBmcExterns
  exits := []

end

#guard aigBmcModule.fns.length == 24
#guard (aigBmcModule.fns.map Fn.name).eraseDups.length == 24
#guard aigBmcModule.exits.isEmpty
#guard aigBmcModule.checkAcyclic == true
#guard aigBmcModule.fns.all (fun f => f.as.length <= 6)

public section

private theorem bmc_reused_hdr_fns_wf : ∀ f ∈ bmc_reused_hdr_fns, Fn.Wf f := by
  intro f hf
  simp only [bmc_reused_hdr_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fd_pch_wf
  · exact fd_pnum_wf
  · exact fd_pvarint_wf

private theorem bmc_reused_fd19_fns_wf : ∀ f ∈ bmc_reused_fd19_fns, Fn.Wf f := by
  intro f hf
  simp only [bmc_reused_fd19_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fd19_hdr_tail_wf
  · exact fd19_skip_lits_wf
  · exact fd19_sum_sizes_wf

theorem aigBmcFns_wf : ∀ f ∈ aigBmcFns, Fn.Wf f := by
  intro f hf
  simp only [aigBmcFns, aigBmcBuildFns, List.mem_append] at hf
  rcases hf with (((h | h) | h) | h) | h
  · exact bmc_reused_hdr_fns_wf f h
  · exact bmc_reused_fd19_fns_wf f h
  · exact LeanQbe.T.Examples.Cec.Witness.Src.ParseAig.fns_wf f h
  · exact Bmc.fns_wf f h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact aig_bmc_wf

theorem aigBmcModule_checkAcyclic : aigBmcModule.checkAcyclic = true := by
  fd_kernel_rfl

theorem aigBmcModule_fns_length : aigBmcModule.fns.length = 24 := rfl

end

end LeanQbe.T.Examples.Cec.Bmc.Src.Module
