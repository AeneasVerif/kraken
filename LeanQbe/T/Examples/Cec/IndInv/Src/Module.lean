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
public import LeanQbe.T.Examples.Cec.IndInv.Src.Header
public import LeanQbe.T.Examples.Cec.IndInv.Src.IndInv
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
meta import LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
meta import LeanQbe.T.Examples.Cec.IndInv.Src.Header
meta import LeanQbe.T.Examples.Cec.IndInv.Src.IndInv
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab

/-!
# AIGER 1.9 Inductive-Invariant Checker Module Assembly (`Cec/IndInv/Src/Module.lean`)

Assembles `aigIndInvFns` & `aigIndInvModule` (`27` C0 functions, sole extern `cec_check_bytes`):
- Reuses `fd_pch`, `fd_pnum`, `fd_pvarint` (`FrontDoor.Src.Header`), `fd19_hdr_tail`,
  `fd19_skip_lits`, `fd19_sum_sizes` (`FrontDoor19.Src.Parse19`), and the `8` proven AIGER 1.9
  loaders `wc_aig_fns` (`Witness.Src.ParseAig`) by reference.
- Adds `ii_core_fns` (`12` fns) and `aiger_indinv_check_bytes` (`1` fn).

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.IndInv.Src.Module

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv

@[expose] public section

/-- Reused byte/decimal/varint readers from `FrontDoor.Src.Header`. -/
def ii_reused_hdr_fns : List Fn :=
  [ fd_pch, fd_pnum, fd_pvarint ]

/-- Reused AIGER 1.9 header-tail and property-skipping helpers from `FrontDoor19.Src.Parse19`. -/
def ii_reused_fd19_fns : List Fn :=
  [ fd19_hdr_tail, fd19_skip_lits, fd19_sum_sizes ]

/-- Ordered `26` C0 functions of the inductive-invariant miter builder. -/
def aigIndInvBuildFns : List Fn :=
  ii_reused_hdr_fns ++ ii_reused_fd19_fns ++ wc_aig_fns ++ ii_core_fns

/-- Ordered `27` C0 functions including the top-level `aiger_indinv_check_bytes`. -/
def aigIndInvFns : List Fn :=
  aigIndInvBuildFns ++ [aiger_indinv_check_bytes]

/-- Sole external callee resolved against `Cec.Src.Module.cecCoreFns`. -/
def aigIndInvExterns : List Extern :=
  [⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]

/-- AIGER 1.9 inductive-invariant checker module calling `cec_check_bytes`. -/
def aigIndInvModule : Module where
  fns := aigIndInvFns
  externs := aigIndInvExterns
  exits := []

end

#guard aigIndInvModule.fns.length == 27
#guard (aigIndInvModule.fns.map Fn.name).eraseDups.length == 27
#guard aigIndInvModule.exits.isEmpty
#guard aigIndInvModule.checkAcyclic == true
#guard aigIndInvModule.fns.all (fun f => f.as.length <= 6)

public section

private theorem ii_reused_hdr_fns_wf : ∀ f ∈ ii_reused_hdr_fns, Fn.Wf f := by
  intro f hf
  simp only [ii_reused_hdr_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fd_pch_wf
  · exact fd_pnum_wf
  · exact fd_pvarint_wf

private theorem ii_reused_fd19_fns_wf : ∀ f ∈ ii_reused_fd19_fns, Fn.Wf f := by
  intro f hf
  simp only [ii_reused_fd19_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fd19_hdr_tail_wf
  · exact fd19_skip_lits_wf
  · exact fd19_sum_sizes_wf

theorem aigIndInvFns_wf : ∀ f ∈ aigIndInvFns, Fn.Wf f := by
  intro f hf
  simp only [aigIndInvFns, aigIndInvBuildFns, List.mem_append] at hf
  rcases hf with (((h | h) | h) | h) | h
  · exact ii_reused_hdr_fns_wf f h
  · exact ii_reused_fd19_fns_wf f h
  · exact LeanQbe.T.Examples.Cec.Witness.Src.ParseAig.fns_wf f h
  · exact IndInv.fns_wf f h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact aiger_indinv_check_bytes_wf

theorem aigIndInvModule_checkAcyclic : aigIndInvModule.checkAcyclic = true := by
  fd_kernel_rfl

theorem aigIndInvModule_fns_length : aigIndInvModule.fns.length = 27 := rfl

end

end LeanQbe.T.Examples.Cec.IndInv.Src.Module
