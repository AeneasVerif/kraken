/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Cec.Src.ArtBridge
meta import LeanQbe.T.Examples.Cec.Src.HeaderElab

/-!
# CEC v2 Hybrid Acyclic Module Assembly (`Cec/Src/HybModule.lean`)

Assembles `cecHybFns` (`35 + 10 = 45` C0 functions in callees-first topological order) and
`cecHybModule` (`12 + 1 = 13` typed `Extern`s linking `Bitblast.Src`, `Kissat.Src`, and
`arisca_full_solve_and_check_aig` from `Arisca.WasmFull.Module`), with kernel-checked
`cecHybModule_checkAcyclic`, `cecHybModule_wf`, and `cecHybModule_namesNodup`.

Strictly data-pure (`0` proof/spec/lemma/ISA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Src.HybModule

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.ArtBridge

@[expose] public section

/-- Ordered `45` functions of the CEC v2 hybrid C0 module (`cecCoreFns ++ cec_art_fns`). -/
def cecHybFns : List Fn :=
  cecCoreFns ++ cec_art_fns

/-- Exact `13` external callees (`cecCoreExterns ++ [arisca_full_solve_and_check_aig]`). -/
def cecHybExterns : List Extern :=
  cecCoreExterns ++
    [⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]⟩]

/-- Closed-to-externs acyclic hybrid `CEC2`/`CEH2` C0 module (`exits := []`). -/
def cecHybModule : Module where
  fns := cecHybFns
  externs := cecHybExterns
  exits := []

end

#guard cecHybModule.fns.length == 49
#guard (cecHybModule.fns.map Fn.name).eraseDups.length == 49
#guard cecHybModule.checkAcyclic == true
#guard cecHybModule.exits.isEmpty
#guard cecHybModule.fns.all (fun f => f.as.length <= 6)

public section

theorem cecHybFns_wf : ∀ f ∈ cecHybFns, Fn.Wf f := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact cecCoreFns_wf f h
  · exact cec_art_fns_wf f h

theorem cecHybModule_checkAcyclic : cecHybModule.checkAcyclic = true := by
  cec_kernel_rfl

theorem cecHybModule_wf : ∀ f ∈ cecHybModule.fns, Fn.Wf f :=
  cecHybFns_wf

theorem cecHybModule_namesNodup : cecHybModule.namesNodup := by
  simp only [Module.namesNodup, Module.names, cecHybModule, cecHybFns, cecCoreFns,
    Header.cec_hdr_fns, AigStrash.cec_strash_fns, ConeSat.cec_cone_fns, ConeSim.cec_sim_fns,
    Driver.cec_driver_fns, cec_art_fns]
  decide

end

end LeanQbe.T.Examples.Cec.Src.HybModule
