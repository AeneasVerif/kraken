/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.Src.Header
public import LeanQbe.T.Examples.Cec.Src.AigStrash
public import LeanQbe.T.Examples.Cec.Src.ConeSat
public import LeanQbe.T.Examples.Cec.Src.ConeSim
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.Header
meta import LeanQbe.T.Examples.Cec.Src.AigStrash
meta import LeanQbe.T.Examples.Cec.Src.ConeSat
meta import LeanQbe.T.Examples.Cec.Src.ConeSim
meta import LeanQbe.T.Examples.Cec.Src.Driver
meta import LeanQbe.T.Examples.Cec.Src.HeaderElab

/-!
# CEC v2 Flat Acyclic Core Module Assembly (`Cec/Src/Module.lean`)

Assembles `cecCoreFns` (`35` C0 functions in callees-first topological order) and
`cecCoreModule` (`12` typed `Extern`s linking `Bitblast.Src.{Aig,Tseitin}` and `Kissat.Src`
Kitten + `kissat_solve_bytes`), with kernel-checked `cecCoreModule_checkAcyclic` and
`cecCoreFns_wf` (`0` LRAT, `0` ARiSCA).

Strictly data-pure (`0` proof/spec/lemma/ISA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Src.Module

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Src.AigStrash
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Src.Driver

@[expose] public section

/-- Ordered `39` functions of the CEC v2 C0 core (`callees-first`). -/
def cecCoreFns : List Fn :=
  cec_hdr_fns ++ cec_strash_fns ++ cec_cone_fns ++ cec_sim_fns ++ cec_driver_fns

/-- Exact `12` external callees resolved against `Bitblast.Src` and `Kissat.Src`. -/
def cecCoreExterns : List Extern :=
  [ ⟨"bv_hash_pair", [i32, i32], [i32]⟩
  , ⟨"bv_dec_len", [i32], [i64]⟩
  , ⟨"bv_lit_bytes", [i32], [i64]⟩
  , ⟨"bv_write_lit", [i64, i32], [i64]⟩
  , ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64]⟩
  , ⟨"bv_write_clause_end", [i64], [i64]⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]⟩
  , ⟨"kitten_max_vars", [i64], [i64]⟩
  , ⟨"kitten_init", [i64, i32], []⟩
  , ⟨"kitten_add_clause", [i64, i64, i32], [.bool]⟩
  , ⟨"kitten_solve", [i64, i64], [i64]⟩
  , ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩ ]

/-- Closed-to-externs acyclic `CEC2`/`CEH2` C0 core module (`exits := []`). -/
def cecCoreModule : Module where
  fns := cecCoreFns
  externs := cecCoreExterns
  exits := []

end

#guard cecCoreModule.fns.length == 39
#guard (cecCoreModule.fns.map Fn.name).eraseDups.length == 39
#guard cecCoreModule.checkAcyclic == true
#guard cecCoreModule.exits.isEmpty
#guard cecCoreModule.fns.all (fun f => f.as.length <= 6)

public section

theorem cecCoreFns_wf : ∀ f ∈ cecCoreFns, Fn.Wf f := by
  intro f hf
  simp only [cecCoreFns, List.mem_append] at hf
  rcases hf with (((h | h) | h) | h) | h
  · exact Header.fns_wf f h
  · exact AigStrash.fns_wf f h
  · exact ConeSat.fns_wf f h
  · exact ConeSim.fns_wf f h
  · exact Driver.fns_wf f h

theorem cecCoreModule_checkAcyclic : cecCoreModule.checkAcyclic = true := by
  cec_kernel_rfl

theorem cecCoreModule_wf : ∀ f ∈ cecCoreModule.fns, Fn.Wf f :=
  cecCoreFns_wf

theorem cecCoreModule_namesNodup : cecCoreModule.namesNodup := by
  simp only [Module.namesNodup, Module.names, cecCoreModule, cecCoreFns,
    cec_hdr_fns, cec_strash_fns, cec_cone_fns, cec_sim_fns, cec_driver_fns]
  decide

end

end LeanQbe.T.Examples.Cec.Src.Module
