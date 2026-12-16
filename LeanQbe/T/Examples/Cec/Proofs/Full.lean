/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Cec.Spec.Header
public import LeanQbe.T.Examples.Cec.Spec.AigStrash
public import LeanQbe.T.Examples.Cec.Spec.ConeSat
public import LeanQbe.T.Examples.Cec.Spec.ConeSim
public import LeanQbe.T.Examples.Cec.Spec.Driver
public import LeanQbe.T.Examples.Cec.Proofs.AigStrash.HtLemmas
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Search
import LeanQbe.T.Examples.Cec.Proofs.Header
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.cec_mk_and
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.cec_aig_xor
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.cec_aig_or
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.cec_strash_step
import LeanQbe.T.Examples.Cec.Proofs.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.cec_sim_cut_word
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.cec_sim_map_cut_cone
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.cec_sim_chunk
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.cec_check_equiv_sim
import LeanQbe.T.Examples.Cec.Proofs.Driver

/-!
# CEC v2 Core Module Composition & Top-Level WP Soundness (`Cec.Proofs.Full`)

Composes the `5` upward-only `SegCert` segment hubs (`Proofs.Header`, `Proofs.AigStrash`,
`Proofs.ConeSat`, `Proofs.ConeSim`, `Proofs.Driver`) into
`cec_moduleOk : ModuleOk cecEnv cecCoreModule` (`39` defined functions + `12` `FullMem`-free
extern rows, `0` waivers, `0` `Kissat.Proof.*` imports, `0` `public section`) and derives
`cec_check_bytes_sound` (`XPost := False`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.AigStrash

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.AigStrash
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.Header

@[expose] public def deps : List SpecEntry :=
  [ ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩
  , ⟨"bv_hash_pair", [i32, i32], [i32], cecBvHashPairSpec, true⟩ ]

public theorem specs_sigs :
    Spec.AigStrash.specs.map SpecEntry.sig = cec_strash_fns.map Fn.sig := rfl

public theorem cert :
    SegCert deps cec_strash_fns Spec.AigStrash.specs := by
  intro Γ hDeps hSat
  have hMkAnd := hSat.has (List.mem_of_getElem? (i := 0) rfl) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩,
      cec_mk_and_wp Γ (hDeps.has (List.mem_of_getElem? (i := 1) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_aig_xor_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_aig_or_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_strash_step_wp Γ (hDeps.has (List.mem_of_getElem? (i := 0) rfl) (by xfree)) hMkAnd⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.AigStrash

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat

/-- External callee contracts consumed by `Cec.Src.ConeSim.cec_sim_fns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"cec_hint_u32", [i64], [.bool, i32], cecHintU32Spec, true⟩
  , ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩
  , ⟨"cec_read_cone", [i64, i32], [.bool], cecReadConeSpec, true⟩
  , ⟨"cec_clear_local", [i64, i32], [], cecClearLocalSpec, true⟩ ]

public theorem specs_sigs :
    Spec.ConeSim.specs.map SpecEntry.sig = cec_sim_fns.map Fn.sig := rfl

/-- Full segment certificate for all `4` C0 functions in `Cec.Src.ConeSim`. -/
public theorem cert :
    SegCert deps cec_sim_fns Spec.ConeSim.specs := by
  intro Γ hDeps hSat
  have hClear := hDeps.has (List.mem_of_getElem? (i := 3) rfl) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, cec_sim_cut_word_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_sim_map_cut_cone_wp Γ (hDeps.has (List.mem_of_getElem? (i := 0) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 2) rfl) (by xfree)) hClear⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_sim_chunk_wp Γ (hSat.has (List.mem_of_getElem? (i := 0) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_check_equiv_sim_wp Γ (hDeps.has (List.mem_of_getElem? (i := 1) rfl) (by xfree))
        (hSat.has (List.mem_of_getElem? (i := 1) rfl) (by xfree)) hClear
        (hSat.has (List.mem_of_getElem? (i := 2) rfl) (by xfree))⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSim

namespace LeanQbe.T.Examples.Cec.Proofs.Full

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Src.AigStrash
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.AigStrash
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Search

/-! ## 1. Canonical `51`-Row Specification Table (`39` Own + `12` Externs) -/

/-- Own `39`-row specification table matching `cecCoreModule.fns` 1-to-1 (`0..5` Header,
`6..9` AigStrash, `10..22` ConeSat, `23..26` ConeSim, `27..38` Driver). -/
@[expose] public def cecOwnSpecs : List SpecEntry :=
  Spec.Header.specs ++ Spec.AigStrash.specs ++ Spec.ConeSat.specs ++
    Spec.ConeSim.specs ++ Spec.Driver.specs

/-- `12`-row extern contract table matching `cecCoreExterns` 1-to-1 (`FullMem`-free). -/
@[expose] public def cecExternRows : List SpecEntry :=
  [ ⟨"bv_hash_pair", [i32, i32], [i32], cecBvHashPairSpec, true⟩
  , ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩
  , ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩
  , ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩
  , ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩
  , ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceSpec, true⟩
  , ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩
  , ⟨"kitten_init", [i64, i32], [], kittenInitSpec, true⟩
  , ⟨"kitten_add_clause", [i64, i64, i32], [.bool], kittenAddClauseSpec, true⟩
  , ⟨"kitten_solve", [i64, i64], [i64], kittenSolveSpec, true⟩
  , ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], solveBytesSpec, true⟩ ]

/-- Full `51`-row canonical specification table (`39` own + `12` externs). -/
@[expose] public def cecSpecTable : List SpecEntry :=
  cecOwnSpecs ++ cecExternRows

/-- Canonical `Env` for `cecCoreModule`. -/
@[expose] public def cecEnv : Env :=
  Env.ofTable cecSpecTable

/-- Callee prefix before `cec_check_bytes` inside `cecCoreModule.fns` (`38` functions). -/
@[expose] public def cecPre : List Fn :=
  cec_hdr_fns ++ cec_strash_fns ++ cec_cone_fns ++ cec_sim_fns ++ cec_driver_fns.take 11

/-- Top-level `cec_check_bytes` entry function matching slot `38` of `cecCoreModule.fns`. -/
@[expose] public def cecCheckBytesFn : Fn :=
  ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], Src.Driver.cec_check_bytes_body⟩

/-- Restricted `Env` visible to `cec_check_bytes` (`38` internal callees + `12` externs). -/
@[expose] public def cecSolvedEnv : Env :=
  Env.restrict cecEnv (cecPre.map Fn.sig ++ cecCoreExterns.map Extern.sig)

/-! ## 2. Table Structural Lemmas (`length`, `nodup`, `noExit`, Row Intro/Elim) -/

public theorem cecSpecTable_length : cecSpecTable.length = 51 := rfl

public theorem cecSpecTable_nodup : (cecSpecTable.map SpecEntry.name).Nodup := by
  show ([ "cec_rd32", "cec_rd32_at", "cec_next_u32", "cec_hint_u32", "cec_subst_lit"
    , "cec_read_cone", "cec_mk_and", "cec_aig_xor", "cec_aig_or", "cec_strash_step"
    , "cec_map_local", "cec_clear_local", "cec_assign_cone_vars", "cec_init_kitten"
    , "cec_fill_gate_lits", "cec_cone_refute_kitten", "cec_cone_dimacs_bytes"
    , "cec_write_cone_dimacs", "cec_cone_refute_kissat", "cec_cone_refute"
    , "cec_check_equiv_sat", "cec_fold_miter_xor", "cec_check_output_sat"
    , "cec_sim_cut_word", "cec_sim_map_cut_cone", "cec_sim_chunk", "cec_check_equiv_sim"
    , "cec_compute_layout", "cec_init_tables", "cec_parse_gates", "cec_parse_outs"
    , "cec_parse_problem", "cec_eval_orig_cex", "cec_check_cex_pi", "cec_exec_hint_op"
    , "cec_check_empty_hints", "cec_init_ctx", "cec_run_ctx", "cec_check_bytes"
    , "bv_hash_pair", "bv_dec_len", "bv_lit_bytes", "bv_write_lit"
    , "bv_write_dimacs_hdr", "bv_write_clause_end", "kissat_init_workspace"
    , "kitten_max_vars", "kitten_init", "kitten_add_clause", "kitten_solve"
    , "kissat_solve_bytes" ] : List String).Nodup
  decide

public theorem cecSpecTable_noExit : ∀ e ∈ cecSpecTable, e.noExit = true := by
  intro e he
  simp only [cecSpecTable, cecOwnSpecs, cecExternRows,
    Spec.Header.specs, Spec.AigStrash.specs, Spec.ConeSat.specs,
    Spec.ConeSim.specs, Spec.Driver.specs,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((he | he) | he) | he) | he) | he
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> rfl
  · rcases he with rfl | rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem cecEnv_noExit :
    ∀ f as bs xs m Q X X',
      cecEnv f as bs xs m Q X → cecEnv f as bs xs m Q X' :=
  Env.ofTable_noExit cecSpecTable_noExit

public theorem cecEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : cecSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → cecEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) cecSpecTable_nodup (hno xs m Q X h)

public theorem ofTable_elim_of_nodup {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons e' es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (Env.ofTable_cons_self _ _ _ _ _ _).mp h
    · have hne : e'.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      exact ih hmem hnd.2 ((Env.ofTable_cons_ne hne _ _ _ _).mp h)

/-- Invert `cecEnv` at row index `i` into the row's effective specification `e.eff`. -/
public theorem cecEnv_elim_at (i : Nat) (e : SpecEntry)
    (hi : cecSpecTable[i]? = some e := by rfl)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : cecEnv e.name e.as e.rs xs m Q X) : e.eff xs m Q X :=
  ofTable_elim_of_nodup (List.mem_of_getElem? hi) cecSpecTable_nodup h

/-! ## 3. Segment Composition & `cec_moduleOk` -/

private theorem cecEnv_sat_self : cecEnv.Sat cecSpecTable :=
  Env.Sat.ofTable_self cecSpecTable_nodup

private theorem cecEnv_sat_strashDeps : cecEnv.Sat Proofs.AigStrash.deps := by
  intro e he xs m Q X h
  simp only [Proofs.AigStrash.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact cecEnv_row_at 4 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 39 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h

private theorem cecEnv_sat_coneDeps : cecEnv.Sat Proofs.ConeSat.deps := by
  intro e he xs m Q X h
  simp only [Proofs.ConeSat.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact cecEnv_row_at 4 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 5 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 7 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 8 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 40 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 41 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 42 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 43 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 44 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 45 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 46 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 47 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 48 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 49 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 50 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h

private theorem cecEnv_sat_coneSimDeps : cecEnv.Sat Proofs.ConeSim.deps := by
  intro e he xs m Q X h
  simp only [Proofs.ConeSim.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact cecEnv_row_at 3 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 4 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 5 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 11 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h

private theorem cecEnv_sat_driverDeps : cecEnv.Sat Proofs.Driver.deps := by
  intro e he xs m Q X h
  simp only [Proofs.Driver.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cecEnv_row_at 0 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 2 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 3 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 9 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 13 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 19 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 20 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 21 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 22 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecEnv_row_at 26 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h

private theorem cecCoreModule_fns_nodup : (cecCoreModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic cecCoreModule_checkAcyclic

/-- All `39` C0 functions of `cecCoreModule` implement `cecSpecTable`. -/
public theorem cec_tableImpl : TableImpl cecEnv cecCoreModule.fns cecSpecTable := by
  have hOwn := Env.Sat.left cecEnv_sat_self
  have hHACS := Env.Sat.left hOwn
  have hHAC := Env.Sat.left hHACS
  have hHA := Env.Sat.left hHAC
  have hH := Proofs.Header.cert cecEnv (Env.Sat.nil cecEnv) (Env.Sat.left hHA)
  have hA := Proofs.AigStrash.cert cecEnv cecEnv_sat_strashDeps (Env.Sat.right hHA)
  have hC := Proofs.ConeSat.cert cecEnv cecEnv_sat_coneDeps (Env.Sat.right hHAC)
  have hS := Proofs.ConeSim.cert cecEnv cecEnv_sat_coneSimDeps (Env.Sat.right hHACS)
  have hD := Proofs.Driver.cert cecEnv cecEnv_sat_driverDeps (Env.Sat.right hOwn)
  have hH_A := TableImpl.append_sigs hH Proofs.Header.specs_sigs hA
  have hH_AC := TableImpl.append_sigs hH_A
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.AigStrash.specs_sigs]) hC
  have hH_ACS := TableImpl.append_sigs hH_AC
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.AigStrash.specs_sigs,
      Proofs.ConeSat.specs_sigs]) hS
  have hAll39 := TableImpl.append_sigs hH_ACS
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.AigStrash.specs_sigs,
      Proofs.ConeSat.specs_sigs, Proofs.ConeSim.specs_sigs]) hD
  have hLen : cecCoreModule.fns.length = cecOwnSpecs.length := rfl
  exact List.append_nil cecCoreModule.fns ▸
    TableImpl.append (f₁ := cecCoreModule.fns) (r₁ := cecOwnSpecs)
      (f₂ := []) (r₂ := cecExternRows) hAll39 hLen trivial

/-- Closed-to-externs `ModuleOk` for `cecCoreModule` (`39` fns + `12` `FullMem`-free externs). -/
public theorem cec_moduleOk : ModuleOk cecEnv cecCoreModule :=
  Module.moduleOk_of_checkAcyclic cecCoreModule_checkAcyclic cecCoreModule_wf
    (Env.ofTable_sound cecCoreModule_fns_nodup cec_tableImpl)

public theorem cecCoreModule_fns_split :
    cecCoreModule.fns = cecPre ++ [cecCheckBytesFn] :=
  rfl

/-- Top-level `cec_check_bytes` WP soundness (`XPost := False`) under `cecEnv` restricted to
the `38` internal callees and `12` declared externs. -/
public theorem cec_check_bytes_sound
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ R) m)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = workCap.toNat →
      (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
      (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
      (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
      (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ R) m' →
      Q (res, ()) m') :
    Func.wp cecSolvedEnv Src.Driver.cec_check_bytes_body
      (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q (fun _ _ _ _ => False) :=
  cec_moduleOk.wp_restrict (fn := cecCheckBytesFn) cecCoreModule_fns_split
    (cecEnv_row_at 38
      ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩
      (by rfl) (by intro _ _ _ _ h; exact h)
      (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q (fun _ _ _ _ => False)
      ⟨probBs, hintsBs, workBs, R, hplen, hhlen, hwlen, hm, hQ⟩)

end LeanQbe.T.Examples.Cec.Proofs.Full
