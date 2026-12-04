/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Src.HybModule
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge
public import LeanQbe.T.Examples.Cec.Proofs.Full
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge
import LeanQbe.T.Logic.FrameCalc

/-!
# CEC v2 Hybrid Module Composition & Top-Level WP Soundness (`Cec.Proofs.HybFull`)

Composes `Proofs.Full.cec_moduleOk` (`39` core functions) and `Proofs.ArtBridge.cert` (`14`
certificate-opaque ARiSCA cut-cone bridge functions) into
`cecHyb_moduleOk : ModuleOk cecHybEnv cecHybModule` (`53` defined functions + `13` `FullMem`-free
extern rows, `0` waivers, `0` `Kissat.Proof.*` imports, `0` `public section`) and derives
`cec_check_bytes_hybrid_sound` (`XPost := False`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.HybFull

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Src.HybModule
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Arisca.Spec.Module

/-! ## 1. Canonical `66`-Row Hybrid Specification Table (`53` Own + `13` Externs) -/

/-- Own `53`-row specification table matching `cecHybModule.fns` 1-to-1 (`0..38` core + `39..52`
`ArtBridge`, with slot `52 = cec_check_bytes_hybrid`). -/
@[expose] public def cecHybOwnSpecs : List SpecEntry :=
  cecOwnSpecs ++ Spec.ArtBridge.specs

/-- `13`-row extern contract table matching `cecHybExterns` 1-to-1 (`12` core externs +
`arisca_full_solve_and_check_aig`). -/
@[expose] public def cecHybExternRows : List SpecEntry :=
  cecExternRows ++
    [⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩]

/-- Full `66`-row canonical hybrid specification table (`53` own + `13` externs). -/
@[expose] public def cecHybSpecTable : List SpecEntry :=
  cecHybOwnSpecs ++ cecHybExternRows

/-- Canonical `Env` for `cecHybModule`. -/
@[expose] public def cecHybEnv : Env :=
  Env.ofTable cecHybSpecTable

/-- Callee prefix before `cec_check_bytes_hybrid` inside `cecHybModule.fns` (`52` functions). -/
@[expose] public def cecHybPre : List Fn :=
  cecCoreFns ++ cec_art_fns.take 13

/-- Top-level `cec_check_bytes_hybrid` entry function matching slot `52` of `cecHybModule.fns`. -/
@[expose] public def cecCheckBytesHybridFn : Fn :=
  ⟨"cec_check_bytes_hybrid", [i64, i64, i64, i64, i64, i64], [i64],
    Src.ArtBridge.cec_check_bytes_hybrid_body⟩

/-- Restricted `Env` visible to `cec_check_bytes_hybrid` (`52` internal callees + `13` externs). -/
@[expose] public def cecHybSolvedEnv : Env :=
  Env.restrict cecHybEnv (cecHybPre.map Fn.sig ++ cecHybExterns.map Extern.sig)

/-! ## 2. Table Structural Lemmas (`length`, `nodup`, `noExit`, Row Intro/Elim) -/

public theorem cecHybSpecTable_length : cecHybSpecTable.length = 66 := rfl

public theorem cecHybSpecTable_nodup : (cecHybSpecTable.map SpecEntry.name).Nodup := by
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
    , "cec_art_read_pairs", "cec_art_map_cut", "cec_art_build_cone", "cec_art_map_olit"
    , "cec_art_read_targets", "cec_art_commit", "cec_check_equiv_art_cut"
    , "cec_art_read_aux", "cec_art_read_aux_olits", "cec_check_equiv_art_cut_aux"
    , "cec_re_strash", "cec_exec_hint_op_hybrid", "cec_run_ctx_hybrid"
    , "cec_check_bytes_hybrid"
    , "bv_hash_pair", "bv_dec_len", "bv_lit_bytes", "bv_write_lit"
    , "bv_write_dimacs_hdr", "bv_write_clause_end", "kissat_init_workspace"
    , "kitten_max_vars", "kitten_init", "kitten_add_clause", "kitten_solve"
    , "kissat_solve_bytes", "arisca_full_solve_and_check_aig" ] : List String).Nodup
  decide

public theorem cecHybSpecTable_noExit : ∀ e ∈ cecHybSpecTable, e.noExit = true := by
  intro e he
  rcases List.mem_append.mp he with hOwn | hExt
  · rcases List.mem_append.mp hOwn with hCore | hArt
    · exact cecSpecTable_noExit e (List.mem_append_left _ hCore)
    · simp only [Spec.ArtBridge.specs, List.mem_cons, List.not_mem_nil, or_false] at hArt
      rcases hArt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> rfl
  · rcases List.mem_append.mp hExt with hCoreExt | hArisca
    · exact cecSpecTable_noExit e (List.mem_append_right _ hCoreExt)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hArisca
      subst hArisca
      rfl

public theorem cecHybEnv_noExit :
    ∀ f as bs xs m Q X X',
      cecHybEnv f as bs xs m Q X → cecHybEnv f as bs xs m Q X' :=
  Env.ofTable_noExit cecHybSpecTable_noExit

public theorem cecHybEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : cecHybSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → cecHybEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) cecHybSpecTable_nodup (hno xs m Q X h)

private theorem ofTable_elim_of_nodup {tbl : List SpecEntry} {e : SpecEntry}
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

/-- Invert `cecHybEnv` at row index `i` into the row's effective specification `e.eff`. -/
public theorem cecHybEnv_elim_at (i : Nat) (e : SpecEntry)
    (hi : cecHybSpecTable[i]? = some e := by rfl)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : cecHybEnv e.name e.as e.rs xs m Q X) : e.eff xs m Q X :=
  ofTable_elim_of_nodup (List.mem_of_getElem? hi) cecHybSpecTable_nodup h

/-! ## 3. Core Lifting, `ArtBridge` Composition & `cecHyb_moduleOk` -/

private theorem env_ofTable_sub {t1 t2 : List SpecEntry}
    (hsub : ∀ e ∈ t1, e ∈ t2) (hnd2 : (t2.map SpecEntry.name).Nodup) :
    ∀ f as bs xs m Q X, Env.ofTable t1 f as bs xs m Q X → Env.ofTable t2 f as bs xs m Q X := by
  intro f as bs xs m Q X h
  induction t1 with
  | nil => exact h.elim
  | cons e es ih =>
    rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, hrest⟩
    · exact Env.ofTable_of_mem (hsub e List.mem_cons_self) hnd2 heff
    · exact ih (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hrest

private theorem cecSpecTable_mem_hyb {e : SpecEntry} (he : e ∈ cecSpecTable) :
    e ∈ cecHybSpecTable := by
  rcases List.mem_append.mp he with hOwn | hExt
  · exact List.mem_append_left _ (List.mem_append_left _ hOwn)
  · exact List.mem_append_right _ (List.mem_append_left _ hExt)

/-- Every contract valid in `cecEnv` embeds directly into `cecHybEnv`. -/
public theorem cecEnv_le_cecHybEnv :
    ∀ f as bs xs m Q X, cecEnv f as bs xs m Q X → cecHybEnv f as bs xs m Q X :=
  env_ofTable_sub (fun _ he => cecSpecTable_mem_hyb he) cecHybSpecTable_nodup

private theorem tableImpl_cecCore_aux :
    ∀ (pre fs : List Fn) (rows : List SpecEntry),
      cecCoreModule.fns = pre ++ fs →
      rows.map SpecEntry.sig = fs.map Fn.sig →
      (∀ e ∈ rows, e ∈ cecSpecTable) →
      TableImpl cecHybEnv fs rows
  | _, [], [], _, _, _ => trivial
  | _, [], _ :: _, _, hsig, _ => by simp at hsig
  | _, _ :: _, [], _, hsig, _ => by simp at hsig
  | pre, f :: fs, r :: rows, hsplit, hsig, hmem => by
    simp only [List.map_cons, List.cons.injEq] at hsig
    obtain ⟨hs0, hsrest⟩ := hsig
    rcases r with ⟨rname, ras, rrs, rspec, rno⟩
    rcases f with ⟨fname, fas, frs, fbody⟩
    simp only [SpecEntry.sig, Fn.sig, Prod.mk.injEq] at hs0
    rcases hs0 with ⟨rfl, rfl, rfl⟩
    have hr_in : SpecEntry.mk rname ras rrs rspec rno ∈ cecSpecTable :=
      hmem _ List.mem_cons_self
    have hfn := cec_moduleOk.fnsOk pre ⟨rname, ras, rrs, fbody⟩ fs hsplit
    refine ⟨⟨⟨rfl, rfl, rfl⟩, fun xs m Q X hsp => ?_⟩,
      tableImpl_cecCore_aux (pre ++ [⟨rname, ras, rrs, fbody⟩]) fs rows
        (by rw [hsplit, List.append_assoc]; rfl) hsrest
        (fun e he => hmem e (List.mem_cons_of_mem _ he))⟩
    have hcore : cecEnv rname ras rrs xs m Q X :=
      Env.ofTable_of_mem hr_in cecSpecTable_nodup hsp
    have hwp_core := hfn.2.2 xs m Q X hcore
    exact wp_env_agree_of_callsOk
      (hfn.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units ras))
      hfn.2.1 (fun g as bs _ xs' m' P' E' hg => cecEnv_le_cecHybEnv g as bs xs' m' P' E' hg)
      m hwp_core

private theorem cecOwnSpecs_sigs :
    cecOwnSpecs.map SpecEntry.sig = cecCoreFns.map Fn.sig := by
  decide

private theorem cecHyb_tableImpl_core :
    TableImpl cecHybEnv cecCoreFns cecOwnSpecs :=
  tableImpl_cecCore_aux [] cecCoreFns cecOwnSpecs rfl cecOwnSpecs_sigs
    (fun _ he => List.mem_append_left _ he)

private theorem cecHybEnv_sat_self : cecHybEnv.Sat cecHybSpecTable :=
  Env.Sat.ofTable_self cecHybSpecTable_nodup

private theorem cecHybEnv_sat_artDeps : cecHybEnv.Sat Proofs.ArtBridge.deps := by
  intro e he xs m Q X h
  simp only [Proofs.ArtBridge.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cecHybEnv_row_at 3 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecHybEnv_row_at 4 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecHybEnv_row_at 6 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecHybEnv_row_at 5 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecHybEnv_row_at 11 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecHybEnv_row_at 34 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecHybEnv_row_at 36 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecHybEnv_row_at 37 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact cecHybEnv_row_at 65 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h

private theorem tableImpl_append_trailing {Γ : Env} :
    ∀ {fs : List Fn} {r₁ r₂ : List SpecEntry},
      fs.length = r₁.length → TableImpl Γ fs r₁ → TableImpl Γ fs (r₁ ++ r₂)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, ⟨h, t⟩ =>
    ⟨h, tableImpl_append_trailing (Nat.succ.inj hl) t⟩

private theorem cecHybModule_fns_nodup : (cecHybModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic cecHybModule_checkAcyclic

/-- All `53` C0 functions of `cecHybModule` implement `cecHybSpecTable`. -/
public theorem cecHyb_tableImpl : TableImpl cecHybEnv cecHybModule.fns cecHybSpecTable := by
  have hOwn := Env.Sat.left cecHybEnv_sat_self
  have hArt := Proofs.ArtBridge.cert cecHybEnv cecHybEnv_sat_artDeps (Env.Sat.right hOwn)
  have hAll53 := TableImpl.append_sigs cecHyb_tableImpl_core cecOwnSpecs_sigs hArt
  have hLen : cecHybModule.fns.length = cecHybOwnSpecs.length := rfl
  exact tableImpl_append_trailing hLen hAll53

/-- Closed-to-externs `ModuleOk` for `cecHybModule` (`53` fns + `13` `FullMem`-free externs). -/
public theorem cecHyb_moduleOk : ModuleOk cecHybEnv cecHybModule :=
  Module.moduleOk_of_checkAcyclic cecHybModule_checkAcyclic cecHybModule_wf
    (Env.ofTable_sound cecHybModule_fns_nodup cecHyb_tableImpl)

public theorem cecHybModule_fns_split :
    cecHybModule.fns = cecHybPre ++ [cecCheckBytesHybridFn] :=
  rfl

/-- Top-level `cec_check_bytes_hybrid` WP soundness (`XPost := False`) under `cecHybEnv` restricted
to the `52` internal callees and `13` declared externs. -/
public theorem cec_check_bytes_hybrid_sound
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ R) m)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = d.work_cap.toNat →
      (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
      (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
      (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
      (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
        bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
        cecWasmMem vmCtx memBase memCap ⋆ R) m' →
      Q (res, ()) m') :
    Func.wp cecHybSolvedEnv Src.ArtBridge.cec_check_bytes_hybrid_body
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False) :=
  cecHyb_moduleOk.wp_restrict (fn := cecCheckBytesHybridFn) cecHybModule_fns_split
    (cecHybEnv_row_at 52
      ⟨"cec_check_bytes_hybrid", [i64, i64, i64, i64, i64, i64], [i64],
        cecCheckBytesHybridSpec, true⟩
      (by rfl) (by intro _ _ _ _ h; exact h)
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False)
      ⟨d, probBs, hintsBs, workBs, memBase, memCap, R, hplen, hhlen, hwlen, hm, hQ⟩)

end LeanQbe.T.Examples.Cec.Proofs.HybFull
