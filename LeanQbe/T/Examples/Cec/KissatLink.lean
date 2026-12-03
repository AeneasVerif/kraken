/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.ModuleLink
public import LeanQbe.T.InlinePlanLemmas
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Proof.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Cec.Proofs.Full
public import LeanQbe.T.Examples.Cec.Proofs.BvLink
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Kissat.Proof.Internal.SpecBridge
import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecBridge

/-!
# Closed CEC v2 + Bitblast Core + Kissat Linking (`Cec.KissatLink`)

Lives **outside `Cec/Proofs/`** (per R3, keeping `Cec/Proofs/*` free of legacy `Kissat.Proof.*`
imports). Composes any verified Kissat module `K` (`ModuleOk Kissat.Proof.Full.fullEnv K` with
`K.fns.map Fn.sig = kissatModule.fns.map Fn.sig`, `K.externs = []`, `K.exits = []`), the
`63`-function Bitblast core (`bbCoreX_moduleOk`), and the `35`-function CEC core (`cec_moduleOk`)
into a closed `0`-extern, `0`-exit module `(K.fns ++ bbCoreFns) ++ cecCoreFns`:
- `cecLinkedModOf K`, `cecLinkedEnvOf K`, `cecLinked_moduleOk` (parametric over `K`),
- `cecLinkedMod` / `cecLinked_uninl_moduleOk` (`K := kissatModule`, `419 + 63 + 35 = 517` fns),
- `cecPlanLinkedMod` / `cecPlanLinked_moduleOk` (`K := kissatModule.inlinePlan fullPlan`),
- `cec_check_bytes_linked_sound` (`Env.ofModule`, `XPost := False`, `<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.KissatLink

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proof.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.AigStrash
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.BvLink

/-! ## 1. Linked Module & Environment Definitions -/

/-- Intermediate linked module `K.link bbCoreModule` (`K.fns ++ bbCoreFns`). -/
@[expose] def cecKbCoreModOf (K : Module) : Module :=
  K.link bbCoreModule

/-- Intermediate linked environment combining `Kissat.Proof.Full.fullEnv` and `bbCoreEnvX`. -/
@[expose] def cecKbCoreEnvOf (K : Module) : Env :=
  Env.linkUnion K fullEnv bbCoreModule bbCoreEnvX

/-- Closed linked CEC v2 module `(K.link bbCoreModule).link cecCoreModule`
(`(K.fns ++ bbCoreFns) ++ cecCoreFns`, `externs = K.externs`, `exits = []`). -/
@[expose] def cecLinkedModOf (K : Module) : Module :=
  (cecKbCoreModOf K).link cecCoreModule

/-- Closed linked CEC v2 environment combining `cecKbCoreEnvOf K` and `cecEnv`. -/
@[expose] def cecLinkedEnvOf (K : Module) : Env :=
  Env.linkUnion (cecKbCoreModOf K) (cecKbCoreEnvOf K) cecCoreModule cecEnv

/-- Un-inlined closed linked CEC v2 module (`419 + 63 + 35 = 517` functions, `0` externs). -/
@[expose] def cecLinkedMod : Module :=
  cecLinkedModOf kissatModule

/-- Un-inlined closed linked CEC v2 environment. -/
@[expose] def cecLinkedEnv : Env :=
  cecLinkedEnvOf kissatModule

/-- Plan-inlined closed linked CEC v2 module matching M4 `KLinked.kbCoreMod ++ cecCoreFns`. -/
@[expose] def cecPlanLinkedMod : Module :=
  cecLinkedModOf (kissatModule.inlinePlan fullPlan)

/-- Plan-inlined closed linked CEC v2 environment. -/
@[expose] def cecPlanLinkedEnv : Env :=
  cecLinkedEnvOf (kissatModule.inlinePlan fullPlan)

/-! ## 2. Name Disjointness & Extern Signature Resolution -/

private def isBvName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: _ =>
    b0.toBitVec.toNat == 98 && b1.toBitVec.toNat == 118 && b2.toBitVec.toNat == 95
  | _ => false

private def isCecName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    b0.toBitVec.toNat == 99 && b1.toBitVec.toNat == 101 &&
    b2.toBitVec.toNat == 99 && b3.toBitVec.toNat == 95
  | _ => false

private theorem bb_all_bv_not_cec :
    (bbCoreModule.fns.map Fn.name).all (fun s => isBvName s && !isCecName s) = true := by
  t_kernel_rfl

private theorem cec_all_cec :
    (cecCoreModule.fns.map Fn.name).all isCecName = true := by
  t_kernel_rfl

private theorem kissat_no_bv_cec :
    (fullSpecs.map SpecEntry.name).all (fun s => !isBvName s && !isCecName s) = true := by
  t_kernel_rfl

private theorem bb_disj_kissat :
    ∀ s ∈ bbCoreModule.fns.map Fn.name, s ∉ kissatModule.fns.map Fn.name := by
  intro s hs hK
  rw [← fullSpecs_names] at hK
  have h1 := List.all_eq_true.mp bb_all_bv_not_cec s hs
  have h2 := List.all_eq_true.mp kissat_no_bv_cec s hK
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  rw [h1.1] at h2
  cases h2.1

private theorem cec_disj_kissat :
    ∀ s ∈ cecCoreModule.fns.map Fn.name, s ∉ kissatModule.fns.map Fn.name := by
  intro s hs hK
  rw [← fullSpecs_names] at hK
  have h1 := List.all_eq_true.mp cec_all_cec s hs
  have h2 := List.all_eq_true.mp kissat_no_bv_cec s hK
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  rw [h1] at h2
  cases h2.2

private theorem cec_disj_bb :
    ∀ s ∈ cecCoreModule.fns.map Fn.name, s ∉ bbCoreModule.fns.map Fn.name := by
  intro s hs hB
  have h1 := List.all_eq_true.mp cec_all_cec s hs
  have h2 := List.all_eq_true.mp bb_all_bv_not_cec s hB
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  rw [h1] at h2
  cases h2.2

private theorem unitUnsatTrace_to_legacy {mv : Nat} {vals : List (BitVec 8)}
    {bs : List UInt8} {nc : Nat} (h : Kissat.Spec.UnitUnsatTrace mv vals bs nc) :
    Kissat.Proof.Spec.UnitUnsatTrace mv vals bs nc := by
  induction h with
  | conflict hl hpc hv htail => exact Kissat.Proof.Spec.UnitUnsatTrace.conflict hl hpc hv htail
  | step hl hpc hv _ ih => exact Kissat.Proof.Spec.UnitUnsatTrace.step hl hpc hv ih

private theorem solveBytes_spec_to_legacy :
    Kissat.Spec.Search.solveBytesSpec.Le Kissat.Proof.Spec.Solver.solveBytesSpec := by
  rintro ⟨cp, cl, wp, wl, fuel, ⟨⟩⟩ m Q X ⟨⟨bs, w⟩, R, hpre, hm, hQ⟩
  refine ⟨⟨bs, w⟩, R, hpre, hm, fun ⟨r, ()⟩ () m' hp hm' => ?_⟩
  refine hQ (r, ()) () m' ⟨hp.1, hp.2.1, fun hu => hp.2.2 ?_⟩ hm'
  rcases hu with ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, unitUnsatTrace_to_legacy h7⟩

private theorem mem_fn_sig_of_getElem? {fs : List Fn} {i : Nat} {fn : Fn}
    (h : fs[i]? = some fn) : fn.sig ∈ fs.map Fn.sig :=
  List.mem_map.mpr ⟨fn, List.mem_of_getElem? h, rfl⟩

private theorem sig_bb_hash_pair :
    ("bv_hash_pair", [i32, i32], [i32]) ∈ bbCoreModule.fns.map Fn.sig :=
  List.mem_map.mpr ⟨bvHashPairFn, bvHashPairFn_mem_bbCore, rfl⟩

private theorem sig_bb_dec_len :
    ("bv_dec_len", [i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[16]? =
      some ⟨"bv_dec_len", [i32], [i64], Bitblast.Src.Tseitin.bv_dec_len_body⟩)

private theorem sig_bb_lit_bytes :
    ("bv_lit_bytes", [i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[17]? =
      some ⟨"bv_lit_bytes", [i32], [i64], Bitblast.Src.Tseitin.bv_lit_bytes_body⟩)

private theorem sig_bb_write_lit :
    ("bv_write_lit", [i64, i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[19]? =
      some ⟨"bv_write_lit", [i64, i32], [i64], Bitblast.Src.Tseitin.bv_write_lit_body⟩)

private theorem sig_bb_write_dimacs_hdr :
    ("bv_write_dimacs_hdr", [i64, i32, i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[20]? =
      some ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64],
        Bitblast.Src.Tseitin.bv_write_dimacs_hdr_body⟩)

private theorem sig_bb_write_clause_end :
    ("bv_write_clause_end", [i64], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[21]? =
      some ⟨"bv_write_clause_end", [i64], [i64], Bitblast.Src.Tseitin.bv_write_clause_end_body⟩)

private theorem mem_kissatFns_of_internal {fn : Fn} (h : fn ∈ Kissat.Src.Internal.fns) :
    fn ∈ kissatModule.fns := by
  rw [kissatModule_fns]
  unfold kissatFns
  iterate 30 apply List.mem_append_left
  exact List.mem_append_right _ h

private theorem mem_kissatFns_of_kitten {fn : Fn} (h : fn ∈ Kissat.Src.Kitten.fns) :
    fn ∈ kissatModule.fns := by
  rw [kissatModule_fns]
  unfold kissatFns
  iterate 10 apply List.mem_append_left
  exact List.mem_append_right _ h

private theorem sig_k_init_ws :
    ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Kissat.Src.Internal.kissat_init_workspace_body⟩,
     mem_kissatFns_of_internal (List.mem_of_getElem? (rfl : Kissat.Src.Internal.fns[11]? = _)),
     rfl⟩

private theorem sig_k_kitten_max_vars :
    ("kitten_max_vars", [i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kitten_max_vars", [i64], [i64], Kissat.Src.Kitten.kitten_max_vars_body⟩,
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[0]? = _)),
     rfl⟩

private theorem sig_k_kitten_init :
    ("kitten_init", [i64, i32], []) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kitten_init", [i64, i32], [], Kissat.Src.Kitten.kitten_init_body⟩,
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[2]? = _)),
     rfl⟩

private theorem sig_k_kitten_add_clause :
    ("kitten_add_clause", [i64, i64, i32], [.bool]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kitten_add_clause", [i64, i64, i32], [.bool], Kissat.Src.Kitten.kitten_add_clause_body⟩,
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[5]? = _)),
     rfl⟩

private theorem sig_k_kitten_solve :
    ("kitten_solve", [i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kitten_solve", [i64, i64], [i64], Kissat.Src.Kitten.kitten_solve_body⟩,
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[11]? = _)),
     rfl⟩

private theorem sig_k_solve_bytes :
    ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr ⟨fullSolveBytesFn, fullSolveBytesFn_mem, rfl⟩

private theorem names_eq_of_fnSigs_eq {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    K.fns.map Fn.name = kissatModule.fns.map Fn.name := by
  have := congrArg (List.map Prod.fst) hSigs
  simpa [List.map_map, Function.comp_def, Fn.sig] using this

/-! ## 3. Parametric & Instantiated `ModuleOk` Theorems -/

/-- Step 1: Link `(K, fullEnv)` with `(bbCoreModule, bbCoreEnvX)`. -/
theorem cecKbCore_moduleOk (K : Module)
    (hOk : ModuleOk fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    ModuleOk (cecKbCoreEnvOf K) (cecKbCoreModOf K) := by
  have hNames := names_eq_of_fnSigs_eq hSigs
  refine ModuleOk.link hOk bbCoreX_moduleOk hEx rfl ?_ (fun _ h => nomatch h) (fun _ h => nomatch h)
  intro s hs hK
  simp only [Module.names, hExt, List.map_nil, List.append_nil, hNames] at hK
  exact bb_disj_kissat s hs hK

private theorem mem_kb_sigs_of_bb {K : Module} {s : SigEntry}
    (h : s ∈ bbCoreModule.fns.map Fn.sig) : s ∈ (cecKbCoreModOf K).sigs :=
  List.mem_append_left _ (by
    rw [cecKbCoreModOf, Module.link, List.map_append]
    exact List.mem_append_right _ h)

private theorem mem_kb_sigs_of_k {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) {s : SigEntry}
    (h : s ∈ kissatModule.fns.map Fn.sig) : s ∈ (cecKbCoreModOf K).sigs :=
  List.mem_append_left _ (by
    rw [cecKbCoreModOf, Module.link, List.map_append, hSigs]
    exact List.mem_append_left _ h)

private theorem mem_k_sigs {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) {s : SigEntry}
    (h : s ∈ kissatModule.fns.map Fn.sig) : s ∈ K.sigs :=
  List.mem_append_left _ (hSigs.symm ▸ h)

private theorem fullEnv_noExit_all :
    ∀ f as bs xs m Q X X',
      fullEnv f as bs xs m Q X → fullEnv f as bs xs m Q X' :=
  Env.ofTable_noExit fullSpecs_noExit

/-- Parametric closed `ModuleOk` for `cecLinkedModOf K` over any verified Kissat module `K`
having the same function signatures as `kissatModule` (`0` externs, `0` exits). -/
theorem cecLinked_moduleOk (K : Module)
    (hOk : ModuleOk fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    ModuleOk (cecLinkedEnvOf K) (cecLinkedModOf K) := by
  have hKb := cecKbCore_moduleOk K hOk hExt hEx hSigs
  have hNames := names_eq_of_fnSigs_eq hSigs
  refine ModuleOk.link hKb cec_moduleOk rfl rfl ?_ ?_ ?_
  · intro s hs hKbM
    simp only [cecKbCoreModOf, Module.link, Module.names, hExt, List.map_nil, List.append_nil,
      List.map_append, hNames, List.mem_append] at hKbM
    rcases hKbM with hK | hB
    · exact cec_disj_kissat s hs hK
    · exact cec_disj_bb s hs hB
  · intro s hs
    simp only [cecCoreModule, cecCoreExterns, List.map_cons, List.map_nil, Extern.sig,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_kb_sigs_of_bb sig_bb_hash_pair
    · exact mem_kb_sigs_of_bb sig_bb_dec_len
    · exact mem_kb_sigs_of_bb sig_bb_lit_bytes
    · exact mem_kb_sigs_of_bb sig_bb_write_lit
    · exact mem_kb_sigs_of_bb sig_bb_write_dimacs_hdr
    · exact mem_kb_sigs_of_bb sig_bb_write_clause_end
    · exact mem_kb_sigs_of_k hSigs sig_k_init_ws
    · exact mem_kb_sigs_of_k hSigs sig_k_kitten_max_vars
    · exact mem_kb_sigs_of_k hSigs sig_k_kitten_init
    · exact mem_kb_sigs_of_k hSigs sig_k_kitten_add_clause
    · exact mem_kb_sigs_of_k hSigs sig_k_kitten_solve
    · exact mem_kb_sigs_of_k hSigs sig_k_solve_bytes
  · intro e he xs m Q X h
    simp only [cecCoreModule, cecCoreExterns, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Env.linkUnion_inr sig_bb_hash_pair
        (bbCoreEnvX_bv_hash_pair (X := X) (cecEnv_elim_at 39 _ rfl h))
    · exact Env.linkUnion_inr sig_bb_dec_len
        (bbCoreEnvX_row_at 16 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecEnv_elim_at 40 _ rfl h))
    · exact Env.linkUnion_inr sig_bb_lit_bytes
        (bbCoreEnvX_row_at 17 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecEnv_elim_at 41 _ rfl h))
    · exact Env.linkUnion_inr sig_bb_write_lit
        (bbCoreEnvX_row_at 19 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecEnv_elim_at 42 _ rfl h))
    · exact Env.linkUnion_inr sig_bb_write_dimacs_hdr
        (bbCoreEnvX_row_at 20 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecEnv_elim_at 43 _ rfl h))
    · exact Env.linkUnion_inr sig_bb_write_clause_end
        (bbCoreEnvX_row_at 21 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecEnv_elim_at 44 _ rfl h))
    · exact Env.linkUnion_inl (mem_k_sigs hSigs sig_k_init_ws)
        (Kissat.Proof.Internal.fullEnv_has_kissat_init_workspace xs m Q X
          (cecEnv_elim_at 45 _ rfl h))
    · exact Env.linkUnion_inl (mem_k_sigs hSigs sig_k_kitten_max_vars)
        (Kissat.Proof.Kitten.fullEnv_has_kitten_max_vars xs m Q X
          (cecEnv_elim_at 46 _ rfl h))
    · exact Env.linkUnion_inl (mem_k_sigs hSigs sig_k_kitten_init)
        (Kissat.Proof.Kitten.fullEnv_has_kitten_init xs m Q X
          (cecEnv_elim_at 47 _ rfl h))
    · exact Env.linkUnion_inl (mem_k_sigs hSigs sig_k_kitten_add_clause)
        (Kissat.Proof.Kitten.fullEnv_has_kitten_add_clause xs m Q X
          (cecEnv_elim_at 48 _ rfl h))
    · exact Env.linkUnion_inl (mem_k_sigs hSigs sig_k_kitten_solve)
        (Kissat.Proof.Kitten.fullEnv_has_kitten_solve xs m Q X
          (cecEnv_elim_at 49 _ rfl h))
    · exact Env.linkUnion_inl (mem_k_sigs hSigs sig_k_solve_bytes)
        (Kissat.Proof.Full.fullEnv_solve_bytes_of
          (solveBytes_spec_to_legacy xs m Q X (cecEnv_elim_at 50 _ rfl h)))

/-- Un-inlined closed `ModuleOk` (`K := kissatModule`). -/
theorem cecLinked_uninl_moduleOk : ModuleOk cecLinkedEnv cecLinkedMod :=
  cecLinked_moduleOk kissatModule full_moduleOk rfl rfl rfl

/-- Plan-inlined closed `ModuleOk` (`K := kissatModule.inlinePlan fullPlan`, ready for M4). -/
theorem cecPlanLinked_moduleOk : ModuleOk cecPlanLinkedEnv cecPlanLinkedMod := by
  refine cecLinked_moduleOk (kissatModule.inlinePlan fullPlan)
    (Module.inlinePlan_ok fullPlan full_moduleOk) rfl rfl ?_
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil] at hs
  exact hs

/-! ## 4. Top-Level Linked Soundness & Entry Membership -/

theorem cecLinkedEnvOf_noExit (K : Module) :
    ∀ f as bs xs m Q X X',
      cecLinkedEnvOf K f as bs xs m Q X → cecLinkedEnvOf K f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ =>
      Env.linkUnion_noExit
        (fun f as bs xs m Q X X' _ => fullEnv_noExit_all f as bs xs m Q X X')
        (fun f as bs xs m Q X X' _ => bbCoreEnvX_noExit f as bs xs m Q X X')
        f as bs xs m Q X X')
    (fun f as bs xs m Q X X' _ => cecEnv_noExit f as bs xs m Q X X')

theorem cecCheckBytesFn_mem_linked (K : Module) :
    cecCheckBytesFn ∈ (cecLinkedModOf K).fns :=
  List.mem_append_right _ (by
    rw [cecCoreModule_fns_split]
    exact List.mem_append_right _ List.mem_cons_self)

theorem cecLinkedEnvOf_cecCheckBytesSpec (K : Module)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : cecCheckBytesSpec xs m Q X) :
    cecLinkedEnvOf K "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X := by
  have hsig : ("cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      cecCoreModule.fns.map Fn.sig := by
    rw [cecCoreModule_fns_split, List.map_append]
    exact List.mem_append_right _ List.mem_cons_self
  exact Env.linkUnion_inr hsig
    (cecEnv_row_at 38
      ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩
      rfl (fun _ _ _ _ hs => hs) xs m Q X h)

/-- Parametric top-level linked WP soundness for `cec_check_bytes` under
`Env.ofModule (cecLinkedModOf K) (cecLinkedEnvOf K)` (`XPost := False`). -/
theorem cec_check_bytes_linked_sound_of (K : Module)
    (hOk : ModuleOk fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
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
    Func.wp (Env.ofModule (cecLinkedModOf K) (cecLinkedEnvOf K))
      Src.Driver.cec_check_bytes_body
      (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q (fun _ _ _ _ => False) := by
  have hMod := (cecLinked_moduleOk K hOk hExt hEx hSigs).ofModule
  have hmem := cecCheckBytesFn_mem_linked K
  have hsig : cecCheckBytesFn.sig ∈ (cecLinkedModOf K).sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hmem)
  exact hMod.wp_mem hmem
    ⟨hsig, cecLinkedEnvOf_cecCheckBytesSpec K
      ⟨probBs, hintsBs, workBs, R, hplen, hhlen, hwlen, hm, hQ⟩⟩

/-- Closed un-inlined top-level WP soundness for `cec_check_bytes` under
`Env.ofModule cecLinkedMod cecLinkedEnv` (`0` externs, `0` exits, `XPost := False`). -/
theorem cec_check_bytes_linked_sound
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
    Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
      Src.Driver.cec_check_bytes_body
      (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q (fun _ _ _ _ => False) :=
  cec_check_bytes_linked_sound_of kissatModule full_moduleOk rfl rfl rfl
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs R m Q
    hplen hhlen hwlen hm hQ

/-- Closed plan-inlined top-level WP soundness for `cec_check_bytes` under
`Env.ofModule cecPlanLinkedMod cecPlanLinkedEnv` (`0` externs, `0` exits, `XPost := False`). -/
theorem cec_check_bytes_planLinked_sound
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
    Func.wp (Env.ofModule cecPlanLinkedMod cecPlanLinkedEnv)
      Src.Driver.cec_check_bytes_body
      (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q (fun _ _ _ _ => False) := by
  refine cec_check_bytes_linked_sound_of (kissatModule.inlinePlan fullPlan)
    (Module.inlinePlan_ok fullPlan full_moduleOk) rfl rfl ?_
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs R m Q
    hplen hhlen hwlen hm hQ
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil] at hs
  exact hs

end LeanQbe.T.Examples.Cec.KissatLink
