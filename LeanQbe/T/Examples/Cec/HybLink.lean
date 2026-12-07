/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.ModuleLink
public import LeanQbe.T.LinkLfp
public import LeanQbe.T.InlinePlanLemmas
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Arisca.WasmFull.Spec
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
public import LeanQbe.T.Examples.Cec.Src.HybModule
public import LeanQbe.T.Examples.Cec.Proofs.HybFull
public import LeanQbe.T.Examples.Cec.Proofs.BvLink
public import LeanQbe.T.Examples.Cec.Proofs.FullNv
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes

/-!
# Hybrid CEC v2 + Bitblast/ARiSCA + Kissat Linking & Non-Vacuity (`Cec.HybLink`)

Composes:
1. `baHostMod` (`114` fns = `47` WasmFull ARiSCA + `63` Bitblast Core + `4` ArtSolver, `1` Wasm
   extern `wasmGuestExtern`, with `baFullEnvX` discharging CEC's exact `cecBvHashPairSpec`),
2. any verified Kissat module `K` (`419` fns, un-inlined `kissatModule` or
   `kissatModule.inlinePlan fullPlan`, deduplicating the shared pure helper `u64_mul128` via
   `kissatNoMul128ModOf K` to `418` fns + extern `u64_mul128` discharged by ARiSCA's stronger
   exact `u64Mul128Spec`), and
3. `cecHybModule` (`45` fns = `35` core + `10` ArtBridge, `13` externs),

into a `577`-function acyclic host module `(baHostMod.link (kissatNoMul128ModOf K)).link
cecHybModule` whose ONLY remaining extern is `wasmGuestExtern` (`"arisca_wasm_solve_aig"` with
`wasmSolveAigSpec`):
- `cecHybLinked_moduleOk` & `cecHybPlanLinked_moduleOk` (`0` `ModuleOk` hypotheses),
- `cec_check_bytes_hybrid_linked_sound` & `cec_check_bytes_hybrid_planLinked_sound` parameterized
  solely by `(Γguest : Env) (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec)` under
  least-fixed-point operational module semantics `cecHybExecEnv Γguest` (`0` `ModuleOk` hypotheses),
- `cec_check_bytes_hybrid_nv_accept` (`ret = 20#64`) & `cec_check_bytes_hybrid_nv_cex`
  (`ret = 10#64`): kernel-verified concrete `768`-byte `Mem 64` non-vacuity witnesses (`0`
  `ModuleOk` hypotheses, `<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.HybLink

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Spec.Lib
open LeanQbe.T.Examples.Arisca.Spec.Module
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Src.HybModule
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.AigStrash
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.BvLink
open LeanQbe.T.Examples.Cec.Proofs.HybFull
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.NvKit

/-! ## 1. `baHostMod` Exact `bv_hash_pair` Environment Extension (`baFullEnvX`) -/

/-- `baHostMod` environment: `baFullEnv` enriched with CEC's exact `cecBvHashPairSpec` row at
`"bv_hash_pair"` (`0` Bitblast Src/Spec edits). -/
@[expose] def baFullEnvX : Env :=
  fun f as bs xs m Q X =>
    Bitblast.Proofs.AriscaFull.baFullEnv f as bs xs m Q X ∨
      (f = "bv_hash_pair" ∧
        ∃ (ha : as = [i32, i32]) (hr : bs = [i32]),
          cecBvHashPairSpec (ha ▸ xs) m (hr ▸ Q) X)

theorem bvHashPairFn_mem_baHost : bvHashPairFn ∈ baHostMod.fns :=
  List.mem_of_getElem? (rfl : baHostMod.fns[51]? = some bvHashPairFn)

theorem baFullEnvX_of_baFullEnv {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Bitblast.Proofs.AriscaFull.baFullEnv f as bs xs m Q X) :
    baFullEnvX f as bs xs m Q X :=
  Or.inl h

theorem baFullEnvX_bv_hash_pair {xs : Tup Val [i32, i32]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (h : cecBvHashPairSpec xs m Q X) :
    baFullEnvX "bv_hash_pair" [i32, i32] [i32] xs m Q X :=
  Or.inr ⟨rfl, rfl, rfl, h⟩

theorem baFullEnvX_row_at (i : Nat) (e : SpecEntry)
    (hi : Bitblast.Proofs.AriscaFull.baFullSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → baFullEnvX e.name e.as e.rs xs m Q X :=
  fun xs m Q X h => Or.inl (Bitblast.Proofs.AriscaFull.baFullEnv_row_at i e hi hno xs m Q X h)

theorem baFullEnvX_noExit :
    ∀ f as bs xs m Q X X',
      baFullEnvX f as bs xs m Q X → baFullEnvX f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases h with hba | ⟨hnm, ha, hr, hh⟩
  · exact Or.inl (Bitblast.Proofs.AriscaFull.baFullEnv_noExit f as bs xs m Q X X' hba)
  · exact Or.inr ⟨hnm, ha, hr, cecBvHashPairSpec_xfree _ m _ X X' hh⟩

/-- `ModuleOk` for `baHostMod` (`114` fns + `wasmGuestExtern`) under `baFullEnvX`. -/
theorem baHostModX_moduleOk : ModuleOk baFullEnvX baHostMod := by
  have hnd : (baHostMod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp Bitblast.Proofs.AriscaFull.baHostMod_ok.nodup).1
  refine ModuleOk.extend_env Bitblast.Proofs.AriscaFull.baHostMod_ok
    (fun _ _ _ _ _ _ _ h => Or.inl h) ?_
  intro pre fn post hsplit xs m Q X h'
  rcases h' with hba | ⟨hnm, ha, hr, hh⟩
  · exact Or.inl hba
  · have hmem : fn ∈ baHostMod.fns :=
      hsplit ▸ List.mem_append_right _ List.mem_cons_self
    have heq : fn = bvHashPairFn := fn_eq_of_mem_nodup hnd hmem bvHashPairFn_mem_baHost hnm
    subst heq
    exact Or.inr (bv_hash_pair_exact_wp baFullEnvX xs m Q X hh)

/-! ## 2. Linked Hybrid Module & Environment Definitions -/

/-- Shared 64×64→128 multiply extern signature deduplicated between `baHostMod` (slot `3`,
exact `Arisca.Spec.Header.u64Mul128Spec`) and `kissatModule` (slot `10`, pure
`Kissat.Spec.Float64.u64Mul128Spec`). -/
@[expose] def u64Mul128Extern : Extern :=
  ⟨"u64_mul128", [i64, i64], [i64, i64]⟩

/-- Kissat module with duplicate `u64_mul128` promoted to a single typed extern (`418` fns). -/
@[expose] def kissatNoMul128ModOf (K : Module) : Module :=
  { fns := K.fns.filter (fun fn => fn.name != "u64_mul128")
  , externs := [u64Mul128Extern]
  , exits := [] }

/-- Step-1 linked module `baHostMod.link (kissatNoMul128ModOf K)` (`114 + 418 = 532` fns,
`externs = [wasmGuestExtern]`, `exits = []`). -/
@[expose] def cecBaKModOf (K : Module) : Module :=
  baHostMod.link (kissatNoMul128ModOf K)

/-- Step-1 linked environment combining `baFullEnvX` and `Kissat.Proofs.Full.fullEnv`. -/
@[expose] def cecBaKEnvOf (K : Module) : Env :=
  Env.linkUnion baHostMod baFullEnvX (kissatNoMul128ModOf K) Kissat.Proofs.Full.fullEnv

/-- Linked hybrid CEC v2 module `(baHostMod.link (kissatNoMul128ModOf K)).link cecHybModule`
(`(baHostMod.fns ++ (kissatNoMul128ModOf K).fns) ++ cecHybFns`, `externs = [wasmGuestExtern]`,
`exits = []`). -/
@[expose] def cecHybLinkedModOf (K : Module) : Module :=
  (cecBaKModOf K).link cecHybModule

/-- Linked hybrid CEC v2 environment combining `cecBaKEnvOf K` and `cecHybEnv`. -/
@[expose] def cecHybLinkedEnvOf (K : Module) : Env :=
  Env.linkUnion (cecBaKModOf K) (cecBaKEnvOf K) cecHybModule cecHybEnv

/-- Un-inlined linked hybrid CEC v2 module (`114 + 418 + 45 = 577` fns, `1` Wasm extern). -/
@[expose] def cecHybLinkedMod : Module :=
  cecHybLinkedModOf kissatModule

/-- Un-inlined linked hybrid CEC v2 environment. -/
@[expose] def cecHybLinkedEnv : Env :=
  cecHybLinkedEnvOf kissatModule

/-- Plan-inlined linked hybrid CEC v2 module (`114 + 418 + 45 = 577` fns, ready for M4d). -/
@[expose] def cecHybPlanLinkedMod : Module :=
  cecHybLinkedModOf (kissatModule.inlinePlan fullPlan)

/-- Plan-inlined linked hybrid CEC v2 environment. -/
@[expose] def cecHybPlanLinkedEnv : Env :=
  cecHybLinkedEnvOf (kissatModule.inlinePlan fullPlan)

/-- Guest-parameterized operational execution environment for `cecHybLinkedModOf K`: every
internal function is interpreted by its least-fixed-point semantics `Env.semScc`, while the sole
declared extern `wasmGuestExtern` delegates to `Γguest`. -/
@[expose] def cecHybExecEnvOf (K : Module) (Γguest : Env) : Env :=
  Env.sccStep (cecHybLinkedModOf K) (Env.semScc (cecHybLinkedModOf K) Γguest) Γguest

/-- Guest-parameterized operational execution environment for `cecHybLinkedMod`. -/
@[expose] def cecHybExecEnv (Γguest : Env) : Env :=
  cecHybExecEnvOf kissatModule Γguest

/-- Guest-parameterized operational execution environment for `cecHybPlanLinkedMod`. -/
@[expose] def cecHybPlanExecEnv (Γguest : Env) : Env :=
  cecHybExecEnvOf (kissatModule.inlinePlan fullPlan) Γguest

/-! ## 3. Name Disjointness & Extern Signature Resolution (`13` Externs + `u64_mul128`) -/

private def isBvName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: _ =>
    b0.toBitVec.toNat == 98 && b1.toBitVec.toNat == 118 && b2.toBitVec.toNat == 95
  | _ => false

private def isArName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: rest =>
    (b0.toBitVec.toNat == 97 && b1.toBitVec.toNat == 114 && b2.toBitVec.toNat == 95) ||
    (match rest with
     | b3 :: b4 :: b5 :: b6 :: _ =>
       b0.toBitVec.toNat == 97 && b1.toBitVec.toNat == 114 && b2.toBitVec.toNat == 105 &&
       b3.toBitVec.toNat == 115 && b4.toBitVec.toNat == 99 && b5.toBitVec.toNat == 97 &&
       b6.toBitVec.toNat == 95
     | _ => false)
  | _ => false

private def isExactU64Mul128 (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] =>
    b0.toBitVec.toNat == 117 && b1.toBitVec.toNat == 54 && b2.toBitVec.toNat == 52 &&
    b3.toBitVec.toNat == 95 && b4.toBitVec.toNat == 109 && b5.toBitVec.toNat == 117 &&
    b6.toBitVec.toNat == 108 && b7.toBitVec.toNat == 49 && b8.toBitVec.toNat == 50 &&
    b9.toBitVec.toNat == 56
  | _ => false

private def isBaName (s : String) : Bool :=
  isBvName s || isArName s || isExactU64Mul128 s

private def isCecName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    b0.toBitVec.toNat == 99 && b1.toBitVec.toNat == 101 &&
    b2.toBitVec.toNat == 99 && b3.toBitVec.toNat == 95
  | _ => false

private theorem baHost_all_ba_not_cec :
    baHostMod.names.all (fun s => isBaName s && !isCecName s) = true := by
  t_kernel_rfl

private theorem cecHyb_all_cec :
    (cecHybModule.fns.map Fn.name).all isCecName = true := by
  t_kernel_rfl

private theorem kissat_no_ba_except_mul128 :
    (Kissat.Proofs.Full.fullSpecs.map SpecEntry.name).all
      (fun s => (if isExactU64Mul128 s then true else !isBaName s) && !isCecName s) = true := by
  t_kernel_rfl

private theorem kissat_u64_only :
    (Kissat.Proofs.Full.fullSpecs.map SpecEntry.name).filter isExactU64Mul128 =
      ["u64_mul128"] := by
  t_kernel_rfl

private theorem kissat_disj_baHost_ne {s : String}
    (hs : s ∈ kissatModule.fns.map Fn.name) (hne : s ≠ "u64_mul128") :
    s ∉ baHostMod.names := by
  intro hBa
  rw [← Kissat.Proofs.Full.fullSpecs_names] at hs
  have h1 := List.all_eq_true.mp kissat_no_ba_except_mul128 s hs
  have h2 := List.all_eq_true.mp baHost_all_ba_not_cec s hBa
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  cases hu : isExactU64Mul128 s with
  | true =>
    have hmem : s ∈ (Kissat.Proofs.Full.fullSpecs.map SpecEntry.name).filter isExactU64Mul128 :=
      List.mem_filter.mpr ⟨hs, hu⟩
    rw [kissat_u64_only, List.mem_singleton] at hmem
    exact hne hmem
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
    rw [h2.1] at h1
    cases h1.1

private theorem cecHyb_disj_kissat :
    ∀ s ∈ cecHybModule.fns.map Fn.name, s ∉ kissatModule.fns.map Fn.name := by
  intro s hs hK
  rw [← Kissat.Proofs.Full.fullSpecs_names] at hK
  have h1 := List.all_eq_true.mp cecHyb_all_cec s hs
  have h2 := List.all_eq_true.mp kissat_no_ba_except_mul128 s hK
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  rw [h1] at h2
  cases h2.2

private theorem cecHyb_disj_baHost :
    ∀ s ∈ cecHybModule.fns.map Fn.name, s ∉ baHostMod.names := by
  intro s hs hBa
  have h1 := List.all_eq_true.mp cecHyb_all_cec s hs
  have h2 := List.all_eq_true.mp baHost_all_ba_not_cec s hBa
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  rw [h1] at h2
  cases h2.2

private theorem mem_fn_sig_of_getElem? {fs : List Fn} {i : Nat} {fn : Fn}
    (h : fs[i]? = some fn) : fn.sig ∈ fs.map Fn.sig :=
  List.mem_map.mpr ⟨fn, List.mem_of_getElem? h, rfl⟩

private theorem sig_ba_hash_pair :
    ("bv_hash_pair", [i32, i32], [i32]) ∈ baHostMod.fns.map Fn.sig :=
  List.mem_map.mpr ⟨bvHashPairFn, bvHashPairFn_mem_baHost, rfl⟩

private theorem sig_ba_dec_len :
    ("bv_dec_len", [i32], [i64]) ∈ baHostMod.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : baHostMod.fns[63]? =
      some ⟨"bv_dec_len", [i32], [i64], Bitblast.Src.Tseitin.bv_dec_len_body⟩)

private theorem sig_ba_lit_bytes :
    ("bv_lit_bytes", [i32], [i64]) ∈ baHostMod.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : baHostMod.fns[64]? =
      some ⟨"bv_lit_bytes", [i32], [i64], Bitblast.Src.Tseitin.bv_lit_bytes_body⟩)

private theorem sig_ba_write_lit :
    ("bv_write_lit", [i64, i32], [i64]) ∈ baHostMod.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : baHostMod.fns[66]? =
      some ⟨"bv_write_lit", [i64, i32], [i64], Bitblast.Src.Tseitin.bv_write_lit_body⟩)

private theorem sig_ba_write_dimacs_hdr :
    ("bv_write_dimacs_hdr", [i64, i32, i32], [i64]) ∈ baHostMod.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : baHostMod.fns[67]? =
      some ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64],
        Bitblast.Src.Tseitin.bv_write_dimacs_hdr_body⟩)

private theorem sig_ba_write_clause_end :
    ("bv_write_clause_end", [i64], [i64]) ∈ baHostMod.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : baHostMod.fns[68]? =
      some ⟨"bv_write_clause_end", [i64], [i64], Bitblast.Src.Tseitin.bv_write_clause_end_body⟩)

private theorem sig_ba_arisca_aig :
    ("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      baHostMod.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : baHostMod.fns[45]? =
      some ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
        Arisca.WasmFull.arisca_full_solve_and_check_aig_body⟩)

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
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[14]? = _)),
     rfl⟩

private theorem sig_k_solve_bytes :
    ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr ⟨fullSolveBytesFn, fullSolveBytesFn_mem, rfl⟩

private theorem sig_ba_u64_mul128 :
    ("u64_mul128", [i64, i64], [i64, i64]) ∈ baHostMod.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : baHostMod.fns[3]? =
      some ⟨"u64_mul128", [i64, i64], [i64, i64], Arisca.Src.Header.u64_mul128_body⟩)

private theorem sig_k_u64_mul128 :
    ("u64_mul128", [i64, i64], [i64, i64]) ∈ kissatModule.fns.map Fn.sig := by
  have hmem : Kissat.Src.Float64.u64_mul128 ∈ kissatModule.fns := by
    rw [kissatModule_fns]
    unfold kissatFns
    iterate 40 apply List.mem_append_left
    exact List.mem_of_getElem? (i := 10) rfl
  exact List.mem_map.mpr ⟨Kissat.Src.Float64.u64_mul128, hmem, rfl⟩

private theorem names_eq_of_fnSigs_eq {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    K.fns.map Fn.name = kissatModule.fns.map Fn.name := by
  have := congrArg (List.map Prod.fst) hSigs
  simpa [List.map_map, Function.comp_def, Fn.sig] using this

/-! ## 4. Parametric & Concrete `ModuleOk` Theorems -/

private theorem ofTable_elim_nodup {tbl : List SpecEntry} {e : SpecEntry}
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

mutual
private theorem expr_callsOk_mono {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) → e.callsOk s₁ ex → e.callsOk s₂ ex
  | .let_ _ k, hc => expr_callsOk_mono hsub (k (Tup.units _)) hc
  | .load _ _ k, hc => expr_callsOk_mono hsub (k ()) hc
  | .store _ _ k, hc => expr_callsOk_mono hsub k hc
  | .call _ _ k, hc => ⟨hsub _ hc.1, expr_callsOk_mono hsub (k (Tup.units _)) hc.2⟩
  | .jnz _ t e, hc => ⟨expr_callsOk_mono hsub t hc.1, expr_callsOk_mono hsub e hc.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, hc => hc
  | .group bodies k, hc =>
    ⟨blocks_callsOk_mono hsub (bodies (Tup.units _)) hc.1,
     expr_callsOk_mono hsub (k (Tup.units _)) hc.2⟩

private theorem blocks_callsOk_mono {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk s₁ ex → bs.callsOk s₂ ex
  | _, .nil, _ => trivial
  | _, .cons b bs, hc =>
    ⟨expr_callsOk_mono hsub (b (Tup.units _)) hc.1, blocks_callsOk_mono hsub bs hc.2⟩
end

private theorem filter_split_exists {α : Type _} (p : α → Bool) :
    ∀ {xs pre' post' : List α} {a : α},
      xs.filter p = pre' ++ a :: post' →
      ∃ pre post, xs = pre ++ a :: post ∧ pre.filter p = pre'
  | [], pre', _, _, h => by cases pre' <;> simp at h
  | x :: xs, pre', post', a, h => by
    simp only [List.filter_cons] at h
    cases hx : p x with
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, post, hxs, hpre⟩ := filter_split_exists p h
      exact ⟨x :: pre, post, by rw [hxs]; rfl, by simp [hx, hpre]⟩
    | true =>
      simp only [hx, ↓reduceIte] at h
      cases pre' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact ⟨[], xs, by rw [h.1]; rfl, rfl⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨pre, post, hxs, hpre⟩ := filter_split_exists p h.2
        exact ⟨x :: pre, post, by rw [hxs]; rfl,
          by rw [List.filter_cons, hx]; simp only [↓reduceIte, h.1, hpre]⟩

/-- Deduplicating `u64_mul128` out of `K` preserves `ModuleOk Kissat.Proofs.Full.fullEnv`. -/
theorem kissatNoMul128_moduleOk (K : Module)
    (hOk : ModuleOk Kissat.Proofs.Full.fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    ModuleOk Kissat.Proofs.Full.fullEnv (kissatNoMul128ModOf K) := by
  have hndK : (K.fns.map Fn.name).Nodup := (List.nodup_append.mp hOk.nodup).1
  refine ⟨?_, fun pre' fn post' hsplit' => ?_⟩
  · change ((K.fns.filter (fun fn => fn.name != "u64_mul128")).map Fn.name ++ ["u64_mul128"]).Nodup
    rw [List.nodup_append]
    refine ⟨hndK.sublist (List.Sublist.map _ List.filter_sublist), by decide,
      fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb; subst hb; subst hab
    obtain ⟨fn, hfn, hnm⟩ := List.mem_map.mp ha
    exact (bne_iff_ne.mp (List.mem_filter.mp hfn).2) hnm
  · change K.fns.filter (fun fn => fn.name != "u64_mul128") = pre' ++ fn :: post' at hsplit'
    obtain ⟨pre, post, hsplit, hpre'⟩ :=
      filter_split_exists (fun fn : Fn => fn.name != "u64_mul128") hsplit'
    have hfnOk := hOk.fnsOk pre fn post hsplit
    refine ⟨hfnOk.1, ?_, hfnOk.2.2⟩
    have hcalls0 : fn.callsOk (pre.map Fn.sig) [] := by
      simpa only [hExt, hEx, List.map_nil, List.append_nil] using hfnOk.2.1
    refine expr_callsOk_mono (fun s hs => ?_) _ hcalls0
    obtain ⟨g, hgPre, rfl⟩ := List.mem_map.mp hs
    by_cases hnm : g.name = "u64_mul128"
    · apply List.mem_append_right
      have hgMem : g ∈ K.fns := hsplit ▸ List.mem_append_left _ hgPre
      have hgSig : g.sig ∈ kissatModule.fns.map Fn.sig := hSigs ▸ List.mem_map_of_mem hgMem
      have hgSig' : ("u64_mul128", g.as, g.rs) ∈ kissatModule.fns.map Fn.sig := by
        simpa only [Fn.sig, hnm] using hgSig
      have hndSig : ((kissatModule.fns.map Fn.sig).map Prod.fst).Nodup := by
        have : (kissatModule.fns.map Fn.sig).map Prod.fst = kissatModule.fns.map Fn.name := by
          simp [List.map_map, Function.comp_def, Fn.sig]
        rw [this, ← Kissat.Proofs.Full.fullSpecs_names]
        exact Kissat.Proofs.Full.fullSpecs_nodup
      have hpair := mem_unique_fst hndSig hgSig' sig_k_u64_mul128
      have hseq : g.sig = u64Mul128Extern.sig := by
        simp only [Fn.sig, u64Mul128Extern, Extern.sig, hnm, hpair.1, hpair.2]
      exact hseq ▸ List.mem_cons_self
    · apply List.mem_append_left
      rw [← hpre']
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hgPre, bne_iff_ne.mpr hnm⟩)

/-- Step 1: Link `(baHostMod, baFullEnvX)` with `(kissatNoMul128ModOf K, fullEnv)`,
discharging the deduplicated `u64_mul128` extern via ARiSCA's exact `u64Mul128Spec`. -/
theorem cecBaK_moduleOk (K : Module)
    (hOk : ModuleOk Kissat.Proofs.Full.fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    ModuleOk (cecBaKEnvOf K) (cecBaKModOf K) := by
  have hK' := kissatNoMul128_moduleOk K hOk hExt hEx hSigs
  have hNames := names_eq_of_fnSigs_eq hSigs
  refine ModuleOk.link baHostModX_moduleOk hK' rfl rfl ?_ ?_ ?_
  · intro s hs hBa
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hs
    have ⟨hfnK, hne⟩ := List.mem_filter.mp hfn
    have hmemK : fn.name ∈ kissatModule.fns.map Fn.name :=
      hNames ▸ List.mem_map_of_mem hfnK
    exact kissat_disj_baHost_ne hmemK (bne_iff_ne.mp hne) hBa
  · intro s hs
    simp only [kissatNoMul128ModOf, u64Mul128Extern, List.map_cons, List.map_nil, Extern.sig,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact List.mem_append_left _ sig_ba_u64_mul128
  · intro e he xs m Q X h
    simp only [kissatNoMul128ModOf, u64Mul128Extern, List.mem_cons, List.not_mem_nil,
      or_false] at he
    subst he
    have heff := ofTable_elim_nodup
      (e := ⟨"u64_mul128", [i64, i64], [i64, i64], Kissat.Spec.Float64.u64Mul128Spec, true⟩)
      (List.mem_of_getElem? (i := 10) rfl) Kissat.Proofs.Full.fullSpecs_nodup h
    rcases xs with ⟨a, b, ⟨⟩⟩
    exact baFullEnvX_row_at 3
      ⟨"u64_mul128", [i64, i64], [i64, i64], Arisca.Spec.Header.u64Mul128Spec, true⟩
      rfl (fun _ _ _ _ hs => hs) (a, b, ()) m Q X (fun lo hi _ => heff lo hi)

private theorem mem_bak_sigs_of_ba {K : Module} {s : SigEntry}
    (h : s ∈ baHostMod.fns.map Fn.sig) : s ∈ (cecBaKModOf K).sigs :=
  List.mem_append_left _ (by
    rw [cecBaKModOf, Module.link, List.map_append]
    exact List.mem_append_left _ h)

private theorem mem_k_fn_sigs {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) {s : SigEntry}
    (h : s ∈ kissatModule.fns.map Fn.sig) (hne : s.1 ≠ "u64_mul128") :
    s ∈ (kissatNoMul128ModOf K).fns.map Fn.sig := by
  rw [← hSigs] at h
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hfn, bne_iff_ne.mpr hne⟩)

private theorem mem_bak_sigs_of_k {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) {s : SigEntry}
    (h : s ∈ kissatModule.fns.map Fn.sig) (hne : s.1 ≠ "u64_mul128") :
    s ∈ (cecBaKModOf K).sigs :=
  List.mem_append_left _ (by
    rw [cecBaKModOf, Module.link, List.map_append]
    exact List.mem_append_right _ (mem_k_fn_sigs hSigs h hne))

private theorem mem_ba_sigs {s : SigEntry} (h : s ∈ baHostMod.fns.map Fn.sig) :
    s ∈ baHostMod.sigs :=
  List.mem_append_left _ h

private theorem kissatFullEnv_noExit_all :
    ∀ f as bs xs m Q X X',
      Kissat.Proofs.Full.fullEnv f as bs xs m Q X →
      Kissat.Proofs.Full.fullEnv f as bs xs m Q X' :=
  Env.ofTable_noExit Kissat.Proofs.Full.fullSpecs_noExit

/-- Parametric `ModuleOk` for `cecHybLinkedModOf K` over any verified Kissat module `K` having the
same function signatures as `kissatModule` (sole remaining extern: `wasmGuestExtern`). -/
theorem cecHybLinked_moduleOk_of (K : Module)
    (hOk : ModuleOk Kissat.Proofs.Full.fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    ModuleOk (cecHybLinkedEnvOf K) (cecHybLinkedModOf K) := by
  have hBaK := cecBaK_moduleOk K hOk hExt hEx hSigs
  have hNames := names_eq_of_fnSigs_eq hSigs
  refine ModuleOk.link hBaK cecHyb_moduleOk rfl rfl ?_ ?_ ?_
  · intro s hs hBaKM
    simp only [cecBaKModOf, Module.link, Module.names, List.map_append, List.mem_append] at hBaKM
    rcases hBaKM with (hBaF | hK) | hBaE
    · exact cecHyb_disj_baHost s hs (List.mem_append_left _ hBaF)
    · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hK
      have hmemK : fn.name ∈ kissatModule.fns.map Fn.name :=
        hNames ▸ List.mem_map_of_mem (List.mem_filter.mp hfn).1
      exact cecHyb_disj_kissat _ hs hmemK
    · exact cecHyb_disj_baHost s hs (List.mem_append_right _ hBaE)
  · intro s hs
    simp only [cecHybModule, cecHybExterns, cecCoreExterns, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, Extern.sig, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_bak_sigs_of_ba sig_ba_hash_pair
    · exact mem_bak_sigs_of_ba sig_ba_dec_len
    · exact mem_bak_sigs_of_ba sig_ba_lit_bytes
    · exact mem_bak_sigs_of_ba sig_ba_write_lit
    · exact mem_bak_sigs_of_ba sig_ba_write_dimacs_hdr
    · exact mem_bak_sigs_of_ba sig_ba_write_clause_end
    · exact mem_bak_sigs_of_k hSigs sig_k_init_ws (by decide)
    · exact mem_bak_sigs_of_k hSigs sig_k_kitten_max_vars (by decide)
    · exact mem_bak_sigs_of_k hSigs sig_k_kitten_init (by decide)
    · exact mem_bak_sigs_of_k hSigs sig_k_kitten_add_clause (by decide)
    · exact mem_bak_sigs_of_k hSigs sig_k_kitten_solve (by decide)
    · exact mem_bak_sigs_of_k hSigs sig_k_solve_bytes (by decide)
    · exact mem_bak_sigs_of_ba sig_ba_arisca_aig
  · intro e he xs m Q X h
    simp only [cecHybModule, cecHybExterns, cecCoreExterns, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Env.linkUnion_inl (mem_ba_sigs sig_ba_hash_pair)
        (baFullEnvX_bv_hash_pair (X := X) (cecHybEnv_elim_at 53 _ rfl h))
    · exact Env.linkUnion_inl (mem_ba_sigs sig_ba_dec_len)
        (baFullEnvX_row_at 63 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecHybEnv_elim_at 54 _ rfl h))
    · exact Env.linkUnion_inl (mem_ba_sigs sig_ba_lit_bytes)
        (baFullEnvX_row_at 64 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecHybEnv_elim_at 55 _ rfl h))
    · exact Env.linkUnion_inl (mem_ba_sigs sig_ba_write_lit)
        (baFullEnvX_row_at 66 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecHybEnv_elim_at 56 _ rfl h))
    · exact Env.linkUnion_inl (mem_ba_sigs sig_ba_write_dimacs_hdr)
        (baFullEnvX_row_at 67 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecHybEnv_elim_at 57 _ rfl h))
    · exact Env.linkUnion_inl (mem_ba_sigs sig_ba_write_clause_end)
        (baFullEnvX_row_at 68 _ rfl (fun _ _ _ _ hs => hs) xs m Q X (cecHybEnv_elim_at 58 _ rfl h))
    · exact Env.linkUnion_inr (mem_k_fn_sigs hSigs sig_k_init_ws (by decide))
        (Kissat.Proofs.Full.fullEnv_has_kissat_init_workspace xs m Q X
          (cecHybEnv_elim_at 59 _ rfl h))
    · exact Env.linkUnion_inr (mem_k_fn_sigs hSigs sig_k_kitten_max_vars (by decide))
        (Kissat.Proofs.Full.fullEnv_has_kitten_max_vars xs m Q X
          (cecHybEnv_elim_at 60 _ rfl h))
    · exact Env.linkUnion_inr (mem_k_fn_sigs hSigs sig_k_kitten_init (by decide))
        (Kissat.Proofs.Full.fullEnv_has_kitten_init xs m Q X
          (cecHybEnv_elim_at 61 _ rfl h))
    · exact Env.linkUnion_inr (mem_k_fn_sigs hSigs sig_k_kitten_add_clause (by decide))
        (Kissat.Proofs.Full.fullEnv_has_kitten_add_clause xs m Q X
          (cecHybEnv_elim_at 62 _ rfl h))
    · exact Env.linkUnion_inr (mem_k_fn_sigs hSigs sig_k_kitten_solve (by decide))
        (Kissat.Proofs.Full.fullEnv_has_kitten_solve xs m Q X
          (cecHybEnv_elim_at 63 _ rfl h))
    · exact Env.linkUnion_inr (mem_k_fn_sigs hSigs sig_k_solve_bytes (by decide))
        (Kissat.Proofs.Full.fullEnv_solve_bytes_of (cecHybEnv_elim_at 64 _ rfl h))
    · exact Env.linkUnion_inl (mem_ba_sigs sig_ba_arisca_aig)
        (baFullEnvX_row_at 45 _ rfl (fun _ _ _ _ hs => hs) xs m Q X
          (cecHybEnv_elim_at 65 _ rfl h))

/-- Concrete un-inlined `ModuleOk` for `cecHybLinkedMod` (`577` fns, `externs = [wasmGuestExtern]`,
`0` `ModuleOk` hypotheses). -/
theorem cecHybLinked_moduleOk : ModuleOk cecHybLinkedEnv cecHybLinkedMod :=
  cecHybLinked_moduleOk_of kissatModule full_moduleOk rfl rfl rfl

/-- Concrete plan-inlined `ModuleOk` for `cecHybPlanLinkedMod` (`577` fns,
`externs = [wasmGuestExtern]`, ready for M4d, `0` `ModuleOk` hypotheses). -/
theorem cecHybPlanLinked_moduleOk : ModuleOk cecHybPlanLinkedEnv cecHybPlanLinkedMod := by
  refine cecHybLinked_moduleOk_of (kissatModule.inlinePlan fullPlan)
    (Module.inlinePlan_ok fullPlan full_moduleOk) rfl rfl ?_
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil] at hs
  exact hs

theorem cecHybLinkedEnvOf_noExit (K : Module) :
    ∀ f as bs xs m Q X X',
      cecHybLinkedEnvOf K f as bs xs m Q X → cecHybLinkedEnvOf K f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ =>
      Env.linkUnion_noExit
        (fun f as bs xs m Q X X' _ => baFullEnvX_noExit f as bs xs m Q X X')
        (fun f as bs xs m Q X X' _ => kissatFullEnv_noExit_all f as bs xs m Q X X')
        f as bs xs m Q X X')
    (fun f as bs xs m Q X X' _ => cecHybEnv_noExit f as bs xs m Q X X')

theorem cecCheckBytesHybridFn_mem_linked (K : Module) :
    cecCheckBytesHybridFn ∈ (cecHybLinkedModOf K).fns :=
  List.mem_append_right _ (by
    rw [cecHybModule_fns_split]
    exact List.mem_append_right _ List.mem_cons_self)

theorem cecHybLinkedEnvOf_cecCheckBytesHybridSpec (K : Module)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : cecCheckBytesHybridSpec xs m Q X) :
    cecHybLinkedEnvOf K "cec_check_bytes_hybrid" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X := by
  have hsig : ("cec_check_bytes_hybrid", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      cecHybModule.fns.map Fn.sig := by
    rw [cecHybModule_fns_split, List.map_append]
    exact List.mem_append_right _ List.mem_cons_self
  exact Env.linkUnion_inr hsig
    (cecHybEnv_row_at 52
      ⟨"cec_check_bytes_hybrid", [i64, i64, i64, i64, i64, i64], [i64],
        cecCheckBytesHybridSpec, true⟩
      rfl (fun _ _ _ _ hs => hs) xs m Q X h)

theorem cecHybLinkedEnvOf_has_wasmGuest (K : Module) :
    (cecHybLinkedEnvOf K).Has "arisca_wasm_solve_aig" wasmSolveAigSpec := by
  intro xs m Q X h
  have hsigBa : wasmGuestExtern.sig ∈ baHostMod.sigs :=
    List.mem_append_right _ List.mem_cons_self
  have hsigBaK : wasmGuestExtern.sig ∈ (cecBaKModOf K).sigs :=
    List.mem_append_right _ List.mem_cons_self
  exact Env.linkUnion_inl hsigBaK
    (Env.linkUnion_inl hsigBa
      (baFullEnvX_row_at 114
        ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
          wasmSolveAigSpec, true⟩
        rfl (fun _ _ _ _ hs => hs) xs m Q X h))

/-! ## 5. Guest-Parameterized `Env.semScc` Bridge & Linked Soundness -/

private theorem cecHybLinkedEnvOf_elim_wasmGuest {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (h : cecHybLinkedEnvOf K "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q X) :
    wasmSolveAigSpec xs m Q X := by
  have hnotCec : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∉
      cecHybModule.fns.map Fn.sig := by
    intro hmem
    obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hmem
    have hname : "arisca_wasm_solve_aig" ∈ cecHybModule.fns.map Fn.name :=
      List.mem_map.mpr ⟨fn, hfn, congrArg Prod.fst hsig⟩
    have hc := List.all_eq_true.mp cecHyb_all_cec _ hname
    cases hc
  have hnotK : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∉
      (kissatNoMul128ModOf K).fns.map Fn.sig := by
    intro hmem
    obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hmem
    have ⟨hfnK, hne⟩ := List.mem_filter.mp hfn
    have hfnSig : fn.sig ∈ kissatModule.fns.map Fn.sig := hSigs ▸ List.mem_map_of_mem hfnK
    have hname : "arisca_wasm_solve_aig" ∈ kissatModule.fns.map Fn.name := by
      obtain ⟨fn', hfn', hfeq⟩ := List.mem_map.mp hfnSig
      exact List.mem_map.mpr ⟨fn', hfn', (congrArg Prod.fst hfeq).trans (congrArg Prod.fst hsig)⟩
    exact kissat_disj_baHost_ne hname (by decide) (List.mem_append_right _ List.mem_cons_self)
  rcases h with ⟨_, hBaK⟩ | ⟨hCec, _⟩
  · rcases hBaK with ⟨_, hBa⟩ | ⟨hK, _⟩
    · rcases hBa with hBaFull | ⟨hEq, _⟩
      · have heff := ofTable_elim_nodup (e := ⟨"arisca_wasm_solve_aig",
          [i64, i64, i32, i32, i32], [i32, i64, i32], wasmSolveAigSpec, true⟩)
          (List.mem_of_getElem? (i := 114) rfl)
          Bitblast.Proofs.AriscaFull.baFullSpecTable_nodup hBaFull
        exact wasmSolveAigSpec_xfree xs m Q (fun _ _ _ _ => False) X heff
      · exact absurd hEq (by decide)
    · exact absurd hK hnotK
  · exact absurd hCec hnotCec

private theorem moduleOk_le_semScc_of_externs {Γ Γext : Env} {M : Module}
    (hM : ModuleOk Γ M)
    (hExt : ∀ e ∈ M.externs, ∀ xs m Q X,
      Γ e.name e.as e.rs xs m Q X → Γext e.name e.as e.rs xs m Q X) :
    Env.le (Env.restrict Γ (M.fns.map Fn.sig)) (Env.semScc M Γext) := by
  have hidx : ∀ i : Nat, ∀ fn : Fn, M.fns[i]? = some fn →
      ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X →
        Env.semScc M Γext fn.name fn.as fn.rs xs m Q X := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro fn hget xs m Q X hΓ
      have hi : i < M.fns.length := by
        cases hlt : Decidable.em (i < M.fns.length) with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
      have hfn_eq : M.fns[i] = fn := by
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget; exact hget
      have hsplit : M.fns = M.fns.take i ++ fn :: M.fns.drop (i + 1) := by
        rw [← hfn_eq, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
      have hfnOk := hM.fnsOk (M.fns.take i) fn (M.fns.drop (i + 1)) hsplit
      have hwp := hM.wp_restrict hsplit hΓ
      have hfn_mem : fn ∈ M.fns := List.mem_of_getElem? hget
      have hsig : fn.sig ∈ M.fns.map Fn.sig := List.mem_map_of_mem hfn_mem
      have hwp' : Func.wp (Env.sccStep M (Env.semScc M Γext) Γext) fn.body xs m Q X := by
        refine wp_env_agree_of_callsOk
          (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
          hfnOk.2.1 (fun g as bs hg ys m' P' E' hG => ?_) m hwp
        rcases List.mem_append.mp hg with hpre | hext
        · obtain ⟨fn', hfn'Take, hsig'⟩ := List.mem_map.mp hpre
          obtain ⟨j, hjLt, hfn'Eq⟩ := List.mem_iff_getElem.mp hfn'Take
          have hjLen : j < i := by
            rw [List.length_take] at hjLt; exact Nat.lt_of_lt_of_le hjLt (Nat.min_le_left _ _)
          have hgetJ : M.fns[j]? = some fn' := by
            rw [← hfn'Eq, List.getElem_take, List.getElem?_eq_getElem (Nat.lt_trans hjLen hi)]
          rcases Prod.mk.inj hsig' with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact Or.inl ⟨List.mem_map_of_mem (List.mem_of_getElem? hgetJ),
            ih j hjLen fn' hgetJ ys m' P' E' hG.2⟩
        · obtain ⟨e, he, hsigE⟩ := List.mem_map.mp hext
          rcases Prod.mk.inj hsigE with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact Or.inr ⟨hext, hExt e he ys m' P' E' hG.2⟩
      exact Env.lfp_pre (sccOp_mono M Γext) fn.name fn.as fn.rs xs m Q X
        ⟨hsig, fn, hfn_mem, rfl, rfl, rfl, hwp'⟩
  intro f as bs xs m Q X hS
  obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hS.1
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfn
  rcases Prod.mk.inj hsig with ⟨rfl, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
  exact hidx i M.fns[i] (List.getElem?_eq_getElem hi) xs m Q X hS.2

private theorem sccStep_wp_of_mem {M : Module} (hnd : M.namesNodup) (Γext : Env)
    {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hG : Env.sccStep M (Env.semScc M Γext) Γext fn.name fn.as fn.rs xs m Q X) :
    Func.wp (Env.sccStep M (Env.semScc M Γext) Γext) fn.body xs m Q X := by
  have hfnsNd : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hnd).1
  have hdisj := (List.nodup_append.mp hnd).2.2
  rcases hG with ⟨_, hsem⟩ | ⟨hext, _⟩
  · have hop := Env.lfp_post (sccOp_mono M Γext) fn.name fn.as fn.rs xs m Q X hsem
    rcases hop with ⟨_, fn', hfn', hnm, ha, hr, hwp⟩
    have heq : fn' = fn := fn_eq_of_mem_nodup hfnsNd hfn' hfn hnm
    subst heq
    exact hwp
  · obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hext
    exact absurd (congrArg Prod.fst hsig).symm
      (hdisj fn.name (List.mem_map_of_mem hfn) ex.name (List.mem_map_of_mem hex))

/-- Parametric guest-parameterized linked WP soundness for `cec_check_bytes_hybrid` under
`cecHybExecEnvOf K Γguest` (`XPost := False`). -/
theorem cec_check_bytes_hybrid_linked_sound_of (K : Module)
    (hOk : ModuleOk Kissat.Proofs.Full.fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec)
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
    Func.wp (cecHybExecEnvOf K Γguest)
      Src.ArtBridge.cec_check_bytes_hybrid_body
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hMod := cecHybLinked_moduleOk_of K hOk hExt hEx hSigs
  have hLe : Env.le
      (Env.restrict (cecHybLinkedEnvOf K) ((cecHybLinkedModOf K).fns.map Fn.sig))
      (Env.semScc (cecHybLinkedModOf K) Γguest) :=
    moduleOk_le_semScc_of_externs hMod fun e he xs m0 Q0 X0 hE => by
      simp only [cecHybLinkedModOf, cecBaKModOf, Module.link, baHostMod, List.mem_cons,
        List.not_mem_nil, or_false] at he
      subst he
      exact hGuest xs m0 Q0 X0 (cecHybLinkedEnvOf_elim_wasmGuest hSigs hE)
  have hmem := cecCheckBytesHybridFn_mem_linked K
  have hsig : cecCheckBytesHybridFn.sig ∈ (cecHybLinkedModOf K).fns.map Fn.sig :=
    List.mem_map_of_mem hmem
  have hsp : cecCheckBytesHybridSpec
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False) :=
    ⟨d, probBs, hintsBs, workBs, memBase, memCap, R, hplen, hhlen, hwlen, hm, hQ⟩
  have hsem := hLe "cec_check_bytes_hybrid" [i64, i64, i64, i64, i64, i64] [i64]
    (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False)
    ⟨hsig, cecHybLinkedEnvOf_cecCheckBytesHybridSpec K hsp⟩
  exact sccStep_wp_of_mem hMod.nodup Γguest hmem (Or.inl ⟨hsig, hsem⟩)

/-- Top-level linked hybrid CEC v2 WP soundness (`577` functions, sole extern
`arisca_wasm_solve_aig` parameterized by `hGuest : Γguest.Has "arisca_wasm_solve_aig"
wasmSolveAigSpec`, `0` `ModuleOk` hypotheses, `XPost := False`). -/
theorem cec_check_bytes_hybrid_linked_sound
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec)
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
    Func.wp (cecHybExecEnv Γguest)
      Src.ArtBridge.cec_check_bytes_hybrid_body
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False) :=
  cec_check_bytes_hybrid_linked_sound_of kissatModule full_moduleOk rfl rfl rfl
    Γguest hGuest probPtr probLen hintsPtr hintsLen vmCtx hdPtr
    d probBs hintsBs workBs memBase memCap R m Q hplen hhlen hwlen hm hQ

/-- Plan-inlined linked hybrid CEC v2 WP soundness (`577` functions, ready for M4d, `0` `ModuleOk`
hypotheses, `XPost := False`). -/
theorem cec_check_bytes_hybrid_planLinked_sound
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec)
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
    Func.wp (cecHybPlanExecEnv Γguest)
      Src.ArtBridge.cec_check_bytes_hybrid_body
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False) := by
  refine cec_check_bytes_hybrid_linked_sound_of (kissatModule.inlinePlan fullPlan)
    (Module.inlinePlan_ok fullPlan full_moduleOk) rfl rfl ?_
    Γguest hGuest probPtr probLen hintsPtr hintsLen vmCtx hdPtr
    d probBs hintsBs workBs memBase memCap R m Q hplen hhlen hwlen hm hQ
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil] at hs
  exact hs

/-- Companion `Env.ofModule` linked soundness for `cec_check_bytes_hybrid` under
`Env.ofModule cecHybLinkedMod cecHybLinkedEnv` (`0` `ModuleOk` hypotheses, `XPost := False`). -/
theorem cec_check_bytes_hybrid_ofModule_sound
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
    Func.wp (Env.ofModule cecHybLinkedMod cecHybLinkedEnv)
      Src.ArtBridge.cec_check_bytes_hybrid_body
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hMod := cecHybLinked_moduleOk.ofModule
  have hmem := cecCheckBytesHybridFn_mem_linked kissatModule
  have hsig : cecCheckBytesHybridFn.sig ∈ cecHybLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hmem)
  exact hMod.wp_mem hmem
    ⟨hsig, cecHybLinkedEnvOf_cecCheckBytesHybridSpec kissatModule
      ⟨d, probBs, hintsBs, workBs, memBase, memCap, R, hplen, hhlen, hwlen, hm, hQ⟩⟩

/-! ## 6. Concrete `768`-Byte Hybrid `Mem 64` Non-Vacuity Slabs (`NV-0` & `NV-1`) -/

@[expose] def nvHybDescPtr : BitVec 64 := 0x12B8#64
@[expose] def nvHybVmCtx : BitVec 64 := 0x12E8#64
@[expose] def nvHybArWorkPtr : BitVec 64 := 0x1300#64
@[expose] def nvHybMemBase : BitVec 64 := 0x2000#64

/-- Concrete `CecHybDesc` state (`work_ptr = 0x1000`, `work_cap = 640`, `ar_work_cap = 0`,
`wasm_fuel = 0`). -/
@[expose] def nvHybDesc : CecHybDescState :=
  { work_ptr := nvWorkPtr
  , work_cap := nvWorkCap
  , ar_work_ptr := nvHybArWorkPtr
  , ar_work_cap := 0#64
  , wasm_fuel := 0#64
  , reserved := 0#64 }

/-- Little-endian `48`-byte serialization of `nvHybDesc`. -/
@[expose] def nvHybDescBytes : List UInt8 :=
  [ 0x00, 0x10, 0, 0, 0, 0, 0, 0
  , 0x80, 0x02, 0, 0, 0, 0, 0, 0
  , 0x00, 0x13, 0, 0, 0, 0, 0, 0
  , 0, 0, 0, 0, 0, 0, 0, 0
  , 0, 0, 0, 0, 0, 0, 0, 0
  , 0, 0, 0, 0, 0, 0, 0, 0 ]

/-- Little-endian `24`-byte Wasm `vm_ctx` (`[memBase = 0x2000, memLen = 0, memCap = 0]`). -/
@[expose] def nvHybVmBytes : List UInt8 :=
  [ 0x00, 0x20, 0, 0, 0, 0, 0, 0
  , 0, 0, 0, 0, 0, 0, 0, 0
  , 0, 0, 0, 0, 0, 0, 0, 0 ]

@[expose] def nvHybPad28 : List UInt8 := List.replicate 28 (0 : UInt8)
@[expose] def nvHybPad4 : List UInt8 := List.replicate 4 (0 : UInt8)

@[expose] def nvHybSlabBytes : List UInt8 :=
  nvWorkBs ++ nvProbBs ++ nvHybPad28 ++ nvHybDescBytes ++ nvHybVmBytes

@[expose] def nvHybCexSlabBytes : List UInt8 :=
  nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs ++ nvHybPad4 ++ nvHybDescBytes ++ nvHybVmBytes

/-- Concrete `768`-byte `Mem 64` slab for accepting empty-hints hybrid execution (`ret = 20#64`). -/
@[expose] def nvHybMem : Mem 64 :=
  nvHybSlabBytes.At nvWorkPtr

/-- Concrete `768`-byte `Mem 64` slab for counterexample hybrid execution (`ret = 10#64`). -/
@[expose] def nvHybCexMem : Mem 64 :=
  nvHybCexSlabBytes.At nvWorkPtr

private theorem cell64_eq_At_bytes (p v : BitVec 64) (bs : List UInt8)
    (hbs : bs = Int.toBytes 8 ((toBits i64 v).setWidth (8 * i64.bytes)).toInt) :
    Eq (bs.At p) = cell64 p v := by
  subst hbs
  simp only [cell64_eq_cell, cell, show (Ty.bits 64).bytes = 8 from rfl]

private theorem nvHybDescBytes_sep :
    Eq (nvHybDescBytes.At nvHybDescPtr) = cecHybDescMem nvHybDescPtr nvHybDesc := by
  let b0 : List UInt8 := [0x00, 0x10, 0, 0, 0, 0, 0, 0]
  let b1 : List UInt8 := [0x80, 0x02, 0, 0, 0, 0, 0, 0]
  let b2 : List UInt8 := [0x00, 0x13, 0, 0, 0, 0, 0, 0]
  let bz : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0]
  have heq : nvHybDescBytes = ((((b0 ++ b1) ++ b2) ++ bz) ++ bz) ++ bz := rfl
  rw [heq]
  rw [Mem.At_append_sep _ _ _ (by decide), Mem.At_append_sep _ _ _ (by decide),
    Mem.At_append_sep _ _ _ (by decide), Mem.At_append_sep _ _ _ (by decide),
    Mem.At_append_sep _ _ _ (by decide)]
  rw [show b0.length = 8 from rfl, show (b0 ++ b1).length = 16 from rfl,
    show ((b0 ++ b1) ++ b2).length = 24 from rfl,
    show (((b0 ++ b1) ++ b2) ++ bz).length = 32 from rfl,
    show ((((b0 ++ b1) ++ b2) ++ bz) ++ bz).length = 40 from rfl]
  rw [cell64_eq_At_bytes nvHybDescPtr nvHybDesc.work_ptr b0 (by decide),
    cell64_eq_At_bytes (nvHybDescPtr + 8#64) nvHybDesc.work_cap b1 (by decide),
    cell64_eq_At_bytes (nvHybDescPtr + 16#64) nvHybDesc.ar_work_ptr b2 (by decide),
    cell64_eq_At_bytes (nvHybDescPtr + 24#64) nvHybDesc.ar_work_cap bz (by decide),
    cell64_eq_At_bytes (nvHybDescPtr + 32#64) nvHybDesc.wasm_fuel bz (by decide),
    cell64_eq_At_bytes (nvHybDescPtr + 40#64) nvHybDesc.reserved bz (by decide)]
  unfold cecHybDescMem
  ac_rfl

private theorem nvHybVmBytes_sep (f : Mem 64) (hf : Eq (nvHybVmBytes.At nvHybVmCtx) f) :
    cecWasmMem nvHybVmCtx nvHybMemBase 0#64 f := by
  let b0 : List UInt8 := [0x00, 0x20, 0, 0, 0, 0, 0, 0]
  let bz : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0]
  have heq : nvHybVmBytes = (b0 ++ bz) ++ bz := rfl
  rw [heq, Mem.At_append_sep _ _ _ (by decide), Mem.At_append_sep _ _ _ (by decide)] at hf
  rw [show b0.length = 8 from rfl, show (b0 ++ bz).length = 16 from rfl] at hf
  rw [cell64_eq_At_bytes nvHybVmCtx nvHybMemBase b0 (by decide),
    cell64_eq_At_bytes (nvHybVmCtx + 8#64) 0#64 bz (by decide),
    cell64_eq_At_bytes (nvHybVmCtx + 16#64) 0#64 bz (by decide)] at hf
  refine ⟨0#64, Nat.le_refl _, ?_⟩
  have hrz : region nvHybMemBase (0#64 : BitVec 64).toNat = (emp : Mem 64 → Prop) := by
    show region nvHybMemBase 0 = emp; exact region_zero
  rw [hrz]
  simpa only [Std.ExtHashMap.sep_emp, sep_assoc] using hf

/-- `nvHybMem` discharges the full separation-logic precondition of `cecCheckBytesHybridSpec`. -/
theorem nvHybMem_sep :
    (cecHybDescMem nvHybDescPtr nvHybDesc ⋆ bytesMem nvProbPtr nvProbBs ⋆
      bytesMem nvHintsPtr [] ⋆ bytesMem nvHybDesc.work_ptr nvWorkBs ⋆
      region nvHybDesc.ar_work_ptr nvHybDesc.ar_work_cap.toNat ⋆
      cecWasmMem nvHybVmCtx nvHybMemBase 0#64 ⋆ bytesMem nvHintsPtr nvHybPad28) nvHybMem := by
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvProbBs.length = 28 := rfl
  have hl_pad : nvHybPad28.length = 28 := List.length_replicate
  have hl_d : nvHybDescBytes.length = 48 := rfl
  have hl_v : nvHybVmBytes.length = 24 := rfl
  have h1 : (nvWorkBs ++ nvProbBs).length = 668 := by rw [List.length_append, hl_w, hl_p]
  have h2 : (nvWorkBs ++ nvProbBs ++ nvHybPad28).length = 696 := by
    rw [List.length_append, h1, hl_pad]
  have h3 : (nvWorkBs ++ nvProbBs ++ nvHybPad28 ++ nvHybDescBytes).length = 744 := by
    rw [List.length_append, h2, hl_d]
  have hm : Eq (nvHybSlabBytes.At nvWorkPtr) nvHybMem := rfl
  rw [nvHybSlabBytes,
    Mem.At_append_sep _ _ _ (by rw [h3, hl_v]; decide),
    Mem.At_append_sep _ _ _ (by rw [h2, hl_d]; decide),
    Mem.At_append_sep _ _ _ (by rw [h1, hl_pad]; decide),
    Mem.At_append_sep _ _ _ (by rw [hl_w, hl_p]; decide),
    h3, h2, h1, hl_w] at hm
  rw [show nvWorkPtr + BitVec.ofNat 64 640 = nvProbPtr from rfl,
    show nvWorkPtr + BitVec.ofNat 64 668 = nvHintsPtr from rfl,
    show nvWorkPtr + BitVec.ofNat 64 696 = nvHybDescPtr from rfl,
    show nvWorkPtr + BitVec.ofNat 64 744 = nvHybVmCtx from rfl,
    nvHybDescBytes_sep] at hm
  have hm1 := sep_mono_r nvHybVmBytes_sep hm
  rw [← bytesMem_eq_At nvWorkPtr nvWorkBs (by rw [hl_w]; decide),
    ← bytesMem_eq_At nvProbPtr nvProbBs (by rw [hl_p]; decide),
    ← bytesMem_eq_At nvHintsPtr nvHybPad28 (by rw [hl_pad]; decide)] at hm1
  have hrz : region nvHybDesc.ar_work_ptr nvHybDesc.ar_work_cap.toNat =
      (emp : Mem 64 → Prop) := by
    show region nvHybArWorkPtr 0 = emp; exact region_zero
  rw [hrz, bytesMem_nil]
  have heq :
      ((((bytesMem nvWorkPtr nvWorkBs ⋆ bytesMem nvProbPtr nvProbBs) ⋆
          bytesMem nvHintsPtr nvHybPad28) ⋆
        cecHybDescMem nvHybDescPtr nvHybDesc) ⋆
        cecWasmMem nvHybVmCtx nvHybMemBase 0#64) =
      (cecHybDescMem nvHybDescPtr nvHybDesc ⋆ bytesMem nvProbPtr nvProbBs ⋆
        (emp : Mem 64 → Prop) ⋆ bytesMem nvHybDesc.work_ptr nvWorkBs ⋆
        (emp : Mem 64 → Prop) ⋆ cecWasmMem nvHybVmCtx nvHybMemBase 0#64 ⋆
        bytesMem nvHintsPtr nvHybPad28) := by
    simp only [Std.ExtHashMap.sep_emp, nvHybDesc]
    ac_rfl
  exact heq ▸ hm1

/-- `nvHybCexMem` discharges the full separation-logic precondition of `cecCheckBytesHybridSpec`. -/
theorem nvHybCexMem_sep :
    (cecHybDescMem nvHybDescPtr nvHybDesc ⋆ bytesMem nvProbPtr nvBadProbBs ⋆
      bytesMem nvHintsPtr nvCexHintsBs ⋆ bytesMem nvHybDesc.work_ptr nvWorkBs ⋆
      region nvHybDesc.ar_work_ptr nvHybDesc.ar_work_cap.toNat ⋆
      cecWasmMem nvHybVmCtx nvHybMemBase 0#64 ⋆ bytesMem 0x12B4#64 nvHybPad4) nvHybCexMem := by
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvBadProbBs.length = 28 := rfl
  have hl_h : nvCexHintsBs.length = 24 := rfl
  have hl_pad : nvHybPad4.length = 4 := List.length_replicate
  have hl_d : nvHybDescBytes.length = 48 := rfl
  have hl_v : nvHybVmBytes.length = 24 := rfl
  have h1 : (nvWorkBs ++ nvBadProbBs).length = 668 := by rw [List.length_append, hl_w, hl_p]
  have h2 : (nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs).length = 692 := by
    rw [List.length_append, h1, hl_h]
  have h3 : (nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs ++ nvHybPad4).length = 696 := by
    rw [List.length_append, h2, hl_pad]
  have h4 : (nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs ++ nvHybPad4 ++ nvHybDescBytes).length =
      744 := by
    rw [List.length_append, h3, hl_d]
  have hm : Eq (nvHybCexSlabBytes.At nvWorkPtr) nvHybCexMem := rfl
  rw [nvHybCexSlabBytes,
    Mem.At_append_sep _ _ _ (by rw [h4, hl_v]; decide),
    Mem.At_append_sep _ _ _ (by rw [h3, hl_d]; decide),
    Mem.At_append_sep _ _ _ (by rw [h2, hl_pad]; decide),
    Mem.At_append_sep _ _ _ (by rw [h1, hl_h]; decide),
    Mem.At_append_sep _ _ _ (by rw [hl_w, hl_p]; decide),
    h4, h3, h2, h1, hl_w] at hm
  rw [show nvWorkPtr + BitVec.ofNat 64 640 = nvProbPtr from rfl,
    show nvWorkPtr + BitVec.ofNat 64 668 = nvHintsPtr from rfl,
    show nvWorkPtr + BitVec.ofNat 64 692 = 0x12B4#64 from rfl,
    show nvWorkPtr + BitVec.ofNat 64 696 = nvHybDescPtr from rfl,
    show nvWorkPtr + BitVec.ofNat 64 744 = nvHybVmCtx from rfl,
    nvHybDescBytes_sep] at hm
  have hm1 := sep_mono_r nvHybVmBytes_sep hm
  rw [← bytesMem_eq_At nvWorkPtr nvWorkBs (by rw [hl_w]; decide),
    ← bytesMem_eq_At nvProbPtr nvBadProbBs (by rw [hl_p]; decide),
    ← bytesMem_eq_At nvHintsPtr nvCexHintsBs (by rw [hl_h]; decide),
    ← bytesMem_eq_At 0x12B4#64 nvHybPad4 (by rw [hl_pad]; decide)] at hm1
  have hrz : region nvHybDesc.ar_work_ptr nvHybDesc.ar_work_cap.toNat =
      (emp : Mem 64 → Prop) := by
    show region nvHybArWorkPtr 0 = emp; exact region_zero
  rw [hrz]
  have heq :
      (((((bytesMem nvWorkPtr nvWorkBs ⋆ bytesMem nvProbPtr nvBadProbBs) ⋆
            bytesMem nvHintsPtr nvCexHintsBs) ⋆
          bytesMem 0x12B4#64 nvHybPad4) ⋆
        cecHybDescMem nvHybDescPtr nvHybDesc) ⋆
        cecWasmMem nvHybVmCtx nvHybMemBase 0#64) =
      (cecHybDescMem nvHybDescPtr nvHybDesc ⋆ bytesMem nvProbPtr nvBadProbBs ⋆
        bytesMem nvHintsPtr nvCexHintsBs ⋆ bytesMem nvHybDesc.work_ptr nvWorkBs ⋆
        (emp : Mem 64 → Prop) ⋆ cecWasmMem nvHybVmCtx nvHybMemBase 0#64 ⋆
        bytesMem 0x12B4#64 nvHybPad4) := by
    simp only [Std.ExtHashMap.sep_emp, nvHybDesc]
    ac_rfl
  exact heq ▸ hm1

/-! ## 7. Kernel-Verified Hybrid `NV-1` Accepting (`ret = 20`) & CEX (`ret = 10`) -/

private def cecHybFlatTbl : List TFlatFn :=
  reifyFns cecHybModule.fns

private def nvHybAcceptSlab : SlabMem :=
  { base := nvWorkPtr
  , depth := 10
  , len := 768
  , tree :=
      BTree.setBytesAux 10
        (BTree.setBytesAux 10
          (BTree.setBytesAux 10 (BTree.zero 10) 640 nvProbBs)
          696 nvHybDescBytes)
        744 nvHybVmBytes }

private def nvHybCexSlab : SlabMem :=
  { base := nvWorkPtr
  , depth := 10
  , len := 768
  , tree :=
      BTree.setBytesAux 10
        (BTree.setBytesAux 10
          (BTree.setBytesAux 10
            (BTree.setBytesAux 10 (BTree.zero 10) 640 nvBadProbBs)
            668 nvCexHintsBs)
          696 nvHybDescBytes)
        744 nvHybVmBytes }

private theorem nvHybAcceptSlab_rel : nvHybAcceptSlab.Rel nvHybMem := by
  have hwf0 := BTree.zero_wf 10
  have hwf1 := BTree.setBytesAux_wf hwf0 640 nvProbBs
  have hwf2 := BTree.setBytesAux_wf hwf1 696 nvHybDescBytes
  refine ⟨by decide, by decide, BTree.setBytesAux_wf hwf2 744 nvHybVmBytes, fun p => ?_⟩
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvProbBs.length = 28 := rfl
  have hl_pad : nvHybPad28.length = 28 := List.length_replicate
  have hl_d : nvHybDescBytes.length = 48 := rfl
  have hl_v : nvHybVmBytes.length = 24 := rfl
  have h1 : (nvWorkBs ++ nvProbBs).length = 668 := by rw [List.length_append, hl_w, hl_p]
  have h2 : (nvWorkBs ++ nvProbBs ++ nvHybPad28).length = 696 := by
    rw [List.length_append, h1, hl_pad]
  have h3 : (nvWorkBs ++ nvProbBs ++ nvHybPad28 ++ nvHybDescBytes).length = 744 := by
    rw [List.length_append, h2, hl_d]
  have hlen : nvHybSlabBytes.length = 768 := by
    rw [nvHybSlabBytes, List.length_append, h3, hl_v]
  dsimp only [nvHybMem]
  rw [get?_At nvHybSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  rw [show nvHybAcceptSlab.base = nvWorkPtr from rfl,
    show nvHybAcceptSlab.depth = 10 from rfl,
    show nvHybAcceptSlab.len = 768 from rfl]
  suffices h : ∀ idx : Nat,
      nvHybSlabBytes[idx]? =
        if idx < 768 then some (BTree.get 10 nvHybAcceptSlab.tree idx) else none from h _
  intro idx
  by_cases hlt : idx < 768
  · simp only [hlt, ↓reduceIte, nvHybSlabBytes, nvHybAcceptSlab]
    by_cases h744 : idx < 744
    · rw [List.getElem?_append_left (by omega),
        BTree.get_setBytesAux_out hwf2 (by rw [hl_v]; decide) (by omega) (Or.inl h744)]
      by_cases h696 : idx < 696
      · rw [List.getElem?_append_left (by omega),
          BTree.get_setBytesAux_out hwf1 (by rw [hl_d]; decide) (by omega) (Or.inl h696)]
        by_cases h668 : idx < 668
        · rw [List.getElem?_append_left (by omega)]
          by_cases h640 : idx < 640
          · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
            simp only [h640, ↓reduceIte]
            rw [BTree.get_setBytesAux_out hwf0 (by rw [hl_p]; decide) (by omega) (Or.inl h640),
              BTree.get_zero]
          · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
            have hB := BTree.get_setBytesAux_in hwf0 (off := 640) (k := idx - 640)
              (bs := nvProbBs) (by rw [hl_p]; decide) (by omega)
            rw [show 640 + (idx - 640) = idx by omega] at hB; rw [hB]
        · rw [List.getElem?_append_right (by omega), h1, nvHybPad28, List.getElem?_replicate]
          simp only [show idx - 668 < 28 by omega, ↓reduceIte]
          rw [BTree.get_setBytesAux_out hwf0 (by rw [hl_p]; decide) (by omega)
            (Or.inr (by rw [hl_p]; omega)), BTree.get_zero]
      · rw [List.getElem?_append_right (by omega), h2, List.getElem?_eq_getElem (by omega)]
        have hB := BTree.get_setBytesAux_in hwf1 (off := 696) (k := idx - 696)
          (bs := nvHybDescBytes) (by rw [hl_d]; decide) (by omega)
        rw [show 696 + (idx - 696) = idx by omega] at hB; rw [hB]
    · rw [List.getElem?_append_right (by omega), h3, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in hwf2 (off := 744) (k := idx - 744)
        (bs := nvHybVmBytes) (by rw [hl_v]; decide) (by omega)
      rw [show 744 + (idx - 744) = idx by omega] at hB; rw [hB]
  · simp only [hlt, ↓reduceIte]; exact List.getElem?_eq_none (by omega)

private theorem nvHybCexSlab_rel : nvHybCexSlab.Rel nvHybCexMem := by
  have hwf0 := BTree.zero_wf 10
  have hwf1 := BTree.setBytesAux_wf hwf0 640 nvBadProbBs
  have hwf2 := BTree.setBytesAux_wf hwf1 668 nvCexHintsBs
  have hwf3 := BTree.setBytesAux_wf hwf2 696 nvHybDescBytes
  have hwf4 : BTree.Wf 10 nvHybCexSlab.tree := by
    dsimp only [nvHybCexSlab]; exact BTree.setBytesAux_wf hwf3 744 nvHybVmBytes
  refine ⟨by decide, by decide, hwf4, fun p => ?_⟩
  have hl_w : nvWorkBs.length = 640 := List.length_replicate
  have hl_p : nvBadProbBs.length = 28 := rfl
  have hl_h : nvCexHintsBs.length = 24 := rfl
  have hl_pad : nvHybPad4.length = 4 := List.length_replicate
  have hl_d : nvHybDescBytes.length = 48 := rfl
  have hl_v : nvHybVmBytes.length = 24 := rfl
  have h1 : (nvWorkBs ++ nvBadProbBs).length = 668 := by rw [List.length_append, hl_w, hl_p]
  have h2 : (nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs).length = 692 := by
    rw [List.length_append, h1, hl_h]
  have h3 : (nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs ++ nvHybPad4).length = 696 := by
    rw [List.length_append, h2, hl_pad]
  have h4 : (nvWorkBs ++ nvBadProbBs ++ nvCexHintsBs ++ nvHybPad4 ++ nvHybDescBytes).length =
      744 := by
    rw [List.length_append, h3, hl_d]
  have hlen : nvHybCexSlabBytes.length = 768 := by
    rw [nvHybCexSlabBytes, List.length_append, h4, hl_v]
  dsimp only [nvHybCexMem]
  rw [get?_At nvHybCexSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  rw [show nvHybCexSlab.base = nvWorkPtr from rfl,
    show nvHybCexSlab.depth = 10 from rfl,
    show nvHybCexSlab.len = 768 from rfl]
  suffices h : ∀ idx : Nat,
      nvHybCexSlabBytes[idx]? =
        if idx < 768 then some (BTree.get 10 nvHybCexSlab.tree idx) else none from h _
  intro idx
  by_cases hlt : idx < 768
  · simp only [hlt, ↓reduceIte, nvHybCexSlabBytes, nvHybCexSlab]
    by_cases h744 : idx < 744
    · rw [List.getElem?_append_left (by omega),
        BTree.get_setBytesAux_out hwf3 (by rw [hl_v]; decide) (by omega) (Or.inl h744)]
      by_cases h696 : idx < 696
      · rw [List.getElem?_append_left (by omega),
          BTree.get_setBytesAux_out hwf2 (by rw [hl_d]; decide) (by omega) (Or.inl h696)]
        by_cases h692 : idx < 692
        · rw [List.getElem?_append_left (by omega)]
          by_cases h668 : idx < 668
          · rw [List.getElem?_append_left (by omega),
              BTree.get_setBytesAux_out hwf1 (by rw [hl_h]; decide) (by omega) (Or.inl h668)]
            by_cases h640 : idx < 640
            · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
              simp only [h640, ↓reduceIte]
              rw [BTree.get_setBytesAux_out hwf0 (by rw [hl_p]; decide) (by omega)
                (Or.inl h640), BTree.get_zero]
            · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
              have hB := BTree.get_setBytesAux_in hwf0 (off := 640) (k := idx - 640)
                (bs := nvBadProbBs) (by rw [hl_p]; decide) (by omega)
              rw [show 640 + (idx - 640) = idx by omega] at hB; rw [hB]
          · rw [List.getElem?_append_right (by omega), h1, List.getElem?_eq_getElem (by omega)]
            have hB := BTree.get_setBytesAux_in hwf1 (off := 668) (k := idx - 668)
              (bs := nvCexHintsBs) (by rw [hl_h]; decide) (by omega)
            rw [show 668 + (idx - 668) = idx by omega] at hB; rw [hB]
        · rw [List.getElem?_append_right (by omega), h2, nvHybPad4, List.getElem?_replicate]
          simp only [show idx - 692 < 4 by omega, ↓reduceIte]
          rw [BTree.get_setBytesAux_out hwf1 (by rw [hl_h]; decide) (by omega)
              (Or.inr (by rw [hl_h]; omega)),
            BTree.get_setBytesAux_out hwf0 (by rw [hl_p]; decide) (by omega)
              (Or.inr (by rw [hl_p]; omega)),
            BTree.get_zero]
      · rw [List.getElem?_append_right (by omega), h3, List.getElem?_eq_getElem (by omega)]
        have hB := BTree.get_setBytesAux_in hwf2 (off := 696) (k := idx - 696)
          (bs := nvHybDescBytes) (by rw [hl_d]; decide) (by omega)
        rw [show 696 + (idx - 696) = idx by omega] at hB; rw [hB]
    · rw [List.getElem?_append_right (by omega), h4, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in hwf3 (off := 744) (k := idx - 744)
        (bs := nvHybVmBytes) (by rw [hl_v]; decide) (by omega)
      rw [show 744 + (idx - 744) = idx by omega] at hB; rw [hB]
  · simp only [hlt, ↓reduceIte]; exact List.getElem?_eq_none (by omega)

private def runHybSlabAccept : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvHybVmCtx, nvHybDescPtr, ())
  match interp cecHybFlatTbl 500 [] (pushTup args [])
      (reifyFunc Src.ArtBridge.cec_check_bytes_hybrid_body) nvHybAcceptSlab with
  | some ((r, ()), _) => some r
  | none => none

private def runHybSlabCex : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvHybVmCtx, nvHybDescPtr, ())
  match interp cecHybFlatTbl 500 [] (pushTup args [])
      (reifyFunc Src.ArtBridge.cec_check_bytes_hybrid_body) nvHybCexSlab with
  | some ((r, ()), _) => some r
  | none => none

private theorem runHybSlabAccept_eq : runHybSlabAccept = some cecAccept64 := by
  t_kernel_rfl

private theorem runHybSlabCex_eq : runHybSlabCex = some cecSat64 := by
  t_kernel_rfl

private theorem cecHybFlatTbl_sound_exec (Γguest : Env) :
    TblSound (cecHybExecEnv Γguest) cecHybFlatTbl :=
  tblSound_of_wp cecHybModule_wf fun _ hfn _ _ _ _ hG =>
    sccStep_wp_of_mem cecHybLinked_moduleOk.nodup Γguest (List.mem_append_right _ hfn) hG

private theorem cecHybFlatTbl_sound_ofModule :
    TblSound (Env.ofModule cecHybLinkedMod cecHybLinkedEnv) cecHybFlatTbl :=
  tblSound_of_wp cecHybModule_wf fun _ hfn _ _ _ _ hG =>
    cecHybLinked_moduleOk.ofModule.wp_mem (List.mem_append_right _ hfn) hG

private theorem hybrid_nv_accept_of_tblSound {Γ : Env} (htbl : TblSound Γ cecHybFlatTbl) :
    ∀ (Q : Post [i64]),
      Func.wp Γ Src.ArtBridge.cec_check_bytes_hybrid_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' := by
  intro Q hwp
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvHybVmCtx, nvHybDescPtr, ())
  have hrun := runHybSlabAccept_eq
  dsimp only [runHybSlabAccept] at hrun
  cases hs : interp cecHybFlatTbl 500 [] (pushTup args [])
      (reifyFunc Src.ArtBridge.cec_check_bytes_hybrid_body) nvHybAcceptSlab with
  | none => rw [hs] at hrun; cases hrun
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hrun; dsimp only at hrun; cases hrun
    obtain ⟨m', _, hQ⟩ := wp_pin_of_interp_tbl htbl Src.ArtBridge.cec_check_bytes_hybrid_wf
      nvHybAcceptSlab_rel hs hwp
    exact ⟨m', hQ⟩

private theorem hybrid_nv_cex_of_tblSound {Γ : Env} (htbl : TblSound Γ cecHybFlatTbl) :
    ∀ (Q : Post [i64]),
      Func.wp Γ Src.ArtBridge.cec_check_bytes_hybrid_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybCexMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecSat64, ()) m' := by
  intro Q hwp
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvHybVmCtx, nvHybDescPtr, ())
  have hrun := runHybSlabCex_eq
  dsimp only [runHybSlabCex] at hrun
  cases hs : interp cecHybFlatTbl 500 [] (pushTup args [])
      (reifyFunc Src.ArtBridge.cec_check_bytes_hybrid_body) nvHybCexSlab with
  | none => rw [hs] at hrun; cases hrun
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hrun; dsimp only at hrun; cases hrun
    obtain ⟨m', _, hQ⟩ := wp_pin_of_interp_tbl htbl Src.ArtBridge.cec_check_bytes_hybrid_wf
      nvHybCexSlab_rel hs hwp
    exact ⟨m', hQ⟩

/-- Hybrid `NV-1` (accept, `ret = 20#64`): through the empty-hints → `cec_run_ctx` path of
`cec_check_bytes_hybrid` in the `577`-function `cecHybLinkedMod` (for ANY guest environment
`Γguest`, `0` `ModuleOk` hypotheses), any valid `Func.wp` postcondition `Q` on `nvHybMem` MUST hold
at `(20#64, m')` (kernel-reduced via `t_kernel_rfl`, `<= std3`). -/
theorem cec_check_bytes_hybrid_nv_accept (Γguest : Env) :
    ∀ (Q : Post [i64]),
      Func.wp (cecHybExecEnv Γguest) Src.ArtBridge.cec_check_bytes_hybrid_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' :=
  hybrid_nv_accept_of_tblSound (cecHybFlatTbl_sound_exec Γguest)

/-- Hybrid `NV-1` (counterexample, `ret = 10#64`): through `cec_run_ctx_hybrid` →
`cec_exec_hint_op_hybrid` → `cec_exec_hint_op` (`CEC_OP_CEX_PI`) in the `577`-function
`cecHybLinkedMod` (for ANY guest environment `Γguest`, `0` `ModuleOk` hypotheses), any valid
`Func.wp` postcondition `Q` on `nvHybCexMem` MUST hold at `(10#64, m')`. -/
theorem cec_check_bytes_hybrid_nv_cex (Γguest : Env) :
    ∀ (Q : Post [i64]),
      Func.wp (cecHybExecEnv Γguest) Src.ArtBridge.cec_check_bytes_hybrid_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybCexMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecSat64, ()) m' :=
  hybrid_nv_cex_of_tblSound (cecHybFlatTbl_sound_exec Γguest)

/-- Companion `Env.ofModule` hybrid accept `NV-1` (`ret = 20#64`, `0` `ModuleOk` hypotheses). -/
theorem cec_check_bytes_hybrid_ofModule_nv_accept :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecHybLinkedMod cecHybLinkedEnv)
        Src.ArtBridge.cec_check_bytes_hybrid_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' :=
  hybrid_nv_accept_of_tblSound cecHybFlatTbl_sound_ofModule

/-- Companion `Env.ofModule` hybrid counterexample `NV-1` (`ret = 10#64`, `0` `ModuleOk`
hypotheses). -/
theorem cec_check_bytes_hybrid_ofModule_nv_cex :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecHybLinkedMod cecHybLinkedEnv)
        Src.ArtBridge.cec_check_bytes_hybrid_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybCexMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecSat64, ()) m' :=
  hybrid_nv_cex_of_tblSound cecHybFlatTbl_sound_ofModule

/-- Concrete `nvHybMem` precondition discharge for `cec_check_bytes_hybrid_linked_sound`
(`0` `ModuleOk` hypotheses). -/
theorem nv_cec_check_bytes_hybrid_accept_wp
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec) :
    Func.wp (cecHybExecEnv Γguest) Src.ArtBridge.cec_check_bytes_hybrid_body
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybMem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = nvHybDesc.work_cap.toNat ∧
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) ∧
          (res = cecAccept64 →
            ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter) ∧
          (res = cecSat64 →
            ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (cecHybDescMem nvHybDescPtr nvHybDesc ⋆ bytesMem nvProbPtr nvProbBs ⋆
            bytesMem nvHintsPtr [] ⋆ bytesMem nvHybDesc.work_ptr workBs' ⋆
            region nvHybDesc.ar_work_ptr nvHybDesc.ar_work_cap.toNat ⋆
            cecWasmMem nvHybVmCtx nvHybMemBase 0#64 ⋆ bytesMem nvHintsPtr nvHybPad28) m')
      (fun _ _ _ _ => False) :=
  cec_check_bytes_hybrid_linked_sound Γguest hGuest
    nvProbPtr nvProbLen nvHintsPtr nvHintsLen nvHybVmCtx nvHybDescPtr
    nvHybDesc nvProbBs [] nvWorkBs nvHybMemBase 0#64 (bytesMem nvHintsPtr nvHybPad28) nvHybMem _
    nvProbBs_length rfl nvWorkBs_length nvHybMem_sep
    (fun _ workBs' _ hwl hdom h20 h10 hm' => ⟨workBs', hwl, hdom, h20, h10, hm'⟩)

/-- Concrete `nvHybCexMem` precondition discharge for `cec_check_bytes_hybrid_linked_sound`
(`0` `ModuleOk` hypotheses). -/
theorem nv_cec_check_bytes_hybrid_cex_wp
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec) :
    Func.wp (cecHybExecEnv Γguest) Src.ArtBridge.cec_check_bytes_hybrid_body
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybCexMem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = nvHybDesc.work_cap.toNat ∧
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) ∧
          (res = cecAccept64 →
            ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterEquiv p.toMiter) ∧
          (res = cecSat64 →
            ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (cecHybDescMem nvHybDescPtr nvHybDesc ⋆ bytesMem nvProbPtr nvBadProbBs ⋆
            bytesMem nvHintsPtr nvCexHintsBs ⋆ bytesMem nvHybDesc.work_ptr workBs' ⋆
            region nvHybDesc.ar_work_ptr nvHybDesc.ar_work_cap.toNat ⋆
            cecWasmMem nvHybVmCtx nvHybMemBase 0#64 ⋆ bytesMem 0x12B4#64 nvHybPad4) m')
      (fun _ _ _ _ => False) :=
  cec_check_bytes_hybrid_linked_sound Γguest hGuest
    nvProbPtr nvProbLen nvHintsPtr nvCexHintsLen nvHybVmCtx nvHybDescPtr
    nvHybDesc nvBadProbBs nvCexHintsBs nvWorkBs nvHybMemBase 0#64 (bytesMem 0x12B4#64 nvHybPad4)
    nvHybCexMem _ nvBadProbBs_length nvCexHintsBs_length nvWorkBs_length nvHybCexMem_sep
    (fun _ workBs' _ hwl hdom h20 h10 hm' => ⟨workBs', hwl, hdom, h20, h10, hm'⟩)

end LeanQbe.T.Examples.Cec.HybLink
