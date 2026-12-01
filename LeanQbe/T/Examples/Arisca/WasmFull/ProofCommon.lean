/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Arisca.WasmFull.Spec
public import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic
/-! # Legacy Compatibility Shell for `Arisca.WasmFull.ProofCommon` (Retired in Wave 3) -/
set_option autoImplicit false
public section
namespace LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Proofs.Full
export LeanQbe.T.Examples.Arisca.Proofs.Module
  (env_ofTable_append_of_mem_left env_ofTable_append_of_not_mem_left arAigDescMem_to_region
   region32_to_arAigDescMem bv64_ult_sub_max_toNat bv64_pad8_eq bv64_shr2_and_not7_le
   wasmMemInv_store32_at wasmMemInv_store64_at zero_arctx_loop full_copy_to_wasm_loops
   full_copy_to_ctx_loops load_bdesc_aig load_bdesc_aig_off0 load_bdesc_len load_bdesc_spec
   load_desc_aig load_desc_aig_off0 load_desc_olit load_desc_M load_desc_I load_desc_A
   load_desc_O store_desc_aig store_desc_aig_off0 store_desc_olit store_desc_M store_desc_I
   store_desc_A store_desc_O)

theorem fullSpecTable_nodup : (fullSpecTable.map SpecEntry.name).Nodup := by
  show ([ "ar_rd32", "ar_next_word", "ar_aalloc", "u64_mul128", "ar_cmul", "ar_cadd", "ar_csub",
    "ar_cneg", "ar_cfrom_small", "ar_cpow2", "ar_pnum", "ar_pch", "ar_pvarint", "ar_parse_aig",
    "ar_parse_art_header_and_tables", "ar_mcmp", "ar_mhas_from", "ar_sigbit", "ar_msig",
    "ar_mvanish", "ar_munion", "ar_compact", "ar_sort_combine", "ar_gallop", "ar_merge_products",
    "ar_apply", "ar_add_q", "ar_build_sp0", "ar_load_rule", "ar_store_rule", "ar_build_R",
    "ar_ttsim", "ar_dzero", "ar_dlit", "ar_dmul", "ar_daxpy", "ar_dcanon", "ar_install_rule",
    "ar_mask6", "ar_do_gate", "ar_do_cone", "ar_setup_dynamic", "arisca_check_aig",
    "ar_check_main", "arisca_check_bytes", "arisca_full_solve_and_check_aig",
    "arisca_full_solve_and_check_bytes", "arisca_wasm_solve_aig" ] : List String).Nodup; decide
theorem fullSpecTable_noExit : ∀ e ∈ fullSpecTable, e.noExit = true := fun e he => by
  dsimp only [fullSpecTable] at he
  rcases List.mem_append.mp he with h | h
  · exact ariscaSpecTable_noExit e h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
theorem fullEnv_noExit :
    ∀ f as bs xs m Q X X', fullEnv f as bs xs m Q X → fullEnv f as bs xs m Q X' :=
  T.Env.ofTable_noExit fullSpecTable_noExit
theorem fullEnv_row_at (i : Nat) (e : SpecEntry) (hi : fullSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fullEnv e.name e.as e.rs xs m Q X := fun xs m Q X h =>
  T.Env.ofTable_of_mem (List.mem_of_getElem? hi) fullSpecTable_nodup (hno xs m Q X h)
theorem ariscaEnv_le_fullEnv : ariscaEnv.le fullEnv := Proofs.Module.env_ofTable_append_left
end LeanQbe.T.Examples.Arisca.WasmFull
end
