/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Arisca.Proofs.Full
public import LeanQbe.T.Examples.Arisca.Spec.Module
public import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic
public import LeanQbe.T.Examples.Arisca.Proofs.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Examples.Arisca.Proofs.Module.arisca_full_solve_and_check_bytes
public import LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge

/-!
# Coalesced Specification & Proof Compatibility Shell for `Arisca.WasmFull`

Re-exports `Arisca.Spec.Module` / `Arisca.Spec.Lib.WasmGuest` specs, `fullSpecTable` / `fullEnv`,
`Arisca.Proofs.Module` helpers, `arisca_full_solve_and_check_{aig,bytes}_wp`,
`hostAriscaFullMod_ok`, and `bitblast_to_arisca_full_solve_and_check_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmFull

public section

section SpecSurface
open LeanQbe.T LeanQbe.T.Examples.Arisca.Proofs.Full

export LeanQbe.T.Examples.Arisca.Spec.Lib (wasmSolveAigSpec)

export LeanQbe.T.Examples.Arisca.Spec.Module
  (arAigDescMem arBytesDescMem ariscaFullSolveAndCheckAigSpec ariscaFullSolveAndCheckBytesSpec)

/-- Closed `48`-row specification table (`45` ARiSCA fns + `2` Track-1B wrappers + `1` extern). -/
@[expose] def fullSpecTable : List SpecEntry :=
  ariscaSpecTable ++
  [ ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩
  , ⟨"arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckBytesSpec, true⟩
  , ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
      wasmSolveAigSpec, true⟩ ]

/-- Closed canonical `Env` for `hostAriscaFullMod`. -/
@[expose] def fullEnv : T.Env := T.Env.ofTable fullSpecTable
end SpecSurface

section ProofCommonSurface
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
end ProofCommonSurface

section ProofAigSurface
open LeanQbe.T LeanQbe.T.Examples.Arisca.Spec.Header LeanQbe.T.Examples.Arisca.Spec.Driver

theorem arisca_full_solve_and_check_aig_wp (Γ : T.Env)
    (hRd32 : Γ.Has "ar_rd32" arRd32Spec)
    (hCheckAig : Γ.Has "arisca_check_aig" ariscaCheckAigSpec)
    (hWasm : Γ.Has "arisca_wasm_solve_aig" wasmSolveAigSpec) :
    ∀ xs m Q X, ariscaFullSolveAndCheckAigSpec xs m Q X →
      Func.wp Γ arisca_full_solve_and_check_aig_body xs m Q X :=
  Proofs.Module.arisca_full_solve_and_check_aig_wp Γ hRd32 hCheckAig hWasm
end ProofAigSurface

section ProofTopSurface
open LeanQbe.T LeanQbe.T.Examples.Arisca Src.Module List
open LeanQbe.T.Examples.Arisca.Spec Spec.Parse Proofs.Full Proofs.BitblastBridge

export LeanQbe.T.Examples.Arisca.Proofs.Module (ariscaCircuitProp_two_outs_unsat)

theorem arisca_full_solve_and_check_bytes_wp (Γ : T.Env)
    (hParse : Γ.Has "ar_parse_aig" arParseAigSpec)
    (hSolveAig : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec) :
    ∀ xs m Q X, ariscaFullSolveAndCheckBytesSpec xs m Q X →
      Func.wp Γ arisca_full_solve_and_check_bytes_body xs m Q X :=
  Proofs.Module.arisca_full_solve_and_check_bytes_wp Γ hParse hSolveAig

theorem hostAriscaFullMod_ok : ModuleOk fullEnv hostAriscaFullMod :=
  Proofs.Module.moduleOk_append2 hostAriscaFullMod_checkAcyclic hostAriscaFullMod_wf rfl
    ariscaModule_ok rfl rfl fullSpecTable_nodup
    (by rw [(rfl : ariscaSpecTable.map SpecEntry.name = ariscaModule.fns.map Fn.name)]; decide)
    (by rw [(rfl : ariscaSpecTable.map SpecEntry.name = ariscaModule.fns.map Fn.name)]; decide)
    (by decide)
    (arisca_full_solve_and_check_aig_wp fullEnv (fullEnv_row_at 0 _) (fullEnv_row_at 42 _)
      (fullEnv_row_at 47 _))
    (arisca_full_solve_and_check_bytes_wp fullEnv (fullEnv_row_at 13 _) (fullEnv_row_at 45 _))

theorem bitblast_to_arisca_full_solve_and_check_sound {g : Bitblast.Ref.Aig} (hwf : g.Wf)
    {w : Nat} (_hw1 : 1 ≤ w) (_hw128 : w ≤ 128) {lsA lsB : List UInt32}
    {specA specB : (Nat → Bool) → BitVec w}
    (hA : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsA (specA σ))
    (hB : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsB (specB σ))
    (hprop : ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB))) :
    ∀ σ, specA σ = specB σ := fun σ =>
  CircuitLib.AigBridge.bitblast_to_arisca_two_slices_eq hwf (hA σ).1 (hB σ).1 σ
    (specA σ) (specB σ) (hA σ).2 (hB σ).2 hprop
end ProofTopSurface

end

end LeanQbe.T.Examples.Arisca.WasmFull
