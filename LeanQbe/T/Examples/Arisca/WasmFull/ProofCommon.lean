/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Arisca.WasmFull.Spec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.SlabLayout
import Kraken.Separation

/-!
# Shared WP Helpers for Track-1B Full Wasm-ARiSCA (`Arisca.WasmFull.ProofCommon`)

Contains (`<= std3`, `0` `sorry`, strictly arch-neutral):
- `fullSpecTable` uniqueness / `noExit` / `fullEnv` lookup lemmas (`ariscaEnv_le_fullEnv`)
- `ArAigDesc` & `ArBytesDesc` `@[c0_load]`/`@[c0_store]` accessors & `region 32` conversions
- `BitVec 64` alignment / shift / arithmetic helpers
- Factored loop helpers (`zero_arctx_loop`, `full_copy_to_wasm_loops`, `full_copy_to_ctx_loops`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmFull

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit LeanQbe.T.ProofUtil LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proof

public section

/-! ## 1. `fullSpecTable` & Environment Lemmas -/

theorem fullSpecTable_nodup : (fullSpecTable.map SpecEntry.name).Nodup := by
  show ([ "ar_rd32", "ar_next_word", "ar_aalloc", "u64_mul128", "ar_cmul", "ar_cadd",
      "ar_csub", "ar_cneg", "ar_cfrom_small", "ar_cpow2"
    , "ar_pnum", "ar_pch", "ar_pvarint", "ar_parse_aig", "ar_parse_art_header_and_tables"
    , "ar_mcmp", "ar_mhas_from", "ar_sigbit", "ar_msig", "ar_mvanish", "ar_munion"
    , "ar_compact", "ar_sort_combine", "ar_gallop", "ar_merge_products", "ar_apply"
    , "ar_add_q", "ar_build_sp0", "ar_load_rule", "ar_store_rule", "ar_build_R"
    , "ar_ttsim", "ar_dzero", "ar_dlit", "ar_dmul", "ar_daxpy", "ar_dcanon"
    , "ar_install_rule", "ar_mask6", "ar_do_gate", "ar_do_cone", "ar_setup_dynamic"
    , "arisca_check_aig", "ar_check_main", "arisca_check_bytes"
    , "arisca_full_solve_and_check_aig", "arisca_full_solve_and_check_bytes"
    , "arisca_wasm_solve_aig" ] : List String).Nodup
  decide

theorem fullSpecTable_noExit : ∀ e ∈ fullSpecTable, e.noExit = true := by
  intro e he
  dsimp only [fullSpecTable] at he
  rcases List.mem_append.mp he with h | h
  · exact ariscaSpecTable_noExit e h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl

theorem fullEnv_noExit :
    ∀ f as bs xs m Q X X',
      fullEnv f as bs xs m Q X → fullEnv f as bs xs m Q X' :=
  T.Env.ofTable_noExit fullSpecTable_noExit

theorem fullEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : fullSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → fullEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    T.Env.ofTable_of_mem (List.mem_of_getElem? hi) fullSpecTable_nodup (hno xs m Q X h)

private theorem env_ofTable_append_left {t1 t2 : List SpecEntry} :
    (T.Env.ofTable t1).le (T.Env.ofTable (t1 ++ t2)) := by
  induction t1 with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    intro f as bs xs m Q X h
    rcases h with ⟨h', h⟩ | ⟨hn, h⟩
    · exact Or.inl ⟨h', h⟩
    · exact Or.inr ⟨hn, ih f as bs xs m Q X h⟩

private theorem env_ofTable_not_mem {t : List SpecEntry} {f : Sym}
    (hf : f ∉ t.map SpecEntry.name) {as rs xs m Q X} :
    T.Env.ofTable t f as rs xs m Q X → False := by
  induction t with
  | nil => exact False.elim
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hf
    intro h
    rcases h with ⟨h', _⟩ | ⟨_, hs⟩
    · exact absurd h'.1.symm hf.1
    · exact ih hf.2 hs

theorem env_ofTable_append_of_mem_left {t1 t2 : List SpecEntry}
    (hnd : ((t1 ++ t2).map SpecEntry.name).Nodup)
    {f : Sym} (hf : f ∈ t1.map SpecEntry.name) {as rs xs m Q X} :
    T.Env.ofTable (t1 ++ t2) f as rs xs m Q X → T.Env.ofTable t1 f as rs xs m Q X := by
  induction t1 with
  | nil => simp at hf
  | cons e es ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
    intro h
    rcases h with ⟨h', hs⟩ | ⟨hne, hs⟩
    · exact Or.inl ⟨h', hs⟩
    · simp only [List.map_cons, List.mem_cons] at hf
      rcases hf with hf0 | hf'
      · exact False.elim (env_ofTable_not_mem hnd.1 (hf0 ▸ hs))
      · exact Or.inr ⟨hne, ih hnd.2 hf' hs⟩

theorem env_ofTable_append_of_not_mem_left {t1 t2 : List SpecEntry}
    {f : Sym} (hf : f ∉ t1.map SpecEntry.name) {as rs xs m Q X} :
    T.Env.ofTable (t1 ++ t2) f as rs xs m Q X → T.Env.ofTable t2 f as rs xs m Q X := by
  induction t1 with
  | nil => intro h; exact h
  | cons e es ih =>
    simp only [List.cons_append, List.map_cons, List.mem_cons, not_or] at hf ⊢
    intro h
    rcases h with ⟨h', _⟩ | ⟨_, hs⟩
    · exact absurd h'.1.symm hf.1
    · exact ih hf.2 hs

theorem ariscaEnv_le_fullEnv : ariscaEnv.le fullEnv :=
  env_ofTable_append_left

/-! ## 2. `ArAigDesc` & `ArBytesDesc` Accessors, `BitVec`, & Region Helpers -/

private theorem arAigDescMem_eq_arrays (p aigPtr olitPtr : BitVec 64) (M I A O : BitVec 32) :
    arAigDescMem p aigPtr olitPtr M I A O =
      (array64 p [aigPtr, olitPtr] ⋆ array (t := i32) (p + 16#64) [M, I, A, O]) := by
  dsimp only [arAigDescMem]
  have h64 : array64 p [aigPtr, olitPtr] = (cell64 p aigPtr ⋆ cell64 (p + 8#64) olitPtr) := by
    rw [array64_cons, array64_cons, array64_nil, sep_emp]; rfl
  have h32 : array (t := i32) (p + 16#64) [M, I, A, O] =
      (cell (t := i32) (p + 16#64) M ⋆ cell (t := i32) (p + 20#64) I ⋆
       cell (t := i32) (p + 24#64) A ⋆ cell (t := i32) (p + 28#64) O) := by
    repeat rw [array_cons]
    rw [array_nil, sep_emp]
    simp only [Ty.bytes, Ty.size, BitVec.add_assoc,
      show (16#64 : BitVec 64) + 4#64 = 20#64 by decide,
      show (20#64 : BitVec 64) + 4#64 = 24#64 by decide,
      show (24#64 : BitVec 64) + 4#64 = 28#64 by decide]
    rw [← sep_assoc, ← sep_assoc]
  rw [h64, h32]; ac_rfl

private theorem arBytesDescMem_eq_array64 (p aigPtr aigLen spec : BitVec 64) :
    arBytesDescMem p aigPtr aigLen spec = array64 p [aigPtr, aigLen, spec] := by
  dsimp only [arBytesDescMem]
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp]
  simp only [BitVec.add_assoc]
  ac_rfl

@[c0_load] theorem load_bdesc_aig {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 p = some a := by
  rw [arBytesDescMem_eq_array64] at hm
  simpa using loadVal_array64 (i := 0) (by simp) hm

@[c0_load] theorem load_bdesc_aig_off0 {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 0) = some a := by
  simpa using load_bdesc_aig hm

@[c0_load] theorem load_bdesc_len {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 8) = some l := by
  rw [arBytesDescMem_eq_array64] at hm
  simpa using loadVal_array64 (i := 1) (by simp) hm

@[c0_load] theorem load_bdesc_spec {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 16) = some s := by
  rw [arBytesDescMem_eq_array64] at hm
  simpa using loadVal_array64 (i := 2) (by simp) hm

@[c0_load] theorem load_desc_aig {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 p = some a := by
  rw [arAigDescMem_eq_arrays] at hm
  have hm1 : (array64 p [a, o] ⋆ (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  simpa using loadVal_array64 (i := 0) (by simp) hm1

@[c0_load] theorem load_desc_aig_off0 {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 (p + 0) = some a := by
  simpa using load_desc_aig hm

@[c0_load] theorem load_desc_olit {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 (p + 8) = some o := by
  rw [arAigDescMem_eq_arrays] at hm
  have hm1 : (array64 p [a, o] ⋆ (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  simpa using loadVal_array64 (i := 1) (by simp) hm1

@[c0_load] theorem load_desc_M {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 16) = some M := by
  rw [arAigDescMem_eq_arrays] at hm
  have hm1 : (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ (array64 p [a, o] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  simpa using loadVal_array (t := i32) (i := 0) (by decide) (by simp) hm1

@[c0_load] theorem load_desc_I {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 20) = some I := by
  rw [arAigDescMem_eq_arrays] at hm
  have hm1 : (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ (array64 p [a, o] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have h := loadVal_array (t := i32) (i := 1) (by decide) (by simp) hm1
  simpa [BitVec.add_assoc, Ty.bytes, Ty.size] using h

@[c0_load] theorem load_desc_A {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 24) = some A := by
  rw [arAigDescMem_eq_arrays] at hm
  have hm1 : (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ (array64 p [a, o] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have h := loadVal_array (t := i32) (i := 2) (by decide) (by simp) hm1
  simpa [BitVec.add_assoc, Ty.bytes, Ty.size] using h

@[c0_load] theorem load_desc_O {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 28) = some O := by
  rw [arAigDescMem_eq_arrays] at hm
  have hm1 : (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ (array64 p [a, o] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have h := loadVal_array (t := i32) (i := 3) (by decide) (by simp) hm1
  simpa [BitVec.add_assoc, Ty.bytes, Ty.size] using h

@[c0_store] theorem store_desc_aig {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 p ∧ (arAigDescMem p v o M I A O ⋆ R) (storeMem m i64 p v) := by
  rw [arAigDescMem_eq_arrays] at hm ⊢
  have hm1 : (array64 p [a, o] ⋆ (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_array64 (i := 0) v (by simp) hm1
  rw [show ([a, o].set 0 v) = [v, o] from rfl] at hm'
  rw [show p + BitVec.ofNat 64 (8 * 0) = p from by simp] at hok hm'
  exact ⟨hok, sep_cast hm' (by ac_rfl)⟩

@[c0_store] theorem store_desc_aig_off0 {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 (p + 0) ∧ (arAigDescMem p v o M I A O ⋆ R) (storeMem m i64 (p + 0) v) := by
  simpa using store_desc_aig v hm

@[c0_store] theorem store_desc_olit {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 (p + 8) ∧ (arAigDescMem p a v M I A O ⋆ R) (storeMem m i64 (p + 8) v) := by
  rw [arAigDescMem_eq_arrays] at hm ⊢
  have hm1 : (array64 p [a, o] ⋆ (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_array64 (i := 1) v (by simp) hm1
  rw [show ([a, o].set 1 v) = [a, v] from rfl] at hm'
  rw [show p + BitVec.ofNat 64 (8 * 1) = p + 8 from rfl] at hok hm'
  exact ⟨hok, sep_cast hm' (by ac_rfl)⟩

@[c0_store] theorem store_desc_M {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 16) ∧
      (arAigDescMem p a o v I A O ⋆ R) (storeMem m i32 (p + 16) v) := by
  rw [arAigDescMem_eq_arrays] at hm ⊢
  have hm1 : (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ (array64 p [a, o] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_array (t := i32) (i := 0) v (by decide) (by simp) hm1
  rw [show ([M, I, A, O].set 0 v) = [v, I, A, O] from rfl] at hm'
  rw [show p + 16#64 + BitVec.ofNat 64 (i32.bytes * 0) = p + 16 from by
    simp [Ty.bytes, Ty.size]] at hok hm'
  exact ⟨hok, sep_cast hm' (by ac_rfl)⟩

@[c0_store] theorem store_desc_I {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 20) ∧
      (arAigDescMem p a o M v A O ⋆ R) (storeMem m i32 (p + 20) v) := by
  rw [arAigDescMem_eq_arrays] at hm ⊢
  have hm1 : (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ (array64 p [a, o] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_array (t := i32) (i := 1) v (by decide) (by simp) hm1
  rw [show ([M, I, A, O].set 1 v) = [M, v, A, O] from rfl] at hm'
  rw [show p + 16#64 + BitVec.ofNat 64 (i32.bytes * 1) = p + 20 from by
    simp [BitVec.add_assoc, Ty.bytes, Ty.size]] at hok hm'
  exact ⟨hok, sep_cast hm' (by ac_rfl)⟩

@[c0_store] theorem store_desc_A {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 24) ∧
      (arAigDescMem p a o M I v O ⋆ R) (storeMem m i32 (p + 24) v) := by
  rw [arAigDescMem_eq_arrays] at hm ⊢
  have hm1 : (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ (array64 p [a, o] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_array (t := i32) (i := 2) v (by decide) (by simp) hm1
  rw [show ([M, I, A, O].set 2 v) = [M, I, v, O] from rfl] at hm'
  rw [show p + 16#64 + BitVec.ofNat 64 (i32.bytes * 2) = p + 24 from by
    simp [BitVec.add_assoc, Ty.bytes, Ty.size]] at hok hm'
  exact ⟨hok, sep_cast hm' (by ac_rfl)⟩

@[c0_store] theorem store_desc_O {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 28) ∧
      (arAigDescMem p a o M I A v ⋆ R) (storeMem m i32 (p + 28) v) := by
  rw [arAigDescMem_eq_arrays] at hm ⊢
  have hm1 : (array (t := i32) (p + 16#64) [M, I, A, O] ⋆ (array64 p [a, o] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_array (t := i32) (i := 3) v (by decide) (by simp) hm1
  rw [show ([M, I, A, O].set 3 v) = [M, I, A, v] from rfl] at hm'
  rw [show p + 16#64 + BitVec.ofNat 64 (i32.bytes * 3) = p + 28 from by
    simp [BitVec.add_assoc, Ty.bytes, Ty.size]] at hok hm'
  exact ⟨hok, sep_cast hm' (by ac_rfl)⟩

private theorem array_to_region {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    (hfit : t.bytes * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array a xs m) :
    region a (t.bytes * xs.length) m :=
  ⟨bytesOf xs, bytesOf_length xs, array_eq_bytesOf a xs hfit hm⟩

private theorem array64_to_region {a : BitVec 64} {xs : List (BitVec 64)}
    (hfit : 8 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    region a (8 * xs.length) m := by
  induction xs generalizing a m with
  | nil =>
    rw [array64_nil] at hm
    simp only [List.length_nil, Nat.mul_zero, region_zero]; exact hm
  | cons x xs ih =>
    rw [array64_cons] at hm
    simp only [List.length_cons, Nat.mul_succ, Nat.add_comm _ 8] at hfit ⊢
    rw [region_split (by omega)]
    exact sep_mono2 (fun _ hc => cell_to_region (b := 8) hc)
      (fun _ hr => ih (by omega) hr) m hm

theorem arAigDescMem_to_region {p aigPtr olitPtr : BitVec 64} {M I A O : BitVec 32}
    {m : Mem 64} (h : arAigDescMem p aigPtr olitPtr M I A O m) : region p 32 m := by
  rw [arAigDescMem_eq_arrays] at h
  have h1 := sep_mono2
    (fun _ h => array64_to_region (by simp only [List.length_cons, List.length_nil]; decide) h)
    (fun _ h => array_to_region (t := i32)
      (by simp only [List.length_cons, List.length_nil, Ty.bytes, Ty.size]; decide) h) m h
  simp only [List.length_cons, List.length_nil, Ty.bytes, Ty.size] at h1
  change (region p 16 ⋆ region (p + 16#64) 16) m at h1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      region_merge_eq (a := p) (n1 := 16) (n2 := 16) (n := 32) rfl (by decide)] at h1
  exact h1

theorem region32_to_arAigDescMem {p : BitVec 64} {m : Mem 64} (hm : region p 32 m) :
    ∃ aigPtr olitPtr M I A O, arAigDescMem p aigPtr olitPtr M I A O m := by
  have h1 := hm
  rw [show (32 : Nat) = 16 + 16 by rfl, region_split (by decide),
      show (16 : Nat) = 8 * 2 by rfl] at h1
  obtain ⟨⟨xs64, h64⟩, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hm1 =>
    show ∃ q : { xs : List (BitVec 64) // xs.length = 2 }, array64 p q.1 _ from
      let ⟨xs, hl, hx⟩ := region_to_array_u64 2 (by decide) hm1
      ⟨⟨xs, hl⟩, hx⟩) h1)
  rw [sep_comm, show (8 * 2 : Nat) = 4 * 4 by rfl] at h2
  obtain ⟨⟨xs32, h32⟩, h3⟩ := sep_ex_l.mp (sep_mono (fun _ hm2 =>
    show ∃ q : { xs : List (BitVec 32) // xs.length = 4 }, array (t := i32) (p + 16#64) q.1 _ from
      let ⟨xs, hl, hx⟩ := region_to_array_u32 4 (by decide) hm2
      ⟨⟨xs, hl⟩, hx⟩) h2)
  have h64' : xs64.length = 2 := h64
  have h32' : xs32.length = 4 := h32
  rcases xs64 with _ | ⟨aigPtr, _ | ⟨olitPtr, _ | _⟩⟩ <;> simp at h64'
  rcases xs32 with _ | ⟨M, _ | ⟨I, _ | ⟨A, _ | ⟨O, _ | _⟩⟩⟩⟩ <;> simp at h32'
  refine ⟨aigPtr, olitPtr, M, I, A, O, ?_⟩
  rw [arAigDescMem_eq_arrays, show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl]
  exact sep_cast h3 (by ac_rfl)

theorem bv64_ult_sub_max_toNat (p cap : BitVec 64)
    (h : ((0xFFFFFFFFFFFFFFFF#64 - p).ult cap) = false) :
    p.toNat + cap.toNat < 2 ^ 64 := by
  have hp := p.isLt; have hc := cap.isLt
  have hsub : (0xFFFFFFFFFFFFFFFF#64 - p).toNat = 2 ^ 64 - 1 - p.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 by decide]; omega)),
      show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 by decide]
  simp only [BitVec.ult, decide_eq_false_iff_not, not_lt, hsub] at h
  omega

theorem bv64_pad8_eq (p : BitVec 64) :
    (((8 : BitVec 64) - (p &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat =
      (8 - p.toNat % 8) % 8 := by
  have h1 : (p &&& (7 : BitVec 64)).toNat = p.toNat % 8 := by
    rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod p.toNat 3
  have hlt1 : (p &&& (7 : BitVec 64)).toNat < 8 := by rw [h1]; exact Nat.mod_lt _ (by decide)
  have hsub : ((8 : BitVec 64) - (p &&& (7 : BitVec 64))).toNat = 8 - p.toNat % 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show ((8 : BitVec 64)).toNat = 8 from rfl]; omega)),
      show ((8 : BitVec 64)).toNat = 8 from rfl, h1]
  rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl, hsub]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - p.toNat % 8) 3

theorem bv64_and_not7_eq (a : BitVec 64) : (a &&& ~~~7#64).toNat = (a.toNat / 8) * 8 := by
  have hsh : a &&& ~~~7#64 = (a >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi]
    by_cases h3 : i < 3
    · have ht0 : Nat.testBit 7 0 = true := rfl
      have ht1 : Nat.testBit 7 1 = true := rfl
      have ht2 : Nat.testBit 7 2 = true := rfl
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [BitVec.getLsbD, ht0, ht1, ht2]
    · have hnot : (7#64 : BitVec 64).getLsbD i = false := by
        have hlt2 : 7 < 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ i); omega
        simp [BitVec.getLsbD, show (7#64 : BitVec 64).toNat = 7 from rfl,
          Nat.testBit_lt_two_pow hlt2]
      simp only [hnot, h3, decide_true, Bool.not_false, Bool.and_true,
        Bool.true_and, decide_false]
      congr 1; omega
  rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl,
    Nat.mod_eq_of_lt (by have := a.isLt; omega)]

theorem bv64_align8_eq (x : BitVec 64) (hx : align8 x.toNat < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64).toNat = align8 x.toNat := by
  have h7 : (x + 7#64).toNat = x.toNat + 7 := by
    rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl,
      Nat.mod_eq_of_lt (by unfold align8 at hx; omega)]
  rw [bv64_and_not7_eq, h7]
  unfold align8; omega

theorem bv64_shr2_and_not7_le (x : BitVec 64) :
    ((x >>> 2) &&& ~~~7#64).toNat ≤ x.toNat / 4 := by
  rw [bv64_and_not7_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 2 = 4 from rfl]
  omega

theorem wasmMemInv_store32_at {vmCtx memBase memLen memCap : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m)
    {off : BitVec 64} (hoff : off.toNat + 4 ≤ memCap.toNat) (v : BitVec 32) :
    storeOk m i32 (memBase + off) ∧
      WasmMemInv true vmCtx memBase memLen memCap R (storeMem m i32 (memBase + off) v) := by
  have hbv : off = BitVec.ofNat 64 off.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off.isLt])
  rw [hbv]
  exact hm.store_w .w32 hoff v

theorem wasmMemInv_store64_at {vmCtx memBase memLen memCap : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m)
    {off : BitVec 64} (hoff : off.toNat + 8 ≤ memCap.toNat) (v : BitVec 64) :
    storeOk m i64 (memBase + off) ∧
      WasmMemInv true vmCtx memBase memLen memCap R (storeMem m i64 (memBase + off) v) := by
  have hbv : off = BitVec.ofNat 64 off.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off.isLt])
  rw [hbv]
  exact hm.store_w .w64 hoff v

/-! ## 3. Factored Loop WP Helpers -/

/-- Zero-initialize the 776-byte `ArCtx` header at `workBase` and convert `region workBase 776`
into `arCtxMem workBase zeroArCtxState`. -/
theorem zero_arctx_loop {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {workBase : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region workBase 776 ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (arCtxMem workBase zeroArCtxState ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Jz => Blocks.cons (ts := [i64]) (fun ⟨zi, _⟩ =>
          .let_ (op2 (.cmp .ult i64 .bool) (Arg.var zi) (Arg.imm 776#64)) fun ⟨cz, _⟩ =>
          .jnz (Arg.var cz)
            (.let_ (op2 (.add i64) (Arg.var workBase) (Arg.var zi)) fun ⟨zp, _⟩ =>
             .let_ (op1 (.trunc 32 8) (Arg.imm 0#32)) fun ⟨z8, _⟩ =>
             .store (t := i8) (Arg.var z8) (Arg.var zp)
               (.let_ (op2 (.add i64) (Arg.var zi) (Arg.imm 1#64)) fun ⟨zi1, _⟩ =>
                .jump Jz.1 (Arg.var zi1, ())))
            k)
          Blocks.nil)
        (fun Jz => .jump Jz.1 (Arg.imm 0#64, ()))) m := by
  obtain ⟨zs0, hzs0, hm_arr⟩ := region776_to_array_u8 (a := workBase) (R := R) (m := m) hm
  refine wp_loop_group (fun rem (args : Tup Val [i64]) mL =>
    let ⟨zi, _⟩ := args
    zi.toNat ≤ 776 ∧ rem = 776 - zi.toNat ∧
    ∃ zs : List (BitVec 8), zs.length = 776 ∧
      (∀ q < zi.toNat, zs.getD q 0#8 = 0#8) ∧
      (array (t := i8) workBase zs ⋆ R) mL) ?_ ?_
  · intro J rem ⟨zi, _⟩ mL hrec ⟨hzi_le, _, zs, hzs_len, hzs0_q, hmL⟩
    c0_hstraight
    refine head_wp_jnz rfl (fun hcz => ?_) (fun hcz => ?_)
    · simp only [Arg.val, BitVec.ult, decide_eq_true_eq,
        show (776#64 : BitVec 64).toNat = 776 from rfl] at hcz
      have hzi_lt : zi.toNat < zs.length := by rw [hzs_len]; exact hcz
      c0_hstraight
      have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine hrec (776 - (zi + 1#64).toNat) (zi + 1#64, ()) m (by omega)
        ⟨by omega, by rw [hzi1], zs.set zi.toNat 0#8, by simp [hzs_len],
          fun q hq => ?_, sep_cast hm (by ac_rfl)⟩
      rw [hzi1] at hq
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
      · rw [getD_eq_getElem (zs.set _ _) 0#8 (by simp [hzs_len]; omega),
          List.getElem_set_ne (by omega)]
        have h := hzs0_q q hlt
        rwa [getD_eq_getElem zs 0#8 (by omega)] at h
      · rw [getD_eq_getElem (zs.set _ _) 0#8 (by simp [hzs_len]; omega),
          List.getElem_set_self (by simp [hzs_len]; exact hcz)]
    · simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not,
        show (776#64 : BitVec 64).toNat = 776 from rfl] at hcz
      have hzi_eq : zi.toNat = 776 := by omega
      have hzs_rep : zs = List.replicate 776 0#8 := by
        refine List.ext_getElem (by rw [hzs_len, List.length_replicate]) (fun q hq1 _ => ?_)
        simp only [List.getElem_replicate]
        have h := hzs0_q q (by omega)
        rwa [getD_eq_getElem zs 0#8 (by omega)] at h
      rw [hzs_rep] at hmL
      exact hk mL (array_zero776_to_arCtxMem (cx := workBase) (R := R) (m := mL) hmL)
  · intro J hJ; c0_hsteps
    exact hJ 776 (0#64, ()) m ⟨Nat.zero_le _, rfl, zs0, hzs0,
      fun _ hq => absurd hq (Nat.not_lt_zero _), hm_arr⟩

/-- Unidirectional copy of host `aig` (`u64[M+1]`) and `olit` (`u32[O]`) into
`wasm_mem[aigOff ..)` and `wasm_mem[olitOff ..)`, preserving `WasmMemInv` and host arrays. -/
theorem full_copy_to_wasm_loops {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vmCtx memBase memLen memCap hostAigPtr hostOlitPtr aigOffBv olitOffBv : BitVec 64}
    {M O : BitVec 32} {aig : List (BitVec 64)} {olit : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLenA : aig.length = M.toNat + 1) (hLenO : olit.length = O.toNat)
    (hAigCap : aigOffBv.toNat + 8 * (M.toNat + 1) ≤ memCap.toNat)
    (hOlCap : olitOffBv.toNat + 4 * O.toNat ≤ memCap.toNat)
    (hm : WasmMemInv true vmCtx memBase memLen memCap
      (array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', WasmMemInv true vmCtx memBase memLen memCap
      (array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (op2 (.add i64) (Arg.var memBase) (Arg.var aigOffBv)) fun ⟨b1, _⟩ =>
        .group (sig := [[i64]])
          (fun Js => Blocks.cons (ts := [i64])
            (fun ⟨ki, _⟩ =>
              .let_ (op2 (.cmp .ult i64 .bool) (Arg.var ki)
                (Arg.var (BitVec.ofNat 64 (M.toNat + 1)))) fun ⟨c, _⟩ =>
              .jnz (Arg.var c)
                (.let_ (op2 (.mul i64) (Arg.var ki) (Arg.imm 8#64)) fun ⟨off1, _⟩ =>
                 .let_ (op2 (.add i64) (Arg.var b1) (Arg.var off1)) fun ⟨dst, _⟩ =>
                 .let_ (op2 (.mul i64) (Arg.var ki) (Arg.imm 8#64)) fun ⟨off2, _⟩ =>
                 .let_ (op2 (.add i64) (Arg.var hostAigPtr) (Arg.var off2)) fun ⟨src, _⟩ =>
                 .load i64 (Arg.var src) fun v =>
                 .store (t := i64) (Arg.var v) (Arg.var dst)
                   (.let_ (op2 (.add i64) (Arg.var ki) (Arg.imm 1#64)) fun ⟨ki1, _⟩ =>
                    .jump Js.1 (Arg.var ki1, ())))
                (.let_ (op2 (.add i64) (Arg.var memBase) (Arg.var olitOffBv)) fun ⟨b2, _⟩ =>
                 .group (sig := [[i32]])
                   (fun Js2 => Blocks.cons (ts := [i32])
                     (fun ⟨kj, _⟩ =>
                       .let_ (op2 (.cmp .ult i32 .bool) (Arg.var kj) (Arg.var O)) fun ⟨c2, _⟩ =>
                       .jnz (Arg.var c2)
                         (.let_ (op1 (.zext 32 64) (Arg.var kj)) fun ⟨kj64, _⟩ =>
                          .let_ (op2 (.mul i64) (Arg.var kj64) (Arg.imm 4#64)) fun ⟨o1, _⟩ =>
                          .let_ (op2 (.add i64) (Arg.var b2) (Arg.var o1)) fun ⟨dst2, _⟩ =>
                          .let_ (op1 (.zext 32 64) (Arg.var kj)) fun ⟨kj64', _⟩ =>
                          .let_ (op2 (.mul i64) (Arg.var kj64') (Arg.imm 4#64)) fun ⟨o2, _⟩ =>
                          .let_ (op2 (.add i64) (Arg.var hostOlitPtr) (Arg.var o2)) fun ⟨src2, _⟩ =>
                          .load i32 (Arg.var src2) fun v2 =>
                          .store (t := i32) (Arg.var v2) (Arg.var dst2)
                            (.let_ (op2 (.add i32) (Arg.var kj) (Arg.imm 1#32)) fun ⟨kj1, _⟩ =>
                             .jump Js2.1 (Arg.var kj1, ())))
                         k)
                     Blocks.nil)
                   (fun Js2 => .jump Js2.1 (Arg.imm 0#32, ()))))
            Blocks.nil)
          (fun Js => .jump Js.1 (Arg.imm 0#64, ()))) m := by
  let aigW := M.toNat + 1
  have haigW_lt : aigW < 2 ^ 64 := by have := M.isLt; omega
  have haigW_toNat : (BitVec.ofNat 64 (M.toNat + 1)).toNat = aigW := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  c0_hstraight
  refine wp_loop_group (fun rem (args : Tup Val [i64]) mL =>
    let ⟨ki, _⟩ := args
    ki.toNat ≤ aigW ∧ rem = aigW - ki.toNat ∧
    WasmMemInv true vmCtx memBase memLen memCap
      (array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL) ?_ ?_
  · intro J rem ⟨ki, _⟩ mL hrec ⟨hki_le, _, hmL⟩
    c0_hstraight
    refine head_wp_jnz rfl (fun hc => ?_) (fun _ => ?_)
    · simp only [Arg.val, BitVec.ult, decide_eq_true_eq, haigW_toNat] at hc
      have hki_arr : ki.toNat < aig.length := by rw [hLenA]; exact hc
      c0_hstraight
      have hmL_host : (array64 hostAigPtr aig ⋆
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
            cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
            array (t := i32) hostOlitPtr olit ⋆ R)) mL :=
        sep_cast hmL.2 (by ac_rfl)
      refine wp_load_of (c0_load_array64 hmL_host hki_arr) ?_
      have hcap_lt : memCap.toNat < 2 ^ 64 := memCap.isLt
      have hea : (aigOffBv + ki * 8#64).toNat + 8 ≤ memCap.toNat := by
        have hmul : (ki * 8#64).toNat = 8 * ki.toNat := by
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, hmul, Nat.mod_eq_of_lt (by omega)]
        omega
      have hmL_st := wasmMemInv_store64_at hmL
        (off := aigOffBv + ki * 8#64) hea (aig[ki.toNat]'hki_arr)
      rw [← BitVec.add_assoc] at hmL_st
      rw [wp_store_]
      refine ⟨hmL_st.1, ?_⟩
      have hmL' := hmL_st.2
      c0_hstraight
      have hki1 : (ki + 1#64).toNat = ki.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact hrec (aigW - (ki + 1#64).toNat) (ki + 1#64, ()) _ (by omega)
        ⟨by omega, by rw [hki1], hmL'⟩
    · c0_hstraight
      refine wp_loop_group (fun rem2 (args2 : Tup Val [i32]) mL2 =>
        let ⟨kj, _⟩ := args2
        kj.toNat ≤ O.toNat ∧ rem2 = O.toNat - kj.toNat ∧
        WasmMemInv true vmCtx memBase memLen memCap
          (array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL2) ?_ ?_
      · intro J2 rem2 ⟨kj, _⟩ mL2 hrec2 ⟨hkj_le, _, hmL2⟩
        c0_hstraight
        refine head_wp_jnz rfl (fun hc2 => ?_) (fun _ => ?_)
        · simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc2
          have hkj_arr : kj.toNat < olit.length := by rw [hLenO]; exact hc2
          c0_hstraight
          have hmL2_host : (array (t := i32) hostOlitPtr olit ⋆
              (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
                cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
                array64 hostAigPtr aig ⋆ R)) mL2 :=
            sep_cast hmL2.2 (by ac_rfl)
          have hld : loadVal mL2 i32 (hostOlitPtr + kj.setWidth 64 * 4#64) =
              some (olit[kj.toNat]'hkj_arr) := by
            rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (Ty.bytes i32) from rfl,
              c0_u32_mul_ofNat]
            exact loadVal_array (by decide) hkj_arr hmL2_host
          refine wp_load_of hld ?_
          have hcap_lt : memCap.toNat < 2 ^ 64 := memCap.isLt
          let off2 : BitVec 64 := olitOffBv + kj.setWidth 64 * 4#64
          have hea2 : off2.toNat + 4 ≤ memCap.toNat := by
            have hmul : (kj.setWidth 64 * 4#64).toNat = 4 * kj.toNat := by
              rw [BitVec.toNat_mul, BitVec.toNat_setWidth,
                show (4#64 : BitVec 64).toNat = 4 from rfl,
                Nat.mod_eq_of_lt (by have := kj.isLt; omega),
                Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
            dsimp only [off2]
            rw [BitVec.toNat_add, hmul, Nat.mod_eq_of_lt (by omega)]
            omega
          have hmL2_st := wasmMemInv_store32_at hmL2 (off := off2) hea2 (olit[kj.toNat]'hkj_arr)
          rw [show memBase + off2 = memBase + olitOffBv + kj.setWidth 64 * 4#64 by
            dsimp only [off2]; ac_rfl] at hmL2_st
          rw [wp_store_]
          refine ⟨hmL2_st.1, ?_⟩
          have hmL2' := hmL2_st.2
          c0_hstraight
          have hkj1 : (kj + 1#32).toNat = kj.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by have := O.isLt; omega)]
          exact hrec2 (O.toNat - (kj + 1#32).toNat) (kj + 1#32, ()) _ (by omega)
            ⟨by omega, by rw [hkj1], hmL2'⟩
        · exact hk mL2 hmL2
      · intro J2 hJ2; c0_hsteps
        exact hJ2 O.toNat (0#32, ()) mL ⟨Nat.zero_le _, rfl, hmL⟩
  · intro J hJ; c0_hsteps
    exact hJ aigW (0#64, ()) m ⟨Nat.zero_le _, rfl, hm⟩

/-- Copy untouched host `aig` and `olit` into fresh `ArCtx` buffers `cx->aig` and `cx->olit`. -/
theorem full_copy_to_ctx_loops {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cx hostAigPtr hostOlitPtr : BitVec 64} {M O : BitVec 32}
    {s : ArCtxState} {aig cxAig : List (BitVec 64)} {olit cxOlit : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (_hsAig : s.aig = cx + 776#64)
    (_hsOlit : s.olit = cx + BitVec.ofNat 64 (776 + 8 * (M.toNat + 1)))
    (hLenA : aig.length = M.toNat + 1) (hLenCA : cxAig.length = M.toNat + 1)
    (hLenO : olit.length = O.toNat) (hLenCO : cxOlit.length = O.toNat)
    (hm : (arCtxMem cx s ⋆ array64 s.aig cxAig ⋆ array (t := i32) s.olit cxOlit ⋆
      array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (arCtxMem cx s ⋆ array64 s.aig aig ⋆ array (t := i32) s.olit olit ⋆
      array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Js => Blocks.cons (ts := [i64])
          (fun ⟨ki, _⟩ =>
            .let_ (op2 (.cmp .ult i64 .bool) (Arg.var ki)
              (Arg.var (BitVec.ofNat 64 (M.toNat + 1)))) fun ⟨c, _⟩ =>
            .jnz (Arg.var c)
              (.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 40)) fun ⟨pA, _⟩ =>
               .load i64 (Arg.var pA) fun pAig =>
               .let_ (op2 (.mul i64) (Arg.var ki) (Arg.imm 8#64)) fun ⟨o1, _⟩ =>
               .let_ (op2 (.add i64) (Arg.var pAig) (Arg.var o1)) fun ⟨dst, _⟩ =>
               .let_ (op2 (.mul i64) (Arg.var ki) (Arg.imm 8#64)) fun ⟨o2, _⟩ =>
               .let_ (op2 (.add i64) (Arg.var hostAigPtr) (Arg.var o2)) fun ⟨src, _⟩ =>
               .load i64 (Arg.var src) fun v =>
               .store (t := i64) (Arg.var v) (Arg.var dst)
                 (.let_ (op2 (.add i64) (Arg.var ki) (Arg.imm 1#64)) fun ⟨ki1, _⟩ =>
                  .jump Js.1 (Arg.var ki1, ())))
              (.group (sig := [[i32]])
                (fun Js2 => Blocks.cons (ts := [i32])
                  (fun ⟨kj, _⟩ =>
                    .let_ (op2 (.cmp .ult i32 .bool) (Arg.var kj) (Arg.var O)) fun ⟨c2, _⟩ =>
                    .jnz (Arg.var c2)
                      (.let_ (op2 (.add i64) (Arg.var cx) (Arg.imm 56)) fun ⟨pO, _⟩ =>
                       .load i64 (Arg.var pO) fun pOl =>
                       .let_ (op1 (.zext 32 64) (Arg.var kj)) fun ⟨kj64, _⟩ =>
                       .let_ (op2 (.mul i64) (Arg.var kj64) (Arg.imm 4#64)) fun ⟨o3, _⟩ =>
                       .let_ (op2 (.add i64) (Arg.var pOl) (Arg.var o3)) fun ⟨dst2, _⟩ =>
                       .let_ (op1 (.zext 32 64) (Arg.var kj)) fun ⟨kj64', _⟩ =>
                       .let_ (op2 (.mul i64) (Arg.var kj64') (Arg.imm 4#64)) fun ⟨o4, _⟩ =>
                       .let_ (op2 (.add i64) (Arg.var hostOlitPtr) (Arg.var o4)) fun ⟨src2, _⟩ =>
                       .load i32 (Arg.var src2) fun v2 =>
                       .store (t := i32) (Arg.var v2) (Arg.var dst2)
                         (.let_ (op2 (.add i32) (Arg.var kj) (Arg.imm 1#32)) fun ⟨kj1, _⟩ =>
                          .jump Js2.1 (Arg.var kj1, ())))
                      k)
                  Blocks.nil)
                (fun Js2 => .jump Js2.1 (Arg.imm 0#32, ()))))
          Blocks.nil)
        (fun Js => .jump Js.1 (Arg.imm 0#64, ()))) m := by
  let aigW := M.toNat + 1
  have haigW_lt : aigW < 2 ^ 64 := by have := M.isLt; omega
  have haigW_toNat : (BitVec.ofNat 64 (M.toNat + 1)).toNat = aigW := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wp_loop_group (fun rem (args : Tup Val [i64]) mL =>
    let ⟨ki, _⟩ := args
    ki.toNat ≤ aigW ∧ rem = aigW - ki.toNat ∧
    ∃ curA : List (BitVec 64), curA.length = aigW ∧
      (∀ q < ki.toNat, curA.getD q 0#64 = aig.getD q 0#64) ∧
      (arCtxMem cx s ⋆ array64 s.aig curA ⋆ array (t := i32) s.olit cxOlit ⋆
        array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL) ?_ ?_
  · intro J rem ⟨ki, _⟩ mL hrec ⟨hki_le, _, curA, hlenCA, hpreA, hmL⟩
    c0_hstraight
    refine head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
    · simp only [Arg.val, BitVec.ult, decide_eq_true_eq, haigW_toNat] at hc
      have hki_h : ki.toNat < aig.length := by rw [hLenA]; exact hc
      have hki_c : ki.toNat < curA.length := by rw [hlenCA]; exact hc
      c0_hstraight
      have hmL_h : (array64 hostAigPtr aig ⋆ (arCtxMem cx s ⋆ array64 s.aig curA ⋆
          array (t := i32) s.olit cxOlit ⋆ array (t := i32) hostOlitPtr olit ⋆ R)) mL :=
        sep_cast hmL (by ac_rfl)
      rw [wp_load_]
      refine ⟨_, c0_load_array64 hmL_h hki_h, ?_⟩
      have hmL_c : (array64 s.aig curA ⋆ (arCtxMem cx s ⋆ array (t := i32) s.olit cxOlit ⋆
          array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R)) mL :=
        sep_cast hmL (by ac_rfl)
      refine wp_store_sep (c0_store_array64 (aig[ki.toNat]'hki_h) hmL_c hki_c) fun mL' hmL' => ?_
      c0_hstraight
      have hki1 : (ki + 1#64).toNat = ki.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine hrec (aigW - (ki + 1#64).toNat) (ki + 1#64, ()) mL' (by omega)
        ⟨by omega, by rw [hki1], curA.set ki.toNat (aig[ki.toNat]'hki_h), by simp [hlenCA],
          fun q hq => ?_, sep_cast hmL' (by ac_rfl)⟩
      rw [hki1] at hq
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
      · rw [getD_eq_getElem (curA.set _ _) 0#64 (by simp [hlenCA]; omega),
          List.getElem_set_ne (by omega), getD_eq_getElem aig 0#64 (by omega)]
        have h := hpreA q hlt
        rwa [getD_eq_getElem curA 0#64 (by omega), getD_eq_getElem aig 0#64 (by omega)] at h
      · rw [getD_eq_getElem (curA.set _ _) 0#64 (by simp [hlenCA]; omega),
          List.getElem_set_self (by simp [hlenCA]; exact hc),
          getD_eq_getElem aig 0#64 hki_h]
    · simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not, haigW_toNat] at hc
      have hki_eq : ki.toNat = aigW := by omega
      have hcur_eq : curA = aig := by
        refine List.ext_getElem (by rw [hlenCA, hLenA]) (fun q hq1 hq2 => ?_)
        have := hpreA q (by rw [hki_eq, ← hlenCA]; exact hq1)
        rwa [getD_eq_getElem curA 0#64 hq1, getD_eq_getElem aig 0#64 hq2] at this
      rw [hcur_eq] at hmL
      refine wp_loop_group (fun rem2 (args2 : Tup Val [i32]) mL2 =>
        let ⟨kj, _⟩ := args2
        kj.toNat ≤ O.toNat ∧ rem2 = O.toNat - kj.toNat ∧
        ∃ curO : List (BitVec 32), curO.length = O.toNat ∧
          (∀ q < kj.toNat, curO.getD q 0#32 = olit.getD q 0#32) ∧
          (arCtxMem cx s ⋆ array64 s.aig aig ⋆ array (t := i32) s.olit curO ⋆
            array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL2) ?_ ?_
      · intro J2 rem2 ⟨kj, _⟩ mL2 hrec2 ⟨hkj_le, _, curO, hlenCO', hpreO, hmL2⟩
        c0_hstraight
        refine head_wp_jnz rfl (fun hc2 => ?_) (fun hc2 => ?_)
        · simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc2
          have hkj_h : kj.toNat < olit.length := by rw [hLenO]; exact hc2
          have hkj_c : kj.toNat < curO.length := by rw [hlenCO']; exact hc2
          c0_hstraight
          have hkj64 : (kj.setWidth 64).toNat = kj.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := kj.isLt; omega)]
          simp only [hkj64] at hm
          have hkj1 : (kj + 1#32).toNat = kj.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by have := O.isLt; omega)]
          refine hrec2 (O.toNat - (kj + 1#32).toNat) (kj + 1#32, ()) m (by omega)
            ⟨by omega, by rw [hkj1], curO.set kj.toNat (olit[kj.toNat]'hkj_h), by simp [hlenCO'],
              fun q hq => ?_, sep_cast hm (by ac_rfl)⟩
          rw [hkj1] at hq
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
          · rw [getD_eq_getElem (curO.set _ _) 0#32 (by simp [hlenCO']; omega),
              List.getElem_set_ne (by omega), getD_eq_getElem olit 0#32 (by omega)]
            have h := hpreO q hlt
            rwa [getD_eq_getElem curO 0#32 (by omega), getD_eq_getElem olit 0#32 (by omega)] at h
          · rw [getD_eq_getElem (curO.set _ _) 0#32 (by simp [hlenCO']; omega),
              List.getElem_set_self (by simp [hlenCO']; exact hc2),
              getD_eq_getElem olit 0#32 hkj_h]
        · simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not] at hc2
          have hkj_eq : kj.toNat = O.toNat := by omega
          have hcurO_eq : curO = olit := by
            refine List.ext_getElem (by rw [hlenCO', hLenO]) (fun q hq1 hq2 => ?_)
            have := hpreO q (by rw [hkj_eq, ← hlenCO']; exact hq1)
            rwa [getD_eq_getElem curO 0#32 hq1, getD_eq_getElem olit 0#32 hq2] at this
          rw [hcurO_eq] at hmL2
          exact hk mL2 hmL2
      · intro J2 hJ2; c0_hsteps
        exact hJ2 O.toNat (0#32, ()) mL ⟨Nat.zero_le _, rfl, cxOlit, hLenCO,
          fun _ hq => absurd hq (Nat.not_lt_zero _), hmL⟩
  · intro J hJ; c0_hsteps
    exact hJ aigW (0#64, ()) m ⟨Nat.zero_le _, rfl, cxAig, hLenCA,
      fun _ hq => absurd hq (Nat.not_lt_zero _), hm⟩

end

end LeanQbe.T.Examples.Arisca.WasmFull
