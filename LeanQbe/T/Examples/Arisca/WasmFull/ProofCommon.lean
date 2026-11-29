/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Examples.Arisca.WasmFull.Spec
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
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
set_option framecalc.check false

namespace LeanQbe.T.Examples.Arisca.WasmFull

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit LeanQbe.T.ProofUtil LeanQbe.T.Wasm
open LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proof

c0_header_record_bytes! [ArAigDesc, ArBytesDesc] "arisca_full.h"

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

@[local framecalc] private theorem arAigDescMem_eq_At
    (p aigPtr olitPtr : BitVec 64) (M I A O : BitVec 32) :
    arAigDescMem p aigPtr olitPtr M I A O =
      Eq (({ aig := aigPtr, olit := olitPtr, M := M, I := I, A := A, O := O : ArAigDesc }).At
        p) := by
  unfold arAigDescMem ArAigDesc.At ArAigDesc.toBytes
  simp only [cell64, cell, toBits, sep_assoc, show i32.bytes = 4 from rfl]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, sep_assoc, BitVec.add_assoc]
  rfl

@[local framecalc] private theorem arBytesDescMem_eq_At (p aigPtr aigLen spec : BitVec 64) :
    arBytesDescMem p aigPtr aigLen spec =
      Eq (({ aig := aigPtr, aig_len := aigLen, spec := spec : ArBytesDesc }).At p) := by
  unfold arBytesDescMem ArBytesDesc.At ArBytesDesc.toBytes
  simp only [cell64, sep_assoc]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [Int.toBytes_length, BitVec.add_assoc]
  rfl

private theorem load_cell_fc {t : Ty} {addr : BitVec 64} {v : Val t} {m : Mem 64}
    (hb : t.bytes ≤ 2 ^ 64) (h : m =*> cell (t := t) addr v) : loadVal m t addr = some v :=
  loadVal_cell hb h.choose_spec

@[c0_load] theorem load_bdesc_aig {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 p = some a :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] theorem load_bdesc_aig_off0 {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 0) = some a := by
  simpa using load_bdesc_aig hm

@[c0_load] theorem load_bdesc_len {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 8) = some l :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] theorem load_bdesc_spec {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 16) = some s :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] theorem load_desc_aig {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 p = some a :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] theorem load_desc_aig_off0 {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 (p + 0) = some a := by
  simpa using load_desc_aig hm

@[c0_load] theorem load_desc_olit {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 (p + 8) = some o :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] theorem load_desc_M {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 16) = some M :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] theorem load_desc_I {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 20) = some I :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] theorem load_desc_A {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 24) = some A :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] theorem load_desc_O {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 28) = some O :=
  load_cell_fc (by decide) (by framecalc)

@[c0_store] theorem store_desc_aig {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 p ∧ (arAigDescMem p v o M I A O ⋆ R) (storeMem m i64 p v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p v o M I A O ⋆ R) m')
    (fun _ _ _ _ => False) (.store (t := i64) (.var v) (.var p) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] theorem store_desc_aig_off0 {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 (p + 0) ∧ (arAigDescMem p v o M I A O ⋆ R) (storeMem m i64 (p + 0) v) := by
  simpa using store_desc_aig v hm

@[c0_store] theorem store_desc_olit {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 (p + 8) ∧ (arAigDescMem p a v M I A O ⋆ R) (storeMem m i64 (p + 8) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a v M I A O ⋆ R) m')
    (fun _ _ _ _ => False) (.store (t := i64) (.var v) (.var (p + 8)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] theorem store_desc_M {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 16) ∧
      (arAigDescMem p a o v I A O ⋆ R) (storeMem m i32 (p + 16) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a o v I A O ⋆ R) m')
    (fun _ _ _ _ => False) (.store (t := i32) (.var v) (.var (p + 16)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] theorem store_desc_I {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 20) ∧
      (arAigDescMem p a o M v A O ⋆ R) (storeMem m i32 (p + 20) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a o M v A O ⋆ R) m')
    (fun _ _ _ _ => False) (.store (t := i32) (.var v) (.var (p + 20)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] theorem store_desc_A {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 24) ∧
      (arAigDescMem p a o M I v O ⋆ R) (storeMem m i32 (p + 24) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a o M I v O ⋆ R) m')
    (fun _ _ _ _ => False) (.store (t := i32) (.var v) (.var (p + 24)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] theorem store_desc_O {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 28) ∧
      (arAigDescMem p a o M I A v ⋆ R) (storeMem m i32 (p + 28) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a o M I A v ⋆ R) m')
    (fun _ _ _ _ => False) (.store (t := i32) (.var v) (.var (p + 28)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

theorem arAigDescMem_to_region {p aigPtr olitPtr : BitVec 64} {M I A O : BitVec 32}
    {m : Mem 64} (h : arAigDescMem p aigPtr olitPtr M I A O m) : region p 32 m := by
  framecalc

theorem region32_to_arAigDescMem {p : BitVec 64} {m : Mem 64} (hm : region p 32 m) :
    ∃ aigPtr olitPtr M I A O, arAigDescMem p aigPtr olitPtr M I A O m := by
  obtain ⟨⟨a, o, M, I, A, O⟩, hd⟩ := ArAigDesc.of_region hm
  exact ⟨a, o, M, I, A, O, by rw [arAigDescMem_eq_At]; exact hd⟩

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

private theorem take_set_succ {α : Type} {cur tgt : List α} {i : Nat} {v : α}
    (hlen : cur.length = tgt.length) (hi : i < tgt.length)
    (htake : cur.take i = tgt.take i) (hv : v = tgt[i]) :
    (cur.set i v).take (i + 1) = tgt.take (i + 1) := by
  refine List.ext_getElem (by simp [hlen]) (fun q hq _ => ?_)
  have hq' : q < i + 1 := by simp only [List.length_take, List.length_set] at hq; omega
  simp only [List.getElem_take]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq') with hlt | rfl
  · rw [List.getElem_set_ne (by omega)]
    have hq' := congrArg (·.getD q v) htake
    simpa [List.getD_eq_getElem?_getD, hlt, Nat.lt_trans hlt (hlen ▸ hi), Nat.lt_trans hlt hi]
      using hq'
  · rw [List.getElem_set_self (by rw [List.length_set, hlen]; exact hi), hv]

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
  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 8) => st.1)
    (fun st => 776 - st.1.toNat)
    (fun (zi, zs) mL => zi.toNat ≤ 776 ∧ zs.length = 776 ∧
      zs.take zi.toNat = (List.replicate 776 0#8).take zi.toNat ∧
      (array (t := i8) workBase zs ⋆ R) mL)
    (fun J hJ => ?_) (fun J (zi, zs) mL ⟨hzi_le, hzs_len, hzs_take, hmL⟩ hrec => ?_)
  · exact hJ (0#64, zs0) m ⟨Nat.zero_le _, hzs0, rfl, hm_arr⟩
  · sym =>
    fsteps_nogrp
    next =>
      ftactic =>
        have hlt : zi.toNat < 776 := by bv_omega
        have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by bv_omega
        have htake1 : (zs.set (zi.toNat / 1) 0#8).take (zi + 1#64).toNat =
            (List.replicate 776 0#8).take (zi + 1#64).toNat := by
          rw [hzi1, Nat.div_one]
          exact take_set_succ (hzs_len.trans (List.length_replicate ..).symm)
            (by rw [List.length_replicate]; omega) hzs_take (List.getElem_replicate ..).symm
        refine hrec (zi + 1#64, zs.set (zi.toNat / 1) 0#8) _ (by bv_omega)
          ⟨by bv_omega, by simp only [List.length_set, hzs_len], htake1, ?_⟩
      fframe
    next =>
      tactic =>
        have hzi_eq : zi.toNat = 776 := by bv_omega
        have hzs_rep : zs = List.replicate 776 0#8 := by
          rw [← List.take_of_length_le (Nat.le_of_eq hzs_len), ← hzi_eq, hzs_take, hzi_eq,
            List.take_of_length_le (Nat.le_of_eq (List.length_replicate ..))]
        exact hk mL (array_zero776_to_arCtxMem (cx := workBase) (R := R) (hzs_rep ▸ hmL))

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
  have haigW_toNat : (BitVec.ofNat 64 aigW).toNat = aigW := by bv_omega
  c0_hstraight
  refine wp_while_state1 (fun ki : BitVec 64 => ki) (fun ki => aigW - ki.toNat)
    (fun ki mL => ki.toNat ≤ aigW ∧ WasmMemInv true vmCtx memBase memLen memCap
      (array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL)
    (fun J hJ => by c0_hsteps; exact hJ 0#64 m ⟨Nat.zero_le _, hm⟩)
    (fun J ki mL ⟨hki_le, hmL⟩ hrec => ?_)
  c0_hstraight
  refine head_wp_jnz rfl (fun hc => ?_) (fun _ => ?_)
  · have hki_lt : ki.toNat < M.toNat + 1 := by
      simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc; bv_omega
    have hmA : mL =*> array64 hostAigPtr aig := by have := hmL.2; framecalc
    sym =>
    fsteps_nogrp
    tactic =>
      have hea : (aigOffBv + ki * 8#64).toNat + 8 ≤ memCap.toNat := by bv_omega
      have hdiv : (ki * 8#64).toNat / 8 = ki.toNat := by bv_omega
      have hmL_st := wasmMemInv_store64_at hmL hea (aig[(ki * 8#64).toNat / 8]'(by omega))
      rw [← BitVec.add_assoc] at hmL_st
      rw [wp_store_]
      refine ⟨hmL_st.1, ?_⟩
      c0_hstraight
      exact hrec (ki + 1#64) _ (by bv_omega) ⟨by bv_omega, hmL_st.2⟩
  · c0_hstraight
    refine wp_while_state1 (fun kj : BitVec 32 => kj) (fun kj => O.toNat - kj.toNat)
      (fun kj mL2 => kj.toNat ≤ O.toNat ∧ WasmMemInv true vmCtx memBase memLen memCap
        (array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL2)
      (fun J2 hJ2 => by c0_hsteps; exact hJ2 0#32 mL ⟨Nat.zero_le _, hmL⟩)
      (fun J2 kj mL2 ⟨hkj_le, hmL2⟩ hrec2 => ?_)
    c0_hstraight
    refine head_wp_jnz rfl (fun hc2 => ?_) (fun _ => ?_)
    · have hkj_lt : kj.toNat < O.toNat := by
        simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc2; bv_omega
      have hmO : mL2 =*> array (t := i32) hostOlitPtr olit := by have := hmL2.2; framecalc
      sym =>
      fsteps_nogrp
      tactic =>
        let off2 : BitVec 64 := olitOffBv + kj.setWidth 64 * 4#64
        have hea2 : off2.toNat + 4 ≤ memCap.toNat := by dsimp only [off2]; bv_omega
        have hdiv : (kj.setWidth 64 * 4#64).toNat / 4 = kj.toNat := by bv_omega
        have hmL2_st := wasmMemInv_store32_at hmL2 (off := off2) hea2
          (olit[(kj.setWidth 64 * 4#64).toNat / 4]'(by omega))
        rw [show memBase + off2 = memBase + olitOffBv + kj.setWidth 64 * 4#64 by
          dsimp only [off2]; ac_rfl] at hmL2_st
        rw [wp_store_]
        refine ⟨hmL2_st.1, ?_⟩
        c0_hstraight
        exact hrec2 (kj + 1#32) _ (by bv_omega) ⟨by bv_omega, hmL2_st.2⟩
    · exact hk mL2 hmL2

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
  have haigW_toNat : (BitVec.ofNat 64 aigW).toNat = aigW := by bv_omega
  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 64) => st.1)
    (fun st => aigW - st.1.toNat)
    (fun (ki, curA) mL => ki.toNat ≤ aigW ∧ curA.length = aigW ∧
      curA.take ki.toNat = aig.take ki.toNat ∧
      (arCtxMem cx s ⋆ array64 s.aig curA ⋆ array (t := i32) s.olit cxOlit ⋆
        array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL)
    (fun J hJ => by c0_hsteps; exact hJ (0#64, cxAig) m ⟨Nat.zero_le _, hLenCA, rfl, hm⟩)
    (fun J (ki, curA) mL ⟨hki_le, hlenCA, hpreA, hmL⟩ hrec => ?_)
  c0_hstraight
  refine head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
  · c0_hstraight
    have hki_lt : ki.toNat < M.toNat + 1 := by
      simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc; bv_omega
    sym =>
    fsteps_nogrp
    tactic =>
      have hki1 : (ki + 1#64).toNat = ki.toNat + 1 := by bv_omega
      have hdiv : (ki * 8#64).toNat / 8 = ki.toNat := by bv_omega
      refine hrec (ki + 1#64, curA.set ((ki * 8#64).toNat / 8)
        (aig[(ki * 8#64).toNat / 8]'(by omega))) _ (by bv_omega)
        ⟨by bv_omega, by simp only [List.length_set, hlenCA], ?_, ?_⟩
      · rw [hki1, ← hdiv]
        exact take_set_succ (hlenCA.trans hLenA.symm) (by omega) (hdiv ▸ hpreA) rfl
      · rw [← ‹_ = curA.set ((ki * 8#64).toNat / 8) (aig[(ki * 8#64).toNat / 8]'(by omega))›]
        framecalc
  · have hki_eq : ki.toNat = aigW := by
      simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not] at hc; bv_omega
    have hcur_eq : curA = aig := by
      rw [← List.take_of_length_le (Nat.le_of_eq hlenCA), ← hki_eq, hpreA, hki_eq,
        List.take_of_length_le (by omega)]
    rw [hcur_eq] at hmL
    refine wp_while_state1 (fun st : BitVec 32 × List (BitVec 32) => st.1)
      (fun st => O.toNat - st.1.toNat)
      (fun (kj, curO) mL2 => kj.toNat ≤ O.toNat ∧ curO.length = O.toNat ∧
        curO.take kj.toNat = olit.take kj.toNat ∧
        (arCtxMem cx s ⋆ array64 s.aig aig ⋆ array (t := i32) s.olit curO ⋆
          array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL2)
      (fun J2 hJ2 => by c0_hsteps; exact hJ2 (0#32, cxOlit) mL ⟨Nat.zero_le _, hLenCO, rfl, hmL⟩)
      (fun J2 (kj, curO) mL2 ⟨hkj_le, hlenCO', hpreO, hmL2⟩ hrec2 => ?_)
    c0_hstraight
    refine head_wp_jnz rfl (fun hc2 => ?_) (fun hc2 => ?_)
    · c0_hstraight
      have hkj_lt : kj.toNat < O.toNat := by
        simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc2; bv_omega
      sym =>
      fsteps_nogrp
      tactic =>
        have hkj1 : (kj + 1#32).toNat = kj.toNat + 1 := by bv_omega
        have hdiv : (kj.setWidth 64 * 4#64).toNat / 4 = kj.toNat := by bv_omega
        refine hrec2 (kj + 1#32, curO.set ((kj.setWidth 64 * 4#64).toNat / 4)
          (olit[(kj.setWidth 64 * 4#64).toNat / 4]'(by omega))) _ (by bv_omega)
          ⟨by bv_omega, by simp only [List.length_set, hlenCO'], ?_, ?_⟩
        · rw [hkj1, ← hdiv]
          exact take_set_succ (hlenCO'.trans hLenO.symm) (by omega) (hdiv ▸ hpreO) rfl
        · rw [← ‹_ = curO.set ((kj.setWidth 64 * 4#64).toNat / 4)
            (olit[(kj.setWidth 64 * 4#64).toNat / 4]'(by omega))›]
          framecalc
    · have hkj_eq : kj.toNat = O.toNat := by
        simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not] at hc2; bv_omega
      have hcurO_eq : curO = olit := by
        rw [← List.take_of_length_le (Nat.le_of_eq hlenCO'), ← hkj_eq, hpreO, hkj_eq,
          List.take_of_length_le (by omega)]
      rw [hcurO_eq] at hmL2
      exact hk mL2 hmL2

end

end LeanQbe.T.Examples.Arisca.WasmFull
