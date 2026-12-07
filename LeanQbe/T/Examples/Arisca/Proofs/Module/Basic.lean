/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Module.Base
public import LeanQbe.T.LinkLfp
import LeanQbe.T.Wasm.BulkSafety
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.SlabChain
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# Shared Module-Glue WP Helpers (`Arisca.Proofs.Module.Basic`)

Arch-neutral helper lemmas shared across `Arisca.Proofs.Module.*` and compatibility shells:
- Generic `Env.ofTable` append helpers & `ModuleOk` WP lift
- `ArAigDesc` & `ArBytesDesc` `@[c0_load]`/`@[c0_store]` accessors and `region 32` conversions
- `BitVec 64` alignment/bound helpers, `WasmMemInv` indexed stores, & `region_split3`
- Factored loop helpers (`zero_arctx_loop`, `full_copy_to_wasm_loops`, `full_copy_to_ctx_loops`)
- Miter / bit-slice soundness lemmas (`ariscaCircuitProp_two_outs_unsat`, `outSlice_eq_of_lsb`)

Zero `Proof.*` imports, zero `WasmFull.Proof*` imports, zero `public section`,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Module

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step
open LeanQbe.T.ProofKit LeanQbe.T.ProofUtil LeanQbe.T.Wasm
open LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Module
open LeanQbe.T.Examples.Arisca.Proofs.Lib

c0_header_record_bytes! [ArAigDesc, ArBytesDesc] "arisca_full.h"

/-! ## 1. Generic `Env` & `ModuleOk` Table Helpers -/

public theorem env_ofTable_append_left {t1 t2 : List SpecEntry} :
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

public theorem env_ofTable_append_of_mem_left {t1 t2 : List SpecEntry}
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

public theorem env_ofTable_append_of_not_mem_left {t1 t2 : List SpecEntry}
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

/-- Lift a closed `Func.wp` judgment from `Γ` to any stronger `Γ'` using `ModuleOk Γ M`. -/
public theorem wp_lift_of_moduleOk {Γ Γ' : T.Env} {M : T.Module} (hM : ModuleOk Γ M)
    (hΓ : T.Env.le Γ Γ') {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost} (hwp : Func.wp Γ fn.body xs m Q X) :
    Func.wp Γ' fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
  obtain ⟨hwf, hcalls, _⟩ := hM.fnsOk pre fn post hsplit
  exact wp_env_agree_of_callsOk
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hcalls (fun f as bs _ xs' m' P E h => hΓ f as bs xs' m' P E h) m hwp

/-- Lift `ModuleOk` across a 2-function host extension plus 1 extern row in `t`. -/
public theorem moduleOk_append2 {t t1 : List SpecEntry} {m1 M : T.Module}
    {f1 f2 : Fn} {S1 : Spec f1.as f1.rs} {S2 : Spec f2.as f2.rs} {e3 : SpecEntry}
    (hchk : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hMfns : M.fns = m1.fns ++ [f1, f2]) (hM1 : ModuleOk (T.Env.ofTable t1) m1)
    (ht : t = t1 ++ [⟨f1.name, f1.as, f1.rs, S1, true⟩,
      ⟨f2.name, f2.as, f2.rs, S2, true⟩, e3])
    (hnm1 : m1.fns.map Fn.name = t1.map SpecEntry.name)
    (hnd : (t.map SpecEntry.name).Nodup)
    (hn1 : f1.name ∉ t1.map SpecEntry.name) (hn2 : f2.name ∉ t1.map SpecEntry.name)
    (hne : f1.name ≠ f2.name)
    (hw1 : ∀ xs m Q X, S1 xs m Q X → Func.wp (T.Env.ofTable t) f1.body xs m Q X)
    (hw2 : ∀ xs m Q X, S2 xs m Q X → Func.wp (T.Env.ofTable t) f2.body xs m Q X)
    (hx1 : ∀ xs m Q X X', S1 xs m Q X → S1 xs m Q X' := by exact fun _ _ _ _ _ h => h)
    (hx2 : ∀ xs m Q X X', S2 xs m Q X → S2 xs m Q X' := by exact fun _ _ _ _ _ h => h) :
    ModuleOk (T.Env.ofTable t) M := by
  subst ht
  refine Module.moduleOk_of_checkAcyclic hchk hwf fun fn hfn xs m Q X hspec => ?_
  rw [hMfns] at hfn
  rcases List.mem_append.mp hfn with h | h
  · have hmem : fn.name ∈ t1.map SpecEntry.name := hnm1 ▸ List.mem_map_of_mem h
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem h
    exact wp_lift_of_moduleOk hM1 env_ofTable_append_left h <|
      (hM1.fnsOk pre fn post hsp).2.2 xs m Q X (env_ofTable_append_of_mem_left hnd hmem hspec)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hfn1 | hfn2
    · subst fn
      rcases env_ofTable_append_of_not_mem_left hn1 hspec with ⟨_, hwp⟩ | ⟨hbad, _⟩
      · simp only [SpecEntry.cast, SpecEntry.eff, ite_true] at hwp
        exact hw1 xs m Q X (hx1 xs m Q _ X hwp)
      · exact absurd ⟨rfl, rfl, rfl⟩ hbad
    · subst fn
      rcases env_ofTable_append_of_not_mem_left hn2 hspec with
          ⟨⟨h1, _⟩, _⟩ | ⟨_, h2⟩
      · exact False.elim (hne h1)
      · rcases h2 with ⟨_, hwp⟩ | ⟨hbad, _⟩
        · simp only [SpecEntry.cast, SpecEntry.eff, ite_true] at hwp
          exact hw2 xs m Q X (hx2 xs m Q _ X hwp)
        · exact absurd ⟨rfl, rfl, rfl⟩ hbad

/-- Expose the concrete memory state `m` of a `wp` goal to a framing side condition `P m`. -/
public theorem wp_with_mem {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hP : P m) (hk : P m → wp Γ Q X e m) : wp Γ Q X e m := hk hP

/-! ## 2. `ArAigDesc` & `ArBytesDesc` Accessors, `BitVec`, & Region Helpers -/

@[local framecalc] private theorem arAigDescMem_eq_At
    (p aigPtr olitPtr : BitVec 64) (M I A O : BitVec 32) :
    arAigDescMem p aigPtr olitPtr M I A O =
      Eq (({ aig := aigPtr, olit := olitPtr, M := M, I := I, A := A, O := O
        : ArAigDesc }).At p) := by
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

@[c0_load] public theorem load_bdesc_aig {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 p = some a :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] public theorem load_bdesc_aig_off0 {p a l s : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 0) = some a := by
  simpa using load_bdesc_aig hm

@[c0_load] public theorem load_bdesc_len {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 8) = some l :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] public theorem load_bdesc_spec {p a l s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arBytesDescMem p a l s ⋆ R) m) : loadVal m i64 (p + 16) = some s :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] public theorem load_desc_aig {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 p = some a :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] public theorem load_desc_aig_off0 {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 (p + 0) = some a := by
  simpa using load_desc_aig hm

@[c0_load] public theorem load_desc_olit {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i64 (p + 8) = some o :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] public theorem load_desc_M {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 16) = some M :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] public theorem load_desc_I {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 20) = some I :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] public theorem load_desc_A {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 24) = some A :=
  load_cell_fc (by decide) (by framecalc)

@[c0_load] public theorem load_desc_O {p a o : BitVec 64} {M I A O : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    loadVal m i32 (p + 28) = some O :=
  load_cell_fc (by decide) (by framecalc)

@[c0_store] public theorem store_desc_aig {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 p ∧
      (arAigDescMem p v o M I A O ⋆ R) (storeMem m i64 p v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p v o M I A O ⋆ R) m')
    (fun _ _ _ _ => False)
    (.store (t := i64) (.var v) (.var p) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] public theorem store_desc_aig_off0 {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 (p + 0) ∧
      (arAigDescMem p v o M I A O ⋆ R) (storeMem m i64 (p + 0) v) := by
  simpa using store_desc_aig v hm

@[c0_store] public theorem store_desc_olit {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i64 (p + 8) ∧
      (arAigDescMem p a v M I A O ⋆ R) (storeMem m i64 (p + 8) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a v M I A O ⋆ R) m')
    (fun _ _ _ _ => False)
    (.store (t := i64) (.var v) (.var (p + 8)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] public theorem store_desc_M {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 16) ∧
      (arAigDescMem p a o v I A O ⋆ R) (storeMem m i32 (p + 16) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a o v I A O ⋆ R) m')
    (fun _ _ _ _ => False)
    (.store (t := i32) (.var v) (.var (p + 16)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] public theorem store_desc_I {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 20) ∧
      (arAigDescMem p a o M v A O ⋆ R) (storeMem m i32 (p + 20) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a o M v A O ⋆ R) m')
    (fun _ _ _ _ => False)
    (.store (t := i32) (.var v) (.var (p + 20)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] public theorem store_desc_A {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 24) ∧
      (arAigDescMem p a o M I v O ⋆ R) (storeMem m i32 (p + 24) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a o M I v O ⋆ R) m')
    (fun _ _ _ _ => False)
    (.store (t := i32) (.var v) (.var (p + 24)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

@[c0_store] public theorem store_desc_O {p a o : BitVec 64} {M I A O : BitVec 32}
    (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arAigDescMem p a o M I A O ⋆ R) m) :
    storeOk m i32 (p + 28) ∧
      (arAigDescMem p a o M I A v ⋆ R) (storeMem m i32 (p + 28) v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (arAigDescMem p a o M I A v ⋆ R) m')
    (fun _ _ _ _ => False)
    (.store (t := i32) (.var v) (.var (p + 28)) (.ret (rs := []) ())) m
  sym => fsteps; fframe

public theorem arAigDescMem_to_region {p aigPtr olitPtr : BitVec 64} {M I A O : BitVec 32}
    {m : Mem 64} (h : arAigDescMem p aigPtr olitPtr M I A O m) : region p 32 m := by
  framecalc

public theorem region32_to_arAigDescMem {p : BitVec 64} {m : Mem 64} (hm : region p 32 m) :
    ∃ aigPtr olitPtr M I A O, arAigDescMem p aigPtr olitPtr M I A O m := by
  obtain ⟨⟨a, o, M, I, A, O⟩, hd⟩ := ArAigDesc.of_region hm
  exact ⟨a, o, M, I, A, O, by rw [arAigDescMem_eq_At]; exact hd⟩

public theorem region_split3 (a p2 p3 : BitVec 64) {n n1 n2 n3 : Nat}
    (hp2 : a + BitVec.ofNat 64 n1 = p2) (hp3 : a + BitVec.ofNat 64 (n1 + n2) = p3)
    (hsum : n1 + n2 + n3 = n) (hn : n ≤ 2 ^ 64) :
    region a n = (region a n1 ⋆ region p2 n2 ⋆ region p3 n3) := by
  subst hp2 hp3
  have h1 := region_merge_eq (a := a + BitVec.ofNat 64 n1) (n1 := n2) (n2 := n3)
    (n := n2 + n3) rfl (by omega)
  have h2 := region_merge_eq (a := a) (n1 := n1) (n2 := n2 + n3) (n := n) (by omega) hn
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  exact (h2.symm.trans (congrArg (region a n1 ⋆ ·) h1.symm)).trans (sep_assoc ..).symm

public theorem bv64_ult_sub_max_toNat (p cap : BitVec 64)
    (h : ((0xFFFFFFFFFFFFFFFF#64 - p).ult cap) = false) :
    p.toNat + cap.toNat < 2 ^ 64 := by
  have hp := p.isLt; have hc := cap.isLt
  have hsub : (0xFFFFFFFFFFFFFFFF#64 - p).toNat = 2 ^ 64 - 1 - p.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 by decide]; omega)),
      show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 by decide]
  simp only [BitVec.ult, decide_eq_false_iff_not, not_lt, hsub] at h
  omega

public theorem bv64_pad8_eq (p : BitVec 64) :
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

public theorem bv64_shr2_and_not7_le (x : BitVec 64) :
    ((x >>> 2) &&& ~~~7#64).toNat ≤ x.toNat / 4 := by
  rw [bv64_and_not7_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 2 = 4 from rfl]
  omega

public theorem wasmMemInv_store32_at {vmCtx memBase memLen memCap : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m)
    {off : BitVec 64} (hoff : off.toNat + 4 ≤ memCap.toNat) (v : BitVec 32) :
    storeOk m i32 (memBase + off) ∧
      WasmMemInv true vmCtx memBase memLen memCap R (storeMem m i32 (memBase + off) v) := by
  have hbv : off = BitVec.ofNat 64 off.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off.isLt])
  rw [hbv]
  exact hm.store_w .w32 hoff v

public theorem wasmMemInv_store64_at {vmCtx memBase memLen memCap : BitVec 64}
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
    have hq'' := congrArg (·.getD q v) htake
    simpa [List.getD_eq_getElem?_getD, hlt, Nat.lt_trans hlt (hlen ▸ hi), Nat.lt_trans hlt hi]
      using hq''
  · rw [List.getElem_set_self (by rw [List.length_set, hlen]; exact hi), hv]

private theorem list_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem arCtxMem_zero_split (cx : BitVec 64) :
    (arCtxTree cx zeroArCtxState).eval =
      (array64 cx (List.replicate 77 0#64) ⋆
       array (t := i32) (cx + 616) (List.replicate 40 0#32)) := by
  have hrep64 : List.replicate 77 (0#64 : BitVec 64) =
      List.replicate 26 0#64 ++ List.replicate 6 0#64 ++ List.replicate 3 0#64 ++
      List.replicate 2 0#64 ++ List.replicate 6 0#64 ++ List.replicate 2 0#64 ++
      List.replicate 2 0#64 ++ List.replicate 2 0#64 ++ List.replicate 2 0#64 ++
      List.replicate 2 0#64 ++ List.replicate 24 0#64 := by
    simp only [← list_replicate_add]
  have hrep32 : List.replicate 40 (0#32 : BitVec 32) =
      List.replicate 21 0#32 ++ List.replicate 2 0#32 ++ List.replicate 3 0#32 ++
      List.replicate 3 0#32 ++ List.replicate 6 0#32 ++ List.replicate 4 0#32 ++ [0#32] := by
    have : [0#32] = List.replicate 1 (0#32 : BitVec 32) := rfl
    rw [this]; simp only [← list_replicate_add]
  have hs64 : array64 cx (List.replicate 77 0#64) =
      (array64 cx (List.replicate 26 0#64) ⋆ array64 (cx + 208) (List.replicate 6 0#64) ⋆
       array64 (cx + 256) (List.replicate 3 0#64) ⋆ array64 (cx + 280) (List.replicate 2 0#64) ⋆
       array64 (cx + 296) (List.replicate 6 0#64) ⋆ array64 (cx + 344) (List.replicate 2 0#64) ⋆
       array64 (cx + 360) (List.replicate 2 0#64) ⋆ array64 (cx + 376) (List.replicate 2 0#64) ⋆
       array64 (cx + 392) (List.replicate 2 0#64) ⋆ array64 (cx + 408) (List.replicate 2 0#64) ⋆
       array64 (cx + 424) (List.replicate 24 0#64)) := by
    conv => lhs; rw [hrep64]
    repeat rw [array64_append]
    simp [Nat.reduceAdd, Nat.reduceMul]
  have hs32 : array (t := i32) (cx + 616) (List.replicate 40 0#32) =
      (array (t := i32) (cx + 616) (List.replicate 21 0#32) ⋆
       array (t := i32) (cx + 700) (List.replicate 2 0#32) ⋆
       array (t := i32) (cx + 708) (List.replicate 3 0#32) ⋆
       array (t := i32) (cx + 720) (List.replicate 3 0#32) ⋆
       array (t := i32) (cx + 732) (List.replicate 6 0#32) ⋆
       array (t := i32) (cx + 756) (List.replicate 4 0#32) ⋆
       cell (t := i32) (cx + 772) 0#32) := by
    conv => lhs; rw [hrep32]
    repeat rw [array_append]
    rw [array_cons, array_nil, sep_emp]
    simp [Ty.bytes, Ty.size, ptr_add_ofNat]
  rw [hs64, hs32]
  simp only [arCtxTree, SepTree.eval, zeroArCtxState]
  ac_rfl

private theorem bytesOf_replicate_u8 (n : Nat) :
    bytesOf (t := i8) (List.replicate n (0#8 : Val i8)) = List.replicate n (0 : UInt8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.toBytes 1 ((toBits i8 (0#8 : Val i8)).setWidth 8).toInt ++
      bytesOf (t := i8) (List.replicate n (0#8 : Val i8)) = List.replicate (n + 1) 0
    have h1 : Int.toBytes 1 ((toBits i8 (0#8 : Val i8)).setWidth 8).toInt = [0] := by decide
    rw [ih, h1]; rfl

private theorem bytes64_replicate_zero (n : Nat) :
    bytes64 (List.replicate n (0#64 : BitVec 64)) = List.replicate (8 * n) (0 : UInt8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.toBytes 8 (0#64 : BitVec 64).toInt ++ bytes64 (List.replicate n 0#64) =
      List.replicate (8 * (n + 1)) 0
    rw [ih]
    have h8 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := by decide
    rw [h8, ← list_replicate_add, show 8 + 8 * n = 8 * (n + 1) by omega]

private theorem bytesOf_replicate_u32 (n : Nat) :
    bytesOf (t := i32) (List.replicate n (0#32 : Val i32)) =
      List.replicate (4 * n) (0 : UInt8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.toBytes 4 ((toBits i32 (0#32 : Val i32)).setWidth 32).toInt ++
      bytesOf (t := i32) (List.replicate n (0#32 : Val i32)) = List.replicate (4 * (n + 1)) 0
    rw [ih]
    have h4 : Int.toBytes 4 ((toBits i32 (0#32 : Val i32)).setWidth 32).toInt =
        List.replicate 4 (0 : UInt8) := by decide
    rw [h4, ← list_replicate_add, show 4 + 4 * n = 4 * (n + 1) by omega]

private theorem array_zero776_to_arCtxMem {cx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) cx (List.replicate 776 (0#8 : BitVec 8)) ⋆ R) m) :
    (arCtxMem cx zeroArCtxState ⋆ R) m := by
  refine sep_mono (fun m0 hm0 => ?_) hm
  have hm_eq := array_eq_bytesOf (t := i8) cx (List.replicate 776 (0#8 : Val i8))
    (by rw [List.length_replicate]; decide) hm0
  rw [bytesOf_replicate_u8, show (776 : Nat) = 8 * 77 + 4 * 40 by decide,
    list_replicate_add, ← bytes64_replicate_zero 77, ← bytesOf_replicate_u32 40] at hm_eq
  have h1 := array64_bytes cx (List.replicate 77 0#64) (by decide)
  have h2 := array_bytes (t := i32) (cx + 616) (List.replicate 40 0#32)
    (by rw [List.length_replicate]; decide)
  have hlen : (bytes64 (List.replicate 77 0#64)).length +
      (bytesOf (t := i32) (List.replicate 40 0#32)).length ≤ 2 ^ 64 := by
    rw [bytes64_length, bytesOf_length, List.length_replicate, List.length_replicate]
    decide
  have hsep := Mem.At_append_sep (bytes64 (List.replicate 77 0#64))
    (bytesOf (t := i32) (List.replicate 40 0#32)) cx hlen
  rw [bytes64_length, List.length_replicate] at hsep
  have hsep0 : (array64 cx (List.replicate 77 0#64) ⋆
      array (t := i32) (cx + 616) (List.replicate 40 0#32)) m0 := by
    have hm_sep : Eq ((bytes64 (List.replicate 77 0#64) ++
        bytesOf (t := i32) (List.replicate 40 0#32)).At cx) m0 := hm_eq.symm
    rw [hsep] at hm_sep
    exact sep_mono2 (fun _ h => h ▸ h1) (fun _ h => h ▸ h2) _ hm_sep
  have hm_tree : (arCtxTree cx zeroArCtxState).eval m0 := by
    rw [arCtxMem_zero_split]; exact hsep0
  exact ⟨⟨by simp [zeroArCtxState], by simp [zeroArCtxState], by simp [zeroArCtxState],
    by simp [zeroArCtxState], by simp [zeroArCtxState], by simp [zeroArCtxState],
    by simp [zeroArCtxState], by simp [zeroArCtxState], by simp [zeroArCtxState],
    by simp [zeroArCtxState], by simp [zeroArCtxState], by simp [zeroArCtxState],
    by simp [zeroArCtxState]⟩, hm_tree⟩

private theorem region776_to_array_u8 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 776 ⋆ R) m) :
    ∃ xs : List (BitVec 8), xs.length = 776 ∧ (array (t := i8) a xs ⋆ R) m := by
  have hm0 : (region (a + BitVec.ofNat 64 0) 776 ⋆ R) m := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hm
  obtain ⟨xs, hlen, hm1⟩ := region_pop_alloc_u8 776 (by decide) (by decide) hm0
  simp only [align8, Nat.zero_add, Nat.sub_self,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, region_zero, emp_sep, sep_emp] at hm1
  exact ⟨xs, hlen, hm1⟩

/-- Zero-initialize the 776-byte `ArCtx` header at `workBase` and convert `region workBase 776`
into `arCtxMem workBase zeroArCtxState`. -/
public theorem zero_arctx_loop {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
public theorem full_copy_to_wasm_loops {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_while_state1 (fun ki : BitVec 64 => ki) (fun ki => aigW - ki.toNat)
        (fun ki mL => ki.toNat ≤ aigW ∧ WasmMemInv true vmCtx memBase memLen memCap
          (array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL)
        (fun J hJ => hJ 0#64 m ⟨Nat.zero_le _, hm⟩)
        (fun J ki mL ⟨hki_le, hmL⟩ hrec => ?_)
      sym =>
        fsteps_nogrp
        · tactic =>
            have hki_lt : ki.toNat < M.toNat + 1 := by bv_omega
            have hmA : mL =*> array64 hostAigPtr aig := by have := hmL.2; framecalc
            sym =>
              fsteps_nogrp
              tactic =>
                have hea : (aigOffBv + ki * 8#64).toNat + 8 ≤ memCap.toNat := by bv_omega
                have hdiv : (ki * 8#64).toNat / 8 = ki.toNat := by bv_omega
                have hmL_st :=
                  wasmMemInv_store64_at hmL hea (aig[(ki * 8#64).toNat / 8]'(by omega))
                rw [← BitVec.add_assoc] at hmL_st
                rw [wp_store_]
                refine ⟨hmL_st.1, ?_⟩
                simp only [Arg.val]; ar_hstraight
                exact hrec (ki + 1#64) _ (by bv_omega) ⟨by bv_omega, hmL_st.2⟩
        · tactic =>
            refine wp_while_state1 (fun kj : BitVec 32 => kj) (fun kj => O.toNat - kj.toNat)
              (fun kj mL2 => kj.toNat ≤ O.toNat ∧ WasmMemInv true vmCtx memBase memLen memCap
                (array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) mL2)
              (fun J2 hJ2 => hJ2 0#32 mL ⟨Nat.zero_le _, hmL⟩)
              (fun J2 kj mL2 ⟨hkj_le, hmL2⟩ hrec2 => ?_)
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hkj_lt : kj.toNat < O.toNat := by bv_omega
                  have hmO : mL2 =*> array (t := i32) hostOlitPtr olit := by
                    have := hmL2.2; framecalc
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      let off2 : BitVec 64 := olitOffBv + kj.setWidth 64 * 4#64
                      have hea2 : off2.toNat + 4 ≤ memCap.toNat := by
                        dsimp only [off2]; bv_omega
                      have hmL2_st :=
                        wasmMemInv_store32_at hmL2 (off := off2) hea2 (olit[kj.toNat]'(by omega))
                      rw [show memBase + off2 = memBase + olitOffBv + kj.setWidth 64 * 4#64 by
                        dsimp only [off2]; ac_rfl] at hmL2_st
                      rw [wp_store_]
                      refine ⟨hmL2_st.1, ?_⟩
                      simp only [Arg.val]; ar_hstraight
                      exact hrec2 (kj + 1#32) _ (by bv_omega) ⟨by bv_omega, hmL2_st.2⟩
              · tactic => exact hk mL2 hmL2

/-- Copy untouched host `aig` and `olit` into fresh `ArCtx` buffers `cx->aig` and `cx->olit`. -/
public theorem full_copy_to_ctx_loops {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
      array64 hostAigPtr aig ⋆ array (t := i32) hostOlitPtr olit ⋆ R) m' →
        wp Γ Q X k m') :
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
    (fun J hJ => by exact hJ (0#64, cxAig) m ⟨Nat.zero_le _, hLenCA, rfl, hm⟩)
    (fun J (ki, curA) mL ⟨hki_le, hlenCA, hpreA, hmL⟩ hrec => ?_)
  sym =>
    fsteps_nogrp
    · tactic =>
        have hki_lt : ki.toNat < M.toNat + 1 := by bv_omega
        simp only [sep_assoc] at hmL
        refine wp_load_of (load_aig hmL) ?_
        sym =>
          fsteps_nogrp
          tactic =>
            have hki1 : (ki + 1#64).toNat = ki.toNat + 1 := by bv_omega
            have hdiv : (ki * 8#64).toNat / 8 = ki.toNat := by bv_omega
            let vSet := aig[(ki * 8#64).toNat / 8]'(by omega)
            refine hrec (ki + 1#64, curA.set ((ki * 8#64).toNat / 8) vSet) _ (by bv_omega)
              ⟨by bv_omega, by simp only [List.length_set, hlenCA], ?_, ?_⟩
            · rw [hki1, ← hdiv]
              exact take_set_succ (hlenCA.trans hLenA.symm) (by omega) (hdiv ▸ hpreA) rfl
            · rw [← ‹_ = curA.set ((ki * 8#64).toNat / 8) vSet›]
              framecalc
    · tactic =>
        have hki_eq : ki.toNat = aigW := by bv_omega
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
          (fun J2 hJ2 => hJ2 (0#32, cxOlit) mL ⟨Nat.zero_le _, hLenCO, rfl, hmL⟩)
          (fun J2 (kj, curO) mL2 ⟨hkj_le, hlenCO', hpreO, hmL2⟩ hrec2 => ?_)
        sym =>
          fsteps_nogrp
          · tactic =>
              have hkj_lt : kj.toNat < O.toNat := by bv_omega
              simp only [sep_assoc] at hmL2
              refine wp_load_of (load_olit hmL2) ?_
              sym =>
                fsteps_nogrp
                tactic =>
                  have hkj1 : (kj + 1#32).toNat = kj.toNat + 1 := by bv_omega
                  let vSetO := olit[kj.toNat]'(by omega)
                  refine hrec2 (kj + 1#32, curO.set kj.toNat vSetO) _ (by bv_omega)
                    ⟨by bv_omega, by simp only [List.length_set, hlenCO'], ?_, ?_⟩
                  · rw [hkj1]
                    exact take_set_succ (hlenCO'.trans hLenO.symm) (by omega) hpreO rfl
                  · rw [← ‹_ = curO.set kj.toNat vSetO›]
                    framecalc
          · tactic =>
              have hkj_eq : kj.toNat = O.toNat := by bv_omega
              have hcurO_eq : curO = olit := by
                rw [← List.take_of_length_le (Nat.le_of_eq hlenCO'), ← hkj_eq, hpreO, hkj_eq,
                  List.take_of_length_le (by omega)]
              rw [hcurO_eq] at hmL2
              exact hk mL2 hmL2

/-! ## 4. Miter & Bit-Slice Soundness Lemmas -/

/-- Specialized miter soundness: a 2-output `SPEC_MITER` circuit with constant-false reference
output (`outs[1] = 0`) evaluates output literal `outs[0]` to `false` under every valuation. -/
public theorem ariscaCircuitProp_two_outs_unsat {g : Aig}
    (hprop : ariscaCircuitProp 2#32 g) (h2 : g.outs.length = 2)
    (hzero : g.outs.getD 1 0 = 0) :
    ∀ ρ : Nat → Bool, g.litVal ρ (g.outs.getD 0 0) = false := by
  intro ρ
  simp only [ariscaCircuitProp, ↓reduceIte, h2] at hprop
  have heq := hprop.2.2.2 ρ
  rw [show g.outs.length / 2 = 1 by rw [h2]] at heq
  have hout0 : outSlice g ρ 0 1 = (g.litVal ρ (g.outs.getD 0 0)).toNat := by
    simp [outSlice, outSliceL]
  have hout1 : outSlice g ρ 1 1 = 0 := by
    have hz : g.litVal ρ (g.outs[1]?.getD 0) = false := by
      rw [← List.getD_eq_getElem?_getD, hzero]; simp [Aig.litVal, Aig.nodeVal_zero]
    simp [outSlice, outSliceL, hz]
  rw [hout0, hout1] at heq
  have hbit : ((g.litVal ρ (g.outs.getD 0 0)).toNat) % 2 = 0 := by
    have := congrArg BitVec.toNat heq
    simpa [BitVec.toNat_ofNat] using this
  cases hb : g.litVal ρ (g.outs.getD 0 0) with
  | false => rfl
  | true => rw [hb] at hbit; simp at hbit

private theorem outSliceL_append (ag : Aig) (ρ : Nat → Bool) (off : Nat) (xs ys : List Nat) :
    outSliceL ag ρ off (xs ++ ys) = outSliceL ag ρ off xs + outSliceL ag ρ off ys := by
  induction xs with
  | nil => simp [outSliceL]
  | cons x xs ih => simp [outSliceL, ih, Nat.add_assoc]

private theorem outSlice_succ (ag : Aig) (ρ : Nat → Bool) (off k : Nat) :
    outSlice ag ρ off (k + 1) =
      outSlice ag ρ off k + 2 ^ k * (ag.litVal ρ (ag.outs.getD (off + k) 0)).toNat := by
  simp only [outSlice, List.range_succ, outSliceL_append, outSliceL, Nat.add_zero]

/-- Reconstruct a `BitVec w` from an `Aig` output slice `outs[off .. off + w)` matching
each bit of `bv`. -/
public theorem outSlice_eq_of_lsb (ag : Aig) (ρ : Nat → Bool) (off w : Nat) (bv : BitVec w)
    (hlits : ∀ k < w, ag.litVal ρ (ag.outs.getD (off + k) 0) = bv.getLsbD k) :
    BitVec.ofNat w (outSlice ag ρ off w) = bv := by
  have hbits : ∀ k ≤ w, outSlice ag ρ off k = bv.toNat % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp [outSlice, outSliceL, Nat.pow_zero, Nat.mod_one]
    | succ k ih =>
      have hk' : k < w := hk
      rw [outSlice_succ, ih (Nat.le_of_lt hk')]
      have hdiv : bv.toNat % 2 ^ (k + 1) =
          2 ^ k * ((bv.toNat / 2 ^ k) % 2) + bv.toNat % 2 ^ k := by
        rw [Nat.pow_succ, Nat.mod_mul, Nat.add_comm]
      have hlsb : (bv.getLsbD k).toNat = (bv.toNat / 2 ^ k) % 2 := by
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        cases hdec : decide (bv.toNat / 2 ^ k % 2 = 1) with
        | true => simp [of_decide_eq_true hdec]
        | false =>
          have h0 : bv.toNat / 2 ^ k % 2 = 0 := by
            have hm := Nat.mod_two_eq_zero_or_one (bv.toNat / 2 ^ k)
            have hne := of_decide_eq_false hdec
            omega
          simp [h0]
      rw [hlits k hk', hdiv, hlsb, Nat.add_comm]
  have hmod : outSlice ag ρ off w = bv.toNat := by
    rw [hbits w (Nat.le_refl w), Nat.mod_eq_of_lt bv.isLt]
  rw [hmod]
  simp [BitVec.ofNat_toNat]

/-- Equality of two `w`-bit vectors denoted by the two halves of `ag.outs` under
`ariscaCircuitProp 2#32 ag`. -/
public theorem ariscaCircuitProp_two_slices_eq (ag : Aig) (ρ : Nat → Bool) {w : Nat}
    (hlen : ag.outs.length = 2 * w) (hprop : ariscaCircuitProp 2#32 ag)
    {bvA bvB : BitVec w}
    (hA : ∀ k < w, ag.litVal ρ (ag.outs.getD k 0) = bvA.getLsbD k)
    (hB : ∀ k < w, ag.litVal ρ (ag.outs.getD (w + k) 0) = bvB.getLsbD k) :
    bvA = bvB := by
  simp only [ariscaCircuitProp, ↓reduceIte] at hprop
  have heq := hprop.2.2.2 ρ
  rw [show ag.outs.length / 2 = w by rw [hlen]; omega] at heq
  have ha := outSlice_eq_of_lsb ag ρ 0 w bvA (by simpa using hA)
  have hb := outSlice_eq_of_lsb ag ρ w w bvB hB
  rwa [ha, hb] at heq

end LeanQbe.T.Examples.Arisca.Proofs.Module
