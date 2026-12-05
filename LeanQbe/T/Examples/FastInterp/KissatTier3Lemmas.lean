/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.KissatTier3
public import LeanQbe.T.FastInterp.Tier3.Dispatch
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.FastInterp.KissatFi
public import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.FlatLemmas

/-!
# Verified Dispatch Packaging for Kissat Tier-3 Functions (`FastInterp.KissatTier3Lemmas`)

Packages all 8 verified Tier-3 hot Kissat functions (`KissatTier3`) into `Tier3.Dispatch`
structures (`<= std3`, zero `sorry`/`unsafe`/`partial`/`maxHeartbeats`):
- `kissatModule_namesNodup`: `kissatModule.namesNodup` via `Module.namesNodup_of_checkNamesNodup`.
- `<fn>Entry : Tier3FnEntry` for all 8 functions (`kissatBubbleUpEntry`..`kittenPropagateEntry`).
- `kissatTier3Table : Tier3Table`, `kissatTier3Table_in_kissatModule`, and
  `kissatTier3Table_in_kissatFiMod` linking directly to `kissatFiModOfMod kissatModule`.
- `kissatTier3Handler`: `composeHandlers`-backed verified `T3CallHandlerOk kissatModule` builder.
- `kissatTier3ProgVec`: O(1) `alignToProg` table ready for `VM.execCall` (`fi10c-hybrid-vm`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.FastInterp

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.Tier3
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.FastInterp.KissatTier3

/-! ## 1. `kissatModule.namesNodup` & Hot-Function Membership -/

private theorem kissatModule_checkNamesNodup : kissatModule.checkNamesNodup = true := by
  t_kernel_rfl

/-- Unique function/extern/exit names across the 421-function `kissatModule`. -/
public theorem kissatModule_namesNodup : kissatModule.namesNodup :=
  Module.namesNodup_of_checkNamesNodup kissatModule_checkNamesNodup

private theorem heap_mem {fn : Fn} (h : fn ∈ Heap.fns) : fn ∈ kissatModule.fns := by
  simp only [kissatModule, kissatFns, List.mem_append]
  repeat (first | exact Or.inr h | exact Or.inl h | refine Or.inl ?_)

private theorem propSearch_mem {fn : Fn} (h : fn ∈ PropSearch.fns) :
    fn ∈ kissatModule.fns := by
  simp only [kissatModule, kissatFns, List.mem_append]
  repeat (first | exact Or.inr h | exact Or.inl h | refine Or.inl ?_)

private theorem deduce_mem {fn : Fn} (h : fn ∈ Deduce.fns) : fn ∈ kissatModule.fns := by
  simp only [kissatModule, kissatFns, List.mem_append]
  repeat (first | exact Or.inr h | exact Or.inl h | refine Or.inl ?_)

private theorem minimize_mem {fn : Fn} (h : fn ∈ Minimize.fns) : fn ∈ kissatModule.fns := by
  simp only [kissatModule, kissatFns, List.mem_append]
  repeat (first | exact Or.inr h | exact Or.inl h | refine Or.inl ?_)

private theorem decide_mem {fn : Fn} (h : fn ∈ Decide.fns) : fn ∈ kissatModule.fns := by
  simp only [kissatModule, kissatFns, List.mem_append]
  repeat (first | exact Or.inr h | exact Or.inl h | refine Or.inl ?_)

private theorem kitten_mem {fn : Fn} (h : fn ∈ Kitten.fns) : fn ∈ kissatModule.fns := by
  simp only [kissatModule, kissatFns, List.mem_append]
  repeat (first | exact Or.inr h | exact Or.inl h | refine Or.inl ?_)

public theorem kissat_bubble_up_mem : Heap.kissat_bubble_up ∈ kissatModule.fns :=
  heap_mem (List.mem_of_getElem? (i := 0) rfl)

public theorem kissat_bubble_down_mem : Heap.kissat_bubble_down ∈ kissatModule.fns :=
  heap_mem (List.mem_of_getElem? (i := 1) rfl)

public theorem kissat_minimize_mark_mem : Minimize.kissat_minimize_mark ∈ kissatModule.fns :=
  minimize_mem (List.mem_of_getElem? (i := 0) rfl)

public theorem kissat_analyze_literal_mem : Deduce.kissat_analyze_literal ∈ kissatModule.fns :=
  deduce_mem (List.mem_of_getElem? (i := 0) rfl)

public theorem kissat_sort_deduced_clause_mem :
    Minimize.kissat_sort_deduced_clause ∈ kissatModule.fns :=
  minimize_mem (List.mem_of_getElem? (i := 1) rfl)

public theorem kissat_next_decision_variable_mem :
    Decide.kissat_next_decision_variable ∈ kissatModule.fns :=
  decide_mem (List.mem_of_getElem? (i := 0) rfl)

public theorem kissat_search_propagate_mem :
    PropSearch.kissat_search_propagate ∈ kissatModule.fns :=
  propSearch_mem (List.mem_of_getElem? (i := 5) rfl)

public theorem kitten_propagate_mem : Kitten.kitten_propagate ∈ kissatModule.fns :=
  kitten_mem (List.mem_of_getElem? (i := 8) rfl)

/-! ## 2. Verified `Tier3FnEntry` Packaging (`kissatBubbleUpEntry`..`kittenPropagateEntry`) -/

public theorem wordSupp_1_i64 {fn : Fn} (h : fn.as = [i64]) :
    ∀ t ∈ fn.as, t.wordSupported = true := by
  rw [h]; intro t ht; simp at ht; subst ht; rfl

public theorem wordSupp_2_i64_i32 {fn : Fn} (h : fn.as = [i64, i32]) :
    ∀ t ∈ fn.as, t.wordSupported = true := by
  rw [h]; intro t ht; simp at ht; rcases ht with rfl | rfl <;> rfl

public theorem wordSupp_3_i64_i32_i8 {fn : Fn} (h : fn.as = [i64, i32, i8]) :
    ∀ t ∈ fn.as, t.wordSupported = true := by
  rw [h]; intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> rfl

public theorem wordSupp_3_i64_i32_i32 {fn : Fn} (h : fn.as = [i64, i32, i32]) :
    ∀ t ∈ fn.as, t.wordSupported = true := by
  rw [h]; intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> rfl

public theorem encTup1_get0 {t0 : Ty} (args : Tup Val [t0]) :
    (encTup args).getD 0 0 = enc t0 args.1 := by
  dsimp [encTup]; exact encVal_eq_enc t0 args.1

public theorem encTup2_get0 {t0 t1 : Ty} (args : Tup Val [t0, t1]) :
    (encTup args).getD 0 0 = enc t0 args.1 := by
  dsimp [encTup]; exact encVal_eq_enc t0 args.1

public theorem encTup2_get1 {t0 t1 : Ty} (args : Tup Val [t0, t1]) :
    (encTup args).getD 1 0 = enc t1 args.2.1 := by
  dsimp [encTup]; exact encVal_eq_enc t1 args.2.1

public theorem encTup3_get0 {t0 t1 t2 : Ty} (args : Tup Val [t0, t1, t2]) :
    (encTup args).getD 0 0 = enc t0 args.1 := by
  dsimp [encTup]; exact encVal_eq_enc t0 args.1

public theorem encTup3_get1 {t0 t1 t2 : Ty} (args : Tup Val [t0, t1, t2]) :
    (encTup args).getD 1 0 = enc t1 args.2.1 := by
  dsimp [encTup]; exact encVal_eq_enc t1 args.2.1

public theorem encTup3_get2 {t0 t1 t2 : Ty} (args : Tup Val [t0, t1, t2]) :
    (encTup args).getD 2 0 = enc t2 args.2.2.1 := by
  dsimp [encTup]; exact encVal_eq_enc t2 args.2.2.1

public theorem t3Safe_cast {sz : UInt64}
    {step : UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz)}
    {s1 s2 : T3YieldState sz} (hs : T3Safe step s1) (h : s1 = s2) : T3Safe step s2 :=
  h ▸ hs

public theorem t3CallSafe_cast {sz : UInt64}
    {step : UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz)}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {s1 s2 : T3YieldState sz} (hs : T3CallSafe step CallPre CallPost s1) (h : s1 = s2) :
    T3CallSafe step CallPre CallPost s2 :=
  h ▸ hs

public theorem u32_ofNat_zero : UInt32.ofNat 0 = 0 := by decide
public theorem u64_ofNat_zero : UInt64.ofNat 0 = 0 := by decide

public theorem stateEq1_exec {sz : UInt64} (n : Nat) {a0 : UInt64} {mem : T3Mem sz}
    {b : UInt32} {regs : List UInt64}
    (hb : b = 0) (hr : regs = a0 :: List.replicate (n - 1) (UInt64.ofNat 0)) :
    (⟨0, a0 :: List.replicate (n - 1) 0, mem⟩ : T3YieldState sz) = ⟨b, regs, mem⟩ := by
  subst hb; subst hr; rw [u64_ofNat_zero]

public theorem stateEq2_exec {sz : UInt64} (n : Nat) {a0 a1 : UInt64} {mem : T3Mem sz}
    {b : UInt32} {regs : List UInt64}
    (hb : b = 0) (hr : regs = a0 :: a1 :: List.replicate (n - 2) (UInt64.ofNat 0)) :
    (⟨0, a0 :: a1 :: List.replicate (n - 2) 0, mem⟩ : T3YieldState sz) = ⟨b, regs, mem⟩ := by
  subst hb; subst hr; rw [u64_ofNat_zero]

public theorem stateEq3_exec {sz : UInt64} (n : Nat) {a0 a1 a2 : UInt64} {mem : T3Mem sz}
    {b : UInt32} {regs : List UInt64}
    (hb : b = 0) (hr : regs = a0 :: a1 :: a2 :: List.replicate (n - 3) (UInt64.ofNat 0)) :
    (⟨0, a0 :: a1 :: a2 :: List.replicate (n - 3) 0, mem⟩ : T3YieldState sz) =
      ⟨b, regs, mem⟩ := by
  subst hb; subst hr; rw [u64_ofNat_zero]

public theorem stateEq1_ref {sz : UInt64} (n : Nat) {a0 a0' : UInt64} {mem : T3Mem sz}
    {b : UInt32} {regs : List UInt64}
    (hb : b = 0) (ha0 : a0 = a0')
    (hr : regs = a0 :: List.replicate (n - 1) (UInt64.ofNat 0)) :
    (⟨b, regs, mem⟩ : T3YieldState sz) = ⟨0, a0' :: List.replicate (n - 1) 0, mem⟩ := by
  subst hb; subst ha0; subst hr; rw [u64_ofNat_zero]

public theorem stateEq2_ref {sz : UInt64} (n : Nat) {a0 a0' a1 a1' : UInt64} {mem : T3Mem sz}
    {b : UInt32} {regs : List UInt64}
    (hb : b = 0) (ha0 : a0 = a0') (ha1 : a1 = a1')
    (hr : regs = a0 :: a1 :: List.replicate (n - 2) (UInt64.ofNat 0)) :
    (⟨b, regs, mem⟩ : T3YieldState sz) = ⟨0, a0' :: a1' :: List.replicate (n - 2) 0, mem⟩ := by
  subst hb; subst ha0; subst ha1; subst hr; rw [u64_ofNat_zero]

public theorem stateEq3_ref {sz : UInt64} (n : Nat) {a0 a0' a1 a1' a2 a2' : UInt64}
    {mem : T3Mem sz} {b : UInt32} {regs : List UInt64}
    (hb : b = 0) (ha0 : a0 = a0') (ha1 : a1 = a1') (ha2 : a2 = a2')
    (hr : regs = a0 :: a1 :: a2 :: List.replicate (n - 3) (UInt64.ofNat 0)) :
    (⟨b, regs, mem⟩ : T3YieldState sz) =
      ⟨0, a0' :: a1' :: a2' :: List.replicate (n - 3) 0, mem⟩ := by
  subst hb; subst ha0; subst ha1; subst ha2; subst hr; rw [u64_ofNat_zero]

/-- Verified Tier-3 entry for `kissat_bubble_up`. -/
@[expose] public def kissatBubbleUpEntry : Tier3FnEntry :=
  Tier3FnEntry.ofFree2 Heap.kissat_bubble_up (wordSupp_2_i64_i32 rfl)
    kissatBubbleUpT3Step 35 (by decide)
    (fun {sz} a0 a1 mem hs =>
      kissatBubbleUpT3 a0 a1 mem (t3Safe_cast hs (stateEq2_exec 35 u32_ofNat_zero rfl)))
    (fun {_ _} args {_ _} mem hMem {_ _} hI => by
      have h0 : (encTup args).getD 0 0 = enc (Ty.bits 64) args.1 := rfl
      have h1 : (encTup args).getD 1 0 = enc (Ty.bits 32) args.2.1 := rfl
      simp only [h0, h1]
      obtain ⟨hSafe, hpost⟩ := kissatBubbleUpT3_refines args mem hMem hI
      refine ⟨t3Safe_cast hSafe (stateEq2_ref 35 u32_ofNat_zero rfl rfl rfl), ?_⟩
      cases hres : kissatBubbleUpT3 (enc (Ty.bits 64) args.1) (enc (Ty.bits 32) args.2.1) mem
          hSafe <;> simp only [hres] at hpost ⊢
      exact hpost)

/-- Verified Tier-3 entry for `kissat_bubble_down`. -/
@[expose] public def kissatBubbleDownEntry : Tier3FnEntry :=
  Tier3FnEntry.ofFree2 Heap.kissat_bubble_down (wordSupp_2_i64_i32 rfl)
    kissatBubbleDownT3Step 59 (by decide)
    (fun {sz} a0 a1 mem hs =>
      kissatBubbleDownT3 a0 a1 mem (t3Safe_cast hs (stateEq2_exec 59 u32_ofNat_zero rfl)))
    (fun {_ _} args {_ _} mem hMem {_ _} hI => by
      have h0 : (encTup args).getD 0 0 = enc (Ty.bits 64) args.1 := rfl
      have h1 : (encTup args).getD 1 0 = enc (Ty.bits 32) args.2.1 := rfl
      simp only [h0, h1]
      obtain ⟨hSafe, hpost⟩ := kissatBubbleDownT3_refines args mem hMem hI
      refine ⟨t3Safe_cast hSafe (stateEq2_ref 59 u32_ofNat_zero rfl rfl rfl), ?_⟩
      cases hres : kissatBubbleDownT3 (enc (Ty.bits 64) args.1) (enc (Ty.bits 32) args.2.1) mem
          hSafe <;> simp only [hres] at hpost ⊢
      exact hpost)

/-- Verified Tier-3 entry for `kissat_minimize_mark`. -/
@[expose] public def kissatMinimizeMarkEntry : Tier3FnEntry :=
  Tier3FnEntry.ofFree3 Minimize.kissat_minimize_mark (wordSupp_3_i64_i32_i8 rfl)
    kissatMinimizeMarkT3Step 25 (by decide)
    (fun {sz} a0 a1 a2 mem hs =>
      kissatMinimizeMarkT3 a0 a1 a2 mem (t3Safe_cast hs (stateEq3_exec 25 u32_ofNat_zero rfl)))
    (fun {_ _} args {_ _} mem hMem {_ _} hI => by
      have h0 : (encTup args).getD 0 0 = enc (Ty.bits 64) args.1 := rfl
      have h1 : (encTup args).getD 1 0 = enc (Ty.bits 32) args.2.1 := rfl
      have h2 : (encTup args).getD 2 0 = enc (Ty.bits 8) args.2.2.1 := rfl
      simp only [h0, h1, h2]
      obtain ⟨hSafe, hpost⟩ := kissatMinimizeMarkT3_refines args mem hMem hI
      refine ⟨t3Safe_cast hSafe (stateEq3_ref 25 u32_ofNat_zero rfl rfl rfl rfl), ?_⟩
      cases hres : kissatMinimizeMarkT3 (enc (Ty.bits 64) args.1) (enc (Ty.bits 32) args.2.1)
          (enc (Ty.bits 8) args.2.2.1) mem hSafe <;> simp only [hres] at hpost ⊢
      exact hpost)

/-- Verified Tier-3 entry for `kissat_analyze_literal`. -/
@[expose] public def kissatAnalyzeLiteralEntry : Tier3FnEntry :=
  Tier3FnEntry.ofFree3 Deduce.kissat_analyze_literal (wordSupp_3_i64_i32_i32 rfl)
    kissatAnalyzeLiteralT3Step 44 (by decide)
    (fun {sz} a0 a1 a2 mem hs =>
      kissatAnalyzeLiteralT3 a0 a1 a2 mem (t3Safe_cast hs (stateEq3_exec 44 u32_ofNat_zero rfl)))
    (fun {_ _} args {_ _} mem hMem {_ _} hI => by
      have h0 : (encTup args).getD 0 0 = enc (Ty.bits 64) args.1 := rfl
      have h1 : (encTup args).getD 1 0 = enc (Ty.bits 32) args.2.1 := rfl
      have h2 : (encTup args).getD 2 0 = enc (Ty.bits 32) args.2.2.1 := rfl
      simp only [h0, h1, h2]
      obtain ⟨hSafe, hpost⟩ := kissatAnalyzeLiteralT3_refines args mem hMem hI
      refine ⟨t3Safe_cast hSafe (stateEq3_ref 44 u32_ofNat_zero rfl rfl rfl rfl), ?_⟩
      cases hres : kissatAnalyzeLiteralT3 (enc (Ty.bits 64) args.1) (enc (Ty.bits 32) args.2.1)
          (enc (Ty.bits 32) args.2.2.1) mem hSafe <;> simp only [hres] at hpost ⊢
      exact hpost)

/-- Verified Tier-3 entry for `kissat_sort_deduced_clause`. -/
@[expose] public def kissatSortDeducedClauseEntry : Tier3FnEntry :=
  Tier3FnEntry.ofFree1 Minimize.kissat_sort_deduced_clause (wordSupp_1_i64 rfl)
    kissatSortDeducedClauseT3Step 53 (by decide)
    (fun {sz} a0 mem hs =>
      kissatSortDeducedClauseT3 a0 mem (t3Safe_cast hs (stateEq1_exec 53 u32_ofNat_zero rfl)))
    (fun {_ _} args {_ _} mem hMem {_ _} hI => by
      have h0 : (encTup args).getD 0 0 = enc (Ty.bits 64) args.1 := rfl
      simp only [h0]
      obtain ⟨hSafe, hpost⟩ := kissatSortDeducedClauseT3_refines args mem hMem hI
      refine ⟨t3Safe_cast hSafe (stateEq1_ref 53 u32_ofNat_zero rfl rfl), ?_⟩
      cases hres : kissatSortDeducedClauseT3 (enc (Ty.bits 64) args.1) mem hSafe <;>
        simp only [hres] at hpost ⊢
      exact hpost)

/-- Verified Tier-3 entry for `kitten_propagate`. -/
@[expose] public def kittenPropagateEntry : Tier3FnEntry :=
  Tier3FnEntry.ofFree1 Kitten.kitten_propagate (wordSupp_1_i64 rfl)
    kittenPropagateT3Step 173 (by decide)
    (fun {sz} a0 mem hs =>
      kittenPropagateT3 a0 mem (t3Safe_cast hs (stateEq1_exec 173 u32_ofNat_zero rfl)))
    (fun {_ _} args {_ _} mem hMem {_ _} hI => by
      have h0 : (encTup args).getD 0 0 = enc (Ty.bits 64) args.1 := rfl
      simp only [h0]
      obtain ⟨hSafe, hpost⟩ := kittenPropagateT3_refines args mem hMem hI
      refine ⟨t3Safe_cast hSafe (stateEq1_ref 173 u32_ofNat_zero rfl rfl), ?_⟩
      cases hres : kittenPropagateT3 (enc (Ty.bits 64) args.1) mem hSafe <;>
        simp only [hres] at hpost ⊢
      exact hpost)

/-- Verified Tier-3 entry for `kissat_next_decision_variable` (cold `.call` escape). -/
@[expose] public def kissatNextDecisionVarEntry : Tier3FnEntry :=
  Tier3FnEntry.ofEsc1 Decide.kissat_next_decision_variable (wordSupp_1_i64 rfl)
    kissatNextDecisionVarT3Step 24 (by decide)
    (fun {M _} onCall hCall a0 mem hs =>
      kissatNextDecisionVarT3 (T3ModuleCallPre M) (T3ModuleCallPost M) onCall hCall a0 mem
        (t3CallSafe_cast hs (stateEq1_exec 24 u32_ofNat_zero rfl)))
    (fun {M _} args {_ _} mem onCall hCall hMem {_ _} hI => by
      have h0 : (encTup args).getD 0 0 = enc (Ty.bits 64) args.1 := rfl
      simp only [h0]
      obtain ⟨hSafe, hpost⟩ := kissatNextDecisionVarT3_refines args mem onCall hCall hMem hI
      refine ⟨t3CallSafe_cast hSafe (stateEq1_ref 24 u32_ofNat_zero rfl rfl), ?_⟩
      cases hres : kissatNextDecisionVarT3 (T3ModuleCallPre M) (T3ModuleCallPost M)
          onCall hCall (enc (Ty.bits 64) args.1) mem hSafe <;>
        simp only [hres] at hpost ⊢
      exact hpost)

/-- Verified Tier-3 entry for `kissat_search_propagate` (cold `.call` escape). -/
@[expose] public def kissatSearchPropagateEntry : Tier3FnEntry :=
  Tier3FnEntry.ofEsc1 PropSearch.kissat_search_propagate (wordSupp_1_i64 rfl)
    kissatSearchPropagateT3Step 191 (by decide)
    (fun {M _} onCall hCall a0 mem hs =>
      kissatSearchPropagateT3 (T3ModuleCallPre M) (T3ModuleCallPost M) onCall hCall a0 mem
        (t3CallSafe_cast hs (stateEq1_exec 191 u32_ofNat_zero rfl)))
    (fun {M _} args {_ _} mem onCall hCall hMem {_ _} hI => by
      have h0 : (encTup args).getD 0 0 = enc (Ty.bits 64) args.1 := rfl
      simp only [h0]
      obtain ⟨hSafe, hpost⟩ := kissatSearchPropagateT3_refines args mem onCall hCall hMem hI
      refine ⟨t3CallSafe_cast hSafe (stateEq1_ref 191 u32_ofNat_zero rfl rfl), ?_⟩
      cases hres : kissatSearchPropagateT3 (T3ModuleCallPre M) (T3ModuleCallPost M)
          onCall hCall (enc (Ty.bits 64) args.1) mem hSafe <;>
        simp only [hres] at hpost ⊢
      exact hpost)

/-! ## 3. Verified `Tier3Table`, Module Inclusion & Handler Composition -/

/-- All 8 verified Kissat Tier-3 entries (call-free leaves first, call-escaping callers after). -/
@[expose] public def kissatTier3Entries : List Tier3FnEntry :=
  [ kissatBubbleUpEntry
  , kissatBubbleDownEntry
  , kissatMinimizeMarkEntry
  , kissatAnalyzeLiteralEntry
  , kissatSortDeducedClauseEntry
  , kittenPropagateEntry
  , kissatNextDecisionVarEntry
  , kissatSearchPropagateEntry ]

public theorem kissatBubbleUpEntry_fn : kissatBubbleUpEntry.fn = Heap.kissat_bubble_up := rfl
public theorem kissatBubbleDownEntry_fn :
    kissatBubbleDownEntry.fn = Heap.kissat_bubble_down := rfl
public theorem kissatMinimizeMarkEntry_fn :
    kissatMinimizeMarkEntry.fn = Minimize.kissat_minimize_mark := rfl
public theorem kissatAnalyzeLiteralEntry_fn :
    kissatAnalyzeLiteralEntry.fn = Deduce.kissat_analyze_literal := rfl
public theorem kissatSortDeducedClauseEntry_fn :
    kissatSortDeducedClauseEntry.fn = Minimize.kissat_sort_deduced_clause := rfl
public theorem kittenPropagateEntry_fn : kittenPropagateEntry.fn = Kitten.kitten_propagate := rfl
public theorem kissatNextDecisionVarEntry_fn :
    kissatNextDecisionVarEntry.fn = Decide.kissat_next_decision_variable := rfl
public theorem kissatSearchPropagateEntry_fn :
    kissatSearchPropagateEntry.fn = PropSearch.kissat_search_propagate := rfl

public theorem kissatTier3Entries_nodup : (kissatTier3Entries.map (·.fn.name)).Nodup := by
  have h : kissatTier3Entries.map (·.fn.name) =
      [ "kissat_bubble_up", "kissat_bubble_down", "kissat_minimize_mark"
      , "kissat_analyze_literal", "kissat_sort_deduced_clause", "kitten_propagate"
      , "kissat_next_decision_variable", "kissat_search_propagate" ] := rfl
  rw [h]; decide

/-- Deduplicated verified `Tier3Table` for Kissat's 8 hottest functions. -/
@[expose] public def kissatTier3Table : Tier3Table :=
  ⟨kissatTier3Entries, kissatTier3Entries_nodup⟩

public theorem kissatTier3Entries_in_kissatModule :
    ∀ e ∈ kissatTier3Entries, e.fn ∈ kissatModule.fns := by
  intro e he
  simp only [kissatTier3Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kissat_bubble_up_mem
  · exact kissat_bubble_down_mem
  · exact kissat_minimize_mark_mem
  · exact kissat_analyze_literal_mem
  · exact kissat_sort_deduced_clause_mem
  · exact kitten_propagate_mem
  · exact kissat_next_decision_variable_mem
  · exact kissat_search_propagate_mem

public theorem kissatTier3Table_in_kissatModule : kissatTier3Table.InModule kissatModule :=
  kissatTier3Entries_in_kissatModule

public theorem kissatTier3Table_in_kissatFiMod :
    kissatTier3Table.InModule (kissatFiModOfMod kissatModule) :=
  kissatTier3Table_in_kissatModule.mono fun _ h => List.mem_append_left _ h

/-- Construct a verified `T3CallHandlerOk kissatModule` handler layering all 8 Tier-3 entries
atop any verified base handler (e.g. FastInterp VM fallback). -/
@[expose] public def kissatTier3Handler {sz : UInt64}
    (base : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre kissatModule f args mem → T3Out sz)
    (hBase : T3CallHandlerOk kissatModule base) :
    { h : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
        T3ModuleCallPre kissatModule f args mem → T3Out sz //
      T3CallHandlerOk kissatModule h } :=
  composeHandlers kissatModule kissatModule_namesNodup
    kissatTier3Entries kissatTier3Entries_in_kissatModule base hBase

/-- Index-aligned O(1) Tier-3 lookup vector matching `P.fnNames` for `VM.execCall`. -/
@[expose] public def kissatTier3ProgVec (P : Prog) : Array (Option Tier3FnEntry) :=
  kissatTier3Table.alignToProg P

end LeanQbe.T.Examples.FastInterp
