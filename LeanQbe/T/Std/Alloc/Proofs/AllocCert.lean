/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Proofs.BuddyCert
public import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Std.Alloc.Proofs.Slab.Tables
import LeanQbe.T.Std.Alloc.Proofs.Slab.MemOps
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_slab_push
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_slab_unlink
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_slab_alloc
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_slab_free
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_malloc
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_try_free
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_malloc_usable_size
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_calloc
import LeanQbe.T.Std.Alloc.Proofs.Slab.c0_realloc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Phase 1b Complete `C0Alloc` Module Certificate & Concrete Non-Vacuity (`Proofs/AllocCert.lean`)

Assembles the closed whole-module certificate for `c0AllocMod` (`27` acyclic C0 functions:
`6` Phase 1a page-buddy + `21` Phase 1b 23-class slab & public API, `0` externs, `0` exits,
`XPost := fun _ _ _ _ => False`, `<= std3`):
- `c0SlabCert : SegCert Spec.Buddy.specs c0_slab_fns Spec.Slab.slabSpecs`
- `c0AllocCert : SegCert [] c0AllocMod.fns Spec.Slab.allocSpecs`
- `c0AllocEnv`, `c0AllocEnv_sat`, `c0AllocMod_allFns_wf`, `c0AllocMod_moduleOk`,
  `c0AllocMod_fn_sound`
- Closed `<fn>_sound` theorems (`c0_heap_init_alloc_sound`, `c0_malloc_sound`, `c0_try_free_sound`,
  `c0_free_sound`, `c0_malloc_usable_size_sound`, `c0_calloc_sound`, `c0_freezero_sound`,
  `c0_realloc_sound`)
- Concrete `Mem 64` non-vacuity (`nv_alloc_mixed_lifecycle` covering small slab + `c0_calloc` zero
  bytes + large buddy + `c0_realloc` byte preservation + hostile interior & double `c0_try_free`
  rejection + `c0_freezero` + `AllocHeapInv.destroy`, AND `nv_alloc_base0_safety` covering
  `pool_base = 0#64` `FastInterp` safety!)
- `#assert_std3` guards on every exported certificate, soundness theorem, and non-vacuity proof.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Proofs.AllocCert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Proofs.BuddyCert
open LeanQbe.T.Std.Alloc.Proofs.Slab

/-! ## 1. Segment Certificates & Closed 27-Fn `ModuleOk` -/

/-- Canonical segment certificate for the 21 Phase 1b slab + API functions. -/
public theorem c0SlabCert : SegCert Spec.Buddy.specs c0_slab_fns Spec.Slab.slabSpecs := by
  intro Γ hBuddy hSlab
  have hBuddyAlloc := has_c0_buddy_alloc hBuddy
  have hBuddyFree := has_c0_buddy_free hBuddy
  have hSizeToClass := has_c0_size_to_class hSlab
  have hStride := has_c0_slab_stride hSlab
  have hCount := has_c0_slab_count hSlab
  have hRecip := has_c0_slab_recip hSlab
  have hInitWord := has_c0_slab_init_word hSlab
  have hFirstBit := has_c0_bm_first_bit hSlab
  have hBitMask := has_c0_bm_bit_mask hSlab
  have hPagesToOrder := has_c0_pages_to_order hSlab
  have hSlabPush := has_c0_slab_push hSlab
  have hSlabUnlink := has_c0_slab_unlink hSlab
  have hSlabAlloc := has_c0_slab_alloc hSlab
  have hSlabFree := has_c0_slab_free hSlab
  have hMalloc := has_c0_malloc hSlab
  have hTryFree := has_c0_try_free hSlab
  have hFree := has_c0_free hSlab
  have hUsable := has_c0_malloc_usable_size hSlab
  have hZero := has_c0_zero_words hSlab
  have hCopy := has_c0_copy_bytes hSlab
  dsimp only [TableImpl, c0_slab_fns, Spec.Slab.slabSpecs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_size_to_class_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_slab_stride_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_slab_count_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_slab_recip_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_slab_init_word_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bm_first_bit_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bm_bit_mask_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_pages_to_order_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_slab_push_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_slab_unlink_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_slab_alloc_wp Γ hStride hBuddyAlloc hCount hInitWord hSlabPush
      hFirstBit hBitMask hSlabUnlink⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_slab_free_wp Γ hStride hCount hRecip hBitMask hSlabUnlink
      hBuddyFree hSlabPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_malloc_wp Γ hSizeToClass hSlabAlloc hPagesToOrder hBuddyAlloc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_try_free_wp Γ hSlabFree hBuddyFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_free_wp Γ hTryFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_malloc_usable_size_wp Γ hStride hCount hRecip hBitMask⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_zero_words_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_copy_bytes_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_calloc_wp Γ hMalloc hUsable hZero⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_freezero_wp Γ hUsable hZero hTryFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_realloc_wp Γ hMalloc hFree hUsable hSizeToClass hStride hCopy⟩

/-- Closed segment certificate for full `c0AllocMod` (`27` functions, `deps = []`). -/
public theorem c0AllocCert : SegCert [] c0AllocMod.fns Spec.Slab.allocSpecs := by
  intro Γ _hDeps hOwn
  rw [c0AllocMod_fns, Spec.Slab.allocSpecs]
  exact TableImpl.append_sigs
    (c0BuddyCert Γ (Env.Sat.nil Γ) hOwn.left)
    Spec.Buddy.specs_sigs
    (c0SlabCert Γ hOwn.left hOwn.right)

/-- Canonical closed specification environment for `c0AllocMod` (`27` functions). -/
public abbrev c0AllocEnv : Env := Env.ofTable Spec.Slab.allocSpecs

/-- `c0AllocEnv` satisfies every row of `Spec.Slab.allocSpecs`. -/
public theorem c0AllocEnv_sat : c0AllocEnv.Sat Spec.Slab.allocSpecs :=
  Env.Sat.ofTable_self Spec.Slab.allocSpecs_nodup

/-- Every function in `c0AllocMod` is well-formed. -/
public theorem c0AllocMod_allFns_wf : AllFns Fn.Wf c0AllocMod.fns := by
  rw [c0AllocMod_fns]
  refine AllFns.append c0BuddyMod_allFns_wf ?_
  have hmem : ∀ f ∈ c0_slab_fns, f.Wf := fun f hf =>
    c0AllocMod_wf f (by rw [c0AllocMod_fns]; exact List.mem_append_right _ hf)
  have step : ∀ {x : Fn} {xs : List Fn},
      (∀ f ∈ x :: xs, f.Wf) → x.Wf ∧ ∀ f ∈ xs, f.Wf :=
    fun h => ⟨h _ List.mem_cons_self, fun _ hf => h _ (List.mem_cons_of_mem _ hf)⟩
  dsimp only [AllFns, c0_slab_fns] at hmem ⊢
  obtain ⟨w0, hmem⟩ := step hmem; obtain ⟨w1, hmem⟩ := step hmem
  obtain ⟨w2, hmem⟩ := step hmem; obtain ⟨w3, hmem⟩ := step hmem
  obtain ⟨w4, hmem⟩ := step hmem; obtain ⟨w5, hmem⟩ := step hmem
  obtain ⟨w6, hmem⟩ := step hmem; obtain ⟨w7, hmem⟩ := step hmem
  obtain ⟨w8, hmem⟩ := step hmem; obtain ⟨w9, hmem⟩ := step hmem
  obtain ⟨w10, hmem⟩ := step hmem; obtain ⟨w11, hmem⟩ := step hmem
  obtain ⟨w12, hmem⟩ := step hmem; obtain ⟨w13, hmem⟩ := step hmem
  obtain ⟨w14, hmem⟩ := step hmem; obtain ⟨w15, hmem⟩ := step hmem
  obtain ⟨w16, hmem⟩ := step hmem; obtain ⟨w17, hmem⟩ := step hmem
  obtain ⟨w18, hmem⟩ := step hmem; obtain ⟨w19, hmem⟩ := step hmem
  obtain ⟨w20, _⟩ := step hmem
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14,
    w15, w16, w17, w18, w19, w20, trivial⟩

/-- Table implementation witness for `c0AllocMod` under `c0AllocEnv`. -/
public theorem c0AllocMod_tableImpl : TableImpl c0AllocEnv c0AllocMod.fns Spec.Slab.allocSpecs :=
  c0AllocCert c0AllocEnv (Env.Sat.nil c0AllocEnv) c0AllocEnv_sat

/-- Whole-module soundness proof for full `c0AllocMod` under canonical `c0AllocEnv`. -/
public theorem c0AllocMod_moduleOk : ModuleOk c0AllocEnv c0AllocMod :=
  ModuleOk.ofCanonicalSigs c0AllocMod_checkAcyclic c0AllocMod_allFns_wf allocSpecs_sigs
    (fun Γ hOwn => c0AllocCert Γ (Env.Sat.nil Γ) hOwn)

/-- Per-function soundness lookup for any function in `c0AllocMod` under `c0AllocEnv`. -/
public theorem c0AllocMod_fn_sound {fn : Fn} (hfn : fn ∈ c0AllocMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : c0AllocEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp c0AllocEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic c0AllocMod_checkAcyclic)
    c0AllocMod_tableImpl fn hfn xs m Q X hspec

/-! ## 2. Closed Public API Soundness Theorems under `c0AllocEnv` -/

private theorem c0AllocEnv_buddy_sat : c0AllocEnv.Sat Spec.Buddy.specs :=
  c0AllocEnv_sat.left

private theorem c0AllocEnv_slab_sat : c0AllocEnv.Sat Spec.Slab.slabSpecs :=
  c0AllocEnv_sat.right

private theorem mem_slab_mod {f : Fn} (h : f ∈ c0_slab_fns) : f ∈ c0AllocMod.fns := by
  rw [c0AllocMod_fns]; exact List.mem_append_right _ h

public theorem c0_heap_init_sound :
    ∀ xs m Q X, c0HeapInitSpec xs m Q X → Func.wp c0AllocEnv c0_heap_init.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_heap_init)
      (by
        rw [c0AllocMod_fns]; apply List.mem_append_left
        dsimp only [c0BuddyMod, c0_buddy_fns]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      (has_c0_heap_init c0AllocEnv_buddy_sat xs m Q X h)

/-- Upgraded `c0_heap_init` soundness producing `AllocHeapInv h poolBase poolCap AllocMap.empty`
directly via `allocWf_of_empty`. -/
public theorem c0_heap_init_alloc_sound {poolBase poolCap : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post c0_heap_init.rs} {X : XPost}
    (hm : (region poolBase poolCap.toNat ⋆ R) m)
    (hQ : ∀ h m',
      ((h = 0#64 ∧
        (2 ^ 64 ≤ poolBase.toNat + poolCap.toNat ∨
          poolCap.toNat < initPad poolBase + heapBytes + pageStride) ∧
        (region poolBase poolCap.toNat ⋆ R) m') ∨
       (h ≠ 0#64 ∧ h = poolBase + BitVec.ofNat 64 (initPad poolBase) ∧ h.toNat % 16 = 0 ∧
        poolBase.toNat + poolCap.toNat < 2 ^ 64 ∧
        initPad poolBase + heapBytes + pageStride ≤ poolCap.toNat ∧
        (AllocHeapInv h poolBase poolCap.toNat AllocMap.empty ⋆ R) m')) →
      Q (h, ()) m') :
    Func.wp c0AllocEnv c0_heap_init.body (poolBase, poolCap, ()) m Q X := by
  apply c0_heap_init_sound
  refine ⟨R, hm, fun h m' hres => ?_⟩
  rcases hres with ⟨rfl, hbad, hm'⟩ | ⟨st, hnz, hheq, hal, hfit, hmin, hwf, hlive, _, hm'⟩
  · exact hQ 0#64 m' (Or.inl ⟨rfl, hbad, hm'⟩)
  · have hawf : AllocWf st h poolBase poolCap.toNat := allocWf_of_empty hwf hlive
    exact hQ h m' (Or.inr ⟨hnz, hheq, hal, hfit, hmin,
      sep_mono (fun _ hx => ⟨st, hawf, hlive, hx⟩) hm'⟩)

public theorem c0_slab_alloc_sound :
    ∀ xs m Q X, c0SlabAllocSpec xs m Q X → Func.wp c0AllocEnv c0_slab_alloc.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_slab_alloc)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_slab_alloc c0AllocEnv_slab_sat xs m Q X h)

public theorem c0_slab_free_sound :
    ∀ xs m Q X, c0SlabFreeSpec xs m Q X → Func.wp c0AllocEnv c0_slab_free.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_slab_free)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_slab_free c0AllocEnv_slab_sat xs m Q X h)

public theorem c0_malloc_sound :
    ∀ xs m Q X, c0MallocSpec xs m Q X → Func.wp c0AllocEnv c0_malloc.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_malloc)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_malloc c0AllocEnv_slab_sat xs m Q X h)

public theorem c0_try_free_sound :
    ∀ xs m Q X, c0TryFreeSpec xs m Q X → Func.wp c0AllocEnv c0_try_free.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_try_free)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_try_free c0AllocEnv_slab_sat xs m Q X h)

public theorem c0_free_sound :
    ∀ xs m Q X, c0FreeSpec xs m Q X → Func.wp c0AllocEnv c0_free.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_free)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_free c0AllocEnv_slab_sat xs m Q X h)

public theorem c0_malloc_usable_size_sound :
    ∀ xs m Q X, c0MallocUsableSizeSpec xs m Q X →
      Func.wp c0AllocEnv c0_malloc_usable_size.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_malloc_usable_size)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_malloc_usable_size c0AllocEnv_slab_sat xs m Q X h)

public theorem c0_calloc_sound :
    ∀ xs m Q X, c0CallocSpec xs m Q X → Func.wp c0AllocEnv c0_calloc.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_calloc)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_calloc c0AllocEnv_slab_sat xs m Q X h)

public theorem c0_freezero_sound :
    ∀ xs m Q X, c0FreezeroSpec xs m Q X → Func.wp c0AllocEnv c0_freezero.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_freezero)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_freezero c0AllocEnv_slab_sat xs m Q X h)

public theorem c0_realloc_sound :
    ∀ xs m Q X, c0ReallocSpec xs m Q X → Func.wp c0AllocEnv c0_realloc.body xs m Q X :=
  fun xs m Q X h =>
    c0AllocMod_fn_sound (fn := c0_realloc)
      (mem_slab_mod (by
        dsimp only [c0_slab_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (has_c0_realloc c0AllocEnv_slab_sat xs m Q X h)

/-! ## 3. Pigeonhole `¬MayOom` Helpers on Concrete 8-Page Heaps -/

/-- Page span occupied by a live allocation of size `c`: `1` page for slabs, `c / 4096` for
large buddy blocks. -/
private def allocPageSpan (c : Nat) : Nat :=
  if c ≤ 2048 then 1 else c / Spec.pageSize

/-- Does live block `(q, c)` cover page index `i` relative to `dataBase`? -/
private def blockCoversPage (dataBase : BitVec 64) (e : BitVec 64 × Nat) (i : Nat) : Bool :=
  let base := (e.1.toNat - dataBase.toNat) / Spec.pageSize
  decide (dataBase.toNat ≤ e.1.toNat ∧ base ≤ i ∧ i < base + allocPageSpan e.2)

private theorem count_range_blockCoversPage (dataBase : BitVec 64) (n : Nat) (e : BitVec 64 × Nat) :
    ((List.range n).filter (blockCoversPage dataBase e)).length ≤ allocPageSpan e.2 := by
  let lo := (e.1.toNat - dataBase.toNat) / Spec.pageSize
  let len := allocPageSpan e.2
  have hsub : ∀ k, ((List.range k).filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length ≤
      len := by
    intro k
    have haux : ∀ m, ((List.range m).filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length ≤
        min (m - lo) len := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        by_cases hm : lo ≤ m ∧ m < lo + len
        · have h1 : ([m].filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length = 1 := by
            simp [hm]
          rw [List.range_succ, List.filter_append, List.length_append, h1]; omega
        · have h0 : ([m].filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length = 0 := by
            simp [hm]
          rw [List.range_succ, List.filter_append, List.length_append, h0]; omega
    have := haux k; omega
  have hle : ((List.range n).filter (blockCoversPage dataBase e)).length ≤
      ((List.range n).filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length := by
    have hmono : ∀ (l : List Nat) (p q : Nat → Bool),
        (∀ x, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
      intro l p q hpq
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.filter_cons]
        cases hp : p a
        · cases hq : q a <;> simp <;> omega
        · rw [hpq a hp]; simp; omega
    exact hmono (List.range n) _ _ fun x hx => by
      unfold blockCoversPage at hx; simp only [decide_eq_true_eq] at hx ⊢; exact ⟨hx.2.1, hx.2.2⟩
  exact Nat.le_trans hle (hsub n)

private theorem count_range_any_covers (dataBase : BitVec 64) (n : Nat)
    (xs : List (BitVec 64 × Nat)) :
    ((List.range n).filter (fun i => xs.any (fun e => blockCoversPage dataBase e i))).length ≤
      (xs.map (fun e => allocPageSpan e.2)).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have hsplit : ∀ (l : List Nat) (p q : Nat → Bool),
        (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
      intro l p q
      induction l with
      | nil => simp
      | cons a l ih' =>
        simp only [List.filter_cons]
        cases p a <;> cases q a <;> simp <;> omega
    have h1 := hsplit (List.range n) (blockCoversPage dataBase e)
      (fun i => xs.any (fun e' => blockCoversPage dataBase e' i))
    have h2 := count_range_blockCoversPage dataBase n e
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    omega

/-- Any page `i < st.numPages` covered by a non-`pageFree` head `j` is covered by some `(q, c)`
with `st.liveAt q = some c`. -/
private theorem nonfree_head_covered_by_live {st : HeapState} {h poolBase : BitVec 64}
    {poolCap i j : Nat} (hwf : st.Wf h poolBase poolCap)
    (hj_lt : j < st.pages.length) (hj_le : j ≤ i)
    (hi_span : i < j + blockSpan (st.pages.getD j default))
    (hj_ne_int : (st.pages.getD j default).state ≠ pageInterior)
    (hj_ne_free : (st.pages.getD j default).state ≠ pageFree) :
    ∃ q c, st.liveAt q = some c ∧ blockCoversPage st.dataBase (q, c) i = true := by
  have hlay := hwf.1; have hbm := hwf.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst_le : (st.pages.getD j default).state.toNat ≤ 3 := (hbm.1 j hj_lt).1
  have hst : (st.pages.getD j default).state = pageInterior ∨
      (st.pages.getD j default).state = pageFree ∨
      (st.pages.getD j default).state = pageLarge ∨
      (st.pages.getD j default).state = pageSlab := by
    unfold pageInterior pageFree pageLarge pageSlab
    have hcases : (st.pages.getD j default).state.toNat = 0 ∨
        (st.pages.getD j default).state.toNat = 1 ∨
        (st.pages.getD j default).state.toNat = 2 ∨
        (st.pages.getD j default).state.toNat = 3 := by omega
    rcases hcases with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases hst with h | h | hlg | hsl
  · exact absurd h hj_ne_int
  · exact absurd h hj_ne_free
  · have hlb := (hbm.1 j hj_lt).2.2.1 hlg
    have hsp : blockSpan (st.pages.getD j default) = (st.pages.getD j default).run_pages.toNat := by
      unfold blockSpan; rw [ite_eq_right hj_ne_free, ite_eq_left hlg]
    rw [hsp] at hi_span
    have hpa := layoutWf_pageAddr_toNat hlay (by omega : j ≤ st.numPages)
    have hde := layoutWf_dataEnd_toNat hlay
    have hlive_q : st.liveAt (st.pageAddr j) =
        some ((st.pages.getD j default).run_pages.toNat * Spec.pageSize) := by
      unfold HeapState.liveAt
      rw [ite_eq_left (by rw [hpa, hde]; unfold Spec.pageSize; omega)]; dsimp only
      have hoff : (st.pageAddr j).toNat - st.dataBase.toNat = j * 4096 := by
        rw [hpa]; unfold Spec.pageSize; omega
      have hidx : ((st.pageAddr j).toNat - st.dataBase.toNat) >>> pageShift = j := by
        rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
      have hpo : ((st.pageAddr j).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
        rw [hoff]; unfold pageMask; have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [hidx, hpo, List.getElem?_eq_getElem hj_lt, ← getD_eq_getElem_pm st.pages hj_lt]
      dsimp only; rw [ite_eq_left ⟨hlg, rfl⟩]
    refine ⟨st.pageAddr j, (st.pages.getD j default).run_pages.toNat * Spec.pageSize, hlive_q, ?_⟩
    unfold blockCoversPage allocPageSpan
    have hgt : ¬((st.pages.getD j default).run_pages.toNat * Spec.pageSize ≤ 2048) := by
      have := hlb.1; unfold Spec.pageSize; omega
    rw [ite_eq_right hgt, Nat.mul_div_cancel _ (by unfold Spec.pageSize; omega)]
    rw [decide_eq_true_eq, hpa]; unfold Spec.pageSize at *
    refine ⟨by omega, ?_, ?_⟩
    · have : (st.dataBase.toNat + j * 4096 - st.dataBase.toNat) / 4096 = j := by omega
      omega
    · have : (st.dataBase.toNat + j * 4096 - st.dataBase.toNat) / 4096 = j := by omega
      omega
  · have hswf := (hbm.1 j hj_lt).2.2.2 hsl
    rcases hswf with ⟨hsc, _, ⟨s, hs_lt, hs_f⟩, _⟩
    have hsp : blockSpan (st.pages.getD j default) = 1 := by
      unfold blockSpan
      rw [ite_eq_right hj_ne_free, ite_eq_right (by rw [hsl]; decide), ite_eq_left hsl]
    rw [hsp] at hi_span
    have hij : i = j := by omega
    let sc := (st.pages.getD j default).sc_or_ord.toNat
    let q := st.pageAddr j + BitVec.ofNat 64 (s * slabStride sc)
    have hlive_q : st.liveAt q = some (slabStride sc) := by
      rw [liveAt_at_slabSlot hlay (by omega) hsc hs_lt hsl rfl]
      unfold C0PageMeta.isSlotFree; rw [hs_f]; rfl
    have ⟨hfit_s, hto_s, _, _, _, _, _, _, _⟩ :=
      layoutWf_slabSlot_toNat hlay (by omega : j < st.numPages) hsc hs_lt
    refine ⟨q, slabStride sc, hlive_q, ?_⟩
    unfold blockCoversPage allocPageSpan
    rw [ite_eq_left (slabStride_le_2048 sc), decide_eq_true_eq]
    have hpos := slabStride_pos sc
    unfold Spec.pageSize at hfit_s hto_s ⊢
    change s * slabStride sc + slabStride sc ≤ 4096 at hfit_s
    change q.toNat = st.dataBase.toNat + j * 4096 + s * slabStride sc at hto_s
    rw [hto_s]
    have hdiv :
        (st.dataBase.toNat + j * 4096 + s * slabStride sc - st.dataBase.toNat) / 4096 = j := by
      omega
    rw [hdiv]; omega

/-- Small-allocation non-OOM pigeonhole lemma: if every live allocation belongs to `xs` with total
page span `< calcNumPages poolBase poolCap`, then `¬MayOom h poolBase poolCap live sz` for any
`sz ≤ 2048`. -/
private theorem not_mayOom_small_of_fin_live {h poolBase : BitVec 64} {poolCap sz : Nat}
    {live : AllocMap} (xs : List (BitVec 64 × Nat))
    (hsz : sz ≤ 2048)
    (hsup : ∀ q c, live q = some c → (q, c) ∈ xs)
    (hsum : (xs.map (fun e => allocPageSpan e.2)).sum < calcNumPages poolBase poolCap) :
    ¬MayOom h poolBase poolCap live sz := by
  rintro ⟨st, hawf, hlive_eq, hcond⟩
  rw [ite_eq_left hsz] at hcond
  have hwf := hawf.1; have hlay := hwf.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp : st.numPages = calcNumPages poolBase poolCap := hlay.2.2.2.2.2.2.2.1
  have hno_free : ∀ j, j < st.pages.length → (st.pages.getD j default).state ≠ pageFree := by
    intro j hj hfr
    have hpos : 0 < 1 <<< (st.pages.getD j default).sc_or_ord.toNat := by
      rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
    have hge : 1 <<< (st.pages.getD j default).sc_or_ord.toNat ≤ freePagesCount st.pages := by
      have haux : ∀ (l : List C0PageMeta) (k : Nat), k < l.length →
          (l.getD k default).state = pageFree →
          1 <<< (l.getD k default).sc_or_ord.toNat ≤ freePagesCount l := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons x l ih =>
          intro k hk hfk
          unfold freePagesCount
          simp only [List.map_cons, List.sum_cons]
          cases k with
          | zero =>
            simp only [List.getD_cons_zero] at hfk ⊢
            rw [ite_eq_left hfk]; omega
          | succ k' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
            simp only [List.getD_cons_succ] at hfk ⊢
            have := ih k' hk hfk
            unfold freePagesCount at this; omega
      exact haux st.pages j hj hfr
    have := hwf.2.2.2.2; omega
  have hall_cov : ∀ i ∈ List.range st.numPages,
      xs.any (fun e => blockCoversPage st.dataBase e i) = true := by
    intro i hi
    rw [List.mem_range] at hi
    obtain ⟨j, hj_le, hj_lt, hj_ne, hj_span⟩ := (hwf.2.2.1 i (by omega)).elim False.elim id
    obtain ⟨q, c, hq_live, hcov⟩ :=
      nonfree_head_covered_by_live hwf hj_lt hj_le hj_span hj_ne (hno_free j hj_lt)
    rw [hlive_eq] at hq_live
    exact List.any_eq_true.mpr ⟨(q, c), hsup q c hq_live, hcov⟩
  have hfilt : (List.range st.numPages).filter
      (fun i => xs.any (fun e => blockCoversPage st.dataBase e i)) = List.range st.numPages :=
    List.filter_eq_self.mpr hall_cov
  have hcnt := count_range_any_covers st.dataBase st.numPages xs
  rw [hfilt, List.length_range, hnp] at hcnt
  omega

/-- Order-1 large-allocation (`5000 B`, `2` pages) non-OOM pigeonhole lemma on an 8-page heap when
at most 2 small (`≤ 2048 B`) blocks are live. -/
private theorem not_mayOom_5000_of_two_small {h poolBase : BitVec 64} {poolCap : Nat}
    {live : AllocMap} (xs : List (BitVec 64 × Nat))
    (hnp8 : calcNumPages poolBase poolCap = 8)
    (hlen : xs.length ≤ 2)
    (hsmall_xs : ∀ e ∈ xs, e.2 ≤ 2048)
    (hsup : ∀ q c, live q = some c → (q, c) ∈ xs) :
    ¬MayOom h poolBase poolCap live 5000 := by
  rintro ⟨st, hawf, hlive_eq, hcond⟩
  rw [ite_eq_right (by decide : ¬(5000 ≤ 2048))] at hcond
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp : st.numPages = 8 := by rw [hlay.2.2.2.2.2.2.2.1, hnp8]
  have hord1 : natPagesToOrder ((5000 + 4095) / 4096) = 1 := by decide
  rw [hord1] at hcond
  rcases hcond with hlt | h24 | hall
  · unfold Spec.pageSize at hlt; omega
  · unfold numOrders at h24; omega
  · -- Every `pageFree` page must have order `0`!
    have hfree_ord0 : ∀ i, i < st.pages.length → (st.pages.getD i default).state = pageFree →
        (st.pages.getD i default).sc_or_ord.toNat = 0 := by
      intro i hi hfr
      have ho := ((hbm.1 i hi).2.1 hfr).1
      have hmem : i ∈ st.buddyLists ⟨_, ho⟩ := ((hbm.2.1 ⟨_, ho⟩).2.2.2 i).mpr ⟨hi, hfr, rfl⟩
      cases hk : (st.pages.getD i default).sc_or_ord.toNat with
      | zero => rfl
      | succ k' =>
        have hempty := hall ⟨_, ho⟩ (by
          show 1 ≤ (st.pages.getD i default).sc_or_ord.toNat; omega)
        rw [hempty] at hmem; nomatch hmem
    -- Every non-free-covered page is covered by `xs` (at most 2 pages total!).
    have hsum_xs : (xs.map (fun e => allocPageSpan e.2)).sum ≤ 2 := by
      have haux : ∀ l : List (BitVec 64 × Nat), (∀ e ∈ l, e.2 ≤ 2048) →
          (l.map (fun e => allocPageSpan e.2)).sum = l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e l ih =>
          intro hsm
          have he1 : allocPageSpan e.2 = 1 := by
            unfold allocPageSpan; exact ite_eq_left (hsm e List.mem_cons_self)
          simp only [List.map_cons, List.sum_cons, List.length_cons, he1]
          have := ih (fun e' he' => hsm e' (List.mem_cons_of_mem _ he')); omega
      rw [haux xs hsmall_xs]; exact hlen
    -- Check that some pair `r ∈ {0, 1, 2, 3}` has neither `2*r` nor `2*r+1` covered by `xs`.
    let cov (i : Nat) : Bool := xs.any (fun e => blockCoversPage st.dataBase e i)
    have hcnt := count_range_any_covers st.dataBase 8 xs
    have hex_pair : ∃ r, r < 4 ∧ cov (2 * r) = false ∧ cov (2 * r + 1) = false := by
      by_cases h0 : cov 0 = false ∧ cov 1 = false
      · exact ⟨0, by decide, h0.1, h0.2⟩
      · by_cases h1 : cov 2 = false ∧ cov 3 = false
        · exact ⟨1, by decide, h1.1, h1.2⟩
        · by_cases h2 : cov 4 = false ∧ cov 5 = false
          · exact ⟨2, by decide, h2.1, h2.2⟩
          · by_cases h3 : cov 6 = false ∧ cov 7 = false
            · exact ⟨3, by decide, h3.1, h3.2⟩
            · exfalso
              have hpair : ∀ a b : Nat, ¬(cov a = false ∧ cov b = false) →
                  ([a, b].filter cov).length ≥ 1 := by
                intro a b hnot
                cases ha : cov a <;> cases hb : cov b <;> simp_all
              have hr8 : List.range 8 = [0, 1] ++ [2, 3] ++ [4, 5] ++ [6, 7] := by decide
              have hlen8 : ((List.range 8).filter cov).length ≥ 4 := by
                rw [hr8, List.filter_append, List.filter_append, List.filter_append,
                  List.length_append, List.length_append, List.length_append]
                have p0 := hpair 0 1 h0
                have p1 := hpair 2 3 h1
                have p2 := hpair 4 5 h2
                have p3 := hpair 6 7 h3
                omega
              change ((List.range 8).filter cov).length ≤ _ at hcnt
              omega
    rcases hex_pair with ⟨r, hr4, hcov0, hcov1⟩
    -- Both `2*r` and `2*r + 1` must be covered by order-0 `pageFree` blocks -> direct buddies!
    have his_free0 : ∀ idx, idx < 8 → cov idx = false →
        (st.pages.getD idx default).state = pageFree ∧
        (st.pages.getD idx default).sc_or_ord.toNat = 0 := by
      intro idx hidx hnc
      obtain ⟨j, hj_le, hj_lt, hj_ne, hj_span⟩ := (hwf.2.2.1 idx (by omega)).elim False.elim id
      by_cases hfr : (st.pages.getD j default).state = pageFree
      · have ho0 := hfree_ord0 j hj_lt hfr
        have hsp : blockSpan (st.pages.getD j default) = 1 := by
          unfold blockSpan; rw [ite_eq_left hfr, ho0]; rfl
        rw [hsp] at hj_span
        have hij : idx = j := by omega
        subst hij; exact ⟨hfr, ho0⟩
      · exfalso
        obtain ⟨q, c, hq_live, hcov_q⟩ :=
          nonfree_head_covered_by_live hwf hj_lt hj_le hj_span hj_ne hfr
        rw [hlive_eq] at hq_live
        have ht : cov idx = true := List.any_eq_true.mpr ⟨(q, c), hsup q c hq_live, hcov_q⟩
        rw [hnc] at ht; cases ht
    have ⟨hf0, ho0⟩ := his_free0 (2 * r) (by omega) hcov0
    have ⟨hf1, ho1⟩ := his_free0 (2 * r + 1) (by omega) hcov1
    have hxor : (2 * r) ^^^ (1 <<< 0) = 2 * r + 1 := by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    exact hwf.2.2.2.1 (2 * r) (by omega) hf0 (by rw [ho0]; unfold numOrders; decide)
      (by rw [ho0, hxor]; omega) ⟨by rw [ho0, hxor]; exact hf1, by rw [ho0, hxor]; exact ho1⟩

/-! ## 4. Concrete `Mem 64` Non-Vacuity Proofs (`XPost := False`, `<= std3`) -/

/-- Concrete nonzero-base (`poolBase = 0x10000#64`, `poolCap = 33500`, `8` pages) full mixed
allocator lifecycle (`XPost := fun _ _ _ _ => False`):
1. `c0_heap_init(0x10000, 33500)` -> `h = 0x10000 ≠ 0`
2. `c0_malloc(h, 48)` -> small slab block `(p1, cap1)`
3. `c0_calloc(h, 4, 16)` -> zero-filled small slab block `(p2, cap2)` (`bytes p2 (rep cap2 0)`)
4. `c0_malloc(h, 5000)` -> large 2-page buddy block `(p3, cap3)`
5. `c0_realloc(h, p1, 300)` -> preserves `min cap1 300` prefix bytes verbatim into `(p1', cap1')`
6. Hostile `c0_try_free(h, p2 + 1)` -> rejected (`err1 ≠ freeOk`), heap & blocks untouched!
7. `c0_freezero(h, p2)` + `c0_free(h, p3)` + `c0_free(h, p1')` -> `live = AllocMap.empty`
8. Hostile double `c0_try_free(h, p1')` -> rejected (`err2 ≠ freeOk`)!
9. `AllocHeapInv.destroy` -> recovers full raw `region 0x10000#64 33500`! -/
public theorem nv_alloc_mixed_lifecycle :
    Func.wp c0AllocEnv c0_heap_init.body (0x10000#64, 33500#64, ()) (nvRawMem 0x10000#64)
      (fun (h, ()) m1 =>
        h = 0x10000#64 ∧ h ≠ 0#64 ∧
        Func.wp c0AllocEnv c0_malloc.body (h, 48#64, ()) m1
          (fun (p1, ()) m2 =>
            p1 ≠ 0#64 ∧ p1.toNat % 16 = 0 ∧
            Func.wp c0AllocEnv c0_calloc.body (h, 4#64, 16#64, ()) m2
              (fun (p2, ()) m3 =>
                p2 ≠ 0#64 ∧ p2.toNat % 16 = 0 ∧
                Func.wp c0AllocEnv c0_malloc.body (h, 5000#64, ()) m3
                  (fun (p3, ()) m4 =>
                    p3 ≠ 0#64 ∧ p3.toNat % 16 = 0 ∧
                    Func.wp c0AllocEnv c0_realloc.body (h, p1, 300#64, ()) m4
                      (fun (p1', ()) m5 =>
                        p1' ≠ 0#64 ∧ p1'.toNat % 16 = 0 ∧
                        Func.wp c0AllocEnv c0_try_free.body (h, p2 + 1#64, ()) m5
                          (fun (err1, ()) m6 =>
                            err1 ≠ freeOk ∧
                            Func.wp c0AllocEnv c0_freezero.body (h, p2, ()) m6
                              (fun (rc2, ()) m7 =>
                                rc2 = freeOk ∧
                                Func.wp c0AllocEnv c0_free.body (h, p3, ()) m7
                                  (fun () m8 =>
                                    Func.wp c0AllocEnv c0_free.body (h, p1', ()) m8
                                      (fun () m9 =>
                                        Func.wp c0AllocEnv c0_try_free.body (h, p1', ()) m9
                                          (fun (err2, ()) m10 =>
                                            err2 ≠ freeOk ∧ region 0x10000#64 33500 m10)
                                          (fun _ _ _ _ => False))
                                      (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  have hpad : initPad 0x10000#64 = 0 := by decide
  have hnp8 : calcNumPages 0x10000#64 33500 = 8 := by decide
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  refine c0_heap_init_alloc_sound (R := emp)
    (by rw [hcap33500, sep_emp]; exact nvRawMem_region 0x10000#64) ?_
  intro h m1 hres
  rcases hres with ⟨_, hbad, _⟩ | ⟨hnz, hheq, _, _, _, hm1⟩
  · rw [hcap33500, hpad] at hbad; unfold heapBytes pageStride at hbad
    have : (0x10000#64 : BitVec 64).toNat = 65536 := rfl; omega
  rw [hcap33500] at hm1
  have hh_val : h = 0x10000#64 := by rw [hheq, hpad]; decide
  refine ⟨hh_val, hnz, ?_⟩
  -- Step 1: `c0_malloc(h, 48)` -> `(p1, cap1 = 48)`.
  apply c0_malloc_sound
  refine ⟨0x10000#64, 33500, AllocMap.empty, emp, hm1, ?_⟩
  intro p1 m2 hres1
  rcases hres1 with ⟨_, hoom1, _⟩ |
      ⟨cap1, hp1_ne, hp1_al, _, hcap1_ac, _, _, hp1_fit, _, hm2⟩
  · exfalso
    exact not_mayOom_small_of_fin_live [] (by decide) (fun _ _ h => by simp [AllocMap.empty] at h)
      (by rw [hnp8]; decide) hoom1
  have hcap1_val : cap1 = 48 := hcap1_ac.trans (by decide)
  subst hcap1_val
  let L1 : AllocMap := AllocMap.empty.insert p1 48
  refine ⟨hp1_ne, hp1_al, ?_⟩
  -- Step 2: `c0_calloc(h, 4, 16)` -> `(p2, cap2 = 64)` zeroed!
  apply c0_calloc_sound
  refine ⟨0x10000#64, 33500, L1, region p1 48 ⋆ emp, sep_cast hm2 (by ac_rfl), ?_⟩
  intro p2 m3 hres2
  rcases hres2 with ⟨_, hfail2, _⟩ |
      ⟨cap2, _, hp2_ne, hp2_al, _, hcap2_ac, _, _, hp2_fit, hp2_none, hm3⟩
  · exfalso
    rcases hfail2 with hovf | hoom2
    · have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
      have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
      rw [h4, h16] at hovf; omega
    · exact not_mayOom_small_of_fin_live [(p1, 48)] (by decide)
        (fun q c hq => by
          by_cases hqp : q = p1
          · subst hqp; simp [L1] at hq; subst hq; exact List.mem_cons_self
          · simp [L1, AllocMap.insert_ne _ hqp, AllocMap.empty] at hq)
        (by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, allocPageSpan]
          rw [hnp8]; decide) hoom2
  have hcap2_val : cap2 = 64 := hcap2_ac.trans (by decide)
  subst hcap2_val
  have hp2_ne_p1 : p2 ≠ p1 := fun heq => by
    rw [heq] at hp2_none; simp [L1] at hp2_none
  let L2 : AllocMap := L1.insert p2 64
  refine ⟨hp2_ne, hp2_al, ?_⟩
  -- Step 3: `c0_malloc(h, 5000)` -> `(p3, cap3 = 8192)` large buddy block!
  apply c0_malloc_sound
  refine ⟨0x10000#64, 33500, L2, bytes p2 (List.replicate 64 0) ⋆ region p1 48 ⋆ emp,
    sep_cast hm3 (by ac_rfl), ?_⟩
  intro p3 m4 hres3
  rcases hres3 with ⟨_, hoom3, _⟩ |
      ⟨cap3, hp3_ne, hp3_al, _, hcap3_ac, _, _, _, hp3_none, hm4⟩
  · exfalso
    exact not_mayOom_5000_of_two_small [(p2, 64), (p1, 48)] hnp8 (by simp)
      (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> dsimp only <;> decide)
      (fun q c hq => by
        by_cases h2 : q = p2
        · subst h2; simp [L2] at hq; subst hq; exact List.mem_cons_self
        · dsimp only [L2] at hq
          rw [AllocMap.insert_ne _ h2] at hq
          by_cases h1 : q = p1
          · subst h1; simp [L1] at hq; subst hq; exact List.mem_cons_of_mem _ List.mem_cons_self
          · simp [L1, AllocMap.insert_ne _ h1, AllocMap.empty] at hq)
      hoom3
  have hcap3_val : cap3 = 8192 := hcap3_ac.trans (by decide)
  subst hcap3_val
  have hp3_ne_p2 : p3 ≠ p2 := fun heq => by rw [heq] at hp3_none; simp [L2] at hp3_none
  have hp3_ne_p1 : p3 ≠ p1 := fun heq => by
    rw [heq] at hp3_none; simp [L2, L1, AllocMap.insert_ne _ (Ne.symm hp2_ne_p1)] at hp3_none
  let L3 : AllocMap := L2.insert p3 8192
  refine ⟨hp3_ne, hp3_al, ?_⟩
  -- Step 4: `c0_realloc(h, p1, 300)` -> `(p1', cap1')` preserving prefix bytes!
  have hm4_r : (region p1 48 ⋆
      (AllocHeapInv h 0x10000#64 33500 L3 ⋆ region p3 8192 ⋆
        bytes p2 (List.replicate 64 0) ⋆ emp)) m4 := sep_cast hm4 (by ac_rfl)
  have hm4_bs :
      ((fun m => ∃ bs, bs.length = 48 ∧ bytes p1 bs m) ⋆
        (AllocHeapInv h 0x10000#64 33500 L3 ⋆ region p3 8192 ⋆
          bytes p2 (List.replicate 64 0) ⋆ emp)) m4 :=
    sep_mono (fun _ ⟨bs, hl, hf⟩ => ⟨bs, hl, hf.symm⟩) hm4_r
  rcases sep_ex_l.mp hm4_bs with ⟨bs1, hm4_b0⟩
  rcases sep_pure_l.mp hm4_b0 with ⟨hbs1_len, hm4_b⟩
  apply c0_realloc_sound
  dsimp only [c0ReallocSpec]; rw [ite_eq_right hp1_ne]
  refine ⟨0x10000#64, 33500, L3, region p3 8192 ⋆ bytes p2 (List.replicate 64 0) ⋆ emp,
    48, bs1,
    by simp [L3, L2, L1, AllocMap.insert_ne _ (Ne.symm hp3_ne_p1),
        AllocMap.insert_ne _ (Ne.symm hp2_ne_p1)],
    hbs1_len, sep_cast hm4_b (by ac_rfl), ?_⟩
  rw [ite_eq_right (by decide : (300#64 : BitVec 64) ≠ 0#64)]
  intro p1' m5 hres4
  rcases hres4 with ⟨_, hoom4, _⟩ |
      ⟨cap1', bs1', hp1'_ne, hp1'_al, _, _, _, _, _, hp1'_none, hbs1'_len, _, hm5⟩
  · exfalso
    exact not_mayOom_small_of_fin_live [(p3, 8192), (p2, 64), (p1, 48)] (by decide)
      (fun q c hq => by
        by_cases h3 : q = p3
        · subst h3; simp [L3] at hq; subst hq; exact List.mem_cons_self
        · dsimp only [L3] at hq
          rw [AllocMap.insert_ne _ h3] at hq
          by_cases h2 : q = p2
          · subst h2; simp [L2] at hq; subst hq; exact List.mem_cons_of_mem _ List.mem_cons_self
          · dsimp only [L2] at hq
            rw [AllocMap.insert_ne _ h2] at hq
            by_cases h1 : q = p1
            · subst h1; simp [L1] at hq; subst hq
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · simp [L1, AllocMap.insert_ne _ h1, AllocMap.empty] at hq)
      (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, allocPageSpan]
        rw [hnp8]; decide) hoom4
  let L4 : AllocMap := (L3.erase p1).insert p1' cap1'
  have hp1'_ne_p3 : p1' ≠ p3 := fun heq => by
    rw [heq, AllocMap.erase_ne _ hp3_ne_p1] at hp1'_none; simp [L3] at hp1'_none
  have hp1'_ne_p2 : p1' ≠ p2 := fun heq => by
    rw [heq, AllocMap.erase_ne _ hp2_ne_p1] at hp1'_none
    simp [L3, L2, AllocMap.insert_ne _ (Ne.symm hp3_ne_p2)] at hp1'_none
  refine ⟨hp1'_ne, hp1'_al, ?_⟩
  -- Step 5: Hostile `c0_try_free(h, p2 + 1)` -> rejected (`err1 ≠ freeOk`)!
  have hp2_p1_toNat : (p2 + 1#64).toNat = p2.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hp2_p1_nz : p2 + 1#64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hp2_p1_toNat] at this; simp at this
  have hhostile_none : L4 (p2 + 1#64) = none := by
    have hne_al : ∀ (q : BitVec 64), q.toNat % 16 = 0 → p2 + 1#64 ≠ q := fun q hq heq => by
      have := congrArg BitVec.toNat heq; rw [hp2_p1_toNat] at this; omega
    simp only [L4, AllocMap.insert_ne _ (hne_al p1' hp1'_al),
      AllocMap.erase_ne _ (hne_al p1 hp1_al), L3, AllocMap.insert_ne _ (hne_al p3 hp3_al),
      L2, AllocMap.insert_ne _ (hne_al p2 hp2_al), L1, AllocMap.insert_ne _ (hne_al p1 hp1_al),
      AllocMap.empty]
  apply c0_try_free_sound
  refine ⟨0x10000#64, 33500, L4,
    bytes p1' bs1' ⋆ region p3 8192 ⋆ bytes p2 (List.replicate 64 0) ⋆ emp, ?_⟩
  rw [ite_eq_right hp2_p1_nz, hhostile_none]
  refine ⟨sep_cast hm5 (by ac_rfl), fun err1 m6 herr1 hm6 => ⟨herr1, ?_⟩⟩
  -- Step 6: `c0_freezero(h, p2)` -> `rc2 = freeOk`!
  have hL4_p2 : L4 p2 = some 64 := by
    simp only [L4, AllocMap.insert_ne _ (Ne.symm hp1'_ne_p2), AllocMap.erase_ne _ hp2_ne_p1,
      L3, AllocMap.insert_ne _ (Ne.symm hp3_ne_p2), L2, AllocMap.insert_self]
  have hm6_reg2 :
      (AllocHeapInv h 0x10000#64 33500 L4 ⋆ region p2 64 ⋆
        (bytes p1' bs1' ⋆ region p3 8192 ⋆ emp)) m6 := by
    have h1 : (bytes p2 (List.replicate 64 0) ⋆
        (AllocHeapInv h 0x10000#64 33500 L4 ⋆ bytes p1' bs1' ⋆ region p3 8192 ⋆ emp)) m6 :=
      sep_cast hm6 (by ac_rfl)
    have h2 : (region p2 64 ⋆
        (AllocHeapInv h 0x10000#64 33500 L4 ⋆ bytes p1' bs1' ⋆ region p3 8192 ⋆ emp)) m6 :=
      sep_mono (fun _ hx => by
        have hr := bytes_to_region hx; rwa [List.length_replicate] at hr) h1
    exact sep_cast h2 (by ac_rfl)
  apply c0_freezero_sound
  refine ⟨0x10000#64, 33500, L4, bytes p1' bs1' ⋆ region p3 8192 ⋆ emp, ?_⟩
  rw [ite_eq_right hp2_ne, hL4_p2]
  refine ⟨hm6_reg2, fun m7 hm7 => ⟨rfl, ?_⟩⟩
  -- Step 7: `c0_free(h, p3)`!
  let L5 : AllocMap := L4.erase p2
  have hL5_p3 : L5 p3 = some 8192 := by
    simp only [L5, AllocMap.erase_ne _ hp3_ne_p2, L4, AllocMap.insert_ne _ (Ne.symm hp1'_ne_p3),
      AllocMap.erase_ne _ hp3_ne_p1, L3, AllocMap.insert_self]
  apply c0_free_sound
  refine ⟨0x10000#64, 33500, L5, bytes p1' bs1' ⋆ emp, ?_⟩
  rw [ite_eq_right hp3_ne]
  refine ⟨8192, hL5_p3, sep_cast hm7 (by ac_rfl), fun m8 hm8 => ?_⟩
  -- Step 8: `c0_free(h, p1')`!
  let L6 : AllocMap := L5.erase p3
  have hL6_p1' : L6 p1' = some cap1' := by
    simp only [L6, AllocMap.erase_ne _ hp1'_ne_p3, L5, AllocMap.erase_ne _ hp1'_ne_p2,
      L4, AllocMap.insert_self]
  have hm8_reg1' : (AllocHeapInv h 0x10000#64 33500 L6 ⋆ region p1' cap1' ⋆ emp) m8 := by
    have h1 : (bytes p1' bs1' ⋆ (AllocHeapInv h 0x10000#64 33500 L6 ⋆ emp)) m8 :=
      sep_cast hm8 (by ac_rfl)
    have h2 : (region p1' cap1' ⋆ (AllocHeapInv h 0x10000#64 33500 L6 ⋆ emp)) m8 :=
      sep_mono (fun _ hx => by rw [← hbs1'_len]; exact bytes_to_region hx) h1
    exact sep_cast h2 (by ac_rfl)
  apply c0_free_sound
  refine ⟨0x10000#64, 33500, L6, emp, ?_⟩
  rw [ite_eq_right hp1'_ne]
  refine ⟨cap1', hL6_p1', hm8_reg1', fun m9 hm9 => ?_⟩
  -- Step 9: Prove `L6.erase p1' = AllocMap.empty`, reject hostile double free, and destroy!
  have hL_empty : L6.erase p1' = AllocMap.empty := by
    funext q
    by_cases h1' : q = p1'
    · subst h1'; simp [AllocMap.empty]
    · rw [AllocMap.erase_ne _ h1']
      by_cases h3 : q = p3
      · subst h3; simp [L6, AllocMap.empty]
      · simp only [L6, AllocMap.erase_ne _ h3]
        by_cases h2 : q = p2
        · subst h2; simp [L5, AllocMap.empty]
        · simp only [L5, AllocMap.erase_ne _ h2, L4, AllocMap.insert_ne _ h1']
          by_cases h1 : q = p1
          · subst h1; simp [AllocMap.empty]
          · simp [AllocMap.erase_ne _ h1, L3, AllocMap.insert_ne _ h3,
              L2, AllocMap.insert_ne _ h2, L1, AllocMap.insert_ne _ h1, AllocMap.empty]
  rw [hL_empty] at hm9
  apply c0_try_free_sound
  refine ⟨0x10000#64, 33500, AllocMap.empty, emp, ?_⟩
  rw [ite_eq_right hp1'_ne, show AllocMap.empty p1' = none from rfl]
  refine ⟨hm9, fun err2 m10 herr2 hm10 => ⟨herr2, ?_⟩⟩
  rw [sep_emp] at hm10
  exact AllocHeapInv.destroy hm10

/-- Concrete base-0 (`poolBase = 0#64`, `poolCap = 33500`, `8` pages) `FastInterp` safety
non-vacuity (`XPost := fun _ _ _ _ => False`):
`c0_heap_init(0, 33500)` returns `h = 16#64 ≠ 0` (`h % 16 = 0`), `c0_malloc(h, 32)` returns
`p1 ≠ 0` (`p1 % 16 = 0`), `c0_realloc(h, p1, 96)` returns `p2 ≠ 0` (`p2 % 16 = 0`),
`c0_freezero(h, p2)` returns `freeOk`, and `AllocHeapInv.destroy` recovers raw `region 0#64 33500`!
-/
public theorem nv_alloc_base0_safety :
    Func.wp c0AllocEnv c0_heap_init.body (0#64, 33500#64, ()) (nvRawMem 0#64)
      (fun (h, ()) m1 =>
        h = 16#64 ∧ h ≠ 0#64 ∧ h.toNat % 16 = 0 ∧
        Func.wp c0AllocEnv c0_malloc.body (h, 32#64, ()) m1
          (fun (p1, ()) m2 =>
            p1 ≠ 0#64 ∧ p1.toNat % 16 = 0 ∧
            Func.wp c0AllocEnv c0_realloc.body (h, p1, 96#64, ()) m2
              (fun (p2, ()) m3 =>
                p2 ≠ 0#64 ∧ p2.toNat % 16 = 0 ∧
                Func.wp c0AllocEnv c0_freezero.body (h, p2, ()) m3
                  (fun (rc, ()) m4 => rc = freeOk ∧ region 0#64 33500 m4)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  have hpad : initPad 0#64 = 16 := by decide
  have hnp8 : calcNumPages 0#64 33500 = 8 := by decide
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  refine c0_heap_init_alloc_sound (R := emp)
    (by rw [hcap33500, sep_emp]; exact nvRawMem_region 0#64) ?_
  intro h m1 hres
  rcases hres with ⟨_, hbad, _⟩ | ⟨hnz, hheq, hal, _, _, hm1⟩
  · rw [hcap33500, hpad] at hbad; unfold heapBytes pageStride at hbad
    have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
  rw [hcap33500] at hm1
  have hh_val : h = 16#64 := by rw [hheq, hpad]; decide
  refine ⟨hh_val, hnz, hal, ?_⟩
  apply c0_malloc_sound
  refine ⟨0#64, 33500, AllocMap.empty, emp, hm1, ?_⟩
  intro p1 m2 hres1
  rcases hres1 with ⟨_, hoom1, _⟩ | ⟨cap1, hp1_ne, hp1_al, _, hcap1_ac, _, _, _, _, hm2⟩
  · exfalso
    exact not_mayOom_small_of_fin_live [] (by decide) (fun _ _ h => by simp [AllocMap.empty] at h)
      (by rw [hnp8]; decide) hoom1
  have hcap1_val : cap1 = 32 := hcap1_ac.trans (by decide)
  subst hcap1_val
  let L1 : AllocMap := AllocMap.empty.insert p1 32
  refine ⟨hp1_ne, hp1_al, ?_⟩
  have hm2_r : (region p1 32 ⋆ (AllocHeapInv h 0#64 33500 L1 ⋆ emp)) m2 :=
    sep_cast hm2 (by ac_rfl)
  have hm2_bs :
      ((fun m => ∃ bs, bs.length = 32 ∧ bytes p1 bs m) ⋆
        (AllocHeapInv h 0#64 33500 L1 ⋆ emp)) m2 :=
    sep_mono (fun _ ⟨bs, hl, hf⟩ => ⟨bs, hl, hf.symm⟩) hm2_r
  rcases sep_ex_l.mp hm2_bs with ⟨bs1, hm2_b0⟩
  rcases sep_pure_l.mp hm2_b0 with ⟨hbs1_len, hm2_b⟩
  apply c0_realloc_sound
  dsimp only [c0ReallocSpec]; rw [ite_eq_right hp1_ne]
  refine ⟨0#64, 33500, L1, emp, 32, bs1, by simp [L1], hbs1_len, sep_cast hm2_b (by ac_rfl), ?_⟩
  rw [ite_eq_right (by decide : (96#64 : BitVec 64) ≠ 0#64)]
  intro p2 m3 hres2
  rcases hres2 with ⟨_, hoom2, _⟩ |
      ⟨cap2, bs2, hp2_ne, hp2_al, _, _, _, _, _, _, hbs2_len, _, hm3⟩
  · exfalso
    exact not_mayOom_small_of_fin_live [(p1, 32)] (by decide)
      (fun q c hq => by
        by_cases h1 : q = p1
        · subst h1; simp [L1] at hq; subst hq; exact List.mem_cons_self
        · simp [L1, AllocMap.insert_ne _ h1, AllocMap.empty] at hq)
      (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, allocPageSpan]
        rw [hnp8]; decide) hoom2
  have hL1_erase : L1.erase p1 = AllocMap.empty := by
    funext q; by_cases h1 : q = p1
    · subst h1; simp [AllocMap.empty]
    · simp [L1, AllocMap.erase_ne _ h1, AllocMap.insert_ne _ h1, AllocMap.empty]
  rw [hL1_erase] at hm3
  let L2 : AllocMap := AllocMap.empty.insert p2 cap2
  have hm3_reg2 : (AllocHeapInv h 0#64 33500 L2 ⋆ region p2 cap2 ⋆ emp) m3 := by
    have h1 : (bytes p2 bs2 ⋆ (AllocHeapInv h 0#64 33500 L2 ⋆ emp)) m3 := sep_cast hm3 (by ac_rfl)
    have h2 : (region p2 cap2 ⋆ (AllocHeapInv h 0#64 33500 L2 ⋆ emp)) m3 :=
      sep_mono (fun _ hx => by rw [← hbs2_len]; exact bytes_to_region hx) h1
    exact sep_cast h2 (by ac_rfl)
  refine ⟨hp2_ne, hp2_al, ?_⟩
  apply c0_freezero_sound
  refine ⟨0#64, 33500, L2, emp, ?_⟩
  rw [ite_eq_right hp2_ne, show L2 p2 = some cap2 by simp [L2]]
  refine ⟨hm3_reg2, fun m4 hm4 => ⟨rfl, ?_⟩⟩
  have hL2_erase : L2.erase p2 = AllocMap.empty := by
    funext q; by_cases h2 : q = p2
    · subst h2; simp [AllocMap.empty]
    · simp [L2, AllocMap.erase_ne _ h2, AllocMap.insert_ne _ h2, AllocMap.empty]
  rw [hL2_erase, sep_emp] at hm4
  exact AllocHeapInv.destroy hm4

/-! ## 5. Strict `<= std3` Axiom Guards -/

#assert_std3 c0SlabCert
#assert_std3 c0AllocCert
#assert_std3 c0AllocMod_moduleOk
#assert_std3 c0AllocMod_fn_sound
#assert_std3 c0_heap_init_sound
#assert_std3 c0_heap_init_alloc_sound
#assert_std3 c0_slab_alloc_sound
#assert_std3 c0_slab_free_sound
#assert_std3 c0_malloc_sound
#assert_std3 c0_try_free_sound
#assert_std3 c0_free_sound
#assert_std3 c0_malloc_usable_size_sound
#assert_std3 c0_calloc_sound
#assert_std3 c0_freezero_sound
#assert_std3 c0_realloc_sound
#assert_std3 AllocHeapInv.destroy
#assert_std3 nv_alloc_mixed_lifecycle
#assert_std3 nv_alloc_base0_safety

end LeanQbe.T.Std.Alloc.Proofs.AllocCert
