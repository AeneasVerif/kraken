/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
public import LeanQbe.T.Std.Alloc.Proofs.AllocCert
import LeanQbe.T.Std.Alloc.Growable.Proofs.c0_mheap_init
import LeanQbe.T.Std.Alloc.Growable.Proofs.c0_mheap_add_region
import LeanQbe.T.Std.Alloc.Growable.Proofs.c0_mheap_find_region
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapOpsProofs
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Closed Growable Multi-Region Allocator Certificate (`Growable/Proofs/Cert.lean`)

Assembles the closed whole-module certificate for `c0MultiHeapMod` (`35` acyclic C0 functions:
`27` `C0Alloc` slab+buddy + `8` `C0MultiHeap` multi-region allocator primitives, `0` externs,
`0` exits, `XPost := fun _ _ _ _ => False`, `<= std3`):
- `c0MheapSegCert`, `c0MultiHeapCert`
- `c0MultiHeapEnv`, `c0MultiHeapEnv_sat`, `c0MultiHeapMod_allFns_wf`, `c0MultiHeapMod_moduleOk`,
  `c0MultiHeapMod_fn_sound`
- Closed `<fn>_sound` theorems for all `8` `c0_mheap_*` functions
- `MultiHeapInv.destroy_of_empty`: recovers raw `mheapSlot mh ⋆ regionsRawMem regs` whenever
  `live = AllocMap.empty`
- Concrete `Mem 64` non-vacuity (`XPost := False`, `<= std3`):
  1. `nv_mheap_multi_region_growth`: init -> add region 0 -> alloc -> add region 1 -> realloc ->
     usable_size -> free -> hostile double-free rejection -> destroy
  2. `nv_mheap_base0_safety`: add region 0 at `base = 0#64` (`h = 16#64 ≠ 0`) -> alloc -> free ->
     destroy
- `#assert_std3` guards on every exported certificate, soundness theorem, and non-vacuity proof.

Note: LP64 byte-faithful `lean.h` (v4.37.0) `lean_object` RC runtime certification over
`C0MultiHeap` lives in `LeanQbe/T/Examples/LeanKernel/Runtime/Cert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Growable.Proofs.Cert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Proofs.AllocCert
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap

/-! ## 1. Segment Certificates & Closed 35-Fn `ModuleOk` -/

public section

/-- Segment certificate for the `8` `C0MultiHeap` functions over `Spec.Slab.allocSpecs`. -/
theorem c0MheapSegCert : SegCert Spec.Slab.allocSpecs c0_mheap_fns mheapSpecs := by
  intro Γ hAlloc hOwn
  have hHeapInit := has_c0_heap_init hAlloc.left
  have hMalloc := has_c0_malloc hAlloc.right
  have hTryFree := has_c0_try_free hAlloc.right
  have hFree := has_c0_free hAlloc.right
  have hUsable := has_c0_malloc_usable_size hAlloc.right
  have hCopy := has_c0_copy_bytes hAlloc.right
  have hRealloc := has_c0_realloc hAlloc.right
  have hFind := has_c0_mheap_find_region hOwn
  have hMheapMalloc := has_c0_mheap_malloc hOwn
  have hMheapTryFree := has_c0_mheap_try_free hOwn
  have hMheapFree := has_c0_mheap_free hOwn
  dsimp only [TableImpl, c0_mheap_fns, mheapSpecs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_mheap_init_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_mheap_add_region_wp Γ hHeapInit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_mheap_find_region_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_mheap_malloc_wp Γ hMalloc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_mheap_try_free_wp Γ hFind hTryFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_mheap_free_wp Γ hMheapTryFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_mheap_usable_size_wp Γ hFind hUsable⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_mheap_realloc_wp Γ hFind hMheapMalloc hMheapFree hUsable
      hRealloc hCopy hFree⟩

/-- Closed segment certificate for `c0MultiHeapMod` (`35` functions, `deps = []`). -/
theorem c0MultiHeapCert : SegCert [] c0MultiHeapMod.fns multiHeapSpecs := by
  intro Γ _hDeps hOwn
  rw [c0MultiHeapMod_fns, multiHeapSpecs]
  exact TableImpl.append_sigs
    (c0AllocCert Γ (Env.Sat.nil Γ) hOwn.left)
    Spec.Slab.allocSpecs_sigs
    (c0MheapSegCert Γ hOwn.left hOwn.right)

/-- Canonical closed specification environment for `c0MultiHeapMod` (`35` functions). -/
abbrev c0MultiHeapEnv : Env := Env.ofTable multiHeapSpecs

/-- `c0MultiHeapEnv` satisfies every row of `multiHeapSpecs`. -/
theorem c0MultiHeapEnv_sat : c0MultiHeapEnv.Sat multiHeapSpecs :=
  Env.Sat.ofTable_self multiHeapSpecs_nodup

/-- Every function in `c0MultiHeapMod` is well-formed. -/
theorem c0MultiHeapMod_allFns_wf : AllFns Fn.Wf c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]
  refine AllFns.append c0AllocMod_allFns_wf ?_
  have hmem : ∀ f ∈ c0_mheap_fns, f.Wf := fun f hf =>
    c0MultiHeapMod_wf f (by rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf)
  dsimp only [AllFns, c0_mheap_fns] at hmem ⊢
  exact ⟨hmem _ List.mem_cons_self,
    hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))),
    hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))),
    hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))),
    hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))),
    hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))),
    trivial⟩

/-- Table implementation witness for `c0MultiHeapMod` under `c0MultiHeapEnv`. -/
theorem c0MultiHeapMod_tableImpl : TableImpl c0MultiHeapEnv c0MultiHeapMod.fns multiHeapSpecs :=
  c0MultiHeapCert c0MultiHeapEnv (Env.Sat.nil c0MultiHeapEnv) c0MultiHeapEnv_sat

/-- Whole-module soundness proof for `c0MultiHeapMod` (`35` fns) under `c0MultiHeapEnv`. -/
theorem c0MultiHeapMod_moduleOk : ModuleOk c0MultiHeapEnv c0MultiHeapMod :=
  ModuleOk.ofCanonicalSigs c0MultiHeapMod_checkAcyclic c0MultiHeapMod_allFns_wf multiHeapSpecs_sigs
    (fun Γ hOwn => c0MultiHeapCert Γ (Env.Sat.nil Γ) hOwn)

/-- Per-function soundness lookup for any function in `c0MultiHeapMod` under `c0MultiHeapEnv`. -/
theorem c0MultiHeapMod_fn_sound {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp c0MultiHeapEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic c0MultiHeapMod_checkAcyclic)
    c0MultiHeapMod_tableImpl fn hfn xs m Q X hspec

end

/-! ## 2. Closed Public API Soundness Theorems -/

private theorem c0MultiHeapEnv_mheap_sat : c0MultiHeapEnv.Sat mheapSpecs :=
  c0MultiHeapEnv_sat.right

private theorem mem_mheap_mod {f : Fn} (h : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]
  exact List.mem_append_right _ h

public section

theorem c0_mheap_init_sound :
    ∀ xs m Q X, c0MheapInitSpec xs m Q X → Func.wp c0MultiHeapEnv c0_mheap_init.body xs m Q X :=
  fun xs m Q X h =>
    c0MultiHeapMod_fn_sound (fn := c0_mheap_init)
      (mem_mheap_mod List.mem_cons_self)
      (has_c0_mheap_init c0MultiHeapEnv_mheap_sat xs m Q X h)

theorem c0_mheap_add_region_sound :
    ∀ xs m Q X, c0MheapAddRegionSpec xs m Q X →
      Func.wp c0MultiHeapEnv c0_mheap_add_region.body xs m Q X :=
  fun xs m Q X h =>
    c0MultiHeapMod_fn_sound (fn := c0_mheap_add_region)
      (mem_mheap_mod (List.mem_cons_of_mem _ List.mem_cons_self))
      (has_c0_mheap_add_region c0MultiHeapEnv_mheap_sat xs m Q X h)

theorem c0_mheap_find_region_sound :
    ∀ xs m Q X, c0MheapFindRegionSpec xs m Q X →
      Func.wp c0MultiHeapEnv c0_mheap_find_region.body xs m Q X :=
  fun xs m Q X h =>
    c0MultiHeapMod_fn_sound (fn := c0_mheap_find_region)
      (mem_mheap_mod (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (has_c0_mheap_find_region c0MultiHeapEnv_mheap_sat xs m Q X h)

theorem c0_mheap_malloc_sound :
    ∀ xs m Q X, c0MheapMallocSpec xs m Q X →
      Func.wp c0MultiHeapEnv c0_mheap_malloc.body xs m Q X :=
  fun xs m Q X h =>
    c0MultiHeapMod_fn_sound (fn := c0_mheap_malloc)
      (mem_mheap_mod (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      (has_c0_mheap_malloc c0MultiHeapEnv_mheap_sat xs m Q X h)

theorem c0_mheap_try_free_sound :
    ∀ xs m Q X, c0MheapTryFreeSpec xs m Q X →
      Func.wp c0MultiHeapEnv c0_mheap_try_free.body xs m Q X :=
  fun xs m Q X h =>
    c0MultiHeapMod_fn_sound (fn := c0_mheap_try_free)
      (mem_mheap_mod (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      (has_c0_mheap_try_free c0MultiHeapEnv_mheap_sat xs m Q X h)

theorem c0_mheap_free_sound :
    ∀ xs m Q X, c0MheapFreeSpec xs m Q X →
      Func.wp c0MultiHeapEnv c0_mheap_free.body xs m Q X :=
  fun xs m Q X h =>
    c0MultiHeapMod_fn_sound (fn := c0_mheap_free)
      (mem_mheap_mod (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))
      (has_c0_mheap_free c0MultiHeapEnv_mheap_sat xs m Q X h)

theorem c0_mheap_usable_size_sound :
    ∀ xs m Q X, c0MheapUsableSizeSpec xs m Q X →
      Func.wp c0MultiHeapEnv c0_mheap_usable_size.body xs m Q X :=
  fun xs m Q X h =>
    c0MultiHeapMod_fn_sound (fn := c0_mheap_usable_size)
      (mem_mheap_mod (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      (has_c0_mheap_usable_size c0MultiHeapEnv_mheap_sat xs m Q X h)

theorem c0_mheap_realloc_sound :
    ∀ xs m Q X, c0MheapReallocSpec xs m Q X →
      Func.wp c0MultiHeapEnv c0_mheap_realloc.body xs m Q X :=
  fun xs m Q X h =>
    c0MultiHeapMod_fn_sound (fn := c0_mheap_realloc)
      (mem_mheap_mod (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))))))
      (has_c0_mheap_realloc c0MultiHeapEnv_mheap_sat xs m Q X h)

/-- When `multiLive regs = AllocMap.empty`, every individual region is empty. -/
theorem multiLive_eq_empty_imp :
    ∀ {regs : List RegionEntry}, multiLive regs = AllocMap.empty →
      ∀ r ∈ regs, r.live = AllocMap.empty
  | [], _, _, h => nomatch h
  | r :: rs, h, x, hx => by
      have hr : r.live = AllocMap.empty := by
        funext p
        have hp := congrFun h p
        dsimp only [multiLive, AllocMap.empty] at hp ⊢
        cases hlp : r.live p with
        | none => rfl
        | some c => rw [hlp] at hp; nomatch hp
      have hrs : multiLive rs = AllocMap.empty := by
        funext p
        have hp := congrFun h p
        dsimp only [multiLive, AllocMap.empty] at hp ⊢
        rw [hr] at hp; exact hp
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hr
      · exact multiLive_eq_empty_imp hrs x hmem

/-- Teardown corollary: any empty `MultiHeapInv mh regs AllocMap.empty` collapses back to raw
`mheapSlot mh ⋆ regionsRawMem regs` (no side condition required!). -/
theorem MultiHeapInv.destroy_of_empty {mh : BitVec 64} {regs : List RegionEntry} {m : Mem 64}
    (hm : MultiHeapInv mh regs AllocMap.empty m) :
    (mheapSlot mh ⋆ regionsRawMem regs) m := by
  have hempty : ∀ r ∈ regs, r.live = AllocMap.empty := by
    rcases hm with ⟨_, _, _, hml, _⟩
    exact multiLive_eq_empty_imp hml
  exact MultiHeapInv.destroy hempty hm

end

/-! ## 3. Non-OOM on Empty Region & Raw Memory Setup Helpers -/

/-- Any non-degenerate empty `C0Heap` region (`0 < calcNumPages base cap`) cannot OOM on small
allocations (`sz ≤ 2048`). -/
private theorem not_mayOom_small_of_empty {h poolBase : BitVec 64} {poolCap sz : Nat}
    (hsz : sz ≤ 2048) (hnp_pos : 0 < calcNumPages poolBase poolCap) :
    ¬MayOom h poolBase poolCap AllocMap.empty sz := by
  rintro ⟨st, hawf, hlive_eq, hcond⟩
  rw [ite_eq_left hsz] at hcond
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp : st.numPages = calcNumPages poolBase poolCap := hlay.2.2.2.2.2.2.2.1
  obtain ⟨j, _, hj_lt, hj_ne, _⟩ := (hwf.2.2.1 0 (by omega)).elim False.elim id
  have hst_le : (st.pages.getD j default).state.toNat ≤ 3 := (hbm.1 j hj_lt).1
  have hcases : (st.pages.getD j default).state = pageInterior ∨
      (st.pages.getD j default).state = pageFree ∨
      (st.pages.getD j default).state = pageLarge ∨
      (st.pages.getD j default).state = pageSlab := by
    unfold pageInterior pageFree pageLarge pageSlab
    have hc : (st.pages.getD j default).state.toNat = 0 ∨
        (st.pages.getD j default).state.toNat = 1 ∨
        (st.pages.getD j default).state.toNat = 2 ∨
        (st.pages.getD j default).state.toNat = 3 := by omega
    rcases hc with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases hcases with hint | hfr | hlg | hsl
  · exact hj_ne hint
  · have hpos : 0 < 1 <<< (st.pages.getD j default).sc_or_ord.toNat := by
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
      exact haux st.pages j hj_lt hfr
    have := hwf.2.2.2.2; omega
  · have hpa := layoutWf_pageAddr_toNat hlay (by omega : j ≤ st.numPages)
    have hde := layoutWf_dataEnd_toNat hlay
    have hlive_j : st.liveAt (st.pageAddr j) =
        some ((st.pages.getD j default).run_pages.toNat * Spec.pageSize) := by
      unfold HeapState.liveAt
      rw [ite_eq_left (by rw [hpa, hde]; unfold Spec.pageSize; omega)]; dsimp only
      have hoff : (st.pageAddr j).toNat - st.dataBase.toNat = j * 4096 := by
        rw [hpa]; unfold Spec.pageSize; omega
      have hidx : ((st.pageAddr j).toNat - st.dataBase.toNat) >>> pageShift = j := by
        rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
      have hpo : ((st.pageAddr j).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
        rw [hoff]; unfold pageMask
        have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [hidx, hpo, List.getElem?_eq_getElem hj_lt, ← getD_eq_getElem_pm st.pages hj_lt]
      dsimp only; rw [ite_eq_left ⟨hlg, rfl⟩]
    rw [hlive_eq] at hlive_j; simp [AllocMap.empty] at hlive_j
  · rcases (hbm.1 j hj_lt).2.2.2 hsl with ⟨hsc, _, ⟨s, hs_lt, hs_f⟩, _⟩
    let sc := (st.pages.getD j default).sc_or_ord.toNat
    let q := st.pageAddr j + BitVec.ofNat 64 (s * slabStride sc)
    have hlive_q : st.liveAt q = some (slabStride sc) := by
      rw [liveAt_at_slabSlot hlay (by omega) hsc hs_lt hsl rfl]
      unfold C0PageMeta.isSlotFree; rw [hs_f]; rfl
    rw [hlive_eq] at hlive_q; simp [AllocMap.empty] at hlive_q

private theorem region_to_array64 :
    ∀ (n : Nat) (p : BitVec 64), 8 * n ≤ 2 ^ 64 →
      ∀ m, region p (8 * n) m → ∃ xs : List (BitVec 64), xs.length = n ∧ array64 p xs m
  | 0, _, _, _, hm => by rw [region_zero] at hm; exact ⟨[], rfl, hm⟩
  | n + 1, p, hfit, m, hm => by
      have hsplit : region p (8 * (n + 1)) = (region p 8 ⋆ region (p + 8#64) (8 * n)) :=
        (region_merge_eq (by omega) hfit).symm
      rw [hsplit] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
      obtain ⟨w, hw⟩ := region_to_cell_bits (b := 8) hm1
      obtain ⟨xs, hlen, hxs⟩ := region_to_array64 n (p + 8#64) (by omega) m2 hm2
      exact ⟨w :: xs, by simp [hlen], sep_iff.mpr ⟨m1, m2, hu, hd, hw, hxs⟩⟩

private theorem region_to_mheapSlot (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  have h1 : region mh 1552 = (region mh 8 ⋆ region (mh + 8#64) 1544) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h2 : region (mh + 8#64) 1544 =
      (region (mh + 8#64) 8 ⋆ region (mh + 8#64 + 8#64) 1536) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h3 : region (mh + 16#64) 1536 =
      (region (mh + 16#64) 512 ⋆ region (mh + 16#64 + 512#64) 1024) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h4 : region (mh + 528#64) 1024 =
      (region (mh + 528#64) 512 ⋆ region (mh + 528#64 + 512#64) 512) :=
    (region_merge_eq (by decide) (by decide)).symm
  have ha1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, ha1, h3, ha2, h4, ha3] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (mh + 16#64) (by decide) m3 hm3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (mh + 528#64) (by decide) m4 hm4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (mh + 1040#64) (by decide) m5 hm5
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hact,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  exact sep_cast hall (by ac_rfl)

private def nvSlabMem (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At 0#64

private theorem nvSlabMem_region (len : Nat) : region 0#64 len (nvSlabMem len) :=
  ⟨List.replicate len 0, List.length_replicate, rfl⟩

private theorem region_split_at {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  (region_merge_eq rfl hfit).symm

/-! ## 4. Concrete `Mem 64` Non-Vacuity Proofs (`XPost := False`, `<= std3`) -/

public section

/-- Concrete multi-region growth non-vacuity (`XPost := False`, `<= std3`):
Starting from a concrete raw `196608`-byte memory slab (`[0, 0x30000)`):
1. `c0_mheap_init(0x0800)` -> empty multi-heap
2. `c0_mheap_add_region(0x0800, 0x10000, 33500)` -> region 0 registered (`ok = 1`)
3. `c0_mheap_malloc(0x0800, 48)` -> `p1 ≠ 0`, `p1 % 16 = 0` (`cap1 = 48`)
4. `c0_mheap_add_region(0x0800, 0x20000, 33500)` -> disjoint region 1 added (`ok = 1`)
5. `c0_mheap_realloc(0x0800, p1, 256)` -> `p2 ≠ 0`, `p2 % 16 = 0` (guaranteed non-OOM via region 1!)
6. `c0_mheap_usable_size(0x0800, p2)` -> returns exact `cap2`
7. `c0_mheap_try_free(0x0800, p2)` -> `rc = freeOk`, `live = AllocMap.empty`
8. Hostile double `c0_mheap_try_free(0x0800, p2)` -> rejected (`err ≠ freeOk`)
9. `MultiHeapInv.destroy_of_empty` -> recovers `mheapSlot 0x0800` + both raw regions! -/
theorem nv_mheap_multi_region_growth :
    ∃ m0 : Mem 64,
      Func.wp c0MultiHeapEnv c0_mheap_init.body (0x0800#64, ()) m0
        (fun () m1 =>
          Func.wp c0MultiHeapEnv c0_mheap_add_region.body
            (0x0800#64, 0x10000#64, 33500#64, ()) m1
            (fun (ok1, ()) m2 =>
              ok1 = 1#64 ∧
              Func.wp c0MultiHeapEnv c0_mheap_malloc.body (0x0800#64, 48#64, ()) m2
                (fun (p1, ()) m3 =>
                  p1 ≠ 0#64 ∧ p1.toNat % 16 = 0 ∧
                  Func.wp c0MultiHeapEnv c0_mheap_add_region.body
                    (0x0800#64, 0x20000#64, 33500#64, ()) m3
                    (fun (ok2, ()) m4 =>
                      ok2 = 1#64 ∧
                      Func.wp c0MultiHeapEnv c0_mheap_realloc.body (0x0800#64, p1, 256#64, ()) m4
                        (fun (p2, ()) m5 =>
                          p2 ≠ 0#64 ∧ p2.toNat % 16 = 0 ∧
                          Func.wp c0MultiHeapEnv c0_mheap_usable_size.body (0x0800#64, p2, ()) m5
                            (fun (u, ()) m6 =>
                              256 ≤ u.toNat ∧
                              Func.wp c0MultiHeapEnv c0_mheap_try_free.body
                                (0x0800#64, p2, ()) m6
                                (fun (rc1, ()) m7 =>
                                  rc1 = freeOk ∧
                                  Func.wp c0MultiHeapEnv c0_mheap_try_free.body
                                    (0x0800#64, p2, ()) m7
                                    (fun (rc2, ()) m8 =>
                                      rc2 ≠ freeOk ∧
                                      ∃ regsF R',
                                        regsF.length = 2 ∧
                                        (mheapSlot 0x0800#64 ⋆ regionsRawMem regsF ⋆ R') m8)
                                    (fun _ _ _ _ => False))
                                (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
  -- Carve `[0x0800, 0x0800+1552)`, `[0x10000, 0x10000+33500)`, `[0x20000, 0x20000+33500)` from
  -- the concrete `0x30000`-byte slab `[0, 0x30000)`.
  refine ⟨nvSlabMem 0x30000, ?_⟩
  have h0 : region 0#64 0x30000 (nvSlabMem 0x30000) := nvSlabMem_region 0x30000
  rw [show (0x30000 : Nat) = 0x0800 + (1552 + (61936 + (33500 + (32036 + (33500 + 32036))))) from
    rfl] at h0
  rw [region_split_at (by decide), region_split_at (by decide), region_split_at (by decide),
    region_split_at (by decide), region_split_at (by decide), region_split_at (by decide)] at h0
  have ha1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x0800 = 0x0800#64 := by decide
  have ha2 : 0x0800#64 + BitVec.ofNat 64 1552 + BitVec.ofNat 64 61936 = 0x10000#64 := by decide
  have ha3 : 0x10000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x20000#64 := by decide
  rw [ha1, ha2, ha3] at h0
  let Rslack : Mem 64 → Prop :=
    region 0#64 0x0800 ⋆
    region (0x0800#64 + BitVec.ofNat 64 1552) 61936 ⋆
    region (0x10000#64 + BitVec.ofNat 64 33500) 32036 ⋆
    region (0x20000#64 + BitVec.ofNat 64 33500) 32036
  have hA0 : (region 0x0800#64 1552 ⋆
      (region 0x10000#64 33500 ⋆ region 0x20000#64 33500 ⋆ Rslack)) (nvSlabMem 0x30000) :=
    sep_cast h0 (by dsimp only [Rslack]; ac_rfl)
  have hm0 : (mheapSlot 0x0800#64 ⋆
      (region 0x10000#64 33500 ⋆ region 0x20000#64 33500 ⋆ Rslack)) (nvSlabMem 0x30000) :=
    sep_mono (P' := mheapSlot 0x0800#64) (fun _ => region_to_mheapSlot 0x0800#64) hA0
  -- Step 1: `c0_mheap_init(0x0800)`
  apply c0_mheap_init_sound
  refine ⟨region 0x10000#64 33500 ⋆ region 0x20000#64 33500 ⋆ Rslack, hm0, fun m1 hm1 => ?_⟩
  -- Step 2: `c0_mheap_add_region(0x0800, 0x10000, 33500)`
  have hpad1 : initPad 0x10000#64 = 0 := by decide
  have hnp1 : calcNumPages 0x10000#64 33500 = 8 := by decide
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  apply c0_mheap_add_region_sound
  refine ⟨[], AllocMap.empty, region 0x20000#64 33500 ⋆ Rslack,
    by rw [hcap33500]; exact sep_cast hm1 (by ac_rfl), fun ok1 m2 hres1 => ?_⟩
  rcases hres1 with ⟨_, hbad1, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · exfalso
    rcases hbad1 with h1 | h2 | h3 | h4 | ⟨_, hm, _⟩
    · unfold mheapMaxRegions at h1; simp at h1
    · exact absurd h2 (by decide)
    · rw [hcap33500] at h3; have : (0x10000#64 : BitVec 64).toNat = 65536 := rfl; omega
    · rw [hcap33500, hpad1] at h4; unfold heapBytes pageStride at h4; omega
    · nomatch hm
  rw [hcap33500] at hm2
  dsimp only [List.nil_append] at hm2
  let r0 : RegionEntry :=
    { h := 0x10000#64 + BitVec.ofNat 64 (initPad 0x10000#64), base := 0x10000#64, cap := 33500,
      live := AllocMap.empty }
  refine ⟨rfl, ?_⟩
  -- Step 3: `c0_mheap_malloc(0x0800, 48)` -> guaranteed non-OOM since `r0.live = empty`!
  apply c0_mheap_malloc_sound
  refine ⟨[r0], AllocMap.empty, region 0x20000#64 33500 ⋆ Rslack, hm2, fun p1 m3 hres2 => ?_⟩
  rcases hres2 with ⟨_, hoom1, _⟩ |
      ⟨regs1, cap1, hgeom1, hp1_ne, hp1_al, _, hcap1_ac, _, _, _, _, hm3⟩
  · exfalso
    have h0_oom := hoom1 r0 List.mem_cons_self
    exact not_mayOom_small_of_empty (by decide) (by dsimp only [r0]; rw [hnp1]; decide) h0_oom
  have hcap1_val : cap1 = 48 := hcap1_ac.trans (by decide)
  subst hcap1_val
  let L1 : AllocMap := AllocMap.empty.insert p1 48
  refine ⟨hp1_ne, hp1_al, ?_⟩
  -- Step 4: `c0_mheap_add_region(0x0800, 0x20000, 33500)` (disjoint from `[0x10000, +33500)`)
  have hpad2 : initPad 0x20000#64 = 0 := by decide
  have hnp2 : calcNumPages 0x20000#64 33500 = 8 := by decide
  apply c0_mheap_add_region_sound
  refine ⟨regs1, L1, region p1 48 ⋆ Rslack,
    by rw [hcap33500]; exact sep_cast hm3 (by ac_rfl), fun ok2 m4 hres3 => ?_⟩
  rcases hres3 with ⟨_, hbad2, _⟩ | ⟨rfl, _, _, _, _, _, hm4⟩
  · exfalso
    rcases hbad2 with h1 | h2 | h3 | h4 | ⟨r, hr_mem, hnot_disj⟩
    · have := hgeom1.1; unfold mheapMaxRegions at h1; simp at this; omega
    · exact absurd h2 (by decide)
    · rw [hcap33500] at h3; have : (0x20000#64 : BitVec 64).toNat = 131072 := rfl; omega
    · rw [hcap33500, hpad2] at h4; unfold heapBytes pageStride at h4; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr_mem
      have hi0 : i < [r0].length := by rw [← hgeom1.1]; exact hi
      have hgi := hgeom1.2 i hi0 hi
      have hi_eq : i = 0 := by simp at hi0; omega
      subst hi_eq
      have hb_eq : (regs1[0]'hi).base = 0x10000#64 := hgi.2.1
      have hc_eq : (regs1[0]'hi).cap = 33500 := hgi.2.2
      apply hnot_disj
      unfold DisjointInterval
      rw [hcap33500, hb_eq, hc_eq]
      right; decide
  rw [hcap33500] at hm4
  let r1 : RegionEntry :=
    { h := 0x20000#64 + BitVec.ofNat 64 (initPad 0x20000#64), base := 0x20000#64, cap := 33500,
      live := AllocMap.empty }
  refine ⟨rfl, ?_⟩
  -- Step 5: `c0_mheap_realloc(0x0800, p1, 256)` -> guaranteed non-OOM since `r1 ∈ regs1 ++ [r1]`!
  have hm4_r : (region p1 48 ⋆ (MultiHeapInv 0x0800#64 (regs1 ++ [r1]) L1 ⋆ Rslack)) m4 :=
    sep_cast hm4 (by dsimp only [r1]; ac_rfl)
  have hm4_bs :
      ((fun m => ∃ bs, bs.length = 48 ∧ bytes p1 bs m) ⋆
        (MultiHeapInv 0x0800#64 (regs1 ++ [r1]) L1 ⋆ Rslack)) m4 :=
    sep_mono (P' := fun m => ∃ bs, bs.length = 48 ∧ bytes p1 bs m)
      (fun _ ⟨bs, hl, hf⟩ => ⟨bs, hl, hf.symm⟩) hm4_r
  rcases sep_ex_l.mp hm4_bs with ⟨bs1, hm4_b0⟩
  rcases sep_pure_l.mp hm4_b0 with ⟨hbs1_len, hm4_b⟩
  apply c0_mheap_realloc_sound
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hp1_ne]
  refine ⟨regs1 ++ [r1], L1, Rslack, 48, bs1, by simp [L1], hbs1_len,
    sep_cast hm4_b (by ac_rfl), ?_⟩
  rw [ite_eq_right (by decide : (256#64 : BitVec 64) ≠ 0#64)]
  intro p2 m5 hres4
  rcases hres4 with ⟨_, hoom2, _⟩ |
      ⟨regs2, cap2, bs2, hgeom2, hp2_ne, hp2_al, h256_le, _, _, _, _, _, hbs2_len, _, hm5⟩
  · exfalso
    have h1_oom := hoom2 r1 (by simp)
    exact not_mayOom_small_of_empty (by decide) (by dsimp only [r1]; rw [hnp2]; decide) h1_oom
  have hL1_erase : L1.erase p1 = AllocMap.empty := by
    funext q; by_cases hqp : q = p1
    · subst hqp; simp [AllocMap.empty]
    · simp [L1, AllocMap.erase_ne _ hqp, AllocMap.insert_ne _ hqp, AllocMap.empty]
  rw [hL1_erase] at hm5
  let L2 : AllocMap := AllocMap.empty.insert p2 cap2
  refine ⟨hp2_ne, hp2_al, ?_⟩
  -- Step 6: `c0_mheap_usable_size(0x0800, p2)`
  apply c0_mheap_usable_size_sound
  refine ⟨regs2, L2, bytes p2 bs2 ⋆ Rslack, sep_cast hm5 (by ac_rfl), fun u hu => ?_⟩
  rw [ite_eq_right hp2_ne, show L2 p2 = some cap2 by simp [L2]] at hu
  dsimp only [Option.getD] at hu
  refine ⟨by rw [hu]; exact h256_le, ?_⟩
  -- Step 7: `c0_mheap_try_free(0x0800, p2)` -> `rc1 = freeOk`, `live = empty`
  have hm5_reg2 : (MultiHeapInv 0x0800#64 regs2 L2 ⋆ region p2 cap2 ⋆ Rslack) m5 := by
    have hA : (bytes p2 bs2 ⋆ (MultiHeapInv 0x0800#64 regs2 L2 ⋆ Rslack)) m5 :=
      sep_cast hm5 (by ac_rfl)
    have hB : (region p2 cap2 ⋆ (MultiHeapInv 0x0800#64 regs2 L2 ⋆ Rslack)) m5 :=
      sep_mono (P' := region p2 cap2) (fun _ hx => by rw [← hbs2_len]; exact bytes_to_region hx) hA
    exact sep_cast hB (by ac_rfl)
  apply c0_mheap_try_free_sound
  refine ⟨regs2, L2, Rslack, ?_⟩
  rw [ite_eq_right hp2_ne, show L2 p2 = some cap2 by simp [L2]]
  refine ⟨hm5_reg2, fun regs3 m7 hgeom3 hm7 => ⟨rfl, ?_⟩⟩
  have hL2_erase : L2.erase p2 = AllocMap.empty := by
    funext q; by_cases hqp : q = p2
    · subst hqp; simp [AllocMap.empty]
    · simp [L2, AllocMap.erase_ne _ hqp, AllocMap.insert_ne _ hqp, AllocMap.empty]
  rw [hL2_erase] at hm7
  -- Step 8: Hostile double `c0_mheap_try_free(0x0800, p2)` -> rejected (`rc2 ≠ freeOk`)!
  apply c0_mheap_try_free_sound
  refine ⟨regs3, AllocMap.empty, Rslack, ?_⟩
  rw [ite_eq_right hp2_ne, show AllocMap.empty p2 = none from rfl]
  refine ⟨hm7, fun rc2 m8 hrc2 hm8 => ⟨hrc2, ?_⟩⟩
  -- Step 9: `MultiHeapInv.destroy_of_empty` recovers `mheapSlot 0x0800 ⋆ regionsRawMem regs3`!
  have hlen3 : regs3.length = 2 := by
    have h1 := hgeom1.1; have h2 := hgeom2.1; have h3 := hgeom3.1
    simp at h1 h2; omega
  have hm8_raw : ((mheapSlot 0x0800#64 ⋆ regionsRawMem regs3) ⋆ Rslack) m8 :=
    sep_mono (P' := mheapSlot 0x0800#64 ⋆ regionsRawMem regs3)
      (fun _ => MultiHeapInv.destroy_of_empty) hm8
  exact ⟨regs3, Rslack, hlen3, hm8_raw⟩

/-- Concrete base-0 (`poolBase = 0#64`, `FastInterp` address-0 safety) non-vacuity
(`XPost := False`, `<= std3`):
`c0_mheap_add_region(0x10000, 0#64, 33500)` preserves `initPad 0#64 = 16`, producing non-NULL
handle `h = 16#64 ≠ 0#64` (`h % 16 = 0`), allocates `p ≠ 0#64`, frees `p`, and tears down cleanly
back to raw `mheapSlot 0x10000#64 ⋆ region 0#64 33500`! -/
theorem nv_mheap_base0_safety :
    ∃ m0 : Mem 64,
      Func.wp c0MultiHeapEnv c0_mheap_init.body (0x10000#64, ()) m0
        (fun () m1 =>
          Func.wp c0MultiHeapEnv c0_mheap_add_region.body (0x10000#64, 0#64, 33500#64, ()) m1
            (fun (ok, ()) m2 =>
              ok = 1#64 ∧
              Func.wp c0MultiHeapEnv c0_mheap_malloc.body (0x10000#64, 32#64, ()) m2
                (fun (p, ()) m3 =>
                  p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧
                  Func.wp c0MultiHeapEnv c0_mheap_free.body (0x10000#64, p, ()) m3
                    (fun () m4 =>
                      ∃ R', (mheapSlot 0x10000#64 ⋆ region 0#64 33500 ⋆ R') m4)
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
  refine ⟨nvSlabMem 0x11000, ?_⟩
  have h0 : region 0#64 0x11000 (nvSlabMem 0x11000) := nvSlabMem_region 0x11000
  rw [show (0x11000 : Nat) = 33500 + (32036 + (1552 + 2544)) from rfl] at h0
  rw [region_split_at (by decide), region_split_at (by decide), region_split_at (by decide)] at h0
  have ha1 : (0#64 : BitVec 64) + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x10000#64 := by
    decide
  rw [ha1] at h0
  let Rslack : Mem 64 → Prop :=
    region ((0#64 : BitVec 64) + BitVec.ofNat 64 33500) 32036 ⋆
    region (0x10000#64 + BitVec.ofNat 64 1552) 2544
  have hA0 : (region 0x10000#64 1552 ⋆ (region 0#64 33500 ⋆ Rslack)) (nvSlabMem 0x11000) :=
    sep_cast h0 (by dsimp only [Rslack]; ac_rfl)
  have hm0 : (mheapSlot 0x10000#64 ⋆ (region 0#64 33500 ⋆ Rslack)) (nvSlabMem 0x11000) :=
    sep_mono (P' := mheapSlot 0x10000#64) (fun _ => region_to_mheapSlot 0x10000#64) hA0
  apply c0_mheap_init_sound
  refine ⟨region 0#64 33500 ⋆ Rslack, hm0, fun m1 hm1 => ?_⟩
  have hpad0 : initPad 0#64 = 16 := by decide
  have hnp0 : calcNumPages 0#64 33500 = 8 := by decide
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  apply c0_mheap_add_region_sound
  refine ⟨[], AllocMap.empty, Rslack,
    by rw [hcap33500]; exact sep_cast hm1 (by ac_rfl), fun ok m2 hres1 => ?_⟩
  rcases hres1 with ⟨_, hbad, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · exfalso
    rcases hbad with h1 | h2 | h3 | h4 | ⟨_, hm, _⟩
    · unfold mheapMaxRegions at h1; simp at h1
    · exact absurd h2 (by decide)
    · rw [hcap33500] at h3; have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    · rw [hcap33500, hpad0] at h4; unfold heapBytes pageStride at h4; omega
    · nomatch hm
  rw [hcap33500] at hm2
  dsimp only [List.nil_append] at hm2
  let r0 : RegionEntry :=
    { h := 0#64 + BitVec.ofNat 64 (initPad 0#64), base := 0#64, cap := 33500,
      live := AllocMap.empty }
  refine ⟨rfl, ?_⟩
  apply c0_mheap_malloc_sound
  refine ⟨[r0], AllocMap.empty, Rslack, hm2, fun p m3 hres2 => ?_⟩
  rcases hres2 with ⟨_, hoom, _⟩ | ⟨regs1, cap1, hgeom1, hp_ne, hp_al, _, _, _, _, _, _, hm3⟩
  · exfalso
    exact not_mayOom_small_of_empty (by decide) (by dsimp only [r0]; rw [hnp0]; decide)
      (hoom r0 List.mem_cons_self)
  let L1 : AllocMap := AllocMap.empty.insert p cap1
  refine ⟨hp_ne, hp_al, ?_⟩
  apply c0_mheap_free_sound
  refine ⟨regs1, L1, Rslack, ?_⟩
  rw [ite_eq_right hp_ne]
  refine ⟨cap1, by simp [L1], hm3, fun regs2 m4 hgeom2 hm4 => ?_⟩
  have hL1_erase : L1.erase p = AllocMap.empty := by
    funext q; by_cases hqp : q = p
    · subst hqp; simp [AllocMap.empty]
    · simp [L1, AllocMap.erase_ne _ hqp, AllocMap.insert_ne _ hqp, AllocMap.empty]
  rw [hL1_erase] at hm4
  have hlen2 : regs2.length = 1 := by have h1 := hgeom1.1; have h2 := hgeom2.1; simp at h1; omega
  have hgeom02 := SameRegionsGeom.trans hgeom1 hgeom2
  rcases regs2 with _ | ⟨r2, _ | ⟨_, _⟩⟩
  · simp at hlen2
  · have hg0 := hgeom02.2 0 (by simp) (by simp)
    have hr2_b : r2.base = 0#64 := hg0.2.1
    have hr2_c : r2.cap = 33500 := hg0.2.2
    have hm4_raw : ((mheapSlot 0x10000#64 ⋆ regionsRawMem [r2]) ⋆ Rslack) m4 :=
      sep_mono (P' := mheapSlot 0x10000#64 ⋆ regionsRawMem [r2])
        (fun _ => MultiHeapInv.destroy_of_empty) hm4
    dsimp only [regionsRawMem] at hm4_raw
    rw [hr2_b, hr2_c, sep_emp] at hm4_raw
    exact ⟨Rslack, hm4_raw⟩
  · simp at hlen2

end

/-! ## 5. Strict `<= std3` Axiom Guards -/

#assert_std3 c0MheapSegCert
#assert_std3 c0MultiHeapCert
#assert_std3 c0MultiHeapMod_allFns_wf
#assert_std3 c0MultiHeapMod_moduleOk
#assert_std3 c0MultiHeapMod_fn_sound
#assert_std3 c0_mheap_init_sound
#assert_std3 c0_mheap_add_region_sound
#assert_std3 c0_mheap_find_region_sound
#assert_std3 c0_mheap_malloc_sound
#assert_std3 c0_mheap_try_free_sound
#assert_std3 c0_mheap_free_sound
#assert_std3 c0_mheap_usable_size_sound
#assert_std3 c0_mheap_realloc_sound
#assert_std3 MultiHeapInv.destroy_of_empty
#assert_std3 nv_mheap_multi_region_growth
#assert_std3 nv_mheap_base0_safety

end LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
