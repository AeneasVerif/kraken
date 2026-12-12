/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Spec.Buddy
import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `c0_heap_init` (`Proofs/Buddy/c0_heap_init.lean`)

Verifies `c0_heap_init_body` against `c0HeapInitSpec` (`Γ`-parametric in `c0_buddy_free_range`,
`framecalc.check true`, `<= std3`). Handles `pool_base == 0` via `pad = 16` so `h = 16 ≠ 0`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.Alloc.Proofs.Buddy

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv32_sw64_mul4_i (x : BitVec 32) :
    BitVec.setWidth 64 x * 4#64 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and15_toNat (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem initPad_bv64_ne (poolBase : BitVec 64) (hne : poolBase ≠ 0#64) :
    (16#64 - (poolBase &&& 15#64)) &&& 15#64 = BitVec.ofNat 64 (initPad poolBase) := by
  apply BitVec.eq_of_toNat_eq
  unfold initPad
  rw [ite_eq_right hne, bv64_and15_toNat, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, bv64_and15_toNat, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega),
    bv64_and15_toNat, show (16#64 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat]
  omega

private theorem c0Arr4_set_all_zero (a : C0Arr (BitVec 64) 4) :
    (((a.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64 = initPageMeta.bm := by
  apply C0Arr.ext
  rcases a with ⟨l, hl⟩
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hl
  rfl

private theorem list_getD_set_nil_step {xs : List (BitVec 32)} {i : BitVec 32} {n : Nat}
    (hi : i.toNat < n) (hlen : xs.length = n) (hn : n < 2 ^ 32)
    (hp : ∀ k, k < i.toNat → xs.getD k nilPage = nilPage) :
    (i + (1 : BitVec 32)).toNat = i.toNat + 1 ∧
    (xs.set i.toNat nilPage).length = n ∧
    (∀ k, k < (i + (1 : BitVec 32)).toNat → (xs.set i.toNat nilPage).getD k nilPage = nilPage) := by
  have hi1 : (i + (1 : BitVec 32)).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show ((1 : BitVec 32) : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hi1, by simp [hlen], fun k hk => ?_⟩
  rw [hi1] at hk
  by_cases hki : k = i.toNat
  · subst hki; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hki)]; exact hp k (by omega)

private theorem init_meta_region_pop (base : BitVec 64) {k np : Nat}
    (hk : k < np) (hnp : np ≤ maxPages) :
    region (base + BitVec.ofNat 64 (48 * k)) (48 * (np - k)) =
      (region (base + BitVec.ofNat 64 (48 * k)) 48 ⋆
        region (base + BitVec.ofNat 64 (48 * (k + 1))) (48 * (np - (k + 1)))) := by
  have hsum : 48 + 48 * (np - (k + 1)) = 48 * (np - k) := by omega
  have hfit : 48 * (np - k) ≤ 2 ^ 64 := by unfold maxPages at hnp; omega
  have hadd : base + BitVec.ofNat 64 (48 * k) + BitVec.ofNat 64 48 =
      base + BitVec.ofNat 64 (48 * (k + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (base + ·) (congrArg (BitVec.ofNat 64) (by omega))
  rw [← hadd]
  exact (region_merge_eq hsum hfit).symm

private def mkInitHdr (poolBase poolCap : BitVec 64) : C0HeapHdr :=
  let np := calcNumPages poolBase poolCap.toNat
  let h := poolBase + BitVec.ofNat 64 (initPad poolBase)
  { pool_base := poolBase
    pool_cap := poolCap
    meta_ptr := h + 272#64
    data_base := h + BitVec.ofNat 64 (272 + 48 * np)
    data_end := h + BitVec.ofNat 64 (272 + 4144 * np)
    buddy_nonempty := 0#64
    slab_nonempty := 0#64
    live_allocs := 0#64
    live_bytes := 0#64
    num_pages := BitVec.ofNat 32 np
    free_pages := 0#32 }

private theorem init_np_arith {poolBase poolCap : BitVec 64}
    (hmin : initPad poolBase + heapBytes + pageStride ≤ poolCap.toNat) :
    let np := calcNumPages poolBase poolCap.toNat
    let h := poolBase + BitVec.ofNat 64 (initPad poolBase)
    1 ≤ np ∧ np ≤ maxPages ∧
    (BitVec.ofNat 64 np).toNat = np ∧
    (BitVec.ofNat 32 np).toNat = np ∧
    BitVec.setWidth 32 (BitVec.ofNat 64 np) = BitVec.ofNat 32 np ∧
    h + 272#64 + BitVec.ofNat 64 np * 48#64 = h + BitVec.ofNat 64 (272 + 48 * np) ∧
    h + BitVec.ofNat 64 (272 + 48 * np) + (BitVec.ofNat 64 np <<< (12 : Nat)) =
      h + BitVec.ofNat 64 (272 + 4144 * np) := by
  dsimp only
  let np := calcNumPages poolBase poolCap.toNat
  let h := poolBase + BitVec.ofNat 64 (initPad poolBase)
  have hnp_pos : 1 ≤ np := calcNumPages_pos hmin
  have hnp_max : np ≤ maxPages := calcNumPages_le_max poolBase poolCap.toNat
  have h64 : (BitVec.ofNat 64 np).toNat = np := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold maxPages at hnp_max; omega)]
  have h32 : (BitVec.ofNat 32 np).toNat = np :=
    ofNat32_toNat_of_le hnp_max
  have hsw : BitVec.setWidth 32 (BitVec.ofNat 64 np) = BitVec.ofNat 32 np := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h64, BitVec.toNat_ofNat]
  have hmul : h + 272#64 + BitVec.ofNat 64 np * 48#64 = h + BitVec.ofNat 64 (272 + 48 * np) := by
    rw [BitVec.add_assoc]
    refine congrArg (h + ·) (BitVec.eq_of_toNat_eq ?_)
    have hlt64 : 272 + 48 * np < 2 ^ 64 := by unfold maxPages at hnp_max; omega
    rw [BitVec.toNat_add, BitVec.toNat_mul, h64,
      show (272#64 : BitVec 64).toNat = 272 from rfl,
      show (48#64 : BitVec 64).toNat = 48 from rfl, BitVec.toNat_ofNat,
      Nat.mul_comm np 48, Nat.mod_eq_of_lt (by omega : 48 * np < 2 ^ 64),
      Nat.mod_eq_of_lt hlt64]
  have hshl : h + BitVec.ofNat 64 (272 + 48 * np) + (BitVec.ofNat 64 np <<< (12 : Nat)) =
      h + BitVec.ofNat 64 (272 + 4144 * np) := by
    rw [BitVec.add_assoc]
    refine congrArg (h + ·) (BitVec.eq_of_toNat_eq ?_)
    have hlt1 : 272 + 48 * np < 2 ^ 64 := by unfold maxPages at hnp_max; omega
    have hlt2 : np * 4096 < 2 ^ 64 := by unfold maxPages at hnp_max; omega
    have hlt3 : 272 + 4144 * np < 2 ^ 64 := by unfold maxPages at hnp_max; omega
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h64, Nat.shiftLeft_eq,
      show 2 ^ 12 = 4096 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3,
      Nat.mod_eq_of_lt (by omega : 272 + 48 * np + np * 4096 < 2 ^ 64)]
    omega
  exact ⟨hnp_pos, hnp_max, h64, h32, hsw, hmul, hshl⟩

private theorem init_div_eq {poolBase poolCap : BitVec 64}
    (hmin : initPad poolBase + heapBytes + pageStride ≤ poolCap.toNat) :
    ((poolCap - BitVec.ofNat 64 (initPad poolBase) - (272 : BitVec 64)) /
        (4144 : BitVec 64)).toNat =
      (poolCap.toNat - initPad poolBase - heapBytes) / pageStride := by
  have hpad_le := initPad_le poolBase
  have hpad_toNat : (BitVec.ofNat 64 (initPad poolBase)).toNat = initPad poolBase := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub1 : (poolCap - BitVec.ofNat 64 (initPad poolBase)).toNat =
      poolCap.toNat - initPad poolBase := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, hpad_toNat]; unfold heapBytes pageStride at hmin; omega), hpad_toNat]
  have hsub2 : (poolCap - BitVec.ofNat 64 (initPad poolBase) - (272 : BitVec 64)).toNat =
      poolCap.toNat - initPad poolBase - 272 := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, hsub1, show (272 : BitVec 64).toNat = 272 from rfl]
      unfold heapBytes pageStride at hmin; omega), hsub1]; rfl
  rw [BitVec.toNat_udiv, hsub2]; rfl

private theorem init_region_split {poolBase poolCap : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hmin : initPad poolBase + heapBytes + pageStride ≤ poolCap.toNat)
    (hm : (region poolBase poolCap.toNat ⋆ R) m) :
    let pad := initPad poolBase
    let np := calcNumPages poolBase poolCap.toNat
    let h := poolBase + BitVec.ofNat 64 pad
    let metaAddr := h + 272#64
    let dataBase := h + BitVec.ofNat 64 (272 + 48 * np)
    let dataEnd := h + BitVec.ofNat 64 (272 + 4144 * np)
    let tailSlack := poolCap.toNat - (pad + heapBytes + pageStride * np)
    ∃ (hdr0 : C0HeapHdr) (bh0 : List (BitVec 32)) (sh0 : List (BitVec 32)) (fl0 : BitVec 32),
      bh0.length = 24 ∧ sh0.length = 23 ∧
      (bytes h hdr0.toBytes ⋆
       (region poolBase pad ⋆
        array (t := i32) (h + 80#64) bh0 ⋆
        array (t := i32) (h + 176#64) sh0 ⋆
        cell (t := i32) (h + 268#64) fl0 ⋆
        region metaAddr (48 * np) ⋆
        region dataBase (np * pageSize) ⋆
        region dataEnd tailSlack ⋆ R)) m := by
  dsimp only
  let pad := initPad poolBase
  let np := calcNumPages poolBase poolCap.toNat
  let h := poolBase + BitVec.ofNat 64 pad
  have htot : pad + heapBytes + pageStride * np ≤ poolCap.toNat := calcNumPages_mul_le hmin
  have hcap_le : poolCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt poolCap.isLt
  have hsp1 : region poolBase poolCap.toNat =
      (region poolBase pad ⋆ region h (poolCap.toNat - pad)) := by
    have hsum : pad + (poolCap.toNat - pad) = poolCap.toNat := by
      unfold heapBytes pageStride at hmin; omega
    exact (region_merge_eq hsum hcap_le).symm
  have hsp2 : region h (poolCap.toNat - pad) =
      (region h 272 ⋆ region (h + 272#64) (poolCap.toNat - pad - 272)) := by
    have hsum : 272 + (poolCap.toNat - pad - 272) = poolCap.toNat - pad := by
      unfold heapBytes pageStride at hmin; omega
    exact (region_merge_eq hsum (by omega)).symm
  have hsp2a : region h 272 =
      (region h 80 ⋆ region (h + 80#64) 96 ⋆ region (h + 176#64) 92 ⋆ region (h + 268#64) 4) := by
    have m1 : (region h 80 ⋆ region (h + 80#64) 96) = region h 176 :=
      region_merge_eq rfl (by decide)
    have m2 : (region h 176 ⋆ region (h + 176#64) 92) = region h 268 :=
      region_merge_eq rfl (by decide)
    have m3 : (region h 268 ⋆ region (h + 268#64) 4) = region h 272 :=
      region_merge_eq rfl (by decide)
    rw [← m3, ← m2, ← m1]
  have hsp3 : region (h + 272#64) (poolCap.toNat - pad - 272) =
      (region (h + 272#64) (48 * np) ⋆
        region (h + BitVec.ofNat 64 (272 + 48 * np)) (poolCap.toNat - pad - 272 - 48 * np)) := by
    have hsum : 48 * np + (poolCap.toNat - pad - 272 - 48 * np) = poolCap.toNat - pad - 272 := by
      unfold heapBytes pageStride at htot; omega
    have hadd : h + 272#64 + BitVec.ofNat 64 (48 * np) = h + BitVec.ofNat 64 (272 + 48 * np) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← hadd]
    exact (region_merge_eq hsum (by omega)).symm
  have hsp4 : region (h + BitVec.ofNat 64 (272 + 48 * np)) (poolCap.toNat - pad - 272 - 48 * np) =
      (region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
        region (h + BitVec.ofNat 64 (272 + 4144 * np))
          (poolCap.toNat - (pad + heapBytes + pageStride * np))) := by
    have hsum : np * pageSize + (poolCap.toNat - (pad + heapBytes + pageStride * np)) =
        poolCap.toNat - pad - 272 - 48 * np := by
      unfold heapBytes pageStride at htot ⊢; unfold pageSize; omega
    have hadd : h + BitVec.ofNat 64 (272 + 48 * np) + BitVec.ofNat 64 (np * pageSize) =
        h + BitVec.ofNat 64 (272 + 4144 * np) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (h + ·) (congrArg (BitVec.ofNat 64) (by unfold pageSize; omega))
    rw [← hadd]
    exact (region_merge_eq hsum (by omega)).symm
  rw [hsp1, hsp2, hsp2a, hsp3, hsp4] at hm
  have h1 : (region h 80 ⋆
      (region (h + 80#64) 96 ⋆ region (h + 176#64) 92 ⋆ region (h + 268#64) 4 ⋆
       region poolBase pad ⋆ region (h + 272#64) (48 * np) ⋆
       region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
       region (h + BitVec.ofNat 64 (272 + 4144 * np))
         (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆ R)) m := by
    framecalc using hm
  obtain ⟨hdr0, h1⟩ := C0HeapHdr.of_region_frame h1
  have h2 : (region (h + 80#64) (4 * 24) ⋆
      (bytes h hdr0.toBytes ⋆ region (h + 176#64) 92 ⋆ region (h + 268#64) 4 ⋆
       region poolBase pad ⋆ region (h + 272#64) (48 * np) ⋆
       region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
       region (h + BitVec.ofNat 64 (272 + 4144 * np))
         (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆ R)) m := by
    framecalc using h1
  have h2' := sep_mono (fun _ hx => region_to_array_bits (b := 4) (h + 80#64) 24 (by decide) hx) h2
  rw [sep_ex_l] at h2'; obtain ⟨bh0, h2'⟩ := h2'; rw [sep_pure_l] at h2'
  obtain ⟨hbh0, h2'⟩ := h2'
  have h3 : (region (h + 176#64) (4 * 23) ⋆
      (bytes h hdr0.toBytes ⋆ array (t := i32) (h + 80#64) bh0 ⋆ region (h + 268#64) 4 ⋆
       region poolBase pad ⋆ region (h + 272#64) (48 * np) ⋆
       region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
       region (h + BitVec.ofNat 64 (272 + 4144 * np))
         (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆ R)) m := by
    framecalc using h2'
  have h3' := sep_mono (fun _ hx => region_to_array_bits (b := 4) (h + 176#64) 23 (by decide) hx) h3
  rw [sep_ex_l] at h3'; obtain ⟨sh0, h3'⟩ := h3'; rw [sep_pure_l] at h3'
  obtain ⟨hsh0, h3'⟩ := h3'
  have h4 : (region (h + 268#64) 4 ⋆
      (bytes h hdr0.toBytes ⋆ array (t := i32) (h + 80#64) bh0 ⋆
       array (t := i32) (h + 176#64) sh0 ⋆
       region poolBase pad ⋆ region (h + 272#64) (48 * np) ⋆
       region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
       region (h + BitVec.ofNat 64 (272 + 4144 * np))
         (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆ R)) m := by
    framecalc using h3'
  have h4' := sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx) h4
  rw [sep_ex_l] at h4'; obtain ⟨fl0, h4'⟩ := h4'
  refine ⟨hdr0, bh0, sh0, fl0, hbh0, hsh0, ?_⟩
  framecalc using h4'

private theorem init_heapState_ready {poolBase poolCap : BitVec 64}
    (hcap : poolBase.toNat + poolCap.toNat < 2 ^ 64)
    (hmin : initPad poolBase + heapBytes + pageStride ≤ poolCap.toNat)
    {bh sh : List (BitVec 32)}
    (hbh_len : bh.length = 24) (hbh_all : ∀ k, k < 24 → bh.getD k nilPage = nilPage)
    (hsh_len : sh.length = 23) (hsh_all : ∀ k, k < 23 → sh.getD k nilPage = nilPage) :
    let np := calcNumPages poolBase poolCap.toNat
    let h := poolBase + BitVec.ofNat 64 (initPad poolBase)
    let stInit : HeapState :=
      { poolBase := poolBase
        poolCap := poolCap.toNat
        hdr := mkInitHdr poolBase poolCap
        buddyHeads := bh
        slabHeads := sh
        flags := 0#32
        pages := List.replicate np initPageMeta
        buddyLists := fun _ => []
        slabLists := fun _ => [] }
    stInit.LayoutWf h poolBase poolCap.toNat ∧
    stInit.BuddyMetaWf ∧
    NoFreeBuddies stInit.pages ∧
    stInit.hdr.free_pages.toNat = freePagesCount stInit.pages ∧
    RangeUnclaimed stInit.pages 0 np ∧
    CoveredOutside stInit.pages (fun j => False ∨ (0 ≤ j ∧ j < np)) ∧
    stInit.liveAt = AllocMap.empty ∧
    dataPagesMem stInit.dataBase stInit.pages stInit.pages.length = emp := by
  dsimp only
  let np := calcNumPages poolBase poolCap.toNat
  let h := poolBase + BitVec.ofNat 64 (initPad poolBase)
  have hnp_pos : 1 ≤ np := calcNumPages_pos hmin
  have hnp_max : np ≤ maxPages := calcNumPages_le_max poolBase poolCap.toNat
  have hnp_toNat : (BitVec.ofNat 32 np).toNat = np :=
    ofNat32_toNat_of_le hnp_max
  have hcap_bv : BitVec.ofNat 64 poolCap.toNat = poolCap := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hall_int : ∀ j, j < (List.replicate np initPageMeta).length →
      ((List.replicate np initPageMeta).getD j default).state = pageInterior := by
    intro j hj
    rw [List.length_replicate] at hj
    rw [getD_eq_getElem_pm _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
    rfl
  let stInit : HeapState :=
    { poolBase := poolBase, poolCap := poolCap.toNat,
      hdr := mkInitHdr poolBase poolCap, buddyHeads := bh, slabHeads := sh, flags := 0#32,
      pages := List.replicate np initPageMeta, buddyLists := fun _ => [], slabLists := fun _ => [] }
  have hlay : stInit.LayoutWf h poolBase poolCap.toNat := by
    refine ⟨rfl, rfl, hcap, hmin, rfl, rfl, hcap_bv.symm, hnp_toNat,
      by change 1 ≤ (BitVec.ofNat 32 np).toNat; omega,
      by change (BitVec.ofNat 32 np).toNat ≤ maxPages; rw [hnp_toNat]; exact hnp_max,
      rfl, by unfold heapBytes metaBytes HeapState.numPages stInit mkInitHdr; rw [hnp_toNat],
      by unfold heapBytes pageStride HeapState.numPages stInit mkInitHdr; rw [hnp_toNat],
      by
        simp only [HeapState.numPages, stInit, mkInitHdr, List.length_replicate]
        exact hnp_toNat.symm,
      hbh_len, hsh_len⟩
  have hbw : PagesBlockWf (List.replicate np initPageMeta) := by
    unfold PagesBlockWf
    intro i hi
    have hi_int := hall_int i hi
    refine ⟨by rw [hi_int]; unfold pageInterior; decide,
      (fun hf => by rw [hi_int] at hf; nomatch hf),
      (fun hl => by rw [hi_int] at hl; nomatch hl),
      (fun hs => by rw [hi_int] at hs; nomatch hs)⟩
  have hbm : stInit.BuddyMetaWf := by
    refine ⟨hbw, fun k => ?_, fun _ _ _ => by simp [stInit, mkInitHdr], fun sc => ?_,
      fun _ _ _ => by simp [stInit, mkInitHdr]⟩
    · refine ⟨hbh_all k.val k.isLt, List.nodup_nil, by simp [stInit, mkInitHdr], fun i => ?_⟩
      constructor
      · intro hm; nomatch hm
      · rintro ⟨hi, hf, _⟩; rw [hall_int i hi] at hf; nomatch hf
    · refine ⟨hsh_all sc.val sc.isLt, List.nodup_nil, by simp [stInit, mkInitHdr], fun i => ?_⟩
      constructor
      · intro hm; nomatch hm
      · rintro ⟨hi, hs, _, _⟩; rw [hall_int i hi] at hs; nomatch hs
  have hnob : NoFreeBuddies (List.replicate np initPageMeta) := fun i hi hf => by
    rw [hall_int i hi] at hf; nomatch hf
  have hfp : (0#32 : BitVec 32).toNat = freePagesCount (List.replicate np initPageMeta) := by
    rw [freePagesCount_all_interior _ hall_int]; rfl
  have hunc : RangeUnclaimed (List.replicate np initPageMeta) 0 np :=
    ⟨by simp, fun q _ hq => hall_int q (by simpa using hq), fun i hi => by omega⟩
  have hcov : CoveredOutside (List.replicate np initPageMeta) (fun j => False ∨ (0 ≤ j ∧ j < np)) :=
    fun j hj => Or.inl (Or.inr ⟨Nat.zero_le j, by simpa using hj⟩)
  have hlive : stInit.liveAt = AllocMap.empty := by
    funext p
    unfold HeapState.liveAt AllocMap.empty
    split
    · dsimp only
      split
      · rename_i pm heq
        have hpm : pm = initPageMeta := by
          have hlt : (p.toNat - stInit.dataBase.toNat) >>> pageShift < stInit.pages.length := by
            cases Nat.lt_or_ge _ stInit.pages.length with
            | inl hlt => exact hlt
            | inr hge => rw [List.getElem?_eq_none hge] at heq; nomatch heq
          rw [List.getElem?_eq_getElem hlt] at heq
          dsimp only [stInit] at heq
          rw [List.getElem_replicate] at heq
          exact (Option.some.inj heq).symm
        subst hpm; rfl
      · rfl
    · rfl
  have hdata : dataPagesMem stInit.dataBase stInit.pages stInit.pages.length = emp :=
    dataPagesMem_all_interior _ _ _ hall_int
  exact ⟨hlay, hbm, hnob, hfp, hunc, hcov, hlive, hdata⟩

private theorem init_wrap_of_add_lt {b c : Nat} (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (hlt : (b + c) % 2 ^ 64 < b) : 2 ^ 64 ≤ b + c := by
  omega

private theorem init_nowrap_of_not_add_lt {b c : Nat} (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (hge : ¬ ((b + c) % 2 ^ 64 < b)) : b + c < 2 ^ 64 := by
  omega

/-- Canonical `Γ`-parametric WP soundness proof for `c0_heap_init`. -/
public theorem c0_heap_init_wp (Γ : Env)
    (hFreeRange : Γ.Has "c0_buddy_free_range" c0BuddyFreeRangeSpec) :
    ∀ (xs : Tup Val c0_heap_init.as) (m : Mem 64)
      (Q : Post c0_heap_init.rs) (X : XPost),
    c0HeapInitSpec xs m Q X → Func.wp Γ c0_heap_init.body xs m Q X := by
  dsimp [c0_heap_init]
  rintro ⟨poolBase, poolCap, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wp c0_heap_init_body
  sym =>
    fsteps_nogrp
    · tactic =>
        refine Or.inl ⟨rfl, Or.inr ?_, hm⟩
        rw [hc]; unfold heapBytes pageStride; simp
    · tactic =>
        exact Or.inl ⟨rfl, Or.inl (init_wrap_of_add_lt poolBase.isLt poolCap.isLt hc), hm⟩
    · ftactic =>
        have hcap_lt : poolBase.toNat + poolCap.toNat < 2 ^ 64 :=
          init_nowrap_of_not_add_lt poolBase.isLt poolCap.isLt hc
        refine wp_join_state1 (t := i64) (α := Unit) (fun _ => BitVec.ofNat 64 (initPad poolBase))
          (fun _ m1 => m1 = m) ?_ ?_
        · intro _J1 () m1 hm1
          subst m1
          have hpad_le := initPad_le poolBase
          have hpad_toNat : (BitVec.ofNat 64 (initPad poolBase)).toNat = initPad poolBase := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hmin_add : (BitVec.ofNat 64 (initPad poolBase) + (4416 : BitVec 64)).toNat =
              initPad poolBase + 4416 := by
            rw [BitVec.toNat_add, hpad_toNat,
              show (4416 : BitVec 64).toNat = 4416 from rfl, Nat.mod_eq_of_lt (by omega)]
          sym =>
            fsteps_nogrp
            · tactic =>
                refine Or.inl ⟨rfl, Or.inr ?_, hm⟩
                have h4416 : (4416 : BitVec 64).toNat = 4416 := rfl
                rw [h4416, Nat.mod_eq_of_lt (by omega : initPad poolBase + 4416 < 2 ^ 64)] at hc
                unfold heapBytes pageStride; omega
            · ftactic =>
                have hmin : initPad poolBase + heapBytes + pageStride ≤ poolCap.toNat := by
                  have h4416 : (4416 : BitVec 64).toNat = 4416 := rfl
                  rw [h4416, Nat.mod_eq_of_lt (by omega : initPad poolBase + 4416 < 2 ^ 64)] at hc
                  unfold heapBytes pageStride; omega
                refine wp_join_state1 (t := i64) (α := Unit)
                  (fun _ => BitVec.ofNat 64 (calcNumPages poolBase poolCap.toNat))
                  (fun _ m2 => m2 = m) ?_ ?_
                · intro _J2 () m2 hm2
                  subst m2
                  dsimp only [Blocks.get]
                  let pad := initPad poolBase
                  let np := calcNumPages poolBase poolCap.toNat
                  let h := poolBase + BitVec.ofNat 64 pad
                  have ⟨hnp_pos, hnp_max, _, hnp_toNat32, hnp_sw32, hnp_mul48, hnp_shl12⟩ :=
                    init_np_arith hmin
                  obtain ⟨hdr0, bh0, sh0, fl0, hbh0_len, hsh0_len, hm_sp⟩ :=
                    init_region_split hmin hm
                  clear hm
                  generalize hF0_eq :
                    (region poolBase pad ⋆ array (t := i32) (h + 80#64) bh0 ⋆
                     array (t := i32) (h + 176#64) sh0 ⋆ cell (t := i32) (h + 268#64) fl0 ⋆
                     region (h + 272#64) (48 * np) ⋆
                     region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
                     region (h + BitVec.ofNat 64 (272 + 4144 * np))
                       (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆ R) = F0 at hm_sp
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i mH hmH
                      have hmH_hdr : (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆ F0) mH := by
                        unfold mkInitHdr; dsimp only [pad, np, h] at hmH ⊢
                        rw [← hnp_sw32, ← hnp_shl12, ← hnp_mul48]; exact hmH
                      clear hmH; rw [← hF0_eq] at hmH_hdr
                      have hmH1 : (array (t := i32) (h + 80#64) bh0 ⋆
                          (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆ region poolBase pad ⋆
                           array (t := i32) (h + 176#64) sh0 ⋆ cell (t := i32) (h + 268#64) fl0 ⋆
                           region (h + 272#64) (48 * np) ⋆
                           region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
                           region (h + BitVec.ofNat 64 (272 + 4144 * np))
                             (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆ R)) mH := by
                        framecalc using hmH_hdr
                      clear hmH_hdr
                      generalize hF1_eq :
                        (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆ region poolBase pad ⋆
                         array (t := i32) (h + 176#64) sh0 ⋆ cell (t := i32) (h + 268#64) fl0 ⋆
                         region (h + 272#64) (48 * np) ⋆
                         region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
                         region (h + BitVec.ofNat 64 (272 + 4144 * np))
                           (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆ R) = F1 at hmH1
                      refine wp_while_record (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
                        (fun (i, _) => (i, ())) (fun (i, _) => 24 - i.toNat)
                        (fun (i, bh) => i.toNat ≤ 24 ∧ bh.length = 24 ∧
                          ∀ k, k < i.toNat → bh.getD k nilPage = nilPage)
                        (fun (_, bh) => array (t := i32) (h + 80#64) bh) F1 ?_ ?_
                      · intro _L1 hL1
                        dsimp only [wp, vals, Arg.val]
                        exact hL1 (0#32, bh0) mH
                          ⟨Nat.zero_le _, hbh0_len, fun _ hlt => by simp at hlt⟩ hmH1
                      · rintro _L1 ⟨i, bh⟩ m1 ⟨hi_le, hbh_l, hbh_p⟩ hm1 ih1
                        dsimp only [Blocks.get] at hm1 ⊢
                        by_cases hilt : i.toNat < 24
                        · have hi_bh : i.toNat < bh.length := by omega
                          have hmul4 := bv32_sw64_mul4_i i
                          rw [array_focus (t := i32) (h + 80#64) bh hi_bh,
                            show i32.bytes = 4 from rfl] at hm1
                          have hm1' : (cell (t := i32)
                              (h + 80#64 + BitVec.ofNat 64 (4 * i.toNat)) bh[i.toNat] ⋆
                              (array (t := i32) (h + 80#64) (bh.take i.toNat) ⋆
                               array (t := i32)
                                 (h + 80#64 + BitVec.ofNat 64 (4 * i.toNat) + 4#64)
                                 (bh.drop (i.toNat + 1)) ⋆ F1)) m1 := by
                            framecalc using hm1
                          clear hm1
                          sym =>
                            fsteps
                            tactic =>
                              rename_i m1' hm1'
                              have ⟨hi1, hl1, hp1⟩ :=
                                list_getD_set_nil_step hilt hbh_l (by decide) hbh_p
                              refine ih1 (i + 1, bh.set i.toNat nilPage) m1'
                                (by dsimp only; omega) ⟨by omega, hl1, hp1⟩ ?_
                              dsimp only
                              rw [array_set (t := i32) (h + 80#64) bh hi_bh nilPage,
                                show i32.bytes = 4 from rfl]
                              unfold nilPage; framecalc using hm1'
                        · have hi24 : i.toNat = 24 := by omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [← hF1_eq] at hm1
                              have hm1_sh : (array (t := i32) (h + 176#64) sh0 ⋆
                                  (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆
                                   region poolBase pad ⋆ array (t := i32) (h + 80#64) bh ⋆
                                   cell (t := i32) (h + 268#64) fl0 ⋆
                                   region (h + 272#64) (48 * np) ⋆
                                   region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
                                   region (h + BitVec.ofNat 64 (272 + 4144 * np))
                                     (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆
                                   R)) m1 := by
                                framecalc using hm1
                              clear hm1
                              generalize hF2_eq :
                                (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆
                                 region poolBase pad ⋆ array (t := i32) (h + 80#64) bh ⋆
                                 cell (t := i32) (h + 268#64) fl0 ⋆
                                 region (h + 272#64) (48 * np) ⋆
                                 region (h + BitVec.ofNat 64 (272 + 48 * np)) (np * pageSize) ⋆
                                 region (h + BitVec.ofNat 64 (272 + 4144 * np))
                                   (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆
                                 R) = F2 at hm1_sh
                              refine wp_while_record (ts := [i32])
                                (α := BitVec 32 × List (BitVec 32))
                                (fun (j, _) => (j, ())) (fun (j, _) => 23 - j.toNat)
                                (fun (j, sh) => j.toNat ≤ 23 ∧ sh.length = 23 ∧
                                  ∀ k, k < j.toNat → sh.getD k nilPage = nilPage)
                                (fun (_, sh) => array (t := i32) (h + 176#64) sh) F2 ?_ ?_
                              · intro _L2 hL2
                                dsimp only [wp, vals, Arg.val]
                                exact hL2 (0#32, sh0) m1
                                  ⟨Nat.zero_le _, hsh0_len, fun _ hlt => by simp at hlt⟩ hm1_sh
                              · rintro _L2 ⟨j, sh⟩ m2 ⟨hj_le, hsh_l, hsh_p⟩ hm2 ih2
                                dsimp only [Blocks.get] at hm2 ⊢
                                by_cases hjlt : j.toNat < 23
                                · have hj_sh : j.toNat < sh.length := by omega
                                  have hmul4 := bv32_sw64_mul4_i j
                                  rw [array_focus (t := i32) (h + 176#64) sh hj_sh,
                                    show i32.bytes = 4 from rfl] at hm2
                                  have hm2' : (cell (t := i32)
                                      (h + 176#64 + BitVec.ofNat 64 (4 * j.toNat)) sh[j.toNat] ⋆
                                      (array (t := i32) (h + 176#64) (sh.take j.toNat) ⋆
                                       array (t := i32)
                                         (h + 176#64 + BitVec.ofNat 64 (4 * j.toNat) + 4#64)
                                         (sh.drop (j.toNat + 1)) ⋆ F2)) m2 := by
                                    framecalc using hm2
                                  clear hm2
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i m2' hm2'
                                      have ⟨hj1, hl2, hp2⟩ :=
                                        list_getD_set_nil_step hjlt hsh_l (by decide) hsh_p
                                      refine ih2 (j + 1, sh.set j.toNat nilPage) m2'
                                        (by dsimp only; omega) ⟨by omega, hl2, hp2⟩ ?_
                                      dsimp only
                                      rw [array_set (t := i32) (h + 176#64) sh hj_sh nilPage,
                                        show i32.bytes = 4 from rfl]
                                      unfold nilPage; framecalc using hm2'
                                · have hj23 : j.toNat = 23 := by omega
                                  rw [← hF2_eq] at hm2
                                  have hm2_fl : (cell (t := i32) (h + 268#64) fl0 ⋆
                                      (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆
                                       region poolBase pad ⋆ array (t := i32) (h + 80#64) bh ⋆
                                       array (t := i32) (h + 176#64) sh ⋆
                                       region (h + 272#64) (48 * np) ⋆
                                       region (h + BitVec.ofNat 64 (272 + 48 * np))
                                         (np * pageSize) ⋆
                                       region (h + BitVec.ofNat 64 (272 + 4144 * np))
                                         (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆
                                       R)) m2 := by
                                    framecalc using hm2
                                  clear hm2
                                  generalize hF2b_eq :
                                    (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆
                                     region poolBase pad ⋆ array (t := i32) (h + 80#64) bh ⋆
                                     array (t := i32) (h + 176#64) sh ⋆
                                     region (h + 272#64) (48 * np) ⋆
                                     region (h + BitVec.ofNat 64 (272 + 48 * np))
                                       (np * pageSize) ⋆
                                     region (h + BitVec.ofNat 64 (272 + 4144 * np))
                                       (poolCap.toNat - (pad + heapBytes + pageStride * np)) ⋆
                                     R) = F2b at hm2_fl
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rename_i mF hmF
                                      rw [← hF2b_eq] at hmF
                                      have hmF3 : (region (h + 272#64) (48 * np) ⋆
                                          (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆
                                           region poolBase pad ⋆
                                           array (t := i32) (h + 80#64) bh ⋆
                                           array (t := i32) (h + 176#64) sh ⋆
                                           cell (t := i32) (h + 268#64) 0#32 ⋆
                                           region (h + BitVec.ofNat 64 (272 + 48 * np))
                                             (np * pageSize) ⋆
                                           region (h + BitVec.ofNat 64 (272 + 4144 * np))
                                             (poolCap.toNat -
                                               (pad + heapBytes + pageStride * np)) ⋆
                                           R)) mF := by
                                        framecalc using hmF
                                      clear hmF
                                      generalize hF3_eq :
                                        (bytes h (mkInitHdr poolBase poolCap).toBytes ⋆
                                         region poolBase pad ⋆
                                         array (t := i32) (h + 80#64) bh ⋆
                                         array (t := i32) (h + 176#64) sh ⋆
                                         cell (t := i32) (h + 268#64) 0#32 ⋆
                                         region (h + BitVec.ofNat 64 (272 + 48 * np))
                                           (np * pageSize) ⋆
                                         region (h + BitVec.ofNat 64 (272 + 4144 * np))
                                           (poolCap.toNat -
                                             (pad + heapBytes + pageStride * np)) ⋆
                                         R) = F3 at hmF3
                                      refine wp_while_record (ts := [i32]) (α := BitVec 32)
                                        (fun k => (k, ())) (fun k => np - k.toNat)
                                        (fun k => k.toNat ≤ np)
                                        (fun k =>
                                          pageMetaArray (h + 272#64)
                                            (List.replicate k.toNat initPageMeta) ⋆
                                          region (h + 272#64 + BitVec.ofNat 64 (48 * k.toNat))
                                            (48 * (np - k.toNat))) F3 ?_ ?_
                                      · intro _L3 hL3
                                        dsimp only [wp, vals, Arg.val]
                                        exact hL3 0#32 mF (Nat.zero_le _) (by
                                          rw [show (0#32 : BitVec 32).toNat = 0 from rfl,
                                            List.replicate_zero, pageMetaArray_nil, Nat.mul_zero,
                                            Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
                                            BitVec.add_zero, emp_sep]
                                          exact hmF3)
                                      · intro _L3 k m3 hk_le hm3 ih3
                                        dsimp only [Blocks.get] at hm3 ⊢
                                        by_cases hklt : k.toNat < np
                                        · have hmul48 := bv32_sw64_mul48 k
                                          rw [init_meta_region_pop (h + 272#64) hklt hnp_max] at hm3
                                          have hm3_reg :
                                              (region (h + 272#64 +
                                                BitVec.ofNat 64 (48 * k.toNat)) 48 ⋆
                                               (pageMetaArray (h + 272#64)
                                                  (List.replicate k.toNat initPageMeta) ⋆
                                                region (h + 272#64 +
                                                  BitVec.ofNat 64 (48 * (k.toNat + 1)))
                                                  (48 * (np - (k.toNat + 1))) ⋆ F3)) m3 := by
                                            have h0 : (pageMetaArray (h + 272#64)
                                                  (List.replicate k.toNat initPageMeta) ⋆
                                                (region (h + 272#64 +
                                                  BitVec.ofNat 64 (48 * k.toNat)) 48 ⋆
                                                 (region (h + 272#64 +
                                                   BitVec.ofNat 64 (48 * (k.toNat + 1)))
                                                   (48 * (np - (k.toNat + 1))) ⋆ F3))) m3 := by
                                              simpa only [sep_assoc] using hm3
                                            rw [← sep_assoc (pageMetaArray _ _),
                                              sep_comm (pageMetaArray _ _), sep_assoc] at h0
                                            simpa only [sep_assoc] using h0
                                          obtain ⟨pm0, hm3_pm⟩ :=
                                            C0PageMeta.of_region_frame hm3_reg
                                          clear hm3 hm3_reg
                                          generalize hF3k_eq :
                                            (pageMetaArray (h + 272#64)
                                              (List.replicate k.toNat initPageMeta) ⋆
                                             region (h + 272#64 +
                                               BitVec.ofNat 64 (48 * (k.toNat + 1)))
                                               (48 * (np - (k.toNat + 1))) ⋆ F3) = F3k at hm3_pm
                                          have hk1 : (k + (1 : BitVec 32)).toNat = k.toNat + 1 := by
                                            rw [BitVec.toNat_add,
                                              show ((1 : BitVec 32) : BitVec 32).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by
                                                unfold maxPages at hnp_max; omega)]
                                          sym =>
                                            fsteps
                                            · tactic => omega
                                            · tactic => omega
                                            · tactic =>
                                                rename_i hm3'
                                                rw [← hF3k_eq] at hm3'
                                                rw [hk1, List.replicate_succ', pageMetaArray_append,
                                                  List.length_replicate, pageMetaArray_cons,
                                                  pageMetaArray_nil, sep_emp]
                                                unfold pageMetaCell
                                                have hpm_eq :
                                                    ({ bm := (((pm0.bm.set 0 0#64).set 1 0#64).set
                                                         2 0#64).set 3 0#64,
                                                       next_page := 0xFFFFFFFF#32,
                                                       prev_page := 0xFFFFFFFF#32,
                                                       run_pages := 0#32, free_cnt := 0#16,
                                                       state := 0#8, sc_or_ord := 0#8 } :
                                                      C0PageMeta) = initPageMeta := by
                                                  rw [c0Arr4_set_all_zero]; rfl
                                                rw [← hpm_eq]
                                                framecalc using hm3'
                                        · have hkeq : k.toNat = np := by omega
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              rw [← hF3_eq] at hm3
                                              have ⟨hlayI, hbmI, hnobI, hfpI, huncI, hcovI,
                                                  hliveI, hdataI⟩ :=
                                                init_heapState_ready hcap_lt hmin hbh_l
                                                  (by rwa [hi24] at hbh_p) hsh_l
                                                  (by rwa [hj23] at hsh_p)
                                              let stInit : HeapState :=
                                                { poolBase := poolBase, poolCap := poolCap.toNat,
                                                  hdr := mkInitHdr poolBase poolCap,
                                                  buddyHeads := bh, slabHeads := sh, flags := 0#32,
                                                  pages := List.replicate np initPageMeta,
                                                  buddyLists := fun _ => [],
                                                  slabLists := fun _ => [] }
                                              apply wp_call_of_spec
                                              apply hFreeRange
                                              dsimp only [vals, Arg.val]
                                              refine ⟨poolBase, poolCap.toNat, stInit,
                                                fun _ => False, R, hlayI, hbmI, hnobI, hfpI,
                                                by rw [hnp_sw32,
                                                    show ((0 : BitVec 32)).toNat = 0 from rfl,
                                                    Nat.zero_add]; exact Nat.le_refl _,
                                                by rw [hnp_sw32, hnp_toNat32]
                                                   change 0 + np ≤ (BitVec.ofNat 32 np).toNat
                                                   rw [hnp_toNat32]; omega,
                                                by rw [hnp_sw32, hnp_toNat32,
                                                    show ((0 : BitVec 32)).toNat = 0 from rfl]
                                                   exact huncI,
                                                by rw [hnp_sw32, hnp_toNat32,
                                                    show ((0 : BitVec 32)).toNat = 0 from rfl]
                                                   simpa using hcovI, ?_, ?_⟩
                                              · rw [hkeq, Nat.sub_self, Nat.mul_zero, region_zero,
                                                  sep_emp] at hm3
                                                rw [hnp_sw32, hnp_toNat32,
                                                  show ((0 : BitVec 32)).toNat = 0 from rfl]
                                                unfold heapMem
                                                rw [hdataI]
                                                dsimp only [stInit, HeapState.hdrAddr,
                                                  HeapState.prefixPad, HeapState.metaAddr,
                                                  HeapState.dataBase, HeapState.dataEnd,
                                                  HeapState.tailSlack, HeapState.numPages,
                                                  HeapState.pageAddr, mkInitHdr]
                                                rw [hnp_toNat32, Nat.zero_mul,
                                                  show BitVec.ofNat 64 0 = 0#64 from rfl,
                                                  BitVec.add_zero]
                                                framecalc using hm3
                                              · intro stF mF hlayF hbmF hnobF hsameF hfpF_add
                                                  hfpF_cnt hcovF hliveF hmF
                                                sym =>
                                                  fsteps
                                                  tactic =>
                                                    have hfit_pad :
                                                        poolBase.toNat + initPad poolBase <
                                                          2 ^ 64 := by
                                                      unfold heapBytes pageStride at hmin; omega
                                                    have hnpF : stF.numPages = np := by
                                                      unfold HeapState.numPages
                                                      have h1 :=
                                                        (sameLayout_symm
                                                          hsameF).2.2.2.2.2.2.2.2.2.2.1
                                                      rw [h1]; exact hnp_toNat32
                                                    rw [hnp_sw32, hnp_toNat32] at hfpF_add
                                                    exact Or.inr ⟨stF,
                                                      initPad_add_ne_zero hfit_pad, rfl,
                                                      initPad_add_align16 hfit_pad, hcap_lt, hmin,
                                                      ⟨hlayF, hbmF, hcovF, hnobF, hfpF_cnt⟩,
                                                      hliveF.trans hliveI,
                                                      by rw [hfpF_add, hnpF]
                                                         change 0 + np = np; omega, hmF⟩
                · intro J2 hJ2
                  have hdiv_eq := init_div_eq hmin
                  sym =>
                    fsteps
                    · tactic =>
                        rw [hdiv_eq] at hc
                        have hgt : maxPages <
                            (poolCap.toNat - initPad poolBase - heapBytes) / pageStride := by
                          unfold maxPages; change 2147483647 < _ at hc; exact hc
                        have hmin_eq : calcNumPages poolBase poolCap.toNat = maxPages :=
                          Nat.min_eq_right (by omega)
                        have h := hJ2 () m rfl
                        rw [hmin_eq] at h; exact h
                    · tactic =>
                        rw [hdiv_eq] at hc
                        have hle : (poolCap.toNat - initPad poolBase - heapBytes) / pageStride ≤
                            maxPages := by
                          unfold maxPages; change ¬ (2147483647 < _) at hc; omega
                        have hbv_eq : (poolCap - BitVec.ofNat 64 (initPad poolBase) -
                            (272 : BitVec 64)) / (4144 : BitVec 64) =
                            BitVec.ofNat 64 (calcNumPages poolBase poolCap.toNat) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [hdiv_eq, BitVec.toNat_ofNat]
                          unfold calcNumPages
                          rw [Nat.min_eq_left hle,
                            Nat.mod_eq_of_lt (by unfold maxPages at hle; omega)]
                        rw [hbv_eq]; exact hJ2 () m rfl
        · intro J1 hJ1
          sym =>
            fsteps
            · tactic =>
                have hpad0 : initPad poolBase = 16 := by
                  unfold initPad; rw [ite_eq_left (by exact hc)]
                have h := hJ1 () m rfl
                rw [hpad0] at h; exact h
            · tactic =>
                have heq : (((16 : BitVec 64) - (poolBase &&& 15)) &&& 15) =
                    BitVec.ofNat 64 (initPad poolBase) := initPad_bv64_ne poolBase hc
                rw [heq]; exact hJ1 () m rfl

end LeanQbe.T.Std.Alloc.Proofs.Buddy
