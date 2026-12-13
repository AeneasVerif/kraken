/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Buddy
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `c0_malloc` (`Proofs/Slab/c0_malloc.lean`)

Verifies `c0_malloc_body` against `c0MallocSpec` (`Γ`-parametric in `c0_size_to_class`,
`c0_slab_alloc`, `c0_pages_to_order`, and `c0_buddy_alloc`; `framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Proofs.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

/-- Canonical `Γ`-parametric WP soundness proof for `c0_malloc`. -/
public theorem c0_malloc_wp (Γ : Env)
    (hSizeToClass : Γ.Has "c0_size_to_class" c0SizeToClassSpec)
    (hSlabAlloc : Γ.Has "c0_slab_alloc" c0SlabAllocSpec)
    (hPagesToOrder : Γ.Has "c0_pages_to_order" c0PagesToOrderSpec)
    (hBuddyAlloc : Γ.Has "c0_buddy_alloc" c0BuddyAllocSpec) :
    ∀ (xs : Tup Val c0_malloc.as) (m : Mem 64) (Q : Post c0_malloc.rs) (X : XPost),
    c0MallocSpec xs m Q X → Func.wp Γ c0_malloc.body xs m Q X := by
  dsimp [c0_malloc]
  rintro ⟨h, sz, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hm_inv, hQ⟩
  unfold Func.wp c0_malloc_body
  by_cases hsmall : sz.toNat ≤ 2048
  · -- Small allocation (`sz ≤ 2048`): dispatch to `c0_size_to_class` + `c0_slab_alloc`!
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSizeToClass; dsimp only [vals, Arg.val]
        intro sc hsc_eq hsc_lt
        apply wp_call_of_spec; apply hSlabAlloc; dsimp only [vals, Arg.val]
        refine ⟨poolBase, poolCap, live, R, hsc_lt, hm_inv, ?_⟩
        intro p m' hres
        apply hQ
        rcases hres with ⟨rfl, ⟨st, hawf, hlive, hfp0⟩, hm'⟩ | ⟨hnz, hal, hfit, hnone, hm'⟩
        · exact Or.inl ⟨rfl, ⟨st, hawf, hlive, by simp [hsmall, hfp0]⟩, hm'⟩
        · exact Or.inr ⟨slabStride sc.toNat, hnz, hal,
            by rw [hsc_eq]; exact slabSizeToClass_covers hsmall,
            by unfold allocCap; rw [ite_eq_left hsmall, hsc_eq],
            slabStride_ge_16 hsc_lt, slabStride_align16 sc.toNat, hfit, hnone, hm'⟩
  · -- Large allocation (`sz > 2048`): dispatch to `c0_pages_to_order` + `c0_buddy_alloc`!
    rcases sep_ex_l.mp hm_inv with ⟨st, hm_s⟩
    rcases sep_pure_l.mp hm_s with ⟨hawf, hm_s⟩
    rcases sep_pure_l.mp hm_s with ⟨hlive_eq, hm⟩
    subst hlive_eq
    have hwf := hawf.1
    have hlay := hwf.1
    have hha : h = st.hdrAddr := hlay.2.2.2.2.1
    have hde := layoutWf_dataEnd_toNat hlay
    have hnp_max := layoutWf_numPages_le_max hlay
    have hmax_sub : (st.hdr.data_end - st.hdr.data_base).toNat = st.numPages * Spec.pageSize := by
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def]; change st.dataBase.toNat ≤ st.dataEnd.toNat; rw [hde]; omega)]
      change st.dataEnd.toNat - st.dataBase.toNat = _
      rw [hde, Nat.add_sub_cancel_left, Nat.mul_comm]
    have hm_hdr := heapMem_split_hdr hha hm
    clear hm
    by_cases hbig : st.numPages * Spec.pageSize < sz.toNat
    · have hgt_bv : (st.hdr.data_end - st.hdr.data_base).ult sz = true := by
        simp [BitVec.ult, hmax_sub, hbig]
      sym =>
        fsteps
        tactic =>
          refine Or.inl ⟨rfl, ⟨st, hawf, rfl, by simp [hsmall, hbig]⟩, ?_⟩
          refine sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) ?_
          exact heapMem_update_hdr hha ⟨rfl, rfl, rfl, rfl⟩ hm_hdr
    · have hle_max : sz.toNat ≤ st.numPages * Spec.pageSize := by omega
      have hgt_bv : (st.hdr.data_end - st.hdr.data_base).ult sz = false := by
        simp [BitVec.ult, hmax_sub, show ¬(st.numPages * Spec.pageSize < sz.toNat) by omega]
      have hpg_toNat : ((sz + (4095 : BitVec 64)) >>> (12 : Nat)).toNat =
          (sz.toNat + 4095) / 4096 := by
        have hadd : (sz + (4095 : BitVec 64)).toNat = sz.toNat + 4095 := by
          rw [BitVec.toNat_add, show ((4095 : BitVec 64) : BitVec 64).toNat = 4095 from rfl,
            Nat.mod_eq_of_lt (by
              unfold Spec.pageSize at hle_max; unfold maxPages at hnp_max; omega)]
        rw [BitVec.toNat_ushiftRight, hadd, Nat.shiftRight_eq_div_pow]
      have hpg_ge1 : 1 ≤ (sz.toNat + 4095) / 4096 := by omega
      have hpg_le_np : (sz.toNat + 4095) / 4096 ≤ st.numPages := by
        unfold Spec.pageSize at hle_max; omega
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hPagesToOrder; dsimp only [vals, Arg.val]
          refine ⟨by rw [hpg_toNat]; exact hpg_ge1, by rw [hpg_toNat]; omega,
            fun ord hord_eq hord32 hord_pow => ?_⟩
          rw [hpg_toNat] at hord_eq hord_pow
          apply wp_call_of_spec; apply hBuddyAlloc; dsimp only [vals, Arg.val]
          refine ⟨poolBase, poolCap, st, R, hwf,
            heapMem_update_hdr hha ⟨rfl, rfl, rfl, rfl⟩ hm_hdr, ?_⟩
          intro pidx m1 hres
          rcases hres with ⟨rfl, hfail, hm1⟩ |
              ⟨st1, hp_ne, hord24, hp_lt, hp_al, hp_bound, hwf1, hsame1, _, hlg1, _, hrp1,
                hnone, hlive1, hm1⟩
          · -- OOM from `c0_buddy_alloc(h, ord)`!
            sym =>
              fsteps
              tactic =>
                refine Or.inl ⟨rfl, ⟨st, hawf, rfl, ?_⟩,
                  sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) hm1⟩
                simp only [hsmall, ↓reduceIte]
                rw [hord_eq] at hfail
                rcases hfail with h24 | hall
                · exact Or.inr (Or.inl h24)
                · exact Or.inr (Or.inr hall)
          · -- Large buddy block allocated!
            have hawf1 : AllocWf st1 h poolBase poolCap :=
              allocWf_of_buddy_alloc hawf hwf1 hsame1 hord24 hp_lt hp_al hlg1 hrp1 hlive1
            have hlay1 := hwf1.1
            have hha1 : h = st1.hdrAddr := hlay1.2.2.2.2.1
            have hm1_hdr := heapMem_split_hdr hha1 (by rwa [sep_assoc] at hm1)
            clear hm1
            generalize hRm1 : (region st1.poolBase st1.prefixPad ⋆
              array (t := i32) (h + 80#64) st1.buddyHeads ⋆
              array (t := i32) (h + 176#64) st1.slabHeads ⋆
              cell (t := i32) (h + 268#64) st1.flags ⋆
              pageMetaArray st1.metaAddr st1.pages ⋆
              dataPagesMem st1.dataBase st1.pages st1.pages.length ⋆
              region st1.dataEnd st1.tailSlack ⋆
              (region (st.pageAddr pidx.toNat)
                ((1 <<< ord.toNat) * Spec.pageSize) ⋆ R)) = Rm1 at hm1_hdr
            have hret_eq : st1.hdr.data_base + (BitVec.setWidth 64 pidx <<< 12) =
                st.pageAddr pidx.toNat := by
              rw [(sameLayout_symm hsame1).2.2.2.2.2.1]
              unfold HeapState.pageAddr HeapState.dataBase Spec.pageSize
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
                Nat.shiftLeft_eq]
            have hcap_ge_sz : sz.toNat ≤ (1 <<< ord.toNat) * Spec.pageSize := by
              have h1 := Nat.mul_le_mul_right 4096 hord_pow
              unfold Spec.pageSize; omega
            have hcap_ge16 : 16 ≤ (1 <<< ord.toNat) * Spec.pageSize := by
              have hpos : 0 < 1 <<< ord.toNat := by
                rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
              unfold Spec.pageSize; omega
            have hcap_al16 : ((1 <<< ord.toNat) * Spec.pageSize) % 16 = 0 := by
              unfold Spec.pageSize; omega
            have hfit64 : (st.pageAddr pidx.toNat).toNat + (1 <<< ord.toNat) * Spec.pageSize <
                2 ^ 64 := by
              have hpa := layoutWf_pageAddr_toNat hlay (Nat.le_of_lt hp_lt)
              have hde_lt : st.dataEnd.toNat < 2 ^ 64 := by
                have htot := layoutWf_total_le_cap hlay
                have hhdr := layoutWf_hdrAddr_toNat hlay
                have hdb := layoutWf_dataBase_toNat hlay
                have hcap := hlay.2.2.1
                unfold heapBytes pageStride at htot
                unfold heapBytes metaBytes at hdb
                unfold Spec.pageSize at hde; omega
              have hmul_le : (pidx.toNat + (1 <<< ord.toNat)) * Spec.pageSize ≤
                  Spec.pageSize * st.numPages := by
                rw [Nat.mul_comm Spec.pageSize st.numPages]
                exact Nat.mul_le_mul_right Spec.pageSize hp_bound
              rw [Nat.add_mul] at hmul_le
              rw [hpa]; omega
            sym =>
              fsteps
              · tactic =>
                  rename_i hc
                  exact absurd hc hp_ne
              · tactic =>
                  rename_i _ m2 hm2
                  rw [← hRm1] at hm2
                  let capBv : BitVec 64 :=
                    BitVec.setWidth 64 (1#32 <<< (ord.toNat % 32)) <<< 12
                  have ⟨hawf2, hlive2⟩ := allocWf_update_telemetry hawf1
                    (st1.hdr.live_allocs + 1#64) (st1.hdr.live_bytes + capBv)
                  let hdr2 := C0HeapHdr.set_live_bytes
                    (C0HeapHdr.set_live_allocs st1.hdr (st1.hdr.live_allocs + 1#64))
                    (st1.hdr.live_bytes + capBv)
                  let st2 : HeapState := { st1 with hdr := hdr2 }
                  rw [hret_eq]
                  refine Or.inr ⟨(1 <<< ord.toNat) * Spec.pageSize,
                    layoutWf_pageAddr_ne_zero hlay (Nat.le_of_lt hp_lt),
                    layoutWf_pageAddr_align16 hlay (Nat.le_of_lt hp_lt),
                    hcap_ge_sz, by unfold allocCap; rw [ite_eq_right hsmall, hord_eq],
                    hcap_ge16, hcap_al16, hfit64, hnone, ?_⟩
                  have hm2_st : (heapMem st2 ⋆
                      region (st.pageAddr pidx.toNat)
                        ((1 <<< ord.toNat) * Spec.pageSize) ⋆ R) m2 := by
                    have hupd := heapMem_update_hdr (st := st1) (hdr' := hdr2)
                      hha1 ⟨rfl, rfl, rfl, rfl⟩ hm2
                    fperm hupd
                  exact sep_mono (fun _ => sep_mono (fun _ hx =>
                    ⟨st2, hawf2, hlive2.trans hlive1, hx⟩)) hm2_st

end LeanQbe.T.Std.Alloc.Proofs.Slab
