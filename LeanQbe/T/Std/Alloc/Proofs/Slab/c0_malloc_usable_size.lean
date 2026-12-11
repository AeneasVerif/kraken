/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `c0_malloc_usable_size` (`Proofs/Slab/c0_malloc_usable_size.lean`)

Verifies `c0_malloc_usable_size_body` against `c0MallocUsableSizeSpec` (pure read-only `O(1)`
out-of-band capacity query returning `(if p = 0 then 0 else (live p).getD 0)` while preserving `m`
unchanged; `Γ`-parametric, `framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Proofs.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_malloc_usable_size`. -/
theorem c0_malloc_usable_size_wp (Γ : Env)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hCount : Γ.Has "c0_slab_count" c0SlabCountSpec)
    (hRecip : Γ.Has "c0_slab_recip" c0SlabRecipSpec)
    (hBitMask : Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec) :
    ∀ (xs : Tup Val c0_malloc_usable_size.as) (m : Mem 64)
      (Q : Post c0_malloc_usable_size.rs) (X : XPost),
    c0MallocUsableSizeSpec xs m Q X → Func.wp Γ c0_malloc_usable_size.body xs m Q X := by
  dsimp [c0_malloc_usable_size]
  rintro ⟨h, p, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hm_inv, hQ⟩
  unfold Func.wp c0_malloc_usable_size_body
  by_cases hp0 : p = 0#64
  · sym =>
      fsteps
      tactic => simp [hp0]
  · rcases sep_ex_l.mp hm_inv with ⟨st, hm_s⟩
    rcases sep_pure_l.mp hm_s with ⟨hawf, hm_s⟩
    rcases sep_pure_l.mp hm_s with ⟨hlive_eq, hm⟩
    subst hlive_eq
    have hwf := hawf.1
    have hlay := hwf.1
    have hbm := hwf.2.1
    have hha : h = st.hdrAddr := hlay.2.2.2.2.1
    have hplen := layoutWf_pages_len hlay
    have hde := layoutWf_dataEnd_toNat hlay
    by_cases hin : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat
    · have hdb_le : st.hdr.data_base.toNat ≤ p.toNat := hin.1
      have hde_gt : p.toNat < st.hdr.data_end.toNat := hin.2
      obtain ⟨hpidx_toNat, hpo_toNat, hp_np, hpo_lt, _⟩ := heapState_decode_ptr hlay hin
      let pidxBv := BitVec.setWidth 32 ((p - st.hdr.data_base) >>> (12 : Nat))
      let poBv := BitVec.setWidth 32 ((p - st.hdr.data_base) &&& 4095#64)
      have hp_np : pidxBv.toNat < st.numPages := hp_np
      have hp_lt : pidxBv.toNat < st.pages.length := hplen ▸ hp_np
      have hpo_lt : poBv.toNat < Spec.pageSize := hpo_lt
      have hgd := getD_eq_getElem_pm st.pages hp_lt
      have hm_pm := heapMem_split_pageMeta (P := R) hha hp_lt hm
      clear hm
      generalize haMeta : st.hdr.meta_ptr + BitVec.setWidth 64 pidxBv * 48#64 = aMeta at hm_pm
      have hlive_in : st.liveAt p =
          let pm := st.pages.getD pidxBv.toNat default
          if pm.state = pageLarge ∧ poBv.toNat = 0 then some (pm.run_pages.toNat * Spec.pageSize)
          else if pm.state = pageSlab then
            let sc := pm.sc_or_ord.toNat
            if poBv.toNat % slabStride sc = 0 ∧ poBv.toNat / slabStride sc < slabCount sc ∧
               !pm.isSlotFree (poBv.toNat / slabStride sc) then some (slabStride sc) else none
          else none := by
        unfold HeapState.liveAt; rw [ite_eq_left hin]; dsimp only
        rw [← hpidx_toNat, ← hpo_toNat, List.getElem?_eq_getElem hp_lt,
          ← getD_eq_getElem_pm st.pages hp_lt]
      have hpo_and15 : (poBv &&& 15#32).toNat = poBv.toNat % 16 := by
        rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i hc_st
            have hlg : (st.pages.getD pidxBv.toNat default).state = pageLarge := by
              rw [hgd]; exact (bv8_sw32_eq_iff (by decide)).mp hc_st
            have hpo_ne0 : poBv.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
            rw [ite_eq_right hp0, hlive_in]; dsimp only
            have hnl : ¬((st.pages.getD pidxBv.toNat default).state = pageLarge ∧
                poBv.toNat = 0) := fun h => hpo_ne0 h.2
            have hns : (st.pages.getD pidxBv.toNat default).state ≠ pageSlab := by
              rw [hlg]; decide
            rw [ite_eq_right hnl, ite_eq_right hns]; rfl
        · ftactic =>
            rename_i hc_st
            have hlg : (st.pages.getD pidxBv.toNat default).state = pageLarge := by
              rw [hgd]; exact (bv8_sw32_eq_iff (by decide)).mp hc_st
            have hpo_nat0 : poBv.toNat = 0 := congrArg BitVec.toNat hc
            rw [ite_eq_right hp0, hlive_in]; dsimp only
            rw [ite_eq_left ⟨hlg, hpo_nat0⟩]; dsimp only [Option.getD]
            change (BitVec.setWidth 64 (st.pages[pidxBv.toNat]'hp_lt).run_pages <<< 12).toNat = _
            rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, ← hgd, Nat.shiftLeft_eq]
            have := (st.pages.getD pidxBv.toNat default).run_pages.isLt
            unfold Spec.pageSize; rw [Nat.mod_eq_of_lt (by omega)]
        · ftactic =>
            rename_i hc_st
            have hsl : (st.pages.getD pidxBv.toNat default).state = pageSlab := by
              rw [hgd]; exact (bv8_sw32_eq_iff (by decide)).mp hc_st
            have hlg : (st.pages.getD pidxBv.toNat default).state ≠ pageLarge := by
              rw [hsl]; decide
            let scNat := (st.pages.getD pidxBv.toNat default).sc_or_ord.toNat
            have hmod16 : poBv.toNat % 16 ≠ 0 := fun hz =>
              hc (BitVec.eq_of_toNat_eq (by
                change (poBv &&& 15#32).toNat = 0; rw [hpo_and15, hz]))
            have hal := slabStride_align16 scNat
            have hne_mod : ¬(poBv.toNat % slabStride scNat = 0) := fun h0 => by
              have hmul_eq' : poBv.toNat = slabStride scNat * (poBv.toNat / slabStride scNat) := by
                have := Nat.div_add_mod poBv.toNat (slabStride scNat); omega
              have hm : poBv.toNat % 16 = 0 := by
                rw [hmul_eq', Nat.mul_mod, hal, Nat.zero_mul, Nat.zero_mod]
              exact hmod16 hm
            rw [ite_eq_right hp0, hlive_in]; dsimp only
            rw [ite_eq_right (fun h => hlg h.1), ite_eq_left hsl,
              ite_eq_right (fun h => hne_mod h.1)]; rfl
        · ftactic =>
            rename_i hc_st
            have hsl : (st.pages.getD pidxBv.toNat default).state = pageSlab := by
              rw [hgd]; exact (bv8_sw32_eq_iff (by decide)).mp hc_st
            have hlg : (st.pages.getD pidxBv.toNat default).state ≠ pageLarge := by
              rw [hsl]; decide
            let scNat := (st.pages.getD pidxBv.toNat default).sc_or_ord.toNat
            have hsc : scNat < Spec.numClasses := ((hbm.1 pidxBv.toNat hp_lt).2.2.2 hsl).1
            have hmod0 : poBv.toNat % 16 = 0 := by
              have h1 := congrArg BitVec.toNat hc
              change (poBv &&& 15#32).toNat = 0 at h1; rwa [hpo_and15] at h1
            have hsc_bv_toNat :
                (BitVec.setWidth 32 (st.pages[pidxBv.toNat]'hp_lt).sc_or_ord).toNat =
                scNat := by
              rw [BitVec.toNat_setWidth, ← hgd,
                Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
            have hrec_eq : (((poBv >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat =
                ((poBv.toNat >>> 4) * slabRecip scNat) >>> 16 := by
              have hq : (poBv >>> 4).toNat = poBv.toNat >>> 4 := BitVec.toNat_ushiftRight poBv 4
              have hq_lt : poBv.toNat >>> 4 < 256 := by
                rw [Nat.shiftRight_eq_div_pow]; unfold Spec.pageSize at hpo_lt; omega
              have hr_le := slabRecip_le_65536 scNat
              have hr_toNat : (BitVec.ofNat 32 (slabRecip scNat)).toNat = slabRecip scNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hmul_lt : (poBv.toNat >>> 4) * slabRecip scNat < 2 ^ 32 := by
                have := Nat.mul_le_mul (show poBv.toNat >>> 4 ≤ 255 by omega) hr_le; omega
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hq, hr_toNat,
                Nat.mod_eq_of_lt hmul_lt]
            let slotNat := ((poBv.toNat >>> 4) * slabRecip scNat) >>> 16
            have hcnt_toNat : (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat := by
              have := slabCount_le_256 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hstr_toNat : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
              have := slabStride_le_2048 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            apply wp_call_of_spec; apply hStride; dsimp only [vals, Arg.val, c0SlabStrideSpec]
            rw [hsc_bv_toNat]
            apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0SlabCountSpec]
            rw [hsc_bv_toNat]
            apply wp_call_of_spec; apply hRecip; dsimp only [vals, Arg.val, c0SlabRecipSpec]
            rw [hsc_bv_toNat]
            by_cases hvalid : slotNat < slabCount scNat ∧ slotNat * slabStride scNat = poBv.toNat
            · have hiff := (slabRecip_slot_iff hsc hpo_lt).mp ⟨hmod0, hvalid.1, hvalid.2⟩
              have hs_div : poBv.toNat / slabStride scNat = slotNat := by
                have := Nat.mul_div_cancel slotNat (slabStride_pos scNat); rwa [hvalid.2] at this
              have hs256 : slotNat < 256 := by have := slabCount_le_256 scNat; omega
              have hmul_eq : BitVec.setWidth 64
                  (((poBv >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
                  BitVec.ofNat 64 (slabStride scNat) = BitVec.setWidth 64 poBv := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
                  hrec_eq, hstr_toNat, hvalid.2, Nat.mod_eq_of_lt (by have := poBv.isLt; omega)]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hslot_lt256 :
                      ((BitVec.setWidth 32 (p - st.hdr.data_base &&& 4095) >>>
                        (OfNat.ofNat 4 : Nat) * BitVec.ofNat 32 (slabRecip scNat)) >>>
                        (OfNat.ofNat 16 : Nat)).toNat < 256 := by
                    change (((poBv >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat < 256
                    rw [hrec_eq]; exact hs256
                  have hslot_eq_nat :
                      ((BitVec.setWidth 32 (p - st.hdr.data_base &&& 4095) >>>
                        (OfNat.ofNat 4 : Nat) * BitVec.ofNat 32 (slabRecip scNat)) >>>
                        (OfNat.ofNat 16 : Nat)).toNat = slotNat := hrec_eq
                  apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
                  refine ⟨hslot_lt256, ?_⟩
                  apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
                  refine ⟨hslot_lt256, ?_⟩
                  apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
                  refine ⟨hslot_lt256, ?_⟩
                  apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
                  refine ⟨hslot_lt256, ?_⟩
                  dsimp only
                  rw [hslot_eq_nat, show (0 : BitVec 32).toNat = 0 from rfl,
                    show (1 : BitVec 32).toNat = 1 from rfl,
                    show (2 : BitVec 32).toNat = 2 from rfl,
                    show (3 : BitVec 32).toNat = 3 from rfl]
                  sym =>
                    fsteps
                    · tactic =>
                        have hfree : (st.pages.getD pidxBv.toNat default).isSlotFree slotNat =
                            true := by
                          unfold C0PageMeta.isSlotFree; rw [hgd, bmTo256_getLsbD]
                          exact (bmBitMaskVal_hit_iff _ _ _ _ hs256).mp hc
                        rw [ite_eq_right hp0, hlive_in]; dsimp only
                        rw [ite_eq_right (fun h => hlg h.1), ite_eq_left hsl]
                        rw [ite_eq_right (fun h => by
                          rw [hs_div, hfree] at h; exact absurd h.2.2 (by decide))]
                        rfl
                    · tactic =>
                        have hlive_f : (st.pages.getD pidxBv.toNat default).isSlotFree slotNat =
                            false := by
                          cases hf : (st.pages.getD pidxBv.toNat default).isSlotFree slotNat
                          · rfl
                          · exfalso
                            exact ((bmBitMaskVal_hit_iff _ _ _ _ hs256).mpr (by
                              change bmIsSet (c0ArrToBm _) _
                              rw [← bmTo256_getLsbD, ← hgd]; exact hf)) hc
                        rw [ite_eq_right hp0, hlive_in]; dsimp only
                        rw [ite_eq_right (fun h => hlg h.1), ite_eq_left hsl,
                          ite_eq_left ⟨hiff.1, hiff.2, by rw [hs_div, hlive_f]; rfl⟩]
                        exact hstr_toNat
            · have hnot := mt (slabRecip_slot_iff hsc hpo_lt).mpr (fun h => hvalid ⟨h.2.1, h.2.2⟩)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [ite_eq_right hp0, hlive_in]; dsimp only
                    rw [ite_eq_right (fun h => hlg h.1), ite_eq_left hsl,
                      ite_eq_right (fun h => hnot ⟨h.1, h.2.1⟩)]; rfl
                · ftactic =>
                    rw [ite_eq_right hp0, hlive_in]; dsimp only
                    rw [ite_eq_right (fun h => hlg h.1), ite_eq_left hsl,
                      ite_eq_right (fun h => hnot ⟨h.1, h.2.1⟩)]; rfl
                · ftactic =>
                    rename_i hc_lt
                    exfalso; apply hvalid
                    have hle_c := slabCount_le_256 scNat
                    change ¬(slabCount scNat % 2 ^ 32 ≤
                      (((poBv >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat) at hc_lt
                    rw [hrec_eq] at hc_lt
                    have hlt_s : slotNat < slabCount scNat := by omega
                    refine ⟨hlt_s, ?_⟩
                    have h1 := congrArg BitVec.toNat hc
                    change (BitVec.setWidth 64
                        (((poBv >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
                        BitVec.ofNat 64 (slabStride scNat)).toNat =
                      (BitVec.setWidth 64 poBv).toNat at h1
                    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
                      hrec_eq, hstr_toNat] at h1
                    have hlt64 : slotNat * slabStride scNat < 2 ^ 64 := by
                      have hmul := Nat.mul_le_mul (show slotNat ≤ 256 by omega)
                        (slabStride_le_2048 scNat)
                      omega
                    rwa [Nat.mod_eq_of_lt hlt64] at h1
        · ftactic =>
            rename_i hc_lg
            have hlg : (st.pages.getD pidxBv.toNat default).state ≠ pageLarge := fun h =>
              hc_lg (by rw [← hgd, h]; rfl)
            have hsl : (st.pages.getD pidxBv.toNat default).state ≠ pageSlab := fun h =>
              hc (by rw [← hgd, h]; rfl)
            rw [ite_eq_right hp0, hlive_in]; dsimp only
            rw [ite_eq_right (fun h => hlg h.1), ite_eq_right hsl]; rfl
    · have hm_hdr := heapMem_split_hdr hha hm
      by_cases hlt_db : p.toNat < st.hdr.data_base.toNat
      · sym =>
          fsteps
          tactic =>
            rw [ite_eq_right hp0]; unfold HeapState.liveAt; rw [ite_eq_right hin]; rfl
      · have hge_de : st.hdr.data_end.toNat ≤ p.toNat := by
          unfold HeapState.dataBase HeapState.dataEnd at hin; omega
        sym =>
          fsteps
          tactic =>
            rw [ite_eq_right hp0]; unfold HeapState.liveAt; rw [ite_eq_right hin]; rfl

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
