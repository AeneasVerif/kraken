/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Spec.Buddy
import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
import Kraken.Separation

/-!
# WP Soundness Proof for `c0_buddy_free_range` (`Proofs/Buddy/c0_buddy_free_range.lean`)

Verifies `c0_buddy_free_range_body` against `c0BuddyFreeRangeSpec` (`Γ`-parametric in
`c0_buddy_free`, `framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Proofs.Buddy

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

private structure FreeRangeInv (h poolBase : BitVec 64) (poolCap : Nat)
    (st : HeapState) (rem0 : BitVec 32) (ex : Nat → Prop)
    (cur rem : Nat) (stC : HeapState) : Prop where
  lay   : stC.LayoutWf h poolBase poolCap
  bm    : stC.BuddyMetaWf
  nob   : NoFreeBuddies stC.pages
  same  : stC.SameLayout st
  fpCnt : stC.hdr.free_pages.toNat = freePagesCount stC.pages
  fpSum : stC.hdr.free_pages.toNat + rem = st.hdr.free_pages.toNat + rem0.toNat
  bound : cur + rem ≤ st.numPages
  unc   : 0 < rem → RangeUnclaimed stC.pages cur rem
  cov   : CoveredOutside stC.pages (fun j => ex j ∨ (cur ≤ j ∧ j < cur + rem))
  live  : stC.liveAt = st.liveAt

private theorem free_range_ord_valid {cur rem ord : BitVec 32} (hrem : 0 < rem.toNat)
    (hord_le_max : ord.toNat ≤ 31 - rem.clz.toNat)
    (hord_ctz : cur = 0#32 ∨ ord.toNat ≤ cur.reverse.clz.toNat) :
    0 < 1 <<< ord.toNat ∧
    1 <<< ord.toNat ≤ rem.toNat ∧
    cur.toNat % (1 <<< ord.toNat) = 0 := by
  have hrem_ne : rem ≠ 0#32 := by
    intro h; rw [h] at hrem; simp at hrem
  have ⟨_, hclz_pow⟩ := bv32_clz_pow_le hrem_ne
  have hpos : 0 < 1 <<< ord.toNat := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
  have hle_rem : 1 <<< ord.toNat ≤ rem.toNat := by
    have hpow : 1 <<< ord.toNat ≤ 1 <<< (31 - rem.clz.toNat) := by
      rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow]
      exact Nat.pow_le_pow_right (by decide) hord_le_max
    omega
  have halign : cur.toNat % (1 <<< ord.toNat) = 0 := by
    rcases hord_ctz with rfl | hle_ctz
    · simp
    · by_cases hc0 : cur = 0#32
      · subst hc0; simp
      · exact (bv32_ctz_dvd hc0 hle_ctz).2
  exact ⟨hpos, hle_rem, halign⟩

private theorem free_range_call_prep {h poolBase : BitVec 64} {poolCap cur rem : Nat}
    {st stC : HeapState} {rem0 ord : BitVec 32} {ex : Nat → Prop}
    (hinv : FreeRangeInv h poolBase poolCap st rem0 ex cur rem stC)
    (hfp_le0 : st.hdr.free_pages.toNat + rem0.toNat ≤ st.numPages)
    (hstep_pos : 0 < 1 <<< ord.toNat) (hstep_le : 1 <<< ord.toNat ≤ rem) :
    let step := 1 <<< ord.toNat
    let pm0 := stC.pages.getD cur default
    let pages0 := stC.pages.set cur
      { pm0 with state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
    cur + step ≤ stC.numPages ∧
    stC.hdr.free_pages.toNat + step ≤ stC.numPages ∧
    pm0.state = pageInterior ∧
    RangeUnclaimed pages0 cur step ∧
    (0 < rem - step → RangeUnclaimed pages0 (cur + step) (rem - step)) ∧
    CoveredOutside pages0
      (fun j => (ex j ∨ (cur + step ≤ j ∧ j < cur + rem)) ∨ (cur ≤ j ∧ j < cur + step)) ∧
    stC.liveAt.erase (stC.pageAddr cur) = st.liveAt ∧
    region (st.pageAddr cur) (rem * pageSize) =
      (region (stC.pageAddr cur) (step * pageSize) ⋆
        region (st.pageAddr (cur + step)) ((rem - step) * pageSize)) := by
  dsimp only
  have hnpC : stC.numPages = st.numPages := by
    unfold HeapState.numPages; rw [(sameLayout_symm hinv.same).2.2.2.2.2.2.2.2.2.2.1]
  have hplenC : stC.pages.length = st.numPages := by
    rw [hinv.lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnpC]
  have hrem_pos : 0 < rem := by omega
  have hunc := hinv.unc hrem_pos
  have hcur_lt : cur < stC.pages.length := by have := hunc.1; omega
  have hpm_int : (stC.pages.getD cur default).state = pageInterior :=
    hunc.2.1 cur (Nat.le_refl _) (by omega)
  let pm0 := stC.pages.getD cur default
  let pmInt : C0PageMeta := { pm0 with state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
  let pages0 := stC.pages.set cur pmInt
  have hsame_state : ∀ q, (pages0.getD q default).state = (stC.pages.getD q default).state := by
    intro q
    by_cases hqc : q = cur
    · subst hqc; rw [getD_set_self_pm stC.pages hcur_lt pmInt, hpm_int]
    · rw [getD_set_ne_pm stC.pages hqc pmInt]
  have hsame_span :
      ∀ q, blockSpan (pages0.getD q default) = blockSpan (stC.pages.getD q default) := by
    intro q
    by_cases hqc : q = cur
    · subst hqc
      rw [getD_set_self_pm stC.pages hcur_lt pmInt]
      unfold blockSpan; rw [hpm_int]
      have h1 : pageInterior ≠ pageFree := by decide
      have h2 : pageInterior ≠ pageLarge := by decide
      have h3 : pageInterior ≠ pageSlab := by decide
      simp [h1, h2, h3, pmInt]
    · rw [getD_set_ne_pm stC.pages hqc pmInt]
  have hunc_eq : RangeUnclaimed stC.pages cur ((1 <<< ord.toNat) + (rem - (1 <<< ord.toNat))) := by
    rwa [Nat.add_sub_of_le hstep_le]
  have hunc_left : RangeUnclaimed pages0 cur (1 <<< ord.toNat) :=
    RangeUnclaimed.congr (List.length_set) (RangeUnclaimed.split_left hunc_eq)
      (fun q h1 h2 => by rw [hsame_state]; exact (RangeUnclaimed.split_left hunc_eq).2.1 q h1 h2)
      (fun i hi hne => by
        rw [hsame_span]
        exact (RangeUnclaimed.split_left hunc_eq).2.2 i hi (by rwa [← hsame_state]))
  have hunc_right : 0 < rem - (1 <<< ord.toNat) →
      RangeUnclaimed pages0 (cur + (1 <<< ord.toNat)) (rem - (1 <<< ord.toNat)) := fun _ =>
    RangeUnclaimed.congr (List.length_set) (RangeUnclaimed.split_right hunc_eq)
      (fun q h1 h2 => by rw [hsame_state]; exact (RangeUnclaimed.split_right hunc_eq).2.1 q h1 h2)
      (fun i hi hne => by
        rw [hsame_span]
        exact (RangeUnclaimed.split_right hunc_eq).2.2 i hi (by rwa [← hsame_state]))
  have hcov0 : CoveredOutside pages0
      (fun j => (ex j ∨ (cur + (1 <<< ord.toNat) ≤ j ∧ j < cur + rem)) ∨
        (cur ≤ j ∧ j < cur + (1 <<< ord.toNat))) := by
    intro j hj
    rw [List.length_set] at hj
    rcases hinv.cov j hj with (hex | hin) | ⟨i, hile, hilt, hine, hispan⟩
    · exact Or.inl (Or.inl (Or.inl hex))
    · by_cases hlt : j < cur + (1 <<< ord.toNat)
      · exact Or.inl (Or.inr ⟨hin.1, hlt⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨by omega, hin.2⟩))
    · right
      refine ⟨i, hile, by rw [List.length_set]; exact hilt, ?_, ?_⟩
      · rw [hsame_state]; exact hine
      · rw [hsame_span]; exact hispan
  have hlive_erase : stC.liveAt.erase (stC.pageAddr cur) = st.liveAt := by
    have hnone : stC.liveAt (stC.pageAddr cur) = none :=
      liveAt_pageAddr_of_nonlive hinv.lay (by omega)
        (by rw [hpm_int]; decide) (by rw [hpm_int]; decide)
    rw [← hinv.live]
    funext p
    by_cases hp : p = stC.pageAddr cur
    · subst hp; simp [AllocMap.erase, hnone]
    · simp [AllocMap.erase, hp]
  have hpaC : stC.pageAddr cur = st.pageAddr cur := by
    unfold HeapState.pageAddr HeapState.dataBase
    rw [(sameLayout_symm hinv.same).2.2.2.2.2.1]
  have hreg_split : region (st.pageAddr cur) (rem * pageSize) =
      (region (stC.pageAddr cur) ((1 <<< ord.toNat) * pageSize) ⋆
        region (st.pageAddr (cur + (1 <<< ord.toNat))) ((rem - (1 <<< ord.toNat)) * pageSize)) := by
    have hnp_max : st.numPages ≤ maxPages := by
      rw [← hnpC]; exact hinv.lay.2.2.2.2.2.2.2.2.2.1
    have hfit : rem * pageSize ≤ 2 ^ 64 := by
      have := hinv.bound; unfold pageSize maxPages at *; omega
    have hsum : (1 <<< ord.toNat) * pageSize + (rem - (1 <<< ord.toNat)) * pageSize =
        rem * pageSize := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hstep_le]
    rw [hpaC, pageAddr_add]
    exact (region_merge_eq hsum hfit).symm
  exact ⟨by have := hinv.bound; omega, by have := hinv.fpSum; omega, hpm_int,
    hunc_left, hunc_right, hcov0, hlive_erase, hreg_split⟩

/-- Canonical `Γ`-parametric WP soundness proof for `c0_buddy_free_range`. -/
public theorem c0_buddy_free_range_wp (Γ : Env)
    (hFree : Γ.Has "c0_buddy_free" c0BuddyFreeSpec) :
    ∀ (xs : Tup Val c0_buddy_free_range.as) (m : Mem 64)
      (Q : Post c0_buddy_free_range.rs) (X : XPost),
    c0BuddyFreeRangeSpec xs m Q X → Func.wp Γ c0_buddy_free_range.body xs m Q X := by
  dsimp [c0_buddy_free_range]
  rintro ⟨h, cur0, rem0, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, ex, R, hlay, hbm, hnob, hfp, hbound0, hfp_le0, hunc0, hcov0, hm, hQ⟩
  have hnp_max : st.numPages ≤ maxPages := hlay.2.2.2.2.2.2.2.2.2.1
  unfold Func.wp c0_buddy_free_range_body
  refine wp_while_record (ts := [i32, i32]) (α := Nat × Nat × HeapState)
    (fun (cur, rem, _) => (BitVec.ofNat 32 cur, BitVec.ofNat 32 rem, ()))
    (fun (_, rem, _) => rem)
    (fun (cur, rem, stC) => FreeRangeInv h poolBase poolCap st rem0 ex cur rem stC)
    (fun (cur, rem, stC) => heapMem stC ⋆ region (st.pageAddr cur) (rem * pageSize))
    R
    (fun L hL => by
      dsimp only [wp, vals, Arg.val]
      have hcur_bv : BitVec.ofNat 32 cur0.toNat = cur0 := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hrem_bv : BitVec.ofNat 32 rem0.toNat = rem0 := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [← hcur_bv, ← hrem_bv]
      exact hL (cur0.toNat, rem0.toNat, st) m
        { lay := hlay, bm := hbm, nob := hnob, same := sameLayout_refl st,
          fpCnt := hfp, fpSum := rfl, bound := hbound0, unc := fun _ => hunc0,
          cov := hcov0, live := rfl }
        (by dsimp only; framecalc using hm))
    (fun L (cur, rem, stC) ml hinv hml ih => by
      dsimp only [Blocks.get] at hinv hml ⊢
      have hcur_toNat : (BitVec.ofNat 32 cur).toNat = cur :=
        ofNat32_toNat_of_le (by have := hinv.bound; omega)
      have hrem_toNat : (BitVec.ofNat 32 rem).toNat = rem :=
        ofNat32_toNat_of_le (by have := hinv.bound; omega)
      by_cases hrem_pos : 0 < rem
      · have hrem_ne : BitVec.ofNat 32 rem ≠ 0#32 := by
          intro hz; have := congrArg BitVec.toNat hz; rw [hrem_toNat] at this; simp at this; omega
        have ⟨hclz_le, _⟩ := bv32_clz_pow_le hrem_ne
        have hmax_toNat : (31#32 - (BitVec.ofNat 32 rem).clz).toNat =
            31 - (BitVec.ofNat 32 rem).clz.toNat := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hclz_le)]; rfl
        have hcond_pos : (0#32 : BitVec 32).ult (BitVec.ofNat 32 rem) = true := by
          simp only [BitVec.ult, hrem_toNat, show (0#32 : BitVec 32).toNat = 0 from rfl]
          exact decide_eq_true hrem_pos
        sym =>
          fsteps_nogrp
          ftactic =>
            -- Join 1: `ord = (cur == 0u) ? max_by_rem : c0_ctz32(cur)`
            refine wp_join_state1 (t := i32) (α := BitVec 32) id
              (fun ord0 m1 => m1 = ml ∧
                (BitVec.ofNat 32 cur = 0#32 → ord0.toNat ≤ 31 - (BitVec.ofNat 32 rem).clz.toNat) ∧
                (BitVec.ofNat 32 cur ≠ 0#32 → ord0.toNat ≤ (BitVec.ofNat 32 cur).reverse.clz.toNat))
              (fun _J1 ord0 m1 ⟨hm1, h1z, h1nz⟩ => by
                subst m1
                dsimp only [Blocks.get, id]
                -- Join 2: `if (ord > max_by_rem) { ord = max_by_rem; }`
                refine wp_join_state1 (t := i32) (α := BitVec 32) id
                  (fun ord1 m2 => m2 = ml ∧
                    ord1.toNat ≤ 31 - (BitVec.ofNat 32 rem).clz.toNat ∧
                    (BitVec.ofNat 32 cur = 0#32 ∨
                      ord1.toNat ≤ (BitVec.ofNat 32 cur).reverse.clz.toNat))
                  (fun _J2 ord1 m2 ⟨hm2, h2max, h2ctz⟩ => by
                    subst m2
                    dsimp only [Blocks.get, id]
                    -- Join 3: `if (ord >= C0_NUM_ORDERS) { ord = C0_NUM_ORDERS - 1u; }`
                    refine wp_join_state1 (t := i32) (α := BitVec 32) id
                      (fun ord2 m3 => m3 = ml ∧
                        ord2.toNat < numOrders ∧
                        ord2.toNat ≤ 31 - (BitVec.ofNat 32 rem).clz.toNat ∧
                        (BitVec.ofNat 32 cur = 0#32 ∨
                          ord2.toNat ≤ (BitVec.ofNat 32 cur).reverse.clz.toNat))
                      (fun _J3 ord2 m3 ⟨hm3, h3ord, h3max, h3ctz⟩ => by
                        subst m3
                        dsimp only [Blocks.get, id]
                        have ⟨hstep_pos, hstep_le, halign⟩ :=
                          free_range_ord_valid (cur := BitVec.ofNat 32 cur)
                            (rem := BitVec.ofNat 32 rem) (by rw [hrem_toNat]; exact hrem_pos)
                            h3max h3ctz
                        rw [hrem_toNat] at hstep_le
                        rw [hcur_toNat] at halign
                        have ⟨hbC, hfpC_le, hpm_int, hunc_l, hunc_r, hcov_f, hlive_er, hreg_sp⟩ :=
                          free_range_call_prep hinv hfp_le0 hstep_pos hstep_le
                        apply wp_call_of_spec
                        apply hFree
                        dsimp only [vals, Arg.val]
                        refine ⟨poolBase, poolCap, stC,
                          fun j => ex j ∨ (cur + (1 <<< ord2.toNat) ≤ j ∧ j < cur + rem),
                          region (st.pageAddr (cur + (1 <<< ord2.toNat)))
                            ((rem - (1 <<< ord2.toNat)) * pageSize) ⋆ R,
                          hinv.lay, hinv.bm, hinv.nob, hinv.fpCnt, h3ord,
                          by rw [hcur_toNat]; exact halign,
                          by rw [hcur_toNat]; exact hbC,
                          hfpC_le,
                          by rw [hcur_toNat]; exact Or.inl hpm_int,
                          by rw [hcur_toNat]; exact hunc_l,
                          by rw [hcur_toNat]; exact hcov_f,
                          by rw [hcur_toNat]; rw [hreg_sp] at hml; framecalc using hml, ?_⟩
                        intro stN mN hlayN hbmN hnobN hsameN hfpN_add hfpN_cnt hcovN
                          hdisjN hliveN hmN
                        rw [hcur_toNat] at hdisjN hliveN
                        have hinvN : FreeRangeInv h poolBase poolCap st rem0 ex
                            (cur + (1 <<< ord2.toNat)) (rem - (1 <<< ord2.toNat)) stN :=
                          { lay := hlayN
                            bm := hbmN
                            nob := hnobN
                            same := sameLayout_trans hsameN hinv.same
                            fpCnt := hfpN_cnt
                            fpSum := by have := hinv.fpSum; omega
                            bound := by have := hinv.bound; omega
                            unc := fun hpos =>
                              hdisjN (cur + (1 <<< ord2.toNat)) (rem - (1 <<< ord2.toNat)) hpos
                                (Or.inl (Nat.le_refl _)) (hunc_r hpos)
                            cov := fun j hj => by
                              rcases hcovN j hj with (hex | hin) | hc
                              · exact Or.inl (Or.inl hex)
                              · exact Or.inl (Or.inr ⟨hin.1, by omega⟩)
                              · exact Or.inr hc
                            live := hliveN.trans hlive_er }
                        have hsh32 : ((1 : BitVec 32) <<< (ord2.toNat % 32)) =
                            BitVec.ofNat 32 (1 <<< ord2.toNat) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [Nat.mod_eq_of_lt (by unfold numOrders at h3ord; omega),
                            BitVec.toNat_shiftLeft,
                            show ((1 : BitVec 32) : BitVec 32).toNat = 1 from rfl,
                            BitVec.toNat_ofNat]
                        have hcurN_bv :
                            BitVec.ofNat 32 cur + ((1 : BitVec 32) <<< (ord2.toNat % 32)) =
                            BitVec.ofNat 32 (cur + (1 <<< ord2.toNat)) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [hsh32, BitVec.toNat_add, hcur_toNat,
                            ofNat32_toNat_of_lt (by
                              rw [shiftLeft_one_eq_pow]
                              exact Nat.pow_lt_pow_right (by decide)
                                (by unfold numOrders at h3ord; omega)),
                            BitVec.toNat_ofNat]
                        have hremN_bv :
                            BitVec.ofNat 32 rem - ((1 : BitVec 32) <<< (ord2.toNat % 32)) =
                            BitVec.ofNat 32 (rem - (1 <<< ord2.toNat)) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [hsh32, BitVec.toNat_sub_of_le (by
                              rw [BitVec.le_def, hrem_toNat,
                                ofNat32_toNat_of_lt (by
                                  rw [shiftLeft_one_eq_pow]
                                  exact Nat.pow_lt_pow_right (by decide)
                                    (by unfold numOrders at h3ord; omega))]
                              exact hstep_le),
                            hrem_toNat,
                            ofNat32_toNat_of_lt (by
                              rw [shiftLeft_one_eq_pow]
                              exact Nat.pow_lt_pow_right (by decide)
                                (by unfold numOrders at h3ord; omega)),
                            BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by
                              have := hinv.bound; unfold maxPages at hnp_max; omega)]
                        sym =>
                          fsteps
                          tactic =>
                            rw [hcurN_bv, hremN_bv]
                            exact ih (cur + (1 <<< ord2.toNat), rem - (1 <<< ord2.toNat), stN) mN
                              (by dsimp only; omega) hinvN (by dsimp only; framecalc using hmN))
                      (fun J3 hJ3 => by
                        sym =>
                          fsteps
                          · tactic =>
                              have h24 : (24 : BitVec 32).toNat = 24 := rfl
                              have h23 : ((24 : BitVec 32) - 1).toNat = 23 := rfl
                              refine ⟨rfl, by rw [h23]; unfold numOrders; decide, ?_, ?_⟩
                              · rw [h23]; omega
                              · rcases h2ctz with hz | hctz
                                · exact Or.inl hz
                                · right; rw [h23]; omega
                          · tactic =>
                              have h24 : (24 : BitVec 32).toNat = 24 := rfl
                              exact ⟨rfl, by unfold numOrders; omega, h2max, h2ctz⟩))
                  (fun J2 hJ2 => by
                    have hmax_toNat' : ((31 : BitVec 32) - (BitVec.ofNat 32 rem).clz).toNat =
                        31 - (BitVec.ofNat 32 rem).clz.toNat := hmax_toNat
                    have hsub31 : (2 ^ 32 - (BitVec.ofNat 32 rem).clz.toNat +
                        (31 : BitVec 32).toNat) % 2 ^ 32 =
                        31 - (BitVec.ofNat 32 rem).clz.toNat := by
                      change (2 ^ 32 - _ + 31) % 2 ^ 32 = _; omega
                    sym =>
                      fsteps
                      · tactic =>
                          refine ⟨rfl, by rw [hmax_toNat']; exact Nat.le_refl _, ?_⟩
                          by_cases hcz : BitVec.ofNat 32 cur = 0#32
                          · exact Or.inl hcz
                          · right; have := h1nz hcz; rw [hmax_toNat']; omega
                      · tactic =>
                          refine ⟨rfl, by omega, ?_⟩
                          by_cases hcz : BitVec.ofNat 32 cur = 0#32
                          · exact Or.inl hcz
                          · exact Or.inr (h1nz hcz)))
              (fun J1 hJ1 => by
                have hmax_toNat' : ((31 : BitVec 32) - (BitVec.ofNat 32 rem).clz).toNat =
                    31 - (BitVec.ofNat 32 rem).clz.toNat := hmax_toNat
                sym =>
                  fsteps
                  · tactic =>
                      refine ⟨rfl, fun _ => by rw [hmax_toNat']; exact Nat.le_refl _, fun hne => ?_⟩
                      exact absurd hc hne
                  · tactic =>
                      refine ⟨rfl, fun hz => absurd hz hc, fun _ => ?_⟩
                      change (BitVec.ofNat 32 cur).reverse.clz.toNat ≤ _
                      exact Nat.le_refl _)
      · have hrem0 : rem = 0 := by omega
        subst hrem0
        sym =>
          fsteps
          tactic =>
            have hcov_ex : CoveredOutside stC.pages ex := fun j hj => by
              rcases hinv.cov j hj with (hex | hbad) | hc
              · exact Or.inl hex
              · omega
              · exact Or.inr hc
            have hml' : (heapMem stC ⋆ R) ml := by
              rw [Nat.zero_mul, region_zero] at hml; framecalc using hml
            exact hQ stC ml hinv.lay hinv.bm hinv.nob hinv.same
              (by have := hinv.fpSum; omega) hinv.fpCnt hcov_ex hinv.live hml')

end LeanQbe.T.Std.Alloc.Proofs.Buddy
