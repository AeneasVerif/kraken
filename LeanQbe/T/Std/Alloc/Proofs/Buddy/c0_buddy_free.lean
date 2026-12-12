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
# WP Soundness Proof for `c0_buddy_free` (`Proofs/Buddy/c0_buddy_free.lean`)

Verifies `c0_buddy_free_body` against `c0BuddyFreeSpec` (`Γ`-parametric in `c0_buddy_unlink`
and `c0_buddy_push`, `framecalc.check true`, `<= std3`).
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

private theorem sep_swap12_bf (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem bf_repack_st0
    {Hdr PM Pre BH SH Flg Take Drop Data Slack Reg R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hdr ⋆ (PM ⋆ (Pre ⋆ BH ⋆ SH ⋆ Flg ⋆ Take ⋆ Drop ⋆ Data ⋆ Slack ⋆ (Reg ⋆ R)))) m) :
    ((Pre ⋆ Hdr ⋆ BH ⋆ SH ⋆ Flg ⋆ (PM ⋆ (Take ⋆ Drop)) ⋆ Data ⋆ Slack) ⋆ Reg ⋆ R) m := by
  have h0 :
      (Hdr ⋆ (PM ⋆ (Pre ⋆ (BH ⋆ (SH ⋆ (Flg ⋆ (Take ⋆ (Drop ⋆ (Data ⋆ (Slack ⋆ (Reg ⋆ R)))))))))))
        m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_bf PM Pre, sep_swap12_bf PM BH, sep_swap12_bf PM SH, sep_swap12_bf PM Flg,
    sep_swap12_bf Hdr Pre] at h0
  simpa only [sep_assoc] using h0

private theorem bf_merge_reg {H RegBud RegCur RegRoot R : Mem 64 → Prop} {m : Mem 64}
    (hreg : (RegCur ⋆ RegBud) = RegRoot)
    (hm : (H ⋆ RegBud ⋆ (RegCur ⋆ R)) m) :
    (H ⋆ RegRoot ⋆ R) m := by
  rw [sep_comm RegCur RegBud] at hreg
  have h0 : (H ⋆ ((RegBud ⋆ RegCur) ⋆ R)) m := by simpa only [sep_assoc] using hm
  rw [hreg] at h0
  rwa [← sep_assoc] at h0

/-- Structured loop invariant for `c0_buddy_free`'s XOR coalescing loop. -/
private def FreeLoopInv (h poolBase : BitVec 64) (poolCap : Nat)
    (st : HeapState) (pidx ord : BitVec 32) (ex : Nat → Prop)
    (pages0 : List C0PageMeta) (cur curOrd : Nat) (stC : HeapState) : Prop :=
  curOrd < numOrders ∧
  cur % (1 <<< curOrd) = 0 ∧
  cur + (1 <<< curOrd) ≤ st.numPages ∧
  stC.LayoutWf h poolBase poolCap ∧
  stC.BuddyMetaWf ∧
  stC.SameLayout st ∧
  NoFreeBuddies stC.pages ∧
  stC.hdr.free_pages.toNat = st.hdr.free_pages.toNat + (1 <<< ord.toNat) ∧
  freePagesCount stC.pages + (1 <<< curOrd) = stC.hdr.free_pages.toNat ∧
  RangeUnclaimed stC.pages cur (1 <<< curOrd) ∧
  CoveredOutside stC.pages (fun j => ex j ∨ (cur ≤ j ∧ j < cur + (1 <<< curOrd))) ∧
  (∀ lo len, 0 < len →
    (pidx.toNat + (1 <<< ord.toNat) ≤ lo ∨ lo + len ≤ pidx.toNat) →
    RangeUnclaimed pages0 lo len →
    (cur + (1 <<< curOrd) ≤ lo ∨ lo + len ≤ cur) ∧ RangeUnclaimed stC.pages lo len) ∧
  stC.liveAt = st.liveAt.erase (st.pageAddr pidx.toNat)

/-- Break condition for `c0_buddy_free`: `FreeLoopInv` plus no coalescable free XOR buddy. -/
private def FreeBrkInv (h poolBase : BitVec 64) (poolCap : Nat)
    (st : HeapState) (pidx ord : BitVec 32) (ex : Nat → Prop)
    (pages0 : List C0PageMeta) (cur curOrd : Nat) (stC : HeapState) : Prop :=
  FreeLoopInv h poolBase poolCap st pidx ord ex pages0 cur curOrd stC ∧
  (curOrd + 1 < numOrders →
    (cur ^^^ (1 <<< curOrd)) + (1 <<< curOrd) ≤ st.numPages →
    ¬ ((stC.pages.getD (cur ^^^ (1 <<< curOrd)) default).state = pageFree ∧
       (stC.pages.getD (cur ^^^ (1 <<< curOrd)) default).sc_or_ord.toNat = curOrd))

/-- Step 0: clearing `meta[pidx]` to `pageInterior` + adding `2^ord` to `h->free_pages` establishes
`FreeLoopInv`. -/
private theorem free_entry_state {h poolBase : BitVec 64} {poolCap : Nat}
    {st : HeapState} {pidx ord : BitVec 32} {ex : Nat → Prop}
    (hlay : st.LayoutWf h poolBase poolCap) (hbm : st.BuddyMetaWf)
    (hnob : NoFreeBuddies st.pages) (hfp : st.hdr.free_pages.toNat = freePagesCount st.pages)
    (hord : ord.toNat < numOrders) (halign : pidx.toNat % (1 <<< ord.toNat) = 0)
    (hbound : pidx.toNat + (1 <<< ord.toNat) ≤ st.numPages)
    (hfp_le : st.hdr.free_pages.toNat + (1 <<< ord.toNat) ≤ st.numPages)
    (hpm_kind : (st.pages.getD pidx.toNat default).state = pageInterior ∨
      ((st.pages.getD pidx.toNat default).state = pageLarge ∧
        (st.pages.getD pidx.toNat default).run_pages.toNat = 1 <<< ord.toNat))
    (hunc0 : RangeUnclaimed
      (st.pages.set pidx.toNat
        { st.pages.getD pidx.toNat default with
          state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 })
      pidx.toNat (1 <<< ord.toNat))
    (hcov0 : CoveredOutside
      (st.pages.set pidx.toNat
        { st.pages.getD pidx.toNat default with
          state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 })
      (fun j => ex j ∨ (pidx.toNat ≤ j ∧ j < pidx.toNat + (1 <<< ord.toNat)))) :
    let pages0 := st.pages.set pidx.toNat
      { st.pages.getD pidx.toNat default with
        state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
    let hdr0 := C0HeapHdr.set_free_pages st.hdr
      (st.hdr.free_pages + BitVec.ofNat 32 (1 <<< ord.toNat))
    let st0 : HeapState := { st with hdr := hdr0, pages := pages0 }
    FreeLoopInv h poolBase poolCap st pidx ord ex pages0 pidx.toNat ord.toNat st0 ∧
    dataPagesMem st.dataBase pages0 st.pages.length =
      dataPagesMem st.dataBase st.pages st.pages.length := by
  dsimp only
  have hpos : 0 < 1 <<< ord.toNat := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
  have hplen := layoutWf_pages_len hlay
  have hnp_max := layoutWf_numPages_le_max hlay
  have hbh := layoutWf_buddyHeads_len hlay
  have hp_lt : pidx.toNat < st.pages.length := by omega
  let pm0 := { st.pages.getD pidx.toNat default with
    state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
  let pages0 := st.pages.set pidx.toNat pm0
  let hdr0 := C0HeapHdr.set_free_pages st.hdr
    (st.hdr.free_pages + BitVec.ofNat 32 (1 <<< ord.toNat))
  let st0 : HeapState := { st with hdr := hdr0, pages := pages0 }
  have hnot_free : (st.pages.getD pidx.toNat default).state ≠ pageFree := by
    rcases hpm_kind with hi | ⟨hl, _⟩
    · rw [hi]; decide
    · rw [hl]; decide
  have hnot_slab : (st.pages.getD pidx.toNat default).state ≠ pageSlab := by
    rcases hpm_kind with hi | ⟨hl, _⟩
    · rw [hi]; decide
    · rw [hl]; decide
  have hp_not_bl : ∀ k : Fin 24, pidx.toNat ∉ st.buddyLists k := fun k hm =>
    hnot_free (((hbm.2.1 k).2.2.2 pidx.toNat).mp hm).2.1
  have hp_not_sl : ∀ sc : Fin 23, pidx.toNat ∉ st.slabLists sc := fun sc hm =>
    hnot_slab (((hbm.2.2.2.1 sc).2.2.2 pidx.toNat).mp hm).2.1
  have hsame0 : st0.SameLayout st :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlay0 : st0.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameLayout hlay hsame0 (by rw [List.length_set]) hbh
  have hbw0 : PagesBlockWf pages0 := (PagesBlockWf.clear_block hbm.1 hp_lt pm0 rfl).1
  have hbm0 : st0.BuddyMetaWf :=
    ⟨hbw0, fun k => ⟨PageDll.set_of_not_mem (hbm.2.1 k).1 (hp_not_bl k) pm0,
        (hbm.2.1 k).2.1, (hbm.2.1 k).2.2.1,
        buddyMem_preserved_of_meta List.length_set (hp_not_bl k)
          (fun j _ hne => by rw [getD_set_ne_pm st.pages hne pm0]; exact ⟨rfl, rfl⟩)
          (fun hfr => by rw [getD_set_self_pm st.pages hp_lt pm0] at hfr; nomatch hfr)
          (hbm.2.1 k).2.2.2⟩,
      hbm.2.2.1, fun sc => ⟨PageDll.set_of_not_mem (hbm.2.2.2.1 sc).1 (hp_not_sl sc) pm0,
        (hbm.2.2.2.1 sc).2.1, (hbm.2.2.2.1 sc).2.2.1,
        slabMem_preserved_of_meta List.length_set (hp_not_sl sc)
          (fun j _ hne => by rw [getD_set_ne_pm st.pages hne pm0]; exact ⟨rfl, rfl, rfl⟩)
          (fun hsl _ _ => by rw [getD_set_self_pm st.pages hp_lt pm0] at hsl; nomatch hsl)
          (hbm.2.2.2.1 sc).2.2.2⟩,
      hbm.2.2.2.2⟩
  have hnob0 : NoFreeBuddies pages0 := by
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth
    rcases hboth with ⟨hbf, hbo⟩
    simp only [pages0, List.length_set] at hi hb
    have hine : i ≠ pidx.toNat := by
      intro heq; subst heq; rw [getD_set_self_pm st.pages hp_lt pm0] at hfr; nomatch hfr
    rw [getD_set_ne_pm st.pages hine pm0] at hfr ho hb hbf hbo
    have hbne : (i ^^^ (1 <<< (st.pages.getD i default).sc_or_ord.toNat)) ≠ pidx.toNat := by
      intro heq; rw [heq, getD_set_self_pm st.pages hp_lt pm0] at hbf; nomatch hbf
    rw [getD_set_ne_pm st.pages hbne pm0] at hbf hbo
    exact hnob i hi hfr ho hb ⟨hbf, hbo⟩
  have hfp_add : hdr0.free_pages.toNat = st.hdr.free_pages.toNat + (1 <<< ord.toNat) := by
    change (st.hdr.free_pages + BitVec.ofNat 32 (1 <<< ord.toNat)).toNat = _
    have hlt32 : 1 <<< ord.toNat < 2 ^ 32 := by
      rw [shiftLeft_one_eq_pow]
      exact Nat.pow_lt_pow_right (by decide) (by unfold numOrders at hord; omega)
    rw [BitVec.toNat_add, ofNat32_toNat_of_lt hlt32,
      Nat.mod_eq_of_lt (by unfold maxPages at hnp_max; omega)]
  have hfp0 : freePagesCount pages0 = freePagesCount st.pages := by
    have h := freePagesCount_set st.pages hp_lt pm0
    have hnf2 : pm0.state ≠ pageFree := by dsimp only [pm0]; decide
    simp only [ite_eq_right hnot_free, ite_eq_right hnf2, Nat.add_zero] at h
    exact h
  have hlive0 : st0.liveAt = st.liveAt.erase (st.pageAddr pidx.toNat) :=
    liveAt_clear_to_interior (st := st) (st' := st0) hlay rfl rfl (by rw [List.length_set])
      (by omega)
      (fun j _ hne => by rw [getD_set_ne_pm st.pages hne pm0]; exact ⟨rfl, rfl, rfl, rfl⟩)
      hnot_slab (by rw [getD_set_self_pm st.pages hp_lt pm0])
  have hdata0 : dataPagesMem st.dataBase pages0 st.pages.length =
      dataPagesMem st.dataBase st.pages st.pages.length := by
    have hpm_eq : pageMem st.dataBase pidx.toNat pm0 =
        pageMem st.dataBase pidx.toNat (st.pages.getD pidx.toNat default) := by
      rw [pageMem_of_interior st.dataBase pidx.toNat rfl]
      rcases hpm_kind with hi | ⟨hl, _⟩
      · rw [pageMem_of_interior st.dataBase pidx.toNat hi]
      · rw [pageMem_of_large st.dataBase pidx.toNat hl]
    exact dataPagesMem_set_same_pageMem st.dataBase st.pages pm0 hpm_eq _
  refine ⟨⟨hord, halign, hbound, hlay0, hbm0, hsame0, hnob0, hfp_add,
    by rw [hfp0, ← hfp, hfp_add], hunc0, hcov0, fun lo len _ hdisj hru => ⟨hdisj, hru⟩, hlive0⟩,
    hdata0⟩

/-- Coalescing step lemma: after unlinking XOR buddy `buddy`, merging `[cur, cur+span)` with
`[buddy, buddy+span)` into `[root, root+2*span)` preserves `FreeLoopInv` and merges regions. -/
private theorem free_coalesce_step {h poolBase : BitVec 64} {poolCap cur curOrd : Nat}
    {st stC stN : HeapState} {pidx ord : BitVec 32} {ex : Nat → Prop} {pages0 : List C0PageMeta}
    (hinv : FreeLoopInv h poolBase poolCap st pidx ord ex pages0 cur curOrd stC)
    (hord1 : curOrd + 1 < numOrders)
    (hbuddy_bound : (cur ^^^ (1 <<< curOrd)) + (1 <<< curOrd) ≤ st.numPages)
    (hb_free : (stC.pages.getD (cur ^^^ (1 <<< curOrd)) default).state = pageFree)
    (hb_ord : (stC.pages.getD (cur ^^^ (1 <<< curOrd)) default).sc_or_ord.toNat = curOrd)
    (hlayN : stN.LayoutWf h poolBase poolCap) (hbmN : stN.BuddyMetaWf)
    (hsameN : stN.SameLayout stC) (hfpN_hdr : stN.hdr.free_pages = stC.hdr.free_pages)
    (hfpN_cnt : freePagesCount stN.pages + (1 <<< curOrd) = freePagesCount stC.pages)
    (hunc_b : RangeUnclaimed stN.pages (cur ^^^ (1 <<< curOrd)) (1 <<< curOrd))
    (hmetaN : ∀ j, j < stC.pages.length → j ≠ (cur ^^^ (1 <<< curOrd)) →
      (stN.pages.getD j default).state = (stC.pages.getD j default).state ∧
      (stN.pages.getD j default).sc_or_ord = (stC.pages.getD j default).sc_or_ord ∧
      (stN.pages.getD j default).run_pages = (stC.pages.getD j default).run_pages ∧
      (stN.pages.getD j default).free_cnt = (stC.pages.getD j default).free_cnt ∧
      (stN.pages.getD j default).bm = (stC.pages.getD j default).bm)
    (hb_intN : (stN.pages.getD (cur ^^^ (1 <<< curOrd)) default).state = pageInterior)
    (hliveN : stN.liveAt = stC.liveAt) :
    let root := cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))
    FreeLoopInv h poolBase poolCap st pidx ord ex pages0 root (curOrd + 1) stN ∧
    (region (st.pageAddr cur) ((1 <<< curOrd) * pageSize) ⋆
      region (stC.pageAddr (cur ^^^ (1 <<< curOrd))) ((1 <<< curOrd) * pageSize)) =
      region (st.pageAddr root) ((1 <<< (curOrd + 1)) * pageSize) := by
  dsimp only
  rcases hinv with ⟨_, hinv_align, hinv_bound, hinv_lay, _, hinv_same, hinv_nob,
    hinv_fpHdr, hinv_fpCnt, hinv_unc, hinv_cov, hinv_disj, hinv_live⟩
  have hsp_pos : 0 < 1 <<< curOrd := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
  have h2sp : 1 <<< (curOrd + 1) = (1 <<< curOrd) + (1 <<< curOrd) := by
    rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow, Nat.pow_succ]; omega
  have hnp_max : st.numPages ≤ maxPages := by
    have hm := hinv_lay.2.2.2.2.2.2.2.2.2.1
    have : stC.numPages = st.numPages := by
      unfold HeapState.numPages; rw [(sameLayout_symm hinv_same).2.2.2.2.2.2.2.2.2.2.1]
    omega
  have hcur_lt32 : cur < 2 ^ 32 := by unfold maxPages at hnp_max; omega
  obtain ⟨_, hb_ne_cur, hrest⟩ := dyadic_xor_buddy hord1 hinv_align
  obtain ⟨hroot_al, hcases⟩ := hrest hcur_lt32
  have hroot_bound :
      (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) + (1 <<< (curOrd + 1)) ≤ st.numPages := by
    rw [h2sp]
    rcases hcases with ⟨hc, hb⟩ | ⟨hb, hc⟩ <;> omega
  have hplenN : stN.pages.length = stC.pages.length := by
    rw [hlayN.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      show stN.numPages = stC.numPages by
        unfold HeapState.numPages; rw [(sameLayout_symm hsameN).2.2.2.2.2.2.2.2.2.2.1],
      ← hinv_lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have huncC_N : RangeUnclaimed stN.pages cur (1 <<< curOrd) := by
    refine RangeUnclaimed.congr hplenN hinv_unc (fun q hq1 hq2 => ?_) (fun i hi hne => ?_)
    · by_cases hqb : q = cur ^^^ (1 <<< curOrd)
      · subst hqb; exact hb_intN
      · rw [(hmetaN q (by have := hinv_unc.1; omega) hqb).1]; exact hinv_unc.2.1 q hq1 hq2
    · have hib : i ≠ cur ^^^ (1 <<< curOrd) := fun heq => hne (heq ▸ hb_intN)
      have ⟨ms, mo, mr, _, _⟩ := hmetaN i (by have := hinv_unc.1; omega) hib
      unfold blockSpan; rw [ms, mo, mr]; exact hinv_unc.2.2 i hi (by rwa [← ms])
  have hunc_root : RangeUnclaimed stN.pages (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd)))
      (1 <<< (curOrd + 1)) := by
    rw [h2sp]
    rcases hcases with ⟨hc, hb⟩ | ⟨hb, hc⟩
    · exact RangeUnclaimed.merge_adjacent (hc ▸ huncC_N) (hb ▸ hunc_b)
    · exact RangeUnclaimed.merge_adjacent (hb ▸ hunc_b) (hc ▸ huncC_N)
  have hcovN : CoveredOutside stN.pages
      (fun j => ex j ∨ ((cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) ≤ j ∧
        j < (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) + (1 <<< (curOrd + 1)))) := by
    intro j hj
    rw [hplenN] at hj
    by_cases hin : (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) ≤ j ∧
        j < (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) + (1 <<< (curOrd + 1))
    · exact Or.inl (Or.inr hin)
    · have hnot_cur : ¬ (cur ≤ j ∧ j < cur + (1 <<< curOrd)) := by
        rw [h2sp] at hin; rcases hcases with ⟨hc, _⟩ | ⟨_, hc⟩ <;> omega
      have hnot_b : ¬ ((cur ^^^ (1 <<< curOrd)) ≤ j ∧
          j < (cur ^^^ (1 <<< curOrd)) + (1 <<< curOrd)) := by
        rw [h2sp] at hin; rcases hcases with ⟨_, hb⟩ | ⟨hb, _⟩ <;> omega
      rcases hinv_cov j hj with (hex | hbad) | ⟨i, hile, hilt, hine, hispan⟩
      · exact Or.inl (Or.inl hex)
      · exact absurd hbad hnot_cur
      · have hib : i ≠ cur ^^^ (1 <<< curOrd) := by
          intro heq; subst heq
          unfold blockSpan at hispan
          rw [ite_eq_left hb_free, hb_ord] at hispan
          exact hnot_b ⟨hile, hispan⟩
        have ⟨ms, mo, mr, _, _⟩ := hmetaN i hilt hib
        refine Or.inr ⟨i, hile, by omega, by rw [ms]; exact hine, ?_⟩
        unfold blockSpan at hispan ⊢; rw [ms, mo, mr]; exact hispan
  have hnobN : NoFreeBuddies stN.pages := by
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth
    rcases hboth with ⟨hbf, hbo⟩
    rw [hplenN] at hi hb
    have hine : i ≠ cur ^^^ (1 <<< curOrd) := by
      intro heq; subst heq; rw [hb_intN] at hfr; nomatch hfr
    have ⟨ms, mo, _, _, _⟩ := hmetaN i hi hine
    rw [ms] at hfr; rw [mo] at ho hb hbf hbo
    have hbne : (i ^^^ (1 <<< (stC.pages.getD i default).sc_or_ord.toNat)) ≠
        cur ^^^ (1 <<< curOrd) := by
      intro heq; rw [heq, hb_intN] at hbf; nomatch hbf
    have hb_lt : i ^^^ (1 <<< (stC.pages.getD i default).sc_or_ord.toNat) < stC.pages.length := by
      have : 0 < 1 <<< (stC.pages.getD i default).sc_or_ord.toNat := by
        rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
      omega
    have ⟨bs, bo, _, _, _⟩ := hmetaN _ hb_lt hbne
    rw [bs] at hbf; rw [bo] at hbo
    exact hinv_nob i hi hfr ho hb ⟨hbf, hbo⟩
  have hdisjN : ∀ lo len, 0 < len →
      (pidx.toNat + (1 <<< ord.toNat) ≤ lo ∨ lo + len ≤ pidx.toNat) →
      RangeUnclaimed pages0 lo len →
      ((cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) + (1 <<< (curOrd + 1)) ≤ lo ∨
        lo + len ≤ (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd)))) ∧
        RangeUnclaimed stN.pages lo len := by
    intro lo len hlen_pos hdp hru0
    have ⟨hcur_disj, hruC⟩ := hinv_disj lo len hlen_pos hdp hru0
    have hb_disj : (cur ^^^ (1 <<< curOrd)) + (1 <<< curOrd) ≤ lo ∨
        lo + len ≤ (cur ^^^ (1 <<< curOrd)) := by
      by_cases hblt : (cur ^^^ (1 <<< curOrd)) < lo
      · left
        have hsp := hruC.2.2 (cur ^^^ (1 <<< curOrd)) hblt (by rw [hb_free]; decide)
        unfold blockSpan at hsp; rw [ite_eq_left hb_free, hb_ord] at hsp; exact hsp
      · right
        exact Classical.byContradiction fun hgt => by
          have hint_b := hruC.2.1 (cur ^^^ (1 <<< curOrd)) (by omega) (by omega)
          rw [hb_free] at hint_b; nomatch hint_b
    have hroot_disj : (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) + (1 <<< (curOrd + 1)) ≤ lo ∨
        lo + len ≤ (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) := by
      rw [h2sp]; rcases hcases with ⟨hc, hb⟩ | ⟨hb, hc⟩ <;> omega
    have hruN : RangeUnclaimed stN.pages lo len := by
      refine RangeUnclaimed.congr hplenN hruC (fun q hq1 hq2 => ?_) (fun i hi hne => ?_)
      · by_cases hqb : q = cur ^^^ (1 <<< curOrd)
        · subst hqb; exact hb_intN
        · rw [(hmetaN q (by have := hruC.1; omega) hqb).1]; exact hruC.2.1 q hq1 hq2
      · have hib : i ≠ cur ^^^ (1 <<< curOrd) := fun heq => hne (heq ▸ hb_intN)
        have ⟨ms, mo, mr, _, _⟩ := hmetaN i (by have := hruC.1; omega) hib
        unfold blockSpan; rw [ms, mo, mr]; exact hruC.2.2 i hi (by rwa [← ms])
    exact ⟨hroot_disj, hruN⟩
  have hpaC : stC.pageAddr (cur ^^^ (1 <<< curOrd)) = st.pageAddr (cur ^^^ (1 <<< curOrd)) := by
    unfold HeapState.pageAddr HeapState.dataBase
    rw [(sameLayout_symm hinv_same).2.2.2.2.2.1]
  have hfit_m : (1 <<< (curOrd + 1)) * pageSize ≤ 2 ^ 64 := by
    have h1 : 1 <<< (curOrd + 1) < 2 ^ 24 := by
      rw [shiftLeft_one_eq_pow]
      exact Nat.pow_lt_pow_right (by decide) (by unfold numOrders at hord1; omega)
    unfold pageSize; omega
  have hreg_m :
      (region (st.pageAddr cur) ((1 <<< curOrd) * pageSize) ⋆
        region (stC.pageAddr (cur ^^^ (1 <<< curOrd))) ((1 <<< curOrd) * pageSize)) =
      region (st.pageAddr (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))))
        ((1 <<< (curOrd + 1)) * pageSize) := by
    rw [hpaC]
    rcases hcases with ⟨hc, hb⟩ | ⟨hb, hc⟩
    · rw [hb]
      conv => lhs; arg 1; rw [hc]
      rw [pageAddr_add st _ (1 <<< curOrd)]
      exact region_merge_eq (by rw [h2sp, Nat.add_mul]) hfit_m
    · rw [sep_comm, hb]
      conv => lhs; arg 2; rw [hc]
      rw [pageAddr_add st _ (1 <<< curOrd)]
      exact region_merge_eq (by rw [h2sp, Nat.add_mul]) hfit_m
  refine ⟨⟨hord1, hroot_al, hroot_bound, hlayN, hbmN, sameLayout_trans hsameN hinv_same, hnobN,
    by rw [hfpN_hdr, hinv_fpHdr], by rw [h2sp, hfpN_hdr]; omega,
    hunc_root, hcovN, hdisjN, hliveN.trans hinv_live⟩, hreg_m⟩

/-- Final push post-state lemma for `c0_buddy_free`. -/
private theorem free_finish_push {h poolBase : BitVec 64} {poolCap cur curOrd : Nat}
    {st stC stF : HeapState} {pidx ord : BitVec 32} {ex : Nat → Prop} {pages0 : List C0PageMeta}
    (hbrk : FreeBrkInv h poolBase poolCap st pidx ord ex pages0 cur curOrd stC)
    (hlayF : stF.LayoutWf h poolBase poolCap) (hsameF : stF.SameLayout stC)
    (hfpF_hdr : stF.hdr.free_pages = stC.hdr.free_pages)
    (hfpF_cnt : freePagesCount stF.pages = freePagesCount stC.pages + (1 <<< curOrd))
    (hmetaF : ∀ j, j < stC.pages.length → j ≠ cur →
      (stF.pages.getD j default).state = (stC.pages.getD j default).state ∧
      (stF.pages.getD j default).sc_or_ord = (stC.pages.getD j default).sc_or_ord ∧
      (stF.pages.getD j default).run_pages = (stC.pages.getD j default).run_pages ∧
      (stF.pages.getD j default).free_cnt = (stC.pages.getD j default).free_cnt ∧
      (stF.pages.getD j default).bm = (stC.pages.getD j default).bm)
    (hFst : (stF.pages.getD cur default).state = pageFree)
    (hFsc : (stF.pages.getD cur default).sc_or_ord = BitVec.ofNat 8 curOrd)
    (hliveF : stF.liveAt = stC.liveAt) :
    NoFreeBuddies stF.pages ∧
    stF.SameLayout st ∧
    stF.hdr.free_pages.toNat = st.hdr.free_pages.toNat + (1 <<< ord.toNat) ∧
    stF.hdr.free_pages.toNat = freePagesCount stF.pages ∧
    CoveredOutside stF.pages ex ∧
    (∀ lo len, 0 < len →
      (pidx.toNat + (1 <<< ord.toNat) ≤ lo ∨ lo + len ≤ pidx.toNat) →
      RangeUnclaimed pages0 lo len →
      RangeUnclaimed stF.pages lo len) ∧
    stF.liveAt = st.liveAt.erase (st.pageAddr pidx.toNat) := by
  rcases hbrk with ⟨⟨hinv_ordLt, hinv_align, _, hinv_lay, hinv_bm, hinv_same, hinv_nob,
    hinv_fpHdr, hinv_fpCnt, hinv_unc, hinv_cov, hinv_disj, hinv_live⟩, hnoBuddy⟩
  have hplenC : stC.pages.length = st.numPages := by
    rw [hinv_lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    unfold HeapState.numPages; rw [(sameLayout_symm hinv_same).2.2.2.2.2.2.2.2.2.2.1]
  have hplenF : stF.pages.length = stC.pages.length := by
    rw [hlayF.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      show stF.numPages = stC.numPages by
        unfold HeapState.numPages; rw [(sameLayout_symm hsameF).2.2.2.2.2.2.2.2.2.2.1],
      ← hinv_lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hord_bv : (BitVec.ofNat 8 curOrd).toNat = curOrd := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold numOrders at hinv_ordLt; omega)]
  have hnobF : NoFreeBuddies stF.pages := by
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth
    rcases hboth with ⟨hbf, hbo⟩
    rw [hplenF] at hi hb
    by_cases hic : i = cur
    · have hio : (stF.pages.getD i default).sc_or_ord.toNat = curOrd := by
        rw [hic, hFsc, hord_bv]
      rw [hio] at ho hb hbf hbo
      rw [hic] at hb hbf hbo
      have hb_ne_c : (cur ^^^ (1 <<< curOrd)) ≠ cur := (dyadic_xor_buddy ho hinv_align).2.1
      have hb_lt : cur ^^^ (1 <<< curOrd) < stC.pages.length := by
        have : 0 < 1 <<< curOrd := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
        omega
      have ⟨bs, bo, _, _, _⟩ := hmetaF _ hb_lt hb_ne_c
      rw [bs] at hbf; rw [bo] at hbo
      exact hnoBuddy ho (by omega) ⟨hbf, hbo⟩
    · have ⟨ms, mo, _, _, _⟩ := hmetaF i hi hic
      rw [ms] at hfr; rw [mo] at ho hb hbf hbo
      by_cases hbc : (i ^^^ (1 <<< (stC.pages.getD i default).sc_or_ord.toNat)) = cur
      · rw [hbc, hFsc, hord_bv] at hbo
        have hio : (stC.pages.getD i default).sc_or_ord.toNat = curOrd := hbo.symm
        rw [hio] at ho hbc
        have hi_eq : i = cur ^^^ (1 <<< curOrd) := by
          have := congrArg (· ^^^ (1 <<< curOrd)) hbc
          rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
        have hcb_bound : (cur ^^^ (1 <<< curOrd)) + (1 <<< curOrd) ≤ st.numPages := by
          have := ((hinv_bm.1 i hi).2.1 hfr).2.2.1
          rw [hio, hi_eq, hplenC] at this; exact this
        exact hnoBuddy ho hcb_bound ⟨hi_eq ▸ hfr, hi_eq ▸ hio⟩
      · have hb_lt : i ^^^ (1 <<< (stC.pages.getD i default).sc_or_ord.toNat) <
            stC.pages.length := by
          have : 0 < 1 <<< (stC.pages.getD i default).sc_or_ord.toNat := by
            rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
          omega
        have ⟨bs, bo, _, _, _⟩ := hmetaF _ hb_lt hbc
        rw [bs] at hbf; rw [bo] at hbo
        exact hinv_nob i hi hfr ho hb ⟨hbf, hbo⟩
  have hcovF : CoveredOutside stF.pages ex := by
    intro j hj
    rw [hplenF] at hj
    by_cases hin : cur ≤ j ∧ j < cur + (1 <<< curOrd)
    · right
      refine ⟨cur, hin.1, by have := hinv_unc.1; omega, by rw [hFst]; decide, ?_⟩
      unfold blockSpan; rw [ite_eq_left hFst, hFsc, hord_bv]; exact hin.2
    · rcases hinv_cov j hj with (hex | hbad) | ⟨i, hile, hilt, hine, hispan⟩
      · exact Or.inl hex
      · exact absurd hbad hin
      · have hic : i ≠ cur := fun heq =>
          hine (heq ▸ hinv_unc.2.1 cur (Nat.le_refl _) (by
            have : 0 < 1 <<< curOrd := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
            omega))
        have ⟨ms, mo, mr, _, _⟩ := hmetaF i hilt hic
        refine Or.inr ⟨i, hile, by omega, by rw [ms]; exact hine, ?_⟩
        unfold blockSpan at hispan ⊢; rw [ms, mo, mr]; exact hispan
  have hdisjF : ∀ lo len, 0 < len →
      (pidx.toNat + (1 <<< ord.toNat) ≤ lo ∨ lo + len ≤ pidx.toNat) →
      RangeUnclaimed pages0 lo len →
      RangeUnclaimed stF.pages lo len := by
    intro lo len hlen_pos hdp hru0
    have ⟨hc_disj, hruC⟩ := hinv_disj lo len hlen_pos hdp hru0
    have hsp_pos : 0 < 1 <<< curOrd := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
    refine RangeUnclaimed.congr hplenF hruC (fun q hq1 hq2 => ?_) (fun i hi hne => ?_)
    · have hqc : q ≠ cur := by omega
      rw [(hmetaF q (by have := hruC.1; omega) hqc).1]; exact hruC.2.1 q hq1 hq2
    · by_cases hic : i = cur
      · subst hic
        unfold blockSpan; rw [ite_eq_left hFst, hFsc, hord_bv]; omega
      · have ⟨ms, mo, mr, _, _⟩ := hmetaF i (by have := hruC.1; omega) hic
        unfold blockSpan; rw [ms, mo, mr]; exact hruC.2.2 i hi (by rwa [← ms])
  exact ⟨hnobF, sameLayout_trans hsameF hinv_same, by rw [hfpF_hdr, hinv_fpHdr],
    by rw [hfpF_hdr, hfpF_cnt, hinv_fpCnt], hcovF, hdisjF, hliveF.trans hinv_live⟩

/-- Canonical `Γ`-parametric WP soundness proof for `c0_buddy_free`. -/
public theorem c0_buddy_free_wp (Γ : Env)
    (hPush : Γ.Has "c0_buddy_push" c0BuddyPushSpec)
    (hUnlink : Γ.Has "c0_buddy_unlink" c0BuddyUnlinkSpec) :
    ∀ (xs : Tup Val c0_buddy_free.as) (m : Mem 64) (Q : Post c0_buddy_free.rs) (X : XPost),
    c0BuddyFreeSpec xs m Q X → Func.wp Γ c0_buddy_free.body xs m Q X := by
  dsimp [c0_buddy_free]
  rintro ⟨h, pidx, ord, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, ex, R, hlay, hbm, hnob, hfp, hord, halign, hbound, hfp_le,
      hpm_kind, hunc0, hcov0, hm, hQ⟩
  have hpos : 0 < 1 <<< ord.toNat := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
  have hplen := layoutWf_pages_len hlay
  have hnp_max := layoutWf_numPages_le_max hlay
  have hbh := layoutWf_buddyHeads_len hlay
  have hp_lt : pidx.toNat < st.pages.length := by omega
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  let pages0 := st.pages.set pidx.toNat
    { st.pages.getD pidx.toNat default with
      state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
  let hdr0 := C0HeapHdr.set_free_pages st.hdr
    (st.hdr.free_pages + BitVec.ofNat 32 (1 <<< ord.toNat))
  let st0 : HeapState := { st with hdr := hdr0, pages := pages0 }
  have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
    bv32_sw64_mul48 pidx
  have hm_init := heapMem_split_pageMeta hha hp_lt (by rwa [sep_assoc] at hm)
  rw [hmul_pidx] at hm_init
  clear hm
  generalize hF0_eq :
    (region st.poolBase st.prefixPad ⋆
     array (t := i32) (h + 80#64) st.buddyHeads ⋆
     array (t := i32) (h + 176#64) st.slabHeads ⋆
     cell (t := i32) (h + 268#64) st.flags ⋆
     pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
     pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
       (st.pages.drop (pidx.toNat + 1)) ⋆
     dataPagesMem st.dataBase st.pages st.pages.length ⋆
     region st.dataEnd st.tailSlack ⋆
     (region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R)) = F0 at hm_init
  unfold Func.wp c0_buddy_free_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m0 hm0
      rw [← hF0_eq] at hm0
      have ⟨hinv0, hdata0⟩ :=
        free_entry_state hlay hbm hnob hfp hord halign hbound hfp_le hpm_kind hunc0 hcov0
      have hsh32 : (1#32 <<< (ord.toNat % 32)) = BitVec.ofNat 32 (1 <<< ord.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [Nat.mod_eq_of_lt (by unfold numOrders at hord; omega), BitVec.toNat_shiftLeft,
          show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat]
      have hm_st0 :
          (heapMem st0 ⋆
            region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R) m0 := by
        unfold heapMem
        have hha0 : st0.hdrAddr = h := hha.symm
        have hma0 : st0.metaAddr = st.metaAddr := rfl
        have hdb0 : st0.dataBase = st.dataBase := rfl
        have hde0 : st0.dataEnd = st.dataEnd := rfl
        have hts0 : st0.tailSlack = st.tailSlack := rfl
        have hpp0 : st0.prefixPad = st.prefixPad := rfl
        rw [hha0, hma0, hdb0, hde0, hts0, hpp0]
        dsimp only [st0]
        rw [show pages0.length = st.pages.length by simp [pages0], hdata0,
          pageMetaArray_split_replace_mul st.metaAddr st.pages _ pidx.toNat hp_lt]
        rw [hsh32] at hm0
        dsimp only [hdr0, pageInterior]
        rw [getD_eq_getElem_pm st.pages hp_lt]
        unfold pageMetaCell
        unfold HeapState.metaAddr at hm0 ⊢
        try rw [sep_assoc (bytes h _)] at hm0
        exact bf_repack_st0 hm0
      clear hm0 hF0_eq
      refine wp_while_record_break (brkTs := [i32, i32]) (lpTs := [i32, i32])
        (β := Nat × Nat × HeapState) (α := Nat × Nat × HeapState)
        (fun s => (BitVec.ofNat 32 s.1, BitVec.ofNat 32 s.2.1, ()))
        (fun s => FreeBrkInv h poolBase poolCap st pidx ord ex pages0 s.1 s.2.1 s.2.2)
        (fun s => heapMem s.2.2 ⋆ region (st.pageAddr s.1) ((1 <<< s.2.1) * pageSize))
        (fun s => (BitVec.ofNat 32 s.1, BitVec.ofNat 32 s.2.1, ()))
        (fun s => numOrders - 1 - s.2.1)
        (fun s => FreeLoopInv h poolBase poolCap st pidx ord ex pages0 s.1 s.2.1 s.2.2)
        (fun s => heapMem s.2.2 ⋆ region (st.pageAddr s.1) ((1 <<< s.2.1) * pageSize))
        R
        (fun _B (cur, curOrd, stC) ml hbrk hml => by
          dsimp only [Blocks.get] at hbrk hml ⊢
          rcases hbrk.1 with ⟨hinv_ordLt, hinv_align, hinv_bound, hinv_lay, hinv_bm,
            hinv_same, _, _, _, hinv_unc, _, _, _⟩
          have hcur_pos : 0 < 1 <<< curOrd := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
          have hcur_toNat : (BitVec.ofNat 32 cur).toNat = cur :=
            ofNat32_toNat_of_le (by omega)
          have hordC_toNat : (BitVec.ofNat 32 curOrd).toNat = curOrd :=
            ofNat32_toNat_of_lt (by unfold numOrders at hinv_ordLt; omega)
          have hpaC : stC.pageAddr cur = st.pageAddr cur := by
            unfold HeapState.pageAddr HeapState.dataBase
            rw [(sameLayout_symm hinv_same).2.2.2.2.2.1]
          apply wp_call_of_spec
          apply hPush
          dsimp only [vals, Arg.val]
          refine ⟨poolBase, poolCap, stC, R, hinv_lay, hinv_bm,
            by rw [hordC_toNat]; exact hinv_ordLt,
            by rw [hcur_toNat, hordC_toNat]; exact hinv_align,
            by rw [hcur_toNat, hordC_toNat]; exact hinv_unc,
            by rw [hcur_toNat, hordC_toNat, hpaC]; exact hml, ?_⟩
          intro stF mF hlayF hbmF hsameF hfpF_hdr hfpF_cnt hmetaF hFst hFsc _ hliveF hmF
          rw [hcur_toNat] at hmetaF hFst hFsc
          rw [hordC_toNat] at hfpF_cnt hFsc
          have ⟨hnobF, hsameF_st, hfpF_add, hfpF_eq, hcovF, hdisjF, hliveF_st⟩ :=
            free_finish_push hbrk hlayF hsameF hfpF_hdr hfpF_cnt hmetaF hFst hFsc hliveF
          exact hQ stF mF hlayF hbmF hnobF hsameF_st hfpF_add hfpF_eq hcovF
            hdisjF hliveF_st hmF)
        (fun B L (cur, curOrd, stC) ml hB ih hinv hml => by
          dsimp only [Blocks.get] at hinv hml ⊢
          rcases hinv with ⟨hinv_ordLt, hinv_align, hinv_bound, hinv_lay, hinv_bm,
            hinv_same, hinv_nob, hinv_fpHdr, hinv_fpCnt, hinv_unc, hinv_cov, hinv_disj, hinv_live⟩
          have hinv' : FreeLoopInv h poolBase poolCap st pidx ord ex pages0 cur curOrd stC :=
            ⟨hinv_ordLt, hinv_align, hinv_bound, hinv_lay, hinv_bm, hinv_same, hinv_nob,
              hinv_fpHdr, hinv_fpCnt, hinv_unc, hinv_cov, hinv_disj, hinv_live⟩
          have hcur_pos : 0 < 1 <<< curOrd := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
          have hcur_toNat : (BitVec.ofNat 32 cur).toNat = cur :=
            ofNat32_toNat_of_le (by omega)
          have hordC_toNat : (BitVec.ofNat 32 curOrd).toNat = curOrd :=
            ofNat32_toNat_of_lt (by unfold numOrders at hinv_ordLt; omega)
          have hhaC : h = stC.hdrAddr := hinv_lay.2.2.2.2.1
          have hnpC : stC.hdr.num_pages.toNat = st.numPages := by
            unfold HeapState.numPages; rw [(sameLayout_symm hinv_same).2.2.2.2.2.2.2.2.2.2.1]
          have hplenC : stC.pages.length = st.numPages := by
            rw [hinv_lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnpC
          by_cases hlt24 : curOrd + 1 < numOrders
          · have hmod32 : curOrd % 2 ^ 32 % 32 = curOrd := by
              unfold numOrders at hlt24; omega
            have hlt24_32 :
                (curOrd + (1#32 : BitVec 32).toNat) % 2 ^ 32 < (24#32 : BitVec 32).toNat := by
              unfold numOrders at hlt24; simp only [BitVec.toNat_ofNat]; omega
            obtain ⟨hsp_toNat, hbud_toNat, _, _, _, _⟩ :=
              bv32_dyadic_xor_buddy (cur := BitVec.ofNat 32 cur) (ord := curOrd) hlt24
                (by rw [hcur_toNat]; exact hinv_align)
            rw [hcur_toNat] at hbud_toNat
            have hsh_sp : (1#32 <<< curOrd) = 1#32 <<< BitVec.ofNat 32 curOrd := by
              rw [BitVec.shiftLeft_eq', hordC_toNat]
            have hsp_toNat' : (1#32 <<< curOrd).toNat = 1 <<< curOrd := by
              rw [hsh_sp]; exact hsp_toNat
            have hbud_bv_eq : (BitVec.ofNat 32 cur ^^^ (1#32 <<< curOrd)).toNat =
                cur ^^^ (1 <<< curOrd) := by
              rw [hsh_sp]; exact hbud_toNat
            by_cases hbud_in : (cur ^^^ (1 <<< curOrd)) + (1 <<< curOrd) ≤ st.numPages
            · have hbud_lt : cur ^^^ (1 <<< curOrd) < stC.pages.length := by omega
              have hsub_ge : ¬ ((2 ^ 32 - (cur ^^^ (1 <<< curOrd)) + st.numPages) % 2 ^ 32 <
                  1 <<< curOrd) := by
                have hlt32 : st.numPages < 2 ^ 32 := by unfold maxPages at hnp_max; omega
                have h1 : 2 ^ 32 - (cur ^^^ (1 <<< curOrd)) + st.numPages =
                    2 ^ 32 + (st.numPages - (cur ^^^ (1 <<< curOrd))) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              have hbud_bv_eq' :
                  (BitVec.ofNat 32 cur ^^^
                    1#32 <<< ((BitVec.ofNat 32 curOrd).toNat % 32)).toNat =
                  cur ^^^ (1 <<< curOrd) := by
                rw [hordC_toNat, show curOrd % 32 = curOrd by unfold numOrders at hlt24; omega]
                exact hbud_bv_eq
              have hmul_bud : BitVec.setWidth 64
                  (BitVec.ofNat 32 cur ^^^ (1#32 <<< curOrd)) * 48#64 =
                  BitVec.ofNat 64 (48 * (cur ^^^ (1 <<< curOrd))) := by
                rw [bv32_sw64_mul48, hbud_bv_eq]
              have hmetaC : stC.hdr.meta_ptr = st.hdr.meta_ptr :=
                (sameLayout_symm hinv_same).2.2.2.2.1
              have hml_box : True ∧
                  ((heapMem stC ⋆ region (st.pageAddr cur) ((1 <<< curOrd) * pageSize)) ⋆ R) ml :=
                ⟨trivial, hml⟩
              let budBv : BitVec 32 :=
                BitVec.ofNat 32 cur ^^^ 1#32 <<< ((BitVec.ofNat 32 curOrd).toNat % 32)
              have hbudBv_lt : budBv.toNat < stC.pages.length := by
                dsimp only [budBv]; rw [hbud_bv_eq']; exact hbud_lt
              have hml_bud := heapMem_split_pageMeta hhaC hbudBv_lt (by rwa [sep_assoc] at hml)
              have hget_bud : stC.pages[budBv.toNat]'hbudBv_lt =
                  stC.pages[cur ^^^ (1 <<< curOrd)]'hbud_lt := by
                congr 1
              rw [hget_bud, bv32_sw64_mul48 budBv, hmetaC] at hml_bud
              dsimp only [budBv] at hml_bud
              have hgd_bud : stC.pages.getD (cur ^^^ (1 <<< curOrd)) default =
                  stC.pages[cur ^^^ (1 <<< curOrd)]'hbud_lt :=
                getD_eq_getElem_pm stC.pages hbud_lt
              clear hml
              obtain ⟨Fb, _, hml_bud'⟩ : ∃ Fb : Mem 64 → Prop, True ∧
                  (bytes h stC.hdr.toBytes ⋆
                   bytes (st.hdr.meta_ptr + BitVec.ofNat 64
                     (48 * (BitVec.ofNat 32 cur ^^^
                       1#32 <<< ((BitVec.ofNat 32 curOrd).toNat % 32)).toNat))
                     (stC.pages[cur ^^^ (1 <<< curOrd)]'hbud_lt).toBytes ⋆ Fb) ml :=
                ⟨_, trivial, hml_bud⟩
              clear hml_bud
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine hB (cur, curOrd, stC) ml ⟨hinv', fun _ _ hboth => ?_⟩ hml_box.2
                    have hbf1 : (stC.pages[cur ^^^ (1 <<< curOrd)]'hbud_lt).state = 1#8 := by
                      rw [← hgd_bud]; exact hboth.1
                    rw [hbf1] at hc
                    exact hc rfl
                · ftactic =>
                    refine hB (cur, curOrd, stC) ml ⟨hinv', fun _ _ hboth => ?_⟩ hml_box.2
                    have hbo : (stC.pages[cur ^^^ (1 <<< curOrd)]'hbud_lt).sc_or_ord.toNat =
                        curOrd := by
                      rw [← hgd_bud]; exact hboth.2
                    apply hc
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_setWidth, hbo, hordC_toNat]
                    unfold numOrders at hlt24; omega
                · ftactic =>
                    rename_i hc_st
                    apply wp_call_of_spec
                    apply hUnlink
                    dsimp only [vals, Arg.val]
                    have hbud_1_eq :
                        (BitVec.ofNat 32 cur ^^^
                          (1 : BitVec 32) <<< ((BitVec.ofNat 32 curOrd).toNat % 32)).toNat =
                        cur ^^^ (1 <<< curOrd) := hbud_bv_eq'
                    have hcan_st : (stC.pages.getD (cur ^^^ (1 <<< curOrd)) default).state =
                        pageFree := by
                      rw [hgd_bud]; apply BitVec.eq_of_toNat_eq
                      have h1 := congrArg BitVec.toNat hc_st
                      have hlt8 := (stC.pages[cur ^^^ (1 <<< curOrd)]'hbud_lt).state.isLt
                      rw [BitVec.toNat_setWidth] at h1
                      change _ % 2 ^ 32 = 1 at h1
                      unfold pageFree; simp only [BitVec.toNat_ofNat]; omega
                    have hcan_sc :
                        (stC.pages.getD (cur ^^^ (1 <<< curOrd)) default).sc_or_ord.toNat =
                        curOrd := by
                      rw [hgd_bud]
                      have h1 := congrArg BitVec.toNat hc
                      have hlt8 := (stC.pages[cur ^^^ (1 <<< curOrd)]'hbud_lt).sc_or_ord.isLt
                      simp only [BitVec.toNat_setWidth, hordC_toNat] at h1
                      unfold numOrders at hlt24; omega
                    refine ⟨poolBase, poolCap, stC,
                      region (st.pageAddr cur) ((1 <<< curOrd) * pageSize) ⋆ R,
                      hinv_lay, hinv_bm, by rw [hordC_toNat]; exact hinv_ordLt,
                      by rw [hbud_1_eq]; exact hbud_lt,
                      by rw [hbud_1_eq]; exact hcan_st,
                      by rw [hbud_1_eq, hordC_toNat]; exact hcan_sc,
                      by have h0 := hml_box.2; rwa [sep_assoc] at h0, ?_⟩
                    intro stN mN hlayN hbmN hsameN hfpN_hdr hfpN_cnt hunc_b hmetaN
                      hb_intN hliveN hmN
                    rw [hbud_1_eq] at hunc_b hmetaN hb_intN hmN
                    rw [hordC_toNat] at hfpN_cnt hunc_b hmN
                    have ⟨hinvN, hreg_m⟩ :=
                      free_coalesce_step hinv' hlt24 hbud_in hcan_st hcan_sc
                        hlayN hbmN hsameN hfpN_hdr hfpN_cnt hunc_b hmetaN hb_intN hliveN
                    have hroot_bv :
                        BitVec.ofNat 32 cur &&&
                          ~~~((1 : BitVec 32) <<< ((BitVec.ofNat 32 curOrd).toNat % 32)) =
                        BitVec.ofNat 32 (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd))) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [hordC_toNat,
                        show curOrd % 32 = curOrd by unfold numOrders at hlt24; omega,
                        show ((1 : BitVec 32) <<< curOrd) =
                          1#32 <<< BitVec.ofNat 32 curOrd from hsh_sp,
                        BitVec.toNat_and, BitVec.toNat_not, hcur_toNat, hsp_toNat,
                        BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left
                          (by unfold maxPages at hnp_max; omega))]
                    have hord1_bv : BitVec.ofNat 32 curOrd + (1 : BitVec 32) =
                        BitVec.ofNat 32 (curOrd + 1) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_add, hordC_toNat,
                        show ((1 : BitVec 32) : BitVec 32).toNat = 1 from rfl,
                        BitVec.toNat_ofNat]
                    sym =>
                      fsteps
                      tactic =>
                        rw [hroot_bv, hord1_bv]
                        exact ih (cur &&& (2 ^ 32 - 1 - (1 <<< curOrd)), curOrd + 1, stN) mN
                          (by dsimp only; unfold numOrders at hlt24 ⊢; omega) hinvN
                          (bf_merge_reg hreg_m hmN)
            · -- Buddy OOB -> `break`!
              have hoob_cond : st.numPages ≤ cur ^^^ (1 <<< curOrd) ∨
                  (2 ^ 32 - (cur ^^^ (1 <<< curOrd)) + st.numPages) % 2 ^ 32 < 1 <<< curOrd := by
                by_cases hge : st.numPages ≤ cur ^^^ (1 <<< curOrd)
                · exact Or.inl hge
                · right
                  have hlt32 : st.numPages < 2 ^ 32 := by unfold maxPages at hnp_max; omega
                  have h1 : 2 ^ 32 - (cur ^^^ (1 <<< curOrd)) + st.numPages =
                      2 ^ 32 + (st.numPages - (cur ^^^ (1 <<< curOrd))) := by omega
                  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              have hbrk_ok : B (BitVec.ofNat 32 cur, BitVec.ofNat 32 curOrd, ()) ml :=
                hB (cur, curOrd, stC) ml ⟨hinv', fun _ hle => absurd hle hbud_in⟩ hml
              have hml_hdr := heapMem_split_hdr hhaC (by rwa [sep_assoc] at hml)
              clear hml
              obtain ⟨Fh, _, hml_hdr'⟩ : ∃ Fh : Mem 64 → Prop, True ∧
                  (bytes h stC.hdr.toBytes ⋆ Fh) ml := ⟨_, trivial, hml_hdr⟩
              clear hml_hdr
              sym =>
                fsteps
                all_goals tactic => exact hbrk_ok
          · have hge24_32 : ¬ ((curOrd + (1#32 : BitVec 32).toNat) % 2 ^ 32 <
                (24#32 : BitVec 32).toNat) := by
              unfold numOrders at hinv_ordLt hlt24
              simp only [BitVec.toNat_ofNat]; omega
            sym =>
              fsteps
              tactic =>
                exact hB (cur, curOrd, stC) ml ⟨hinv', fun hlt => absurd hlt hlt24⟩ hml)
        (fun _B L _hB hL => by
          dsimp only [wp, vals, Arg.val]
          have hp_bv : BitVec.ofNat 32 pidx.toNat = pidx := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have ho_bv : BitVec.ofNat 32 ord.toNat = ord := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          rw [← hp_bv, ← ho_bv]
          exact hL (pidx.toNat, ord.toNat, st0) m0 hinv0 hm_st0)

end LeanQbe.T.Std.Alloc.Proofs.Buddy
