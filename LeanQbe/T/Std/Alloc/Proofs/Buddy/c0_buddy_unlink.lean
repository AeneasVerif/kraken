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
import LeanQbe.T.Logic.FrameCalc.Std.Join
import Kraken.Separation

/-!
# WP Soundness Proof for `c0_buddy_unlink` (`Proofs/Buddy/c0_buddy_unlink.lean`)

Verifies `c0_buddy_unlink_body` against `c0BuddyUnlinkSpec` (`Γ`-parametric, `framecalc.check true`,
`<= std3`).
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

/-- Pure state-level soundness lemma for `c0_buddy_unlink` post-state construction. -/
private theorem unlink_build_state {h poolBase : BitVec 64} {poolCap : Nat} {st : HeapState}
    {pidx ord : BitVec 32}
    (hlay : st.LayoutWf h poolBase poolCap) (hbm : st.BuddyMetaWf)
    (hord : ord.toNat < numOrders) (hp_lt : pidx.toNat < st.pages.length)
    (hfree : (st.pages.getD pidx.toNat default).state = pageFree)
    (hord_pm : (st.pages.getD pidx.toNat default).sc_or_ord.toNat = ord.toNat) :
    let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
    let next := (st.pages[pidx.toNat]'hp_lt).next_page
    let pages1 :=
      if prev ≠ nilPage then
        st.pages.set prev.toNat { st.pages.getD prev.toNat default with next_page := next }
      else st.pages
    let pages2 :=
      if next ≠ nilPage then
        pages1.set next.toNat { pages1.getD next.toNat default with prev_page := prev }
      else pages1
    let pmClr : C0PageMeta :=
      { pages2.getD pidx.toNat default with
        prev_page := nilPage, next_page := nilPage,
        state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
    let pages3 := pages2.set pidx.toNat pmClr
    let bh' := if prev ≠ nilPage then st.buddyHeads else st.buddyHeads.set ord.toNat next
    let hdr' :=
      if prev = nilPage ∧ next = nilPage then
        C0HeapHdr.set_buddy_nonempty st.hdr
          (st.hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 ord.toNat))
      else st.hdr
    ∃ bl' : Fin 24 → List Nat,
      let st' : HeapState :=
        { st with hdr := hdr', buddyHeads := bh', pages := pages3, buddyLists := bl' }
      st'.LayoutWf h poolBase poolCap ∧
      st'.BuddyMetaWf ∧
      st'.SameLayout st ∧
      st'.hdr.free_pages = st.hdr.free_pages ∧
      freePagesCount st'.pages + (1 <<< ord.toNat) = freePagesCount st.pages ∧
      RangeUnclaimed st'.pages pidx.toNat (1 <<< ord.toNat) ∧
      (∀ j, j < st.pages.length → j ≠ pidx.toNat →
        (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
        (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
        (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
        (st'.pages.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
        (st'.pages.getD j default).bm = (st.pages.getD j default).bm) ∧
      (st'.pages.getD pidx.toNat default).state = pageInterior ∧
      st'.liveAt = st.liveAt ∧
      dataPagesMem st.dataBase st.pages st.pages.length =
        (region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆
          dataPagesMem st.dataBase pages3 st.pages.length) := by
  dsimp only
  let ordFin : Fin 24 := ⟨ord.toNat, hord⟩
  have hplen := layoutWf_pages_len hlay
  have hlen_max : st.pages.length ≤ maxPages := by have := layoutWf_numPages_le_max hlay; omega
  have hbh_len := layoutWf_buddyHeads_len hlay
  have hord_bh : ord.toNat < st.buddyHeads.length := by unfold numOrders at hbh_len hord; omega
  have hp_mem : pidx.toNat ∈ st.buddyLists ordFin :=
    ((hbm.2.1 ordFin).2.2.2 pidx.toNat).mpr ⟨hp_lt, hfree, hord_pm⟩
  let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
  let next := (st.pages[pidx.toNat]'hp_lt).next_page
  let pages1 :=
    if prev ≠ nilPage then
      st.pages.set prev.toNat { st.pages.getD prev.toNat default with next_page := next }
    else st.pages
  let pages2 :=
    if next ≠ nilPage then
      pages1.set next.toNat { pages1.getD next.toNat default with prev_page := prev }
    else pages1
  let pmClr : C0PageMeta :=
    { pages2.getD pidx.toNat default with
      prev_page := nilPage, next_page := nilPage,
      state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
  let pages3 := pages2.set pidx.toNat pmClr
  let bh' := if prev ≠ nilPage then st.buddyHeads else st.buddyHeads.set ord.toNat next
  let hdr' :=
    if prev = nilPage ∧ next = nilPage then
      C0HeapHdr.set_buddy_nonempty st.hdr
        (st.hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 ord.toNat))
    else st.hdr
  obtain ⟨pre, suf, _, _, hnd_ps, hmem_ps, hdll3, _, hpn_nil, hdisj_pres⟩ :=
    PageDll.unlink hlen_max (hbm.2.1 ordFin).1 (hbm.2.1 ordFin).2.1 hp_mem pmClr
  have hlen1 : pages1.length = st.pages.length := by dsimp only [pages1]; split <;> simp
  have hlen2 : pages2.length = st.pages.length := by dsimp only [pages2]; split <;> simp [hlen1]
  have hlen3 : pages3.length = st.pages.length := by simp [pages3, hlen2]
  have hp_lt2 : pidx.toNat < pages2.length := by omega
  have hmeta1 : ∀ j,
      (pages1.getD j default).state = (st.pages.getD j default).state ∧
      (pages1.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pages1.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pages1.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
      (pages1.getD j default).bm = (st.pages.getD j default).bm := fun j => by
    dsimp only [pages1]; split
    · exact meta5_set_same { st.pages.getD prev.toNat default with next_page := next }
        rfl rfl rfl rfl rfl j
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hmeta2 : ∀ j,
      (pages2.getD j default).state = (st.pages.getD j default).state ∧
      (pages2.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pages2.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pages2.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
      (pages2.getD j default).bm = (st.pages.getD j default).bm := fun j => by
    dsimp only [pages2]; split
    · have ⟨a1, a2, a3, a4, a5⟩ := meta5_set_same (pages := pages1) (idx := next.toNat)
        { pages1.getD next.toNat default with prev_page := prev } rfl rfl rfl rfl rfl j
      have ⟨b1, b2, b3, b4, b5⟩ := hmeta1 j
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩
    · exact hmeta1 j
  have hmeta3 : ∀ j, j < st.pages.length → j ≠ pidx.toNat →
      (pages3.getD j default).state = (st.pages.getD j default).state ∧
      (pages3.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pages3.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pages3.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
      (pages3.getD j default).bm = (st.pages.getD j default).bm := fun j _ hne => by
    rw [getD_set_ne_pm pages2 hne pmClr]; exact hmeta2 j
  have hbw1 : PagesBlockWf pages1 := by
    dsimp only [pages1]; split
    · exact PagesBlockWf.set_same_meta hbm.1 _ rfl rfl rfl rfl rfl
    · exact hbm.1
  have hbw2 : PagesBlockWf pages2 := by
    dsimp only [pages2]; split
    · exact PagesBlockWf.set_same_meta hbw1 _ rfl rfl rfl rfl rfl
    · exact hbw1
  have ⟨hbw3, hclr_unc⟩ := PagesBlockWf.clear_block hbw2 hp_lt2 pmClr rfl
  have ⟨hs2, ho2, _, _, _⟩ := hmeta2 pidx.toNat
  have hunc3 : RangeUnclaimed pages3 pidx.toNat (1 <<< ord.toNat) :=
    hclr_unc (1 <<< ord.toNat) (Or.inl ⟨hs2.trans hfree, by rw [ho2, hord_pm]⟩)
  have hfp1 : freePagesCount pages1 = freePagesCount st.pages := by
    dsimp only [pages1]; split
    · exact freePagesCount_set_same_state
        { st.pages.getD prev.toNat default with next_page := next }
        rfl rfl
    · rfl
  have hfp2 : freePagesCount pages2 = freePagesCount st.pages := by
    dsimp only [pages2]; split
    · rw [freePagesCount_set_same_state (pages := pages1) (idx := next.toNat)
        { pages1.getD next.toNat default with prev_page := prev } rfl rfl, hfp1]
    · exact hfp1
  have hfp3 : freePagesCount pages3 + (1 <<< ord.toNat) = freePagesCount st.pages := by
    have h := freePagesCount_set pages2 hp_lt2 pmClr
    have hne_clr : pmClr.state ≠ pageFree := by dsimp only [pmClr]; decide
    simp only [hs2.trans hfree, ↓reduceIte, ho2, hord_pm, ite_eq_right hne_clr, Nat.add_zero] at h
    rw [hfp2] at h; omega
  have hdata1 : dataPagesMem st.dataBase pages1 st.pages.length =
      dataPagesMem st.dataBase st.pages st.pages.length := by
    dsimp only [pages1]; split
    · exact dataPagesMem_set_same_pageMem st.dataBase st.pages _ (by unfold pageMem; rfl) _
    · rfl
  have hdata2 : dataPagesMem st.dataBase pages2 st.pages.length =
      dataPagesMem st.dataBase st.pages st.pages.length := by
    dsimp only [pages2]; split
    · rw [dataPagesMem_set_same_pageMem st.dataBase pages1 _ (by unfold pageMem; rfl) _, hdata1]
    · exact hdata1
  have hdata3 : dataPagesMem st.dataBase st.pages st.pages.length =
      (region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆
        dataPagesMem st.dataBase pages3 st.pages.length) := by
    have h := dataPagesMem_set_free_to_emp st.dataBase pages2 hp_lt2 pmClr (hs2.trans hfree) rfl
    rwa [hlen2, ho2, hord_pm, hdata2] at h
  let bl' : Fin 24 → List Nat := fun k => if k = ordFin then pre ++ suf else st.buddyLists k
  refine ⟨bl', ?_⟩
  let st' : HeapState :=
    { st with hdr := hdr', buddyHeads := bh', pages := pages3, buddyLists := bl' }
  have hhdr_fields :
      st.hdr.pool_base = hdr'.pool_base ∧ st.hdr.pool_cap = hdr'.pool_cap ∧
      st.hdr.meta_ptr = hdr'.meta_ptr ∧ st.hdr.data_base = hdr'.data_base ∧
      st.hdr.data_end = hdr'.data_end ∧ st.hdr.slab_nonempty = hdr'.slab_nonempty ∧
      st.hdr.live_allocs = hdr'.live_allocs ∧ st.hdr.live_bytes = hdr'.live_bytes ∧
      st.hdr.num_pages = hdr'.num_pages := by
    dsimp only [hdr']; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsame : st'.SameLayout st :=
    ⟨rfl, rfl, hhdr_fields.1, hhdr_fields.2.1, hhdr_fields.2.2.1, hhdr_fields.2.2.2.1,
      hhdr_fields.2.2.2.2.1, hhdr_fields.2.2.2.2.2.1, hhdr_fields.2.2.2.2.2.2.1,
      hhdr_fields.2.2.2.2.2.2.2.1, hhdr_fields.2.2.2.2.2.2.2.2, rfl, rfl, rfl⟩
  have hbh'_len : bh'.length = numOrders := by dsimp only [bh']; split <;> simp [hbh_len]
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameLayout hlay hsame hlen3 hbh'_len
  have hfp_hdr : st'.hdr.free_pages = st.hdr.free_pages := by dsimp only [st', hdr']; split <;> rfl
  have hp3_int : (pages3.getD pidx.toNat default).state = pageInterior := by
    rw [getD_set_self_pm pages2 hp_lt2 pmClr]
  have hbm' : st'.BuddyMetaWf := by
    have hsl_eq : hdr'.slab_nonempty = st.hdr.slab_nonempty := hhdr_fields.2.2.2.2.2.1.symm
    refine ⟨hbw3, fun k => ?_, fun k hk1 hk2 => ?_, fun sc => ?_,
      fun k hk1 hk2 => by
        change hdr'.slab_nonempty.getLsbD k = false; rw [hsl_eq]; exact hbm.2.2.2.2 k hk1 hk2⟩
    · by_cases hkeq : k = ordFin
      · subst hkeq
        have hhd_ord : bh'.getD ord.toNat nilPage =
            (if prev ≠ nilPage then st.buddyHeads.getD ord.toNat nilPage else next) := by
          dsimp only [bh']; split
          · rfl
          · simp [List.getD_eq_getElem?_getD, hord_bh]
        refine ⟨by
          simp only [st', bl', ↓reduceIte]
          change PageDll pages3 nilPage (bh'.getD ord.toNat nilPage) (pre ++ suf)
          rw [hhd_ord]; exact hdll3,
          by simp only [st', bl', ↓reduceIte]; exact hnd_ps, ?_, fun j => ?_⟩
        · simp only [st', bl', ↓reduceIte]
          change hdr'.buddy_nonempty.getLsbD ord.toNat = decide (pre ++ suf ≠ [])
          dsimp only [hdr']; split
          · rename_i hpn; rw [hpn_nil.mp hpn]
            change (st.hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 ord.toNat)).getLsbD
              ord.toNat = decide ([] ≠ ([] : List Nat))
            rw [bv64_and_not_shl_getLsbD _ (by unfold numOrders at hord; omega)
              ord.toNat (by unfold numOrders at hord; omega)]; simp
          · rename_i hnpn
            have hne_ps : pre ++ suf ≠ [] := fun h0 => hnpn (hpn_nil.mpr h0)
            have hne_old : st.buddyLists ordFin ≠ [] := fun h0 => by
              rw [h0] at hp_mem; nomatch hp_mem
            have hb_old := (hbm.2.1 ordFin).2.2.1
            simpa [hne_old, hne_ps] using hb_old
        · simp only [st', bl', ↓reduceIte, hlen3]; rw [hmem_ps j]; constructor
          · rintro ⟨hjm, hjne⟩
            have ⟨hjlt, hjfr, hjord⟩ := ((hbm.2.1 ordFin).2.2.2 j).mp hjm
            have ⟨m1, m2, _, _, _⟩ := hmeta3 j hjlt hjne
            exact ⟨hjlt, m1.trans hjfr, by rw [m2]; exact hjord⟩
          · rintro ⟨hjlt, hjfr, hjord⟩
            have hjne : j ≠ pidx.toNat := fun heq => by
              subst heq; rw [hp3_int] at hjfr; nomatch hjfr
            have ⟨m1, m2, _, _, _⟩ := hmeta3 j hjlt hjne
            exact ⟨((hbm.2.1 ordFin).2.2.2 j).mpr
              ⟨hjlt, m1 ▸ hjfr, by rw [← m2]; exact hjord⟩, hjne⟩
      · have hk_ne : k.val ≠ ord.toNat := fun heq => hkeq (Fin.ext heq)
        have hhd_k : bh'.getD k.val nilPage = st.buddyHeads.getD k.val nilPage := by
          dsimp only [bh']; split
          · rfl
          · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk_ne)]
        have hdisj_k : ∀ y ∈ st.buddyLists k, y ∉ st.buddyLists ordFin := fun y hyk hyo => by
          have ⟨_, _, hk_o⟩ := ((hbm.2.1 k).2.2.2 y).mp hyk
          have ⟨_, _, ho_o⟩ := ((hbm.2.1 ordFin).2.2.2 y).mp hyo
          exact hk_ne (hk_o.symm.trans ho_o)
        refine ⟨by
          simp only [st', bl', hkeq, ↓reduceIte, hhd_k]
          exact hdisj_pres _ _ hdisj_k (hbm.2.1 k).1,
          by simp only [st', bl', hkeq, ↓reduceIte]; exact (hbm.2.1 k).2.1, ?_, ?_⟩
        · simp only [st', bl', hkeq, ↓reduceIte]
          change hdr'.buddy_nonempty.getLsbD k.val = decide (st.buddyLists k ≠ [])
          dsimp only [hdr']; split
          · change (st.hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 ord.toNat)).getLsbD
              k.val = decide (st.buddyLists k ≠ [])
            rw [bv64_and_not_shl_getLsbD _ (by unfold numOrders at hord; omega) k.val
              (by have := k.isLt; omega), decide_eq_true hk_ne, Bool.and_true]
            exact (hbm.2.1 k).2.2.1
          · exact (hbm.2.1 k).2.2.1
        · simpa only [st', bl', hkeq, ↓reduceIte] using buddyMem_preserved_of_meta hlen3
            (fun hm => hdisj_k _ hm hp_mem)
            (fun j hj hne => let ⟨m1, m2, _⟩ := hmeta3 j hj hne; ⟨m1, m2⟩)
            (fun hfr => by rw [hp3_int] at hfr; nomatch hfr) (hbm.2.1 k).2.2.2
    · change hdr'.buddy_nonempty.getLsbD k = false; dsimp only [hdr']; split
      · change (st.hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 ord.toNat)).getLsbD k = false
        rw [bv64_and_not_shl_getLsbD _ (by unfold numOrders at hord; omega) k hk2,
          hbm.2.2.1 k hk1 hk2, Bool.false_and]
      · exact hbm.2.2.1 k hk1 hk2
    · have hdisj_sc : ∀ y ∈ st.slabLists sc, y ∉ st.buddyLists ordFin := fun y hys hyo => by
        have ⟨_, hsl, _, _⟩ := ((hbm.2.2.2.1 sc).2.2.2 y).mp hys
        have ⟨_, hfr, _⟩ := ((hbm.2.1 ordFin).2.2.2 y).mp hyo; rw [hfr] at hsl; nomatch hsl
      exact ⟨hdisj_pres _ _ hdisj_sc (hbm.2.2.2.1 sc).1, (hbm.2.2.2.1 sc).2.1,
        by change hdr'.slab_nonempty.getLsbD sc.val = _; rw [hsl_eq]; exact (hbm.2.2.2.1 sc).2.2.1,
        slabMem_preserved_of_meta hlen3 (fun hm => hdisj_sc _ hm hp_mem)
          (fun j hj hne => let ⟨m1, m2, _, m4, _⟩ := hmeta3 j hj hne; ⟨m1, m2, m4⟩)
          (fun hsl _ _ => by rw [hp3_int] at hsl; nomatch hsl) (hbm.2.2.2.1 sc).2.2.2⟩
  have hlive' : st'.liveAt = st.liveAt :=
    liveAt_eq_of_set_nonlive hhdr_fields.2.2.2.1.symm hhdr_fields.2.2.2.2.1.symm hlen3
      (fun j hj hne => let ⟨m1, m2, m3, _, m5⟩ := hmeta3 j hj hne; ⟨m1, m2, m3, m5⟩)
      ⟨by rw [hfree]; decide, by rw [hfree]; decide⟩
      ⟨by rw [hp3_int]; decide, by rw [hp3_int]; decide⟩
  exact ⟨hlay', hbm', hsame, hfp_hdr, hfp3, hunc3, hmeta3, hp3_int, hlive', hdata3⟩

/-- Canonical `Γ`-parametric WP soundness proof for `c0_buddy_unlink`. -/
public theorem c0_buddy_unlink_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_buddy_unlink.as) (m : Mem 64) (Q : Post c0_buddy_unlink.rs) (X : XPost),
    c0BuddyUnlinkSpec xs m Q X → Func.wp Γ c0_buddy_unlink.body xs m Q X := by
  dsimp [c0_buddy_unlink]
  rintro ⟨h, pidx, ord, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, R, hlay, hbm, hord, hp_lt, hfree, hord_pm, hm, hQ⟩
  have hplen := layoutWf_pages_len hlay
  have hlen_max : st.pages.length ≤ maxPages := by have := layoutWf_numPages_le_max hlay; omega
  have hbh_len := layoutWf_buddyHeads_len hlay
  have hord_bh : ord.toNat < st.buddyHeads.length := by unfold numOrders at hbh_len hord; omega
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  let ordFin : Fin 24 := ⟨ord.toNat, hord⟩
  have hp_mem : pidx.toNat ∈ st.buddyLists ordFin :=
    ((hbm.2.1 ordFin).2.2.2 pidx.toNat).mpr ⟨hp_lt, hfree, hord_pm⟩
  obtain ⟨_, _, _, _, _, _, _, _, hprev_ne, _, hnext_ne⟩ :=
    PageDll.unlink_split hlen_max (hbm.2.1 ordFin).1 (hbm.2.1 ordFin).2.1 hp_mem
  let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
  let next := (st.pages[pidx.toNat]'hp_lt).next_page
  let pages1 :=
    if prev ≠ nilPage then
      st.pages.set prev.toNat { st.pages.getD prev.toNat default with next_page := next }
    else st.pages
  let pages2 :=
    if next ≠ nilPage then
      pages1.set next.toNat { pages1.getD next.toNat default with prev_page := prev }
    else pages1
  let pmClr : C0PageMeta :=
    { pages2.getD pidx.toNat default with
      prev_page := nilPage, next_page := nilPage,
      state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
  let pages3 := pages2.set pidx.toNat pmClr
  let bh' := if prev ≠ nilPage then st.buddyHeads else st.buddyHeads.set ord.toNat next
  let hdr' :=
    if prev = nilPage ∧ next = nilPage then
      C0HeapHdr.set_buddy_nonempty st.hdr
        (st.hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 ord.toNat))
    else st.hdr
  have hlen1 : pages1.length = st.pages.length := by dsimp only [pages1]; split <;> simp
  have hlen2 : pages2.length = st.pages.length := by dsimp only [pages2]; split <;> simp [hlen1]
  have hp_lt2 : pidx.toNat < pages2.length := by omega
  have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
    bv32_sw64_mul48 pidx
  -- Focus `meta[pidx]` for initial `prev` / `next` loads.
  unfold heapMem at hm
  rw [← hha] at hm
  rw [pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
  unfold pageMetaCell at hm
  have hm_init :
      (bytes h st.hdr.toBytes ⋆
       bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidx * 48#64)
         (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
       (array (t := i32) (h + 80#64) st.buddyHeads ⋆
        region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 176#64) st.slabHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
        pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
          (st.pages.drop (pidx.toNat + 1)) ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆ R)) m := by
    rw [hmul_pidx]; unfold HeapState.metaAddr at hm ⊢; framecalc using hm
  clear hm
  unfold Func.wp c0_buddy_unlink_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_keep :
          (bytes h st.hdr.toBytes ⋆
           array (t := i32) (h + 80#64) st.buddyHeads ⋆
           pageMetaArray st.metaAddr st.pages ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 176#64) st.slabHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase st.pages st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) m := by
        rw [pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt]
        rw [hmul_pidx] at hm_init
        unfold pageMetaCell
        unfold HeapState.metaAddr at hm_init ⊢
        framecalc using hm_init
      clear hm_init
      -- Join 1: `if (prev != NIL) { ... } else { ... }`
      refine wp_join_state0 (α := Unit)
        (fun () m1 =>
          (bytes h hdr'.toBytes ⋆
           array (t := i32) (h + 80#64) bh' ⋆
           pageMetaArray st.metaAddr pages1 ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 176#64) st.slabHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase st.pages st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) m1)
        ?_ ?_
      · intro _J1 () m1 hm1
        -- Join 2: `if (next != NIL) { meta[next].prev_page = prev; }`
        refine wp_join_state0 (α := Unit)
          (fun () m2 =>
            (bytes h hdr'.toBytes ⋆
             array (t := i32) (h + 80#64) bh' ⋆
             pageMetaArray st.metaAddr pages2 ⋆
             (region st.poolBase st.prefixPad ⋆
              array (t := i32) (h + 176#64) st.slabHeads ⋆
              cell (t := i32) (h + 268#64) st.flags ⋆
              dataPagesMem st.dataBase st.pages st.pages.length ⋆
              region st.dataEnd st.tailSlack ⋆ R)) m2)
          ?_ ?_
        · intro _J2 () m2 hm2
          -- Focus `meta[pidx]` from `pages2` for the 5 clearing stores!
          rw [pageMetaArray_split_mul st.metaAddr pages2 pidx.toNat hp_lt2] at hm2
          unfold pageMetaCell at hm2
          have hm_clr :
              (bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidx * 48#64)
                 (pages2[pidx.toNat]'hp_lt2).toBytes ⋆
               (bytes h hdr'.toBytes ⋆
                array (t := i32) (h + 80#64) bh' ⋆
                pageMetaArray st.metaAddr (pages2.take pidx.toNat) ⋆
                pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                  (pages2.drop (pidx.toNat + 1)) ⋆
                region st.poolBase st.prefixPad ⋆
                array (t := i32) (h + 176#64) st.slabHeads ⋆
                cell (t := i32) (h + 268#64) st.flags ⋆
                dataPagesMem st.dataBase st.pages st.pages.length ⋆
                region st.dataEnd st.tailSlack ⋆ R)) m2 := by
            rw [hmul_pidx]; unfold HeapState.metaAddr at hm2 ⊢; framecalc using hm2
          clear hm2
          sym =>
            fsteps
            tactic =>
              rename_i m3 hm3
              dsimp only at hm3
              have hpmClr_eq :
                  ({ bm := (pages2[pidx.toNat]'hp_lt2).bm
                     next_page := 0xFFFFFFFF#32
                     prev_page := 0xFFFFFFFF#32
                     run_pages := 0#32
                     free_cnt := (pages2[pidx.toNat]'hp_lt2).free_cnt
                     state := 0#8
                     sc_or_ord := 0#8 } : C0PageMeta) = pmClr := by
                dsimp only [pmClr, nilPage, pageInterior]
                rw [getD_eq_getElem_pm pages2 hp_lt2]
              obtain ⟨bl', hlay', hbm', hsame, hfp_hdr, hfp3, hunc3, hmeta3, hp3_int,
                  hlive', hdata3⟩ :=
                unlink_build_state hlay hbm hord hp_lt hfree hord_pm
              let st' : HeapState :=
                { st with hdr := hdr', buddyHeads := bh', pages := pages3, buddyLists := bl' }
              refine hQ st' m3 hlay' hbm' hsame hfp_hdr hfp3 hunc3 hmeta3 hp3_int hlive' ?_
              unfold heapMem
              have hha' : st'.hdrAddr = h := hha.symm
              have hsame' := sameLayout_symm hsame
              have hma' : st'.metaAddr = st.metaAddr := by
                unfold HeapState.metaAddr; exact hsame'.2.2.2.2.1
              have hdb' : st'.dataBase = st.dataBase := by
                unfold HeapState.dataBase; exact hsame'.2.2.2.2.2.1
              have hde' : st'.dataEnd = st.dataEnd := by
                unfold HeapState.dataEnd; exact hsame'.2.2.2.2.2.2.1
              have hts' : st'.tailSlack = st.tailSlack := by
                unfold HeapState.tailSlack HeapState.numPages HeapState.prefixPad
                rw [hsame'.1, hsame'.2.1, hsame'.2.2.2.2.2.2.2.2.2.2.1]
              have hpp' : st'.prefixPad = st.prefixPad := rfl
              rw [hha', hma', hdb', hde', hts', hpp']
              dsimp only [st']
              rw [show pages3.length = st.pages.length by simp [pages3, hlen2]]
              rw [hpmClr_eq, hmul_pidx, hdata3] at hm3
              rw [pageMetaArray_split_replace_mul st.metaAddr pages2 pmClr pidx.toNat hp_lt2]
              unfold pageMetaCell
              unfold HeapState.metaAddr at hm3 ⊢
              framecalc using hm3
        · intro J2 hJ2
          by_cases hnn : next = nilPage
          · have hp2_eq : pages2 = pages1 := by simp [pages2, hnn]
            have hnn_bv : (st.pages[pidx.toNat]'hp_lt).next_page = 0xFFFFFFFF#32 := hnn
            sym =>
              fsteps
              tactic =>
                exact hJ2 () m1 (by rw [hp2_eq]; exact hm1)
          · obtain ⟨n, suf', hn_lt, _, hnext_eq, _, _, _, _⟩ := hnext_ne hnn
            have hnn_bv : (st.pages[pidx.toNat]'hp_lt).next_page ≠ 0xFFFFFFFF#32 := hnn
            have hn_toNat : next.toNat = n := by
              change (st.pages[pidx.toNat]'hp_lt).next_page.toNat = n
              rw [hnext_eq]; exact ofNat32_toNat_of_le (by omega)
            have hn_lt1 : next.toNat < pages1.length := by omega
            have hmul_next : BitVec.setWidth 64 next * 48#64 = BitVec.ofNat 64 (48 * next.toNat) :=
              bv32_sw64_mul48 next
            rw [pageMetaArray_split_mul st.metaAddr pages1 next.toNat hn_lt1] at hm1
            unfold pageMetaCell at hm1
            have hm_next :
                (bytes (st.hdr.meta_ptr + BitVec.setWidth 64 next * 48#64)
                   (pages1[next.toNat]'hn_lt1).toBytes ⋆
                 (bytes h hdr'.toBytes ⋆
                  array (t := i32) (h + 80#64) bh' ⋆
                  pageMetaArray st.metaAddr (pages1.take next.toNat) ⋆
                  pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * next.toNat + 48))
                    (pages1.drop (next.toNat + 1)) ⋆
                  region st.poolBase st.prefixPad ⋆
                  array (t := i32) (h + 176#64) st.slabHeads ⋆
                  cell (t := i32) (h + 268#64) st.flags ⋆
                  dataPagesMem st.dataBase st.pages st.pages.length ⋆
                  region st.dataEnd st.tailSlack ⋆ R)) m1 := by
              rw [hmul_next]; unfold HeapState.metaAddr at hm1 ⊢; framecalc using hm1
            clear hm1
            sym =>
              fsteps
              tactic =>
                rename_i m2 hm2
                have hp2_eq : pages2 =
                    pages1.set next.toNat { pages1[next.toNat]'hn_lt1 with prev_page := prev } := by
                  dsimp only [pages2]
                  rw [ite_eq_left hnn, getD_eq_getElem_pm pages1 hn_lt1]
                refine hJ2 () m2 ?_
                rw [hp2_eq, pageMetaArray_split_replace_mul st.metaAddr pages1 _ next.toNat hn_lt1]
                rw [hmul_next] at hm2
                unfold pageMetaCell
                unfold HeapState.metaAddr at hm2 ⊢
                framecalc using hm2
      · intro J1 hJ1
        by_cases hpn : prev = nilPage
        · have hp1_eq : pages1 = st.pages := by simp [pages1, hpn]
          have hbh1_eq : bh' = st.buddyHeads.set ord.toNat next := by simp [bh', hpn]
          have hpn_bv : (st.pages[pidx.toNat]'hp_lt).prev_page = 0xFFFFFFFF#32 := hpn
          have hord_lt24 : ord.toNat < 24 := hord
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_bh pk pk_h _ hm_bh
              refine wp_join_state0 (α := Unit) (fun () m' => J1 () m')
                (fun _ () _ h => h) (fun J_in hJ_in => ?_)
              by_cases hnn : next = nilPage
              · have hnn_bv : (st.pages[pidx.toNat]'hp_lt).next_page = 0xFFFFFFFF#32 := hnn
                have hhdr1_eq : hdr' = C0HeapHdr.set_buddy_nonempty st.hdr
                    (st.hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 ord.toNat)) := by
                  simp [hdr', hpn, hnn]
                sym =>
                  fsteps
                  tactic =>
                    rename_i m_ne hm_ne
                    refine hJ_in () m_ne (hJ1 () m_ne ?_)
                    rw [hp1_eq, hbh1_eq, hhdr1_eq]
                    rw [pk_h, bv64_shl_small_eq (by unfold numOrders at hord; omega)] at hm_ne
                    framecalc using hm_ne
              · have hnn_bv : (st.pages[pidx.toNat]'hp_lt).next_page ≠ 0xFFFFFFFF#32 := hnn
                have hhdr1_eq : hdr' = st.hdr := by simp [hdr', hnn]
                sym =>
                  fsteps
                  tactic =>
                    refine hJ_in () m_bh (hJ1 () m_bh ?_)
                    rw [hp1_eq, hbh1_eq, hhdr1_eq]
                    rw [pk_h] at hm_bh
                    framecalc using hm_bh
        · obtain ⟨_, p, hp_lt_p, _, hprev_eq, _, _, _, _⟩ := hprev_ne hpn
          have hpn_bv : (st.pages[pidx.toNat]'hp_lt).prev_page ≠ 0xFFFFFFFF#32 := hpn
          have hp_toNat : prev.toNat = p := by
            change (st.pages[pidx.toNat]'hp_lt).prev_page.toNat = p
            rw [hprev_eq]; exact ofNat32_toNat_of_le (by omega)
          have hp_lt_prev : prev.toNat < st.pages.length := by omega
          have hbh1_eq : bh' = st.buddyHeads := by simp [bh', hpn]
          have hhdr1_eq : hdr' = st.hdr := by simp [hdr', hpn]
          have hmul_prev : BitVec.setWidth 64 prev * 48#64 = BitVec.ofNat 64 (48 * prev.toNat) :=
            bv32_sw64_mul48 prev
          rw [pageMetaArray_split_mul st.metaAddr st.pages prev.toNat hp_lt_prev] at hm_keep
          unfold pageMetaCell at hm_keep
          have hm_prev :
              (bytes (st.hdr.meta_ptr + BitVec.setWidth 64 prev * 48#64)
                 (st.pages[prev.toNat]'hp_lt_prev).toBytes ⋆
               (bytes h st.hdr.toBytes ⋆
                array (t := i32) (h + 80#64) st.buddyHeads ⋆
                pageMetaArray st.metaAddr (st.pages.take prev.toNat) ⋆
                pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * prev.toNat + 48))
                  (st.pages.drop (prev.toNat + 1)) ⋆
                region st.poolBase st.prefixPad ⋆
                array (t := i32) (h + 176#64) st.slabHeads ⋆
                cell (t := i32) (h + 268#64) st.flags ⋆
                dataPagesMem st.dataBase st.pages st.pages.length ⋆
                region st.dataEnd st.tailSlack ⋆ R)) m := by
            rw [hmul_prev]; unfold HeapState.metaAddr at hm_keep ⊢; framecalc using hm_keep
          clear hm_keep
          sym =>
            fsteps
            tactic =>
              rename_i m1 hm1
              have hp1_eq : pages1 =
                  st.pages.set prev.toNat
                    { st.pages[prev.toNat]'hp_lt_prev with next_page := next } := by
                dsimp only [pages1]
                rw [ite_eq_left hpn, getD_eq_getElem_pm st.pages hp_lt_prev]
              refine hJ1 () m1 ?_
              rw [hp1_eq, hbh1_eq, hhdr1_eq,
                pageMetaArray_split_replace_mul st.metaAddr st.pages _ prev.toNat hp_lt_prev]
              rw [hmul_prev] at hm1
              unfold pageMetaCell
              unfold HeapState.metaAddr at hm1 ⊢
              framecalc using hm1

end LeanQbe.T.Std.Alloc.Proofs.Buddy
