/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Spec.Buddy
import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.Unlink
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proofs for `c0_buddy_push` & `c0_buddy_unlink` (`Proofs/Buddy/c0_buddy_push.lean`)

Verifies `c0_buddy_push_body` against `c0BuddyPushSpec` and `c0_buddy_unlink_body` against
`c0BuddyUnlinkSpec` (`Γ`-parametric, `framecalc.check true`, `<= std3`) via shared DLL helpers in
`Proofs/Lib/Unlink.lean`.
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

private theorem bv8_ofNat_toNat_ord (ord : Nat) (hord : ord < numOrders) :
    (BitVec.ofNat 8 ord).toNat = ord := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold numOrders at hord; omega)]

/-- Canonical `Γ`-parametric WP soundness proof for `c0_buddy_push`. -/
public theorem c0_buddy_push_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_buddy_push.as) (m : Mem 64) (Q : Post c0_buddy_push.rs) (X : XPost),
    c0BuddyPushSpec xs m Q X → Func.wp Γ c0_buddy_push.body xs m Q X := by
  dsimp [c0_buddy_push]
  rintro ⟨h, pidx, ord, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, R, hlay, hbm, hord, halign, hunc, hm, hQ⟩
  have hp_pos : 0 < 1 <<< ord.toNat := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
  have hp_lt : pidx.toNat < st.pages.length := by have := hunc.1; omega
  have hnp_max := layoutWf_numPages_le_max hlay
  have hplen := layoutWf_pages_len hlay
  have hlen_max : st.pages.length ≤ maxPages := by omega
  have hbh_len := layoutWf_buddyHeads_len hlay
  have hord_bh : ord.toNat < st.buddyHeads.length := by omega
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hint_pidx : (st.pages.getD pidx.toNat default).state = pageInterior :=
    hunc.2.1 pidx.toNat (Nat.le_refl _) (by omega)
  have hpidx_not_bl : ∀ k : Fin 24, pidx.toNat ∉ st.buddyLists k := fun k hmem => by
    have hfr := ((hbm.2.1 k).2.2.2 pidx.toNat).mp hmem |>.2.1; rw [hint_pidx] at hfr; nomatch hfr
  have hpidx_not_sl : ∀ sc : Fin 23, pidx.toNat ∉ st.slabLists sc := fun sc hmem => by
    have hsl := ((hbm.2.2.2.1 sc).2.2.2 pidx.toNat).mp hmem |>.2.1
    rw [hint_pidx] at hsl; nomatch hsl
  let ordFin : Fin 24 := ⟨ord.toNat, hord⟩
  have hm_step := heapMem_split_push false hha hp_lt
    (P := region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R)
    (by rwa [sep_assoc] at hm)
  simp only [Bool.false_eq_true, ↓reduceIte] at hm_step
  clear hm
  unfold Func.wp c0_buddy_push_body
  have hmul48 := bv32_sw64_mul48 pidx
  have hord_lt24 : ord.toNat < 24 := hord
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      let pmNew : C0PageMeta :=
        { st.pages[pidx.toNat]'hp_lt with
          state := pageFree
          sc_or_ord := BitVec.ofNat 8 ord.toNat
          run_pages := BitVec.ofNat 32 (1 <<< ord.toNat)
          prev_page := nilPage
          next_page := st.buddyHeads[ord.toNat]'hord_bh }
      let pages1 : List C0PageMeta := st.pages.set pidx.toNat pmNew
      have hpm_eq :
          ({ bm := (st.pages[pidx.toNat]'hp_lt).bm
             next_page := st.buddyHeads[ord.toNat]'hord_bh
             prev_page := 0xFFFFFFFF#32
             run_pages := 1#32 <<< (ord.toNat % 32)
             free_cnt := (st.pages[pidx.toNat]'hp_lt).free_cnt
             state := 1#8
             sc_or_ord := BitVec.setWidth 8 ord } : C0PageMeta) = pmNew := by
        dsimp only [pmNew, pageFree, nilPage]
        have hmod32 : ord.toNat % 32 = ord.toNat :=
          Nat.mod_eq_of_lt (by unfold numOrders at hord; omega)
        rw [hmod32, ← BitVec.shiftLeft_eq', bv32_shl_one_eq, bv8_setWidth_eq ord]
      have ho : pmNew.sc_or_ord.toNat = ord.toNat := bv8_ofNat_toNat_ord ord.toNat hord
      have hbw1 : PagesBlockWf pages1 :=
        PagesBlockWf.set_free_of_unclaimed hbm.1 hord halign hunc pmNew rfl ho
      have hdata1 : dataPagesMem st.dataBase pages1 st.pages.length =
          (region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆
            dataPagesMem st.dataBase st.pages st.pages.length) := by
        have h := dataPagesMem_set_emp_to_free st.dataBase st.pages hp_lt pmNew hint_pidx rfl
        rwa [ho] at h
      have hfp1 : freePagesCount pages1 = freePagesCount st.pages + (1 <<< ord.toNat) := by
        have h := freePagesCount_set st.pages hp_lt pmNew
        have hne_old : (st.pages.getD pidx.toNat default).state ≠ pageFree := by
          rw [hint_pidx]; decide
        simp only [ite_eq_right hne_old, Nat.add_zero, show pmNew.state = pageFree from rfl,
          ↓reduceIte, ho] at h
        exact h
      have hm_p1 :
          (bytes h st.hdr.toBytes ⋆
           array (t := i32) (h + 80#64) st.buddyHeads ⋆
           pageMetaArray st.hdr.meta_ptr pages1 ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 176#64) st.slabHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase pages1 st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) m1 := by
        dsimp only at hm1
        rw [hpm_eq] at hm1
        rw [hdata1, pageMetaArray_split_replace_mul st.hdr.meta_ptr st.pages pmNew pidx.toNat hp_lt]
        unfold pageMetaCell; unfold HeapState.metaAddr at hm1; framecalc using hm1
      obtain ⟨hlen2, hbw2, hfp2_1, _, hmeta2, hp2_self, hfam_bud', hfam_slab'⟩ :=
        dllFamily_push_full st.dataBase
          (P := fun pm k => pm.state = pageFree ∧ pm.sc_or_ord.toNat = k)
          (Q := fun pm c => pm.state = pageSlab ∧ pm.sc_or_ord.toNat = c ∧ 0 < pm.free_cnt.toNat)
          ⟨hbm.2.1, hbm.2.2.1⟩ hbm.2.2.2 (by decide) hlen_max hp_lt ordFin hord_bh
          hpidx_not_bl hpidx_not_sl
          (fun _ _ _ h1 h2 => h1.2.symm.trans h2.2)
          (fun _ _ _ hP hQ => by rw [hP.1] at hQ; nomatch hQ.1)
          (fun _ _ _ ⟨m1, m2, _⟩ => by simp only [m1, m2])
          (fun _ _ _ ⟨m1, m2, _, m4, _⟩ => by simp only [m1, m2, m4])
          pmNew rfl rfl hbw1 ⟨rfl, ho⟩ (fun _ h => nomatch h.1)
      refine heapMem_push_wp_core Γ Q X false hlen_max hord_bh hord (hbm.2.1 ordFin).1 hm_p1
        fun m3 hm3 => ?_
      simp only [Bool.false_eq_true, ↓reduceIte] at hm3
      let pages2 := pushPages2 st.pages pidx (st.buddyHeads[ord.toNat]'hord_bh) pmNew
      let st' : HeapState :=
        { st with
          hdr := pushHdr false st.hdr ord.toNat
          buddyHeads := st.buddyHeads.set ord.toNat pidx
          pages := pages2
          buddyLists := fun k =>
            if k = ordFin then pidx.toNat :: st.buddyLists k else st.buddyLists k }
      have hsame : st'.SameLayout st :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hlay' : st'.LayoutWf h poolBase poolCap :=
        layoutWf_of_sameLayout hlay hsame hlen2 (by rw [List.length_set, hbh_len])
      have hbm' : st'.BuddyMetaWf := ⟨hbw2, hfam_bud'.1, hfam_bud'.2, hfam_slab'⟩
      have hlive' : st'.liveAt = st.liveAt :=
        liveAt_eq_of_set_nonlive rfl rfl hlen2
          (fun j hj hne => let ⟨m1, m2, m3, _, m5⟩ := hmeta2 j hj hne; ⟨m1, m2, m3, m5⟩)
          ⟨by rw [hint_pidx]; decide, by rw [hint_pidx]; decide⟩
          ⟨by dsimp only [st']; rw [hp2_self]; dsimp only [pmNew]; decide,
            by dsimp only [st']; rw [hp2_self]; dsimp only [pmNew]; decide⟩
      refine hQ st' m3 hlay' hbm' hsame rfl (hfp2_1.trans hfp1) hmeta2
        (by dsimp only [st']; rw [hp2_self])
        (by dsimp only [st']; rw [hp2_self])
        (by dsimp only [st']; rw [hp2_self])
        hlive' ?_
      exact heapMem_finish_push (st := st) (st' := st') false hha.symm
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlen2 hm3

/-- Pure state-level soundness lemma for `c0_buddy_unlink` post-state construction. -/
private theorem unlink_build_state {h poolBase : BitVec 64} {poolCap : Nat} {st : HeapState}
    {pidx ord : BitVec 32}
    (hlay : st.LayoutWf h poolBase poolCap) (hbm : st.BuddyMetaWf)
    (hord : ord.toNat < numOrders) (hp_lt : pidx.toNat < st.pages.length)
    (hfree : (st.pages.getD pidx.toNat default).state = pageFree)
    (hord_pm : (st.pages.getD pidx.toNat default).sc_or_ord.toNat = ord.toNat) :
    let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
    let next := (st.pages[pidx.toNat]'hp_lt).next_page
    let pages2 := unlinkPages2 st.pages prev next
    let pmClr : C0PageMeta :=
      { pages2.getD pidx.toNat default with
        prev_page := nilPage, next_page := nilPage,
        state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
    let pages3 := pages2.set pidx.toNat pmClr
    let bh' := if prev ≠ nilPage then st.buddyHeads else st.buddyHeads.set ord.toNat next
    let hdr' := unlinkHdr false st.hdr ord.toNat prev next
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
        Meta5Eq (st'.pages.getD j default) (st.pages.getD j default)) ∧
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
  have hp_mem : pidx.toNat ∈ st.buddyLists ordFin :=
    ((hbm.2.1 ordFin).2.2.2 pidx.toNat).mpr ⟨hp_lt, hfree, hord_pm⟩
  let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
  let next := (st.pages[pidx.toNat]'hp_lt).next_page
  let pages2 := unlinkPages2 st.pages prev next
  let pmClr : C0PageMeta :=
    { pages2.getD pidx.toNat default with
      prev_page := nilPage, next_page := nilPage,
      state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
  let pages3 := pages2.set pidx.toNat pmClr
  let bh' := if prev ≠ nilPage then st.buddyHeads else st.buddyHeads.set ord.toNat next
  let hdr' := unlinkHdr false st.hdr ord.toNat prev next
  have hlen2 : pages2.length = st.pages.length := unlinkPages2_len st.pages prev next
  have hlen3 : pages3.length = st.pages.length := by simp [pages3, hlen2]
  have hp_lt2 : pidx.toNat < pages2.length := by omega
  obtain ⟨hmeta2, hbw2, hfp2, hdata2⟩ := unlinkPages2_props st.dataBase hbm.1 prev next
  have hmeta3 := pages3_meta5_ne (pidx := pidx.toNat) pmClr hmeta2
  have ⟨hbw3, hclr_unc⟩ := PagesBlockWf.clear_block hbw2 hp_lt2 pmClr rfl
  have ⟨hs2, ho2, _, _, _⟩ := hmeta2 pidx.toNat
  have hunc3 : RangeUnclaimed pages3 pidx.toNat (1 <<< ord.toNat) :=
    hclr_unc (1 <<< ord.toNat) (Or.inl ⟨hs2.trans hfree, by rw [ho2, hord_pm]⟩)
  have hfp3 : freePagesCount pages3 + (1 <<< ord.toNat) = freePagesCount st.pages := by
    have h := freePagesCount_set pages2 hp_lt2 pmClr
    have hne_clr : pmClr.state ≠ pageFree := by dsimp only [pmClr]; decide
    rw [ite_eq_left (hs2.trans hfree), ho2, hord_pm, ite_eq_right hne_clr, Nat.add_zero] at h
    rw [hfp2] at h; omega
  have hdata3 : dataPagesMem st.dataBase st.pages st.pages.length =
      (region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆
        dataPagesMem st.dataBase pages3 st.pages.length) := by
    have h := dataPagesMem_set_free_to_emp st.dataBase pages2 hp_lt2 pmClr (hs2.trans hfree) rfl
    rwa [hlen2, ho2, hord_pm, hdata2] at h
  have hp3_int : (pages3.getD pidx.toNat default).state = pageInterior := by
    rw [getD_set_self_pm pages2 hp_lt2 pmClr]
  obtain ⟨pre, suf, _, hfam_buddy', hfam_slab'⟩ := dllFamily_unlink_pair
    (P := fun pm k => pm.state = pageFree ∧ pm.sc_or_ord.toNat = k)
    (Q := fun pm c => pm.state = pageSlab ∧ pm.sc_or_ord.toNat = c ∧ 0 < pm.free_cnt.toNat)
    ⟨hbm.2.1, hbm.2.2.1⟩ hbm.2.2.2 (by decide) hbh_len hlen_max hp_lt ordFin hp_mem pmClr
    (fun _ _ _ hP hQ => by rw [hP.1] at hQ; nomatch hQ.1)
    (fun _ _ _ h1 h2 => h1.2.symm.trans h2.2)
    (fun _ _ _ ⟨m1, m2, _⟩ => by simp only [m1, m2])
    (fun _ _ _ ⟨m1, m2, _, m4, _⟩ => by simp only [m1, m2, m4])
    hmeta3
    (fun _ h => absurd h.1 (by dsimp only [pmClr]; unfold pageInterior pageFree; decide))
    (fun _ h => absurd h.1 (by dsimp only [pmClr]; unfold pageInterior pageSlab; decide))
  let bl' : Fin 24 → List Nat := fun k => if k = ordFin then pre ++ suf else st.buddyLists k
  refine ⟨bl', ?_⟩
  let st' : HeapState :=
    { st with hdr := hdr', buddyHeads := bh', pages := pages3, buddyLists := bl' }
  have hf := unlinkHdr_fields false st.hdr ord.toNat prev next
  have hbn_eq :
      (if prev = nilPage ∧ next = nilPage then
        st.hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 ordFin.val)
       else st.hdr.buddy_nonempty) = st'.hdr.buddy_nonempty := by
    dsimp only [st', hdr', unlinkHdr, ordFin]; split <;> rfl
  have hsn_eq : st.hdr.slab_nonempty = st'.hdr.slab_nonempty := (hf.2.2.2.2.2.2.2.2.2.1 rfl).symm
  have hsame : st'.SameLayout st :=
    ⟨rfl, rfl, hf.1.symm, hf.2.1.symm, hf.2.2.1.symm, hf.2.2.2.1.symm, hf.2.2.2.2.1.symm,
      hsn_eq, hf.2.2.2.2.2.1.symm, hf.2.2.2.2.2.2.1.symm, hf.2.2.2.2.2.2.2.1.symm, rfl, rfl, rfl⟩
  have hbh'_len : bh'.length = numOrders := by dsimp only [bh']; split <;> simp [hbh_len]
  have hlay' : st'.LayoutWf h poolBase poolCap := layoutWf_of_sameLayout hlay hsame hlen3 hbh'_len
  rw [hbn_eq] at hfam_buddy'; rw [hsn_eq] at hfam_slab'
  have hbm' : st'.BuddyMetaWf := ⟨hbw3, hfam_buddy'.1, hfam_buddy'.2, hfam_slab'⟩
  have hlive' : st'.liveAt = st.liveAt :=
    liveAt_eq_of_set_nonlive hf.2.2.2.1 hf.2.2.2.2.1 hlen3
      (fun j hj hne => let ⟨m1, m2, m3, _, m5⟩ := hmeta3 j hj hne; ⟨m1, m2, m3, m5⟩)
      ⟨by rw [hfree]; decide, by rw [hfree]; decide⟩
      ⟨by rw [hp3_int]; decide, by rw [hp3_int]; decide⟩
  exact ⟨hlay', hbm', hsame, hf.2.2.2.2.2.2.2.2.1, hfp3, hunc3, hmeta3, hp3_int, hlive', hdata3⟩

/-- Canonical `Γ`-parametric WP soundness proof for `c0_buddy_unlink`. -/
public theorem c0_buddy_unlink_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_buddy_unlink.as) (m : Mem 64) (Q : Post c0_buddy_unlink.rs) (X : XPost),
    c0BuddyUnlinkSpec xs m Q X → Func.wp Γ c0_buddy_unlink.body xs m Q X := by
  dsimp [c0_buddy_unlink]
  rintro ⟨h, pidx, ord, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, R, hlay, hbm, hord, hp_lt, hfree, hord_pm, hm, hQ⟩
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hplen := layoutWf_pages_len hlay
  have hlen_max : st.pages.length ≤ maxPages := by have := layoutWf_numPages_le_max hlay; omega
  have hbh_len := layoutWf_buddyHeads_len hlay
  have hord_bh : ord.toNat < st.buddyHeads.length := by unfold numOrders at hbh_len hord; omega
  let ordFin : Fin 24 := ⟨ord.toNat, hord⟩
  have hp_mem : pidx.toNat ∈ st.buddyLists ordFin :=
    ((hbm.2.1 ordFin).2.2.2 pidx.toNat).mpr ⟨hp_lt, hfree, hord_pm⟩
  let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
  let next := (st.pages[pidx.toNat]'hp_lt).next_page
  let pages2 := unlinkPages2 st.pages prev next
  let pmClr : C0PageMeta :=
    { pages2.getD pidx.toNat default with
      prev_page := nilPage, next_page := nilPage,
      state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
  let bh' := if prev ≠ nilPage then st.buddyHeads else st.buddyHeads.set ord.toNat next
  let hdr' := unlinkHdr false st.hdr ord.toNat prev next
  have hp_lt2 : pidx.toNat < pages2.length := by rw [unlinkPages2_len]; exact hp_lt
  have hm_init := heapMem_split_pageMeta hha hp_lt hm
  clear hm
  unfold Func.wp c0_buddy_unlink_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine heapMem_unlink_wp_core Γ Q X false (hdr' := hdr') (bh' := bh') (sh' := st.slabHeads)
        hp_lt hlen_max (hbm.2.1 ordFin).1 (hbm.2.1 ordFin).2.1 hp_mem hord_bh hord
        rfl rfl rfl hm_init _ fun m2 hm2 => ?_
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
            dsimp only [pmClr, nilPage, pageInterior]; rw [getD_eq_getElem_pm pages2 hp_lt2]
          obtain ⟨bl', hlay', hbm', hsame, hfp_hdr, hfp3, hunc3, hmeta3, hp3_int,
              hlive', hdata3⟩ := unlink_build_state hlay hbm hord hp_lt hfree hord_pm
          let pages3 := pages2.set pidx.toNat pmClr
          let st' : HeapState :=
            { st with hdr := hdr', buddyHeads := bh', pages := pages3, buddyLists := bl' }
          refine hQ st' m3 hlay' hbm' hsame hfp_hdr hfp3 hunc3 hmeta3 hp3_int hlive' ?_
          rw [hpmClr_eq] at hm3
          have hm_fin := heapMem_finish_unlink (st := st) (st' := st') (Rrest := R) hp_lt2
            hha.symm hsame.2.2.2.2.1.symm hsame.2.2.2.2.2.1.symm hsame.2.2.2.2.2.2.1.symm rfl
            rfl hsame.2.2.2.2.2.2.2.2.2.2.1.symm rfl rfl rfl rfl rfl
            (by dsimp only [st', pages3]; rw [List.length_set, unlinkPages2_len])
            hdata3 hm3
          fperm hm_fin

end LeanQbe.T.Std.Alloc.Proofs.Buddy
