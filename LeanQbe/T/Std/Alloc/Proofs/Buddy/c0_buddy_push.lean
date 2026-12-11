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
import LeanQbe.T.Logic.FrameCalc.Std.Join
import Kraken.Separation

/-!
# WP Soundness Proof for `c0_buddy_push` (`Proofs/Buddy/c0_buddy_push.lean`)

Verifies `c0_buddy_push_body` against `c0BuddyPushSpec` (`Γ`-parametric, `framecalc.check true`,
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
  have hplen := layoutWf_pages_len hlay
  have hnp_max := layoutWf_numPages_le_max hlay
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
  have hdll_ord := (hbm.2.1 ordFin).1
  have hnd_ord := (hbm.2.1 ordFin).2.1
  have hold_eq : st.buddyHeads[ord.toNat]'hord_bh = st.buddyHeads.getD ord.toNat nilPage := by
    simp [List.getD_eq_getElem?_getD, hord_bh]
  have hpidx_ofNat : BitVec.ofNat 32 pidx.toNat = pidx := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold heapMem at hm
  rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
  unfold pageMetaCell at hm
  have hm_step :
      (bytes h st.hdr.toBytes ⋆
       array (t := i32) (h + 80#64) st.buddyHeads ⋆
       bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
         (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
       (region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 176#64) st.slabHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
        pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
          (st.pages.drop (pidx.toNat + 1)) ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆
        region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R)) m := by
    unfold HeapState.metaAddr at hm ⊢; framecalc using hm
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
        have hsh : (1#32 : BitVec 32) <<< (ord.toNat % 32) = BitVec.ofNat 32 (1 <<< ord.toNat) := by
          rw [hmod32, ← BitVec.shiftLeft_eq', bv32_shl_one_eq]
        rw [hsh, bv8_setWidth_eq ord]
      have hm_p1 :
          (bytes h st.hdr.toBytes ⋆
           array (t := i32) (h + 80#64) st.buddyHeads ⋆
           pageMetaArray st.metaAddr pages1 ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 176#64) st.slabHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase st.pages st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆
            region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R)) m1 := by
        dsimp only at hm1
        rw [hpm_eq] at hm1
        rw [pageMetaArray_split_replace_mul st.metaAddr st.pages pmNew pidx.toNat hp_lt]
        unfold pageMetaCell
        unfold HeapState.metaAddr at hm1 ⊢
        framecalc using hm1
      have hbw1 : PagesBlockWf pages1 :=
        PagesBlockWf.set_free_of_unclaimed hbm.1 hord halign hunc pmNew rfl
          (bv8_ofNat_toNat_ord ord.toNat hord)
      have hdata1 : dataPagesMem st.dataBase pages1 st.pages.length =
          (region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆
            dataPagesMem st.dataBase st.pages st.pages.length) := by
        have h := dataPagesMem_set_emp_to_free st.dataBase st.pages hp_lt pmNew hint_pidx rfl
        have ho : pmNew.sc_or_ord.toNat = ord.toNat := bv8_ofNat_toNat_ord ord.toNat hord
        rwa [ho] at h
      have hfp1 : freePagesCount pages1 = freePagesCount st.pages + (1 <<< ord.toNat) := by
        have h := freePagesCount_set st.pages hp_lt pmNew
        have hne_old : (st.pages.getD pidx.toNat default).state ≠ pageFree := by
          rw [hint_pidx]; decide
        have ho : pmNew.sc_or_ord.toNat = ord.toNat := bv8_ofNat_toNat_ord ord.toNat hord
        simp only [ite_eq_right hne_old, Nat.add_zero, show pmNew.state = pageFree from rfl,
          ↓reduceIte, ho] at h
        exact h
      refine wp_join_state0 (α := List C0PageMeta)
        (fun pagesF ml =>
          pagesF.length = st.pages.length ∧
          PagesBlockWf pagesF ∧
          PageDll pagesF nilPage pidx (pidx.toNat :: st.buddyLists ordFin) ∧
          (∀ k : Fin 24, k ≠ ordFin →
            PageDll pagesF nilPage (st.buddyHeads.getD k.val nilPage) (st.buddyLists k)) ∧
          (∀ sc : Fin 23,
            PageDll pagesF nilPage (st.slabHeads.getD sc.val nilPage) (st.slabLists sc)) ∧
          freePagesCount pagesF = freePagesCount st.pages + (1 <<< ord.toNat) ∧
          (∀ j, j < st.pages.length → j ≠ pidx.toNat →
            (pagesF.getD j default).state = (st.pages.getD j default).state ∧
            (pagesF.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
            (pagesF.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
            (pagesF.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
            (pagesF.getD j default).bm = (st.pages.getD j default).bm) ∧
          (pagesF.getD pidx.toNat default).state = pageFree ∧
          (pagesF.getD pidx.toNat default).sc_or_ord = BitVec.ofNat 8 ord.toNat ∧
          (pagesF.getD pidx.toNat default).run_pages = BitVec.ofNat 32 (1 <<< ord.toNat) ∧
          (bytes h st.hdr.toBytes ⋆
           array (t := i32) (h + 80#64) st.buddyHeads ⋆
           pageMetaArray st.metaAddr pagesF ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 176#64) st.slabHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase pagesF st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) ml)
        ?_ ?_
      · intro _J pagesF m2 ⟨hFlen, hFbw, hFdll, hFother, hFslab, hFfp, hFmeta,
            hFst, hFsc, hFrp, hm2⟩
        sym =>
          fsteps
          tactic =>
            rename_i _ pk pk_h _ _ m3 hm3
            let bh' := st.buddyHeads.set ord.toNat pidx
            let hdr' := C0HeapHdr.set_buddy_nonempty st.hdr
              (st.hdr.buddy_nonempty ||| (1#64 <<< BitVec.ofNat 64 ord.toNat))
            let bl' : Fin 24 → List Nat := fun k =>
              if k = ordFin then pidx.toNat :: st.buddyLists k else st.buddyLists k
            let st' : HeapState :=
              { st with hdr := hdr', buddyHeads := bh', pages := pagesF, buddyLists := bl' }
            have hsame : st'.SameLayout st :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hlay' : st'.LayoutWf h poolBase poolCap :=
              layoutWf_of_sameLayout hlay hsame hFlen (by rw [List.length_set, hbh_len])
            have ⟨hfam_bud', hfam_slab'⟩ := dllFamily_push_pair
              (P := fun pm k => pm.state = pageFree ∧ pm.sc_or_ord.toNat = k)
              (Q := fun pm c =>
                pm.state = pageSlab ∧ pm.sc_or_ord.toNat = c ∧ 0 < pm.free_cnt.toNat)
              ⟨hbm.2.1, hbm.2.2.1⟩ hbm.2.2.2 (by decide) hp_lt ordFin hord_bh hFlen
              hFdll hFother hFslab hpidx_not_bl hpidx_not_sl
              (fun _ _ _ h1 h2 => h1.2.symm.trans h2.2)
              (fun _ _ _ ⟨m1, m2, _⟩ => by simp only [m1, m2])
              (fun _ _ _ ⟨m1, m2, _, m4, _⟩ => by simp only [m1, m2, m4])
              (fun j hj hne => hFmeta j hj hne)
              ⟨hFst, by rw [hFsc]; exact bv8_ofNat_toNat_ord _ hord⟩
              (fun _ h => by rw [hFst] at h; nomatch h.1)
            have hbm' : st'.BuddyMetaWf := ⟨hFbw, hfam_bud'.1, hfam_bud'.2, hfam_slab'⟩
            have hlive' : st'.liveAt = st.liveAt :=
              liveAt_eq_of_set_nonlive rfl rfl hFlen
                (fun j hj hne => let ⟨m1, m2, m3, _, m5⟩ := hFmeta j hj hne; ⟨m1, m2, m3, m5⟩)
                ⟨by rw [hint_pidx]; decide, by rw [hint_pidx]; decide⟩
                ⟨by rw [hFst]; decide, by rw [hFst]; decide⟩
            refine hQ st' m3 hlay' hbm' hsame rfl hFfp hFmeta hFst hFsc hFrp hlive' ?_
            unfold heapMem
            rw [show st'.hdrAddr = h from hha.symm, show st'.metaAddr = st.metaAddr from rfl,
              show st'.dataBase = st.dataBase from rfl, show st'.dataEnd = st.dataEnd from rfl,
              show st'.tailSlack = st.tailSlack from rfl,
              show st'.prefixPad = st.prefixPad from rfl]
            dsimp only [st', bh', hdr']; rw [hFlen]
            rw [pk_h, bv64_shl_small_eq (by unfold numOrders at hord; omega)] at hm3
            framecalc using hm3
      · intro J hJ
        by_cases hnil : st.buddyHeads[ord.toNat]'hord_bh = nilPage
        · have hnil' : st.buddyHeads.getD ord.toNat nilPage = nilPage := by rwa [← hold_eq]
          have hbl0 : st.buddyLists ordFin = [] :=
            (PageDll.hd_eq_nil_iff hlen_max hdll_ord).mp hnil'
          sym =>
            fsteps
            tactic =>
              refine hJ pages1 m1 ⟨by simp [pages1], hbw1, ?_, ?_, ?_, hfp1, ?_, ?_, ?_, ?_, ?_⟩
              · have hp_nil := PageDll.push_nil hp_lt pmNew rfl hnil
                rw [hpidx_ofNat] at hp_nil
                rw [hbl0]
                exact hp_nil
              · intro k hkne
                exact PageDll.set_of_not_mem (hbm.2.1 k).1 (hpidx_not_bl k) pmNew
              · intro sc
                exact PageDll.set_of_not_mem (hbm.2.2.2.1 sc).1 (hpidx_not_sl sc) pmNew
              · intro j _ hne
                rw [getD_set_ne_pm st.pages hne pmNew]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · rw [getD_set_self_pm st.pages hp_lt pmNew]
              · rw [getD_set_self_pm st.pages hp_lt pmNew]
              · rw [getD_set_self_pm st.pages hp_lt pmNew]
              · rw [hdata1]; framecalc using hm_p1
        · obtain ⟨old, rest, hold_lt1, hold_ne_pidx, hbl_eq, _, hmul_old⟩ :=
            push_hd_ne_focus hlen_max hord_bh hdll_ord (hpidx_not_bl ordFin) pmNew hnil
          rw [pageMetaArray_split_mul st.metaAddr pages1 old hold_lt1, ← hmul_old] at hm_p1
          unfold pageMetaCell HeapState.metaAddr at hm_p1
          sym =>
            fsteps
            tactic =>
              rename_i _ m2 hm2
              obtain ⟨h2len, hbw2, hdll2_ord, hother2, hslab2, hfp2_1, hdata2_1, hmeta2, hp2⟩ :=
                push_cons_pages2 st.dataBase
                  (P1 := fun pm k => pm.state = pageFree ∧ pm.sc_or_ord.toNat = k)
                  (P2 := fun pm c =>
                    pm.state = pageSlab ∧ pm.sc_or_ord.toNat = c ∧ 0 < pm.free_cnt.toNat)
                  ordFin hord_bh hbm.2.1 hbm.2.2.2.1
                  (fun _ _ _ h1 h2 => h1.2.symm.trans h2.2)
                  (fun _ _ _ h1 h2 => by rw [h1.1] at h2; nomatch h2.1)
                  hp_lt hpidx_not_bl hpidx_not_sl pmNew rfl rfl hold_lt1 hold_ne_pidx
                  hbl_eq hbw1
              refine hJ _ m2 ⟨h2len, hbw2, hdll2_ord, hother2, hslab2, hfp2_1.trans hfp1,
                fun j _ hj => hmeta2 j hj, by rw [hp2], by rw [hp2], by rw [hp2], ?_⟩
              rw [hmul_old] at hm2
              rw [hdata2_1, hdata1,
                pageMetaArray_split_replace_mul st.metaAddr pages1 _ old hold_lt1]
              unfold pageMetaCell HeapState.metaAddr; framecalc using hm2

end LeanQbe.T.Std.Alloc.Proofs.Buddy
