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
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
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

private theorem bv32_setWidth64_mul48 (x : BitVec 32) :
    BitVec.setWidth 64 x * 48#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  rw [show (48 : Nat) % 2 ^ 64 = 48 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_shl_one_eq (ord : BitVec 32) :
    1#32 <<< ord = BitVec.ofNat 32 (1 <<< ord.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#32 : BitVec 32).toNat = 1 from rfl,
    BitVec.toNat_ofNat]

private theorem bv8_setWidth_eq (ord : BitVec 32) :
    BitVec.setWidth 8 ord = BitVec.ofNat 8 ord.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem bv64_shl_ord_eq (ord : BitVec 32) (hord : ord.toNat < numOrders) :
    (1#64 : BitVec 64) <<< ((BitVec.setWidth 64 ord).toNat % 64) =
      1#64 <<< BitVec.ofNat 64 ord.toNat := by
  have h1 : (BitVec.setWidth 64 ord).toNat % 64 = ord.toNat := by
    rw [bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by unfold numOrders at hord; omega)]
  have h2 : (BitVec.ofNat 64 ord.toNat).toNat = ord.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold numOrders at hord; omega)]
  rw [h1, BitVec.shiftLeft_eq', h2]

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
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp_max : st.numPages ≤ maxPages := hlay.2.2.2.2.2.2.2.2.2.1
  have hlen_max : st.pages.length ≤ maxPages := by omega
  have hbh_len : st.buddyHeads.length = numOrders := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hord_bh : ord.toNat < st.buddyHeads.length := by omega
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hint_pidx : (st.pages.getD pidx.toNat default).state = pageInterior :=
    hunc.2.1 pidx.toNat (Nat.le_refl _) (by omega)
  have hpidx_not_bl : ∀ k : Fin 24, pidx.toNat ∉ st.buddyLists k := by
    intro k hmem
    have hfr := ((hbm.2.1 k).2.2.2 pidx.toNat).mp hmem |>.2.1
    rw [hint_pidx] at hfr; nomatch hfr
  have hpidx_not_sl : ∀ sc : Fin 23, pidx.toNat ∉ st.slabLists sc := by
    intro sc hmem
    have hsl := ((hbm.2.2.2.1 sc).2.2.2 pidx.toNat).mp hmem |>.2.1
    rw [hint_pidx] at hsl; nomatch hsl
  let ordFin : Fin 24 := ⟨ord.toNat, hord⟩
  have hdll_ord : PageDll st.pages nilPage (st.buddyHeads.getD ord.toNat nilPage)
      (st.buddyLists ordFin) := (hbm.2.1 ordFin).1
  have hnd_ord : (st.buddyLists ordFin).Nodup := (hbm.2.1 ordFin).2.1
  have hold_eq : st.buddyHeads[ord.toNat]'hord_bh = st.buddyHeads.getD ord.toNat nilPage := by
    simp [List.getD_eq_getElem?_getD, hord_bh]
  have hpidx_ofNat : BitVec.ofNat 32 pidx.toNat = pidx := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold heapMem at hm
  rw [← hha] at hm
  have hm_split := hm
  rw [pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm_split
  unfold pageMetaCell at hm_split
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
    unfold HeapState.metaAddr at hm_split ⊢
    framecalc using hm_split
  clear hm hm_split
  unfold Func.wp c0_buddy_push_body
  have hmul48 : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
    bv32_setWidth64_mul48 pidx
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
            have hbm' : st'.BuddyMetaWf := by
              refine ⟨hFbw, ?_, ?_, ?_⟩
              · intro k
                have hk_lt : k.val < st.buddyHeads.length := by
                  have := k.isLt; unfold numOrders at hbh_len; omega
                by_cases hkeq : k = ordFin
                · subst hkeq
                  have hgd_bh : bh'.getD ord.toNat nilPage = pidx := by
                    simp [bh', List.getD_eq_getElem?_getD, hord_bh]
                  have hne_cons : pidx.toNat :: st.buddyLists ordFin ≠ [] := List.cons_ne_nil _ _
                  refine ⟨?_,
                    by simpa [st', bl'] using List.nodup_cons.mpr ⟨hpidx_not_bl ordFin, hnd_ord⟩,
                    ?_, ?_⟩
                  · dsimp only [st', bl', ordFin]
                    rw [ite_eq_left rfl, hgd_bh]; exact hFdll
                  · simp only [st', hdr', bl', ordFin, ↓reduceIte]
                    change (st.hdr.buddy_nonempty ||| (1#64 <<< BitVec.ofNat 64 ord.toNat)).getLsbD
                        ord.toNat = decide (pidx.toNat :: st.buddyLists ordFin ≠ [])
                    rw [bv64_or_shl_getLsbD _ (by unfold numOrders at hord; omega)
                      ord.toNat (by unfold numOrders at hord; omega)]
                    simp [hne_cons]
                  · intro i
                    simp only [st', bl', ↓reduceIte, List.mem_cons, hFlen]
                    constructor
                    · rintro (rfl | him)
                      · exact ⟨hp_lt, hFst, by rw [hFsc]; exact bv8_ofNat_toNat_ord _ hord⟩
                      · have ⟨hilt, hifr, hiord⟩ := ((hbm.2.1 ordFin).2.2.2 i).mp him
                        have hine : i ≠ pidx.toNat := fun heq => hpidx_not_bl ordFin (heq ▸ him)
                        have ⟨hm1, hm2, _, _, _⟩ := hFmeta i hilt hine
                        exact ⟨hilt, hm1.trans hifr, by rw [hm2]; exact hiord⟩
                    · rintro ⟨hilt, hifr, hiord⟩
                      by_cases hieq : i = pidx.toNat
                      · exact Or.inl hieq
                      · have ⟨hm1, hm2, _, _, _⟩ := hFmeta i hilt hieq
                        exact Or.inr (((hbm.2.1 ordFin).2.2.2 i).mpr
                          ⟨hilt, hm1 ▸ hifr, by rw [← hm2]; exact hiord⟩)
                · have hk_ne_ord : k.val ≠ ord.toNat := fun heq => hkeq (Fin.ext heq)
                  have hgd_bh : bh'.getD k.val nilPage = st.buddyHeads.getD k.val nilPage := by
                    simp [bh', List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk_ne_ord)]
                  refine ⟨?_,
                    by simpa [st', bl', hkeq] using (hbm.2.1 k).2.1, ?_, ?_⟩
                  · dsimp only [st', bl']
                    rw [ite_eq_right hkeq, hgd_bh]; exact hFother k hkeq
                  · simp only [st', hdr', bl', hkeq, ↓reduceIte]
                    change (st.hdr.buddy_nonempty ||| (1#64 <<< BitVec.ofNat 64 ord.toNat)).getLsbD
                        k.val = decide (st.buddyLists k ≠ [])
                    have hk64 : k.val < 64 := by have := k.isLt; omega
                    rw [bv64_or_shl_getLsbD _ (by unfold numOrders at hord; omega) k.val hk64,
                      decide_eq_false hk_ne_ord, Bool.or_false]
                    exact (hbm.2.1 k).2.2.1
                  · intro i
                    simp only [st', bl', hkeq, ↓reduceIte, hFlen]
                    constructor
                    · intro him
                      have ⟨hilt, hifr, hiord⟩ := ((hbm.2.1 k).2.2.2 i).mp him
                      have hine : i ≠ pidx.toNat := fun heq => hpidx_not_bl k (heq ▸ him)
                      have ⟨hm1, hm2, _, _, _⟩ := hFmeta i hilt hine
                      exact ⟨hilt, hm1.trans hifr, by rw [hm2]; exact hiord⟩
                    · rintro ⟨hilt, hifr, hiord⟩
                      have hine : i ≠ pidx.toNat := by
                        intro heq; subst heq
                        rw [hFsc, bv8_ofNat_toNat_ord _ hord] at hiord
                        exact hk_ne_ord hiord.symm
                      have ⟨hm1, hm2, _, _, _⟩ := hFmeta i hilt hine
                      exact ((hbm.2.1 k).2.2.2 i).mpr
                        ⟨hilt, hm1 ▸ hifr, by rw [← hm2]; exact hiord⟩
              · intro k hk1 hk2
                change (st.hdr.buddy_nonempty ||| (1#64 <<< BitVec.ofNat 64 ord.toNat)).getLsbD k =
                  false
                rw [bv64_or_shl_getLsbD _ (by unfold numOrders at hord; omega) k hk2,
                  decide_eq_false (by omega), Bool.or_false]
                exact hbm.2.2.1 k hk1 hk2
              · refine ⟨fun sc => ?_, hbm.2.2.2.2⟩
                refine ⟨hFslab sc, (hbm.2.2.2.1 sc).2.1, (hbm.2.2.2.1 sc).2.2.1, fun i => ?_⟩
                simp only [st', hFlen]
                constructor
                · intro him
                  have ⟨hilt, hisl, hisc, hfc⟩ := ((hbm.2.2.2.1 sc).2.2.2 i).mp him
                  have hine : i ≠ pidx.toNat := fun heq => hpidx_not_sl sc (heq ▸ him)
                  have ⟨hm1, hm2, _, hm4, _⟩ := hFmeta i hilt hine
                  exact ⟨hilt, hm1.trans hisl, by rw [hm2]; exact hisc, by rw [hm4]; exact hfc⟩
                · rintro ⟨hilt, hisl, hisc, hfc⟩
                  have hine : i ≠ pidx.toNat := by
                    intro heq; subst heq; rw [hFst] at hisl; nomatch hisl
                  have ⟨hm1, hm2, _, hm4, _⟩ := hFmeta i hilt hine
                  exact ((hbm.2.2.2.1 sc).2.2.2 i).mpr
                    ⟨hilt, hm1 ▸ hisl, by rw [← hm2]; exact hisc, by rw [← hm4]; exact hfc⟩
            have hlive' : st'.liveAt = st.liveAt :=
              liveAt_eq_of_set_nonlive rfl rfl hFlen
                (fun j hj hne =>
                  let ⟨m1, m2, m3, _, m5⟩ := hFmeta j hj hne
                  ⟨m1, m2, m3, m5⟩)
                ⟨by rw [hint_pidx]; decide, by rw [hint_pidx]; decide⟩
                ⟨by rw [hFst]; decide, by rw [hFst]; decide⟩
            refine hQ st' m3 hlay' hbm' hsame rfl hFfp hFmeta hFst hFsc hFrp hlive' ?_
            unfold heapMem
            have hha' : st'.hdrAddr = h := hha.symm
            have hma' : st'.metaAddr = st.metaAddr := rfl
            have hdb' : st'.dataBase = st.dataBase := rfl
            have hde' : st'.dataEnd = st.dataEnd := rfl
            have hts' : st'.tailSlack = st.tailSlack := rfl
            have hpp' : st'.prefixPad = st.prefixPad := rfl
            rw [hha', hma', hdb', hde', hts', hpp']
            dsimp only [st', bh', hdr']
            rw [hFlen]
            rw [pk_h, bv64_shl_ord_eq ord hord] at hm3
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
        · have hne' : st.buddyHeads.getD ord.toNat nilPage ≠ nilPage := by rwa [← hold_eq]
          obtain ⟨old, rest, hold_lt, hbl_eq, hhd_eq, _, _⟩ := PageDll.hd_ne_nil hdll_ord hne'
          have hold_toNat : (st.buddyHeads[ord.toNat]'hord_bh).toNat = old := by
            rw [hold_eq, hhd_eq]; exact ofNat32_toNat_of_le (by omega)
          have hp1_len : pages1.length = st.pages.length := by simp [pages1]
          have hold_lt1 : old < pages1.length := by omega
          have hold_ne_pidx : old ≠ pidx.toNat := by
            intro heq; subst heq
            exact hpidx_not_bl ordFin (by rw [hbl_eq]; exact List.mem_cons_self)
          have hm_p1_sp := hm_p1
          rw [pageMetaArray_split_mul st.metaAddr pages1 old hold_lt1] at hm_p1_sp
          unfold pageMetaCell at hm_p1_sp
          have hmul_old : BitVec.setWidth 64 (st.buddyHeads[ord.toNat]'hord_bh) * 48#64 =
              BitVec.ofNat 64 (48 * old) := by
            rw [bv32_setWidth64_mul48, hold_toNat]
          have hm_old :
              (bytes (st.hdr.meta_ptr +
                BitVec.setWidth 64 (st.buddyHeads[ord.toNat]'hord_bh) * 48#64)
                 (pages1[old]'hold_lt1).toBytes ⋆
                (bytes h st.hdr.toBytes ⋆
                 array (t := i32) (h + 80#64) st.buddyHeads ⋆
                 pageMetaArray st.metaAddr (pages1.take old) ⋆
                 pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * old + 48))
                   (pages1.drop (old + 1)) ⋆
                 region st.poolBase st.prefixPad ⋆
                 array (t := i32) (h + 176#64) st.slabHeads ⋆
                 cell (t := i32) (h + 268#64) st.flags ⋆
                 dataPagesMem st.dataBase st.pages st.pages.length ⋆
                 region st.dataEnd st.tailSlack ⋆
                 region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R)) m1 := by
            rw [hmul_old]
            unfold HeapState.metaAddr at hm_p1_sp ⊢
            framecalc using hm_p1_sp
          clear hm_p1 hm_p1_sp
          sym =>
            fsteps
            tactic =>
              rename_i _ m2 hm2
              let pmOld' : C0PageMeta := { pages1[old]'hold_lt1 with prev_page := pidx }
              let pages2 : List C0PageMeta := pages1.set old pmOld'
              have hgd_old : pages1.getD old default = pages1[old]'hold_lt1 :=
                getD_eq_getElem_pm pages1 hold_lt1
              have hpmOld_eq : pmOld' =
                  { pages1.getD old default with prev_page := BitVec.ofNat 32 pidx.toNat } := by
                dsimp only [pmOld']; rw [hgd_old, hpidx_ofNat]
              have hbw2 : PagesBlockWf pages2 :=
                PagesBlockWf.set_same_meta hbw1 pmOld' (by rw [hgd_old]) (by rw [hgd_old])
                  (by rw [hgd_old]) (by rw [hgd_old]) (by rw [hgd_old])
              have hdll2_ord : PageDll pages2 nilPage pidx
                  (pidx.toNat :: st.buddyLists ordFin) := by
                rw [hbl_eq] at hdll_ord hnd_ord ⊢
                have hnot : pidx.toNat ∉ old :: rest := by
                  rw [← hbl_eq]; exact hpidx_not_bl ordFin
                have hp_cons := PageDll.push_cons hdll_ord hnd_ord hp_lt hnot pmNew rfl hold_eq
                simpa [pages2, pages1, hpmOld_eq, hpidx_ofNat] using hp_cons
              have hold_not_other : ∀ k : Fin 24, k ≠ ordFin → old ∉ st.buddyLists k := by
                intro k hkne hmem
                have ⟨_, _, hk_ord⟩ := ((hbm.2.1 k).2.2.2 old).mp hmem
                have ⟨_, _, ho_ord⟩ := ((hbm.2.1 ordFin).2.2.2 old).mp
                  (by rw [hbl_eq]; exact List.mem_cons_self)
                exact hkne (Fin.ext (by omega))
              have hold_not_slab : ∀ sc : Fin 23, old ∉ st.slabLists sc := by
                intro sc hmem
                have ⟨_, hsl, _, _⟩ := ((hbm.2.2.2.1 sc).2.2.2 old).mp hmem
                have ⟨_, hfr, _⟩ := ((hbm.2.1 ordFin).2.2.2 old).mp
                  (by rw [hbl_eq]; exact List.mem_cons_self)
                rw [hfr] at hsl; nomatch hsl
              have hfp2 : freePagesCount pages2 = freePagesCount st.pages + (1 <<< ord.toNat) := by
                have h := freePagesCount_set pages1 hold_lt1 pmOld'
                rw [hgd_old] at h
                have : freePagesCount pages2 = freePagesCount pages1 := by
                  dsimp only [pages2, pmOld'] at h ⊢; omega
                rw [this, hfp1]
              have hdata2 : dataPagesMem st.dataBase pages2 st.pages.length =
                  (region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆
                    dataPagesMem st.dataBase st.pages st.pages.length) := by
                have hsame_pm : pageMem st.dataBase old pmOld' =
                    pageMem st.dataBase old (pages1.getD old default) := by
                  rw [hgd_old]; unfold pageMem; rfl
                rw [dataPagesMem_set_same_pageMem st.dataBase pages1 pmOld' hsame_pm, hdata1]
              refine hJ pages2 m2 ⟨by simp [pages2, pages1], hbw2, hdll2_ord, ?_, ?_, hfp2,
                ?_, ?_, ?_, ?_, ?_⟩
              · intro k hkne
                have h1 := PageDll.set_of_not_mem (hbm.2.1 k).1 (hpidx_not_bl k) pmNew
                exact PageDll.set_of_not_mem h1 (hold_not_other k hkne) pmOld'
              · intro sc
                have h1 := PageDll.set_of_not_mem (hbm.2.2.2.1 sc).1 (hpidx_not_sl sc) pmNew
                exact PageDll.set_of_not_mem h1 (hold_not_slab sc) pmOld'
              · intro j _ hne
                by_cases hjo : j = old
                · subst hjo
                  rw [getD_set_self_pm pages1 hold_lt1 pmOld']
                  dsimp only [pmOld']
                  rw [← hgd_old, getD_set_ne_pm st.pages hold_ne_pidx pmNew]
                  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · rw [getD_set_ne_pm pages1 hjo pmOld', getD_set_ne_pm st.pages hne pmNew]
                  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · rw [getD_set_ne_pm pages1 (Ne.symm hold_ne_pidx) pmOld',
                  getD_set_self_pm st.pages hp_lt pmNew]
              · rw [getD_set_ne_pm pages1 (Ne.symm hold_ne_pidx) pmOld',
                  getD_set_self_pm st.pages hp_lt pmNew]
              · rw [getD_set_ne_pm pages1 (Ne.symm hold_ne_pidx) pmOld',
                  getD_set_self_pm st.pages hp_lt pmNew]
              · rw [hmul_old] at hm2
                rw [hdata2, pageMetaArray_split_replace_mul st.metaAddr pages1 pmOld' old hold_lt1]
                unfold pageMetaCell
                unfold HeapState.metaAddr at hm2 ⊢
                framecalc using hm2

end LeanQbe.T.Std.Alloc.Proofs.Buddy
