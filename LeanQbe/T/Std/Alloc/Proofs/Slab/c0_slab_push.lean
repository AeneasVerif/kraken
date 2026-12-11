/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Std.Alloc.Proofs.Lib.Unlink
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import Kraken.Separation

/-!
# WP Soundness Proof for `c0_slab_push` (`Proofs/Slab/c0_slab_push.lean`)

Verifies `c0_slab_push_body` against `c0SlabPushSpec` (`Γ`-parametric, `framecalc.check true`,
`<= std3`). Mirrors Phase 1a `c0_buddy_push.lean` on `slab_head[sc]` and `slab_nonempty`.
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

private theorem bv16_ofNat_toNat_fc {fc sc : Nat} (hfc : fc < slabCount sc) :
    (BitVec.ofNat 16 fc).toNat = fc := by
  have hle := slabCount_le_256 sc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Pure post-state assembly for `c0_slab_push` after linking `pidx` at head of `slab_head[sc]`. -/
private theorem slab_push_finish {h poolBase : BitVec 64} {poolCap : Nat}
    {st : HeapState} {pidx sc freeCnt : BitVec 32} {pagesF : List C0PageMeta}
    (hlay : st.LayoutWf h poolBase poolCap) (hbm : st.BuddyMetaWf)
    (hsc : sc.toNat < Spec.numClasses) (hp_lt : pidx.toNat < st.pages.length)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx.toNat default).sc_or_ord.toNat = sc.toNat)
    (hfc0 : (st.pages.getD pidx.toNat default).free_cnt = 0#16)
    (hfc_pos : 0 < freeCnt.toNat) (hfc_lt : freeCnt.toNat < slabCount sc.toNat)
    (hFlen : pagesF.length = st.pages.length) (hFbw : PagesBlockWf pagesF)
    (hFdll : PageDll pagesF nilPage pidx (pidx.toNat :: st.slabLists ⟨sc.toNat, hsc⟩))
    (hFother_sl : ∀ c : Fin 23, c ≠ ⟨sc.toNat, hsc⟩ →
      PageDll pagesF nilPage (st.slabHeads.getD c.val nilPage) (st.slabLists c))
    (hFbud : ∀ k : Fin 24,
      PageDll pagesF nilPage (st.buddyHeads.getD k.val nilPage) (st.buddyLists k))
    (hFmeta : ∀ j, j < st.pages.length → j ≠ pidx.toNat →
      (pagesF.getD j default).state = (st.pages.getD j default).state ∧
      (pagesF.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pagesF.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pagesF.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
      (pagesF.getD j default).bm = (st.pages.getD j default).bm)
    (hFst : (pagesF.getD pidx.toNat default).state = pageSlab)
    (hFsc : (pagesF.getD pidx.toNat default).sc_or_ord =
      (st.pages.getD pidx.toNat default).sc_or_ord)
    (hFrp : (pagesF.getD pidx.toNat default).run_pages =
      (st.pages.getD pidx.toNat default).run_pages)
    (hFfc : (pagesF.getD pidx.toNat default).free_cnt = BitVec.ofNat 16 freeCnt.toNat)
    (hFbm : (pagesF.getD pidx.toNat default).bm = (st.pages.getD pidx.toNat default).bm)
    (_hFfp : freePagesCount pagesF = freePagesCount st.pages) :
    let scFin : Fin 23 := ⟨sc.toNat, hsc⟩
    let sh' := st.slabHeads.set sc.toNat pidx
    let hdr' := C0HeapHdr.set_slab_nonempty st.hdr
      (st.hdr.slab_nonempty ||| (1#64 <<< BitVec.ofNat 64 sc.toNat))
    let sl' : Fin 23 → List Nat := fun c =>
      if c = scFin then pidx.toNat :: st.slabLists c else st.slabLists c
    let st' : HeapState :=
      { st with hdr := hdr', slabHeads := sh', pages := pagesF, slabLists := sl' }
    st'.LayoutWf h poolBase poolCap ∧
    st'.BuddyMetaWf ∧
    SameGeom st st' ∧
    (AllPagesCovered st.pages → AllPagesCovered st'.pages) ∧
    (NoFreeBuddies st.pages → NoFreeBuddies st'.pages) ∧
    st'.liveAt = st.liveAt := by
  dsimp only
  let scFin : Fin 23 := ⟨sc.toNat, hsc⟩
  let sh' := st.slabHeads.set sc.toNat pidx
  let hdr' := C0HeapHdr.set_slab_nonempty st.hdr
    (st.hdr.slab_nonempty ||| (1#64 <<< BitVec.ofNat 64 sc.toNat))
  let sl' : Fin 23 → List Nat := fun c =>
    if c = scFin then pidx.toNat :: st.slabLists c else st.slabLists c
  let st' : HeapState :=
    { st with hdr := hdr', slabHeads := sh', pages := pagesF, slabLists := sl' }
  have hsh_len := layoutWf_slabHeads_len hlay
  have hbh_len := layoutWf_buddyHeads_len hlay
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hpidx_not_bl : ∀ k : Fin 24, pidx.toNat ∉ st.buddyLists k := fun k hm => by
    have hf := ((hbm.2.1 k).2.2.2 pidx.toNat).mp hm |>.2.1; rw [hsl] at hf; nomatch hf
  have hpidx_not_sl : ∀ c : Fin 23, pidx.toNat ∉ st.slabLists c := fun c hm => by
    have hpos := ((hbm.2.2.2.1 c).2.2.2 pidx.toNat).mp hm |>.2.2.2; rw [hfc0] at hpos; simp at hpos
  have hgeom : SameGeom st st' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay hgeom hFlen hbh_len (by rw [List.length_set, hsh_len])
  have ⟨hfam_slab', hfam_bud'⟩ := dllFamily_push_pair
    (P := fun pm c => pm.state = pageSlab ∧ pm.sc_or_ord.toNat = c ∧ 0 < pm.free_cnt.toNat)
    (Q := fun pm k => pm.state = pageFree ∧ pm.sc_or_ord.toNat = k)
    hbm.2.2.2 ⟨hbm.2.1, hbm.2.2.1⟩ (by decide) hp_lt scFin hsc_sh hFlen
    hFdll hFother_sl hFbud hpidx_not_sl hpidx_not_bl
    (fun _ _ _ h1 h2 => h1.2.1.symm.trans h2.2.1)
    (fun _ _ _ ⟨m1, m2, _, m4, _⟩ => by simp only [m1, m2, m4])
    (fun _ _ _ ⟨m1, m2, _⟩ => by simp only [m1, m2])
    (fun j hj hne => hFmeta j hj hne)
    ⟨hFst, by rw [hFsc]; exact hsc_pm, by rw [hFfc, bv16_ofNat_toNat_fc hfc_lt]; exact hfc_pos⟩
    (fun _ h => by rw [hFst] at h; nomatch h.1)
  have hbm' : st'.BuddyMetaWf := ⟨hFbw, hfam_bud'.1, hfam_bud'.2, hfam_slab'⟩
  have hall_meta : ∀ j, j < st.pages.length →
      (pagesF.getD j default).state = (st.pages.getD j default).state ∧
      (pagesF.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pagesF.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pagesF.getD j default).bm = (st.pages.getD j default).bm := fun j hj => by
    by_cases hjp : j = pidx.toNat
    · subst hjp; exact ⟨hFst.trans hsl.symm, hFsc, hFrp, hFbm⟩
    · have ⟨m1, m2, m3, _, m5⟩ := hFmeta j hj hjp; exact ⟨m1, m2, m3, m5⟩
  exact ⟨hlay', hbm', hgeom,
    allPagesCovered_of_same_meta hFlen fun j hj =>
      let ⟨m1, m2, m3, _⟩ := hall_meta j hj; ⟨m1, m2, m3⟩,
    noFreeBuddies_of_same_meta hFlen fun j hj =>
      let ⟨m1, m2, _⟩ := hall_meta j hj; ⟨m1, m2⟩,
    liveAt_congr rfl rfl hFlen hall_meta⟩

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_push`. -/
theorem c0_slab_push_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_push.as) (m : Mem 64) (Q : Post c0_slab_push.rs) (X : XPost),
    c0SlabPushSpec xs m Q X → Func.wp Γ c0_slab_push.body xs m Q X := by
  dsimp [c0_slab_push]
  rintro ⟨h, pidx, sc, freeCnt, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, R, hlay, hbm, hsc, hp_lt, hsl, hsc_pm, hfc0, hfc_pos, hfc_lt, hm, hQ⟩
  have hplen := layoutWf_pages_len hlay
  have hnp_max := layoutWf_numPages_le_max hlay
  have hlen_max : st.pages.length ≤ maxPages := by omega
  have hsh_len := layoutWf_slabHeads_len hlay
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hpidx_not_bl : ∀ k : Fin 24, pidx.toNat ∉ st.buddyLists k := fun k hm => by
    have hf := ((hbm.2.1 k).2.2.2 pidx.toNat).mp hm |>.2.1; rw [hsl] at hf; nomatch hf
  have hpidx_not_sl : ∀ c : Fin 23, pidx.toNat ∉ st.slabLists c := fun c hm => by
    have hpos := ((hbm.2.2.2.1 c).2.2.2 pidx.toNat).mp hm |>.2.2.2; rw [hfc0] at hpos; simp at hpos
  let scFin : Fin 23 := ⟨sc.toNat, hsc⟩
  have hdll_sc := (hbm.2.2.2.1 scFin).1
  have hnd_sc := (hbm.2.2.2.1 scFin).2.1
  have hold_eq : st.slabHeads[sc.toNat]'hsc_sh = st.slabHeads.getD sc.toNat nilPage := by
    simp [List.getD_eq_getElem?_getD, hsc_sh]
  have hpidx_ofNat : BitVec.ofNat 32 pidx.toNat = pidx := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold heapMem at hm
  rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
  unfold pageMetaCell at hm
  have hm_step :
      (bytes h st.hdr.toBytes ⋆
       array (t := i32) (h + 176#64) st.slabHeads ⋆
       bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
         (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
       (region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 80#64) st.buddyHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
        pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
          (st.pages.drop (pidx.toNat + 1)) ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆ R)) m := by
    unfold HeapState.metaAddr at hm ⊢; framecalc using hm
  clear hm
  unfold Func.wp c0_slab_push_body
  have hmul48 := bv32_sw64_mul48 pidx
  have hsc_lt23 : sc.toNat < 23 := hsc
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      let pmNew : C0PageMeta :=
        { st.pages[pidx.toNat]'hp_lt with
          free_cnt := BitVec.ofNat 16 freeCnt.toNat
          prev_page := nilPage
          next_page := st.slabHeads[sc.toNat]'hsc_sh }
      let pages1 : List C0PageMeta := st.pages.set pidx.toNat pmNew
      have hpm_eq :
          ({ bm := (st.pages[pidx.toNat]'hp_lt).bm
             next_page := st.slabHeads[sc.toNat]'hsc_sh
             prev_page := 0xFFFFFFFF#32
             run_pages := (st.pages[pidx.toNat]'hp_lt).run_pages
             free_cnt := BitVec.setWidth 16 freeCnt
             state := (st.pages[pidx.toNat]'hp_lt).state
             sc_or_ord := (st.pages[pidx.toNat]'hp_lt).sc_or_ord } : C0PageMeta) = pmNew := by
        dsimp only [pmNew, nilPage]; rw [bv16_setWidth_eq freeCnt]
      have hm_p1 :
          (bytes h st.hdr.toBytes ⋆
           array (t := i32) (h + 176#64) st.slabHeads ⋆
           pageMetaArray st.metaAddr pages1 ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 80#64) st.buddyHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase st.pages st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) m1 := by
        dsimp only at hm1
        rw [hpm_eq] at hm1
        rw [pageMetaArray_split_replace_mul st.metaAddr st.pages pmNew pidx.toNat hp_lt]
        unfold pageMetaCell; unfold HeapState.metaAddr at hm1 ⊢; framecalc using hm1
      have hgd_pidx : st.pages.getD pidx.toNat default = st.pages[pidx.toNat]'hp_lt :=
        getD_eq_getElem_pm st.pages hp_lt
      have hswf_new : SlabPageWf pmNew := by
        have hswf0 := (hbm.1 pidx.toNat hp_lt).2.2.2 hsl
        rcases hswf0 with ⟨h1, _, h3, h4⟩
        refine ⟨by dsimp only [pmNew]; rw [← hgd_pidx]; exact h1,
          by dsimp only [pmNew]; rw [← hgd_pidx, hsc_pm, bv16_ofNat_toNat_fc hfc_lt]; exact hfc_lt,
          by dsimp only [pmNew]; rw [← hgd_pidx]; exact h3,
          by dsimp only [pmNew]; rw [← hgd_pidx]; exact h4⟩
      have ⟨hbw1, _, _, hfp1⟩ := pagesBlockWf_set_slab_from_unit hbm.1 hp_lt pmNew
        (Or.inl hsl) (by dsimp only [pmNew]; rw [← hgd_pidx]; exact hsl) hswf_new
      have hdata1 : dataPagesMem st.dataBase pages1 st.pages.length =
          dataPagesMem st.dataBase st.pages st.pages.length :=
        dataPagesMem_set_same_pageMem st.dataBase st.pages pmNew
          (by rw [hgd_pidx]; unfold pageMem; rfl) _
      refine wp_join_state0 (α := List C0PageMeta)
        (fun pagesF ml =>
          pagesF.length = st.pages.length ∧
          PagesBlockWf pagesF ∧
          PageDll pagesF nilPage pidx (pidx.toNat :: st.slabLists scFin) ∧
          (∀ c : Fin 23, c ≠ scFin →
            PageDll pagesF nilPage (st.slabHeads.getD c.val nilPage) (st.slabLists c)) ∧
          (∀ k : Fin 24,
            PageDll pagesF nilPage (st.buddyHeads.getD k.val nilPage) (st.buddyLists k)) ∧
          freePagesCount pagesF = freePagesCount st.pages ∧
          (∀ j, j < st.pages.length → j ≠ pidx.toNat →
            (pagesF.getD j default).state = (st.pages.getD j default).state ∧
            (pagesF.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
            (pagesF.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
            (pagesF.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
            (pagesF.getD j default).bm = (st.pages.getD j default).bm) ∧
          (pagesF.getD pidx.toNat default).state = pageSlab ∧
          (pagesF.getD pidx.toNat default).sc_or_ord =
            (st.pages.getD pidx.toNat default).sc_or_ord ∧
          (pagesF.getD pidx.toNat default).run_pages =
            (st.pages.getD pidx.toNat default).run_pages ∧
          (pagesF.getD pidx.toNat default).free_cnt = BitVec.ofNat 16 freeCnt.toNat ∧
          (pagesF.getD pidx.toNat default).bm = (st.pages.getD pidx.toNat default).bm ∧
          (bytes h st.hdr.toBytes ⋆
           array (t := i32) (h + 176#64) st.slabHeads ⋆
           pageMetaArray st.metaAddr pagesF ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 80#64) st.buddyHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase pagesF st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) ml)
        ?_ ?_
      · intro _J pagesF m2 ⟨hFlen, hFbw, hFdll, hFother, hFbud, hFfp, hFmeta,
            hFst, hFsc, hFrp, hFfc, hFbm, hm2⟩
        sym =>
          fsteps
          tactic =>
            rename_i _ pk pk_h _ _ m3 hm3
            let sh' := st.slabHeads.set sc.toNat pidx
            let hdr' := C0HeapHdr.set_slab_nonempty st.hdr
              (st.hdr.slab_nonempty ||| (1#64 <<< BitVec.ofNat 64 sc.toNat))
            let sl' : Fin 23 → List Nat := fun c =>
              if c = scFin then pidx.toNat :: st.slabLists c else st.slabLists c
            let st' : HeapState :=
              { st with hdr := hdr', slabHeads := sh', pages := pagesF, slabLists := sl' }
            have ⟨hlay', hbm', hgeom', hcov', hnob', hlive'⟩ :=
              slab_push_finish hlay hbm hsc hp_lt hsl hsc_pm hfc0 hfc_pos hfc_lt hFlen hFbw
                hFdll hFother hFbud hFmeta hFst hFsc hFrp hFfc hFbm hFfp
            refine hQ st' m3 hlay' hbm' hgeom' rfl rfl rfl hFlen hFmeta hFst hFsc hFrp hFfc hFbm
              hFfp hcov' hnob' hlive' ?_
            unfold heapMem
            rw [show st'.hdrAddr = h from hha.symm, show st'.metaAddr = st.metaAddr from rfl,
              show st'.dataBase = st.dataBase from rfl, show st'.dataEnd = st.dataEnd from rfl,
              show st'.tailSlack = st.tailSlack from rfl,
              show st'.prefixPad = st.prefixPad from rfl]
            dsimp only [st', sh', hdr']; rw [hFlen]
            rw [pk_h, bv64_shl_small_eq (by unfold Spec.numClasses at hsc; omega)] at hm3
            framecalc using hm3
      · intro J hJ
        by_cases hnil : st.slabHeads[sc.toNat]'hsc_sh = nilPage
        · have hnil' : st.slabHeads.getD sc.toNat nilPage = nilPage := by rwa [← hold_eq]
          have hsl0 : st.slabLists scFin = [] :=
            (PageDll.hd_eq_nil_iff hlen_max hdll_sc).mp hnil'
          sym =>
            fsteps
            tactic =>
              refine hJ pages1 m1 ⟨by simp [pages1], hbw1, ?_, ?_, ?_, hfp1, ?_, ?_, ?_, ?_, ?_,
                ?_, ?_⟩
              · have hp_nil := PageDll.push_nil hp_lt pmNew rfl hnil
                rw [hpidx_ofNat] at hp_nil; rw [hsl0]; exact hp_nil
              · intro c _; exact PageDll.set_of_not_mem (hbm.2.2.2.1 c).1 (hpidx_not_sl c) pmNew
              · intro k; exact PageDll.set_of_not_mem (hbm.2.1 k).1 (hpidx_not_bl k) pmNew
              · intro j _ hne
                rw [getD_set_ne_pm st.pages hne pmNew]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · rw [getD_set_self_pm st.pages hp_lt pmNew]; dsimp only [pmNew]
                rw [← hgd_pidx]; exact hsl
              · rw [getD_set_self_pm st.pages hp_lt pmNew]; dsimp only [pmNew]; rw [← hgd_pidx]
              · rw [getD_set_self_pm st.pages hp_lt pmNew]; dsimp only [pmNew]; rw [← hgd_pidx]
              · rw [getD_set_self_pm st.pages hp_lt pmNew]
              · rw [getD_set_self_pm st.pages hp_lt pmNew]; dsimp only [pmNew]; rw [← hgd_pidx]
              · rw [hdata1]; framecalc using hm_p1
        · obtain ⟨old, rest, hold_lt1, hold_ne_pidx, hsl_eq, _, hmul_old⟩ :=
            push_hd_ne_focus hlen_max hsc_sh hdll_sc (hpidx_not_sl scFin) pmNew hnil
          rw [pageMetaArray_split_mul st.metaAddr pages1 old hold_lt1, ← hmul_old] at hm_p1
          unfold pageMetaCell HeapState.metaAddr at hm_p1
          sym =>
            fsteps
            tactic =>
              rename_i _ m2 hm2
              obtain ⟨h2len, hbw2, hdll2_sc, hother2, hbud2, hfp2_1, hdata2_1, hmeta2, hp2⟩ :=
                push_cons_pages2 st.dataBase
                  (P1 := fun pm c =>
                    pm.state = pageSlab ∧ pm.sc_or_ord.toNat = c ∧ 0 < pm.free_cnt.toNat)
                  (P2 := fun pm k => pm.state = pageFree ∧ pm.sc_or_ord.toNat = k)
                  scFin hsc_sh hbm.2.2.2.1 hbm.2.1
                  (fun _ _ _ h1 h2 => h1.2.1.symm.trans h2.2.1)
                  (fun _ _ _ h1 h2 => by rw [h1.1] at h2; nomatch h2.1)
                  hp_lt hpidx_not_sl hpidx_not_bl pmNew rfl rfl hold_lt1 hold_ne_pidx
                  hsl_eq hbw1
              refine hJ _ m2 ⟨h2len, hbw2, hdll2_sc, hother2, hbud2, hfp2_1.trans hfp1,
                fun j _ hj => hmeta2 j hj,
                by rw [hp2]; dsimp only [pmNew]; rw [← hgd_pidx]; exact hsl,
                by rw [hp2]; dsimp only [pmNew]; rw [← hgd_pidx],
                by rw [hp2]; dsimp only [pmNew]; rw [← hgd_pidx],
                by rw [hp2],
                by rw [hp2]; dsimp only [pmNew]; rw [← hgd_pidx], ?_⟩
              rw [hmul_old] at hm2
              rw [hdata2_1, hdata1,
                pageMetaArray_split_replace_mul st.metaAddr pages1 _ old hold_lt1]
              unfold pageMetaCell HeapState.metaAddr; framecalc using hm2

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
