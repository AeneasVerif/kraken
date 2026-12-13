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
