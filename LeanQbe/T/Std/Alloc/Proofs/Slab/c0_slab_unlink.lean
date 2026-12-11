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
import Kraken.Separation

/-!
# WP Soundness Proof for `c0_slab_unlink` (`Proofs/Slab/c0_slab_unlink.lean`)

Verifies `c0_slab_unlink_body` against `c0SlabUnlinkSpec` (`Γ`-parametric, `framecalc.check true`,
`<= std3`). Mirrors Phase 1a `c0_buddy_unlink.lean` on `slab_head[sc]` and `slab_nonempty`.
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

/-- Pure post-state construction for `c0_slab_unlink`. -/
private theorem slab_unlink_build_state {h poolBase : BitVec 64} {poolCap : Nat} {st : HeapState}
    {pidx sc : BitVec 32}
    (hlay : st.LayoutWf h poolBase poolCap) (hbm : st.BuddyMetaWf)
    (hsc : sc.toNat < Spec.numClasses) (hp_lt : pidx.toNat < st.pages.length)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx.toNat default).sc_or_ord.toNat = sc.toNat)
    (hfc_pos : 0 < (st.pages.getD pidx.toNat default).free_cnt.toNat) :
    let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
    let next := (st.pages[pidx.toNat]'hp_lt).next_page
    let pages2 := unlinkPages2 st.pages prev next
    let pmClr : C0PageMeta :=
      { pages2.getD pidx.toNat default with
        prev_page := nilPage, next_page := nilPage, free_cnt := 0#16 }
    let pages3 := pages2.set pidx.toNat pmClr
    let sh' := if prev ≠ nilPage then st.slabHeads else st.slabHeads.set sc.toNat next
    let hdr' := unlinkHdr true st.hdr sc.toNat prev next
    ∃ sl' : Fin 23 → List Nat,
      let st' : HeapState :=
        { st with hdr := hdr', slabHeads := sh', pages := pages3, slabLists := sl' }
      st'.LayoutWf h poolBase poolCap ∧
      st'.BuddyMetaWf ∧
      SameGeom st st' ∧
      st'.hdr.free_pages = st.hdr.free_pages ∧
      st'.hdr.live_allocs = st.hdr.live_allocs ∧
      st'.hdr.live_bytes = st.hdr.live_bytes ∧
      st'.pages.length = st.pages.length ∧
      (∀ j, j < st.pages.length → j ≠ pidx.toNat →
        Meta5Eq (st'.pages.getD j default) (st.pages.getD j default)) ∧
      (st'.pages.getD pidx.toNat default).state = pageSlab ∧
      (st'.pages.getD pidx.toNat default).sc_or_ord =
        (st.pages.getD pidx.toNat default).sc_or_ord ∧
      (st'.pages.getD pidx.toNat default).run_pages =
        (st.pages.getD pidx.toNat default).run_pages ∧
      (st'.pages.getD pidx.toNat default).free_cnt = 0#16 ∧
      (st'.pages.getD pidx.toNat default).bm = (st.pages.getD pidx.toNat default).bm ∧
      freePagesCount st'.pages = freePagesCount st.pages ∧
      (AllPagesCovered st.pages → AllPagesCovered st'.pages) ∧
      (NoFreeBuddies st.pages → NoFreeBuddies st'.pages) ∧
      st'.liveAt = st.liveAt ∧
      dataPagesMem st.dataBase pages3 st.pages.length =
        dataPagesMem st.dataBase st.pages st.pages.length := by
  dsimp only
  let scFin : Fin 23 := ⟨sc.toNat, hsc⟩
  have hplen := layoutWf_pages_len hlay
  have hlen_max : st.pages.length ≤ maxPages := by have := layoutWf_numPages_le_max hlay; omega
  have hsh_len := layoutWf_slabHeads_len hlay
  have hbh_len := layoutWf_buddyHeads_len hlay
  have hp_mem : pidx.toNat ∈ st.slabLists scFin :=
    ((hbm.2.2.2.1 scFin).2.2.2 pidx.toNat).mpr ⟨hp_lt, hsl, hsc_pm, hfc_pos⟩
  let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
  let next := (st.pages[pidx.toNat]'hp_lt).next_page
  let pages2 := unlinkPages2 st.pages prev next
  let pmClr : C0PageMeta :=
    { pages2.getD pidx.toNat default with
      prev_page := nilPage, next_page := nilPage, free_cnt := 0#16 }
  let pages3 := pages2.set pidx.toNat pmClr
  let sh' := if prev ≠ nilPage then st.slabHeads else st.slabHeads.set sc.toNat next
  let hdr' := unlinkHdr true st.hdr sc.toNat prev next
  have hlen2 : pages2.length = st.pages.length := unlinkPages2_len st.pages prev next
  have hlen3 : pages3.length = st.pages.length := by simp [pages3, hlen2]
  have hp_lt2 : pidx.toNat < pages2.length := by omega
  obtain ⟨hmeta2, hbw2, hfp2, hdata2⟩ := unlinkPages2_props st.dataBase hbm.1 prev next
  have hmeta3 := pages3_meta5_ne (pidx := pidx.toNat) pmClr hmeta2
  have ⟨hs2_p, hsc2_p, hrp2_p, _, hbm2_p⟩ := hmeta2 pidx.toNat
  have hswf_clr : SlabPageWf pmClr := by
    rcases (hbm.1 pidx.toNat hp_lt).2.2.2 hsl with ⟨h1, _, h3, h4⟩
    have hcnt2 := slabCount_ge_2 hsc
    exact ⟨by dsimp only [pmClr]; rw [hsc2_p]; exact h1,
      by dsimp only [pmClr]; rw [hsc2_p, hsc_pm]; simp; omega,
      by dsimp only [pmClr]; rw [hsc2_p, hbm2_p]; exact h3,
      by dsimp only [pmClr]; rw [hsc2_p, hbm2_p]; exact h4⟩
  have ⟨hbw3, _, _, hfp3_2⟩ := pagesBlockWf_set_slab_from_unit hbw2 hp_lt2 pmClr
    (Or.inl (hs2_p.trans hsl)) (hs2_p.trans hsl) hswf_clr
  have hfp3 : freePagesCount pages3 = freePagesCount st.pages := hfp3_2.trans hfp2
  have hdata3 : dataPagesMem st.dataBase pages3 st.pages.length =
      dataPagesMem st.dataBase st.pages st.pages.length := by
    rw [dataPagesMem_set_same_pageMem st.dataBase pages2 pmClr (by unfold pageMem; rfl) _, hdata2]
  have hp3_self : pages3.getD pidx.toNat default = pmClr := getD_set_self_pm pages2 hp_lt2 pmClr
  obtain ⟨pre, suf, _, hfam_slab', hfam_buddy'⟩ := dllFamily_unlink_pair
    (P := fun pm c => pm.state = pageSlab ∧ pm.sc_or_ord.toNat = c ∧ 0 < pm.free_cnt.toNat)
    (Q := fun pm k => pm.state = pageFree ∧ pm.sc_or_ord.toNat = k)
    hbm.2.2.2 ⟨hbm.2.1, hbm.2.2.1⟩ (by decide) hsh_len hlen_max hp_lt scFin hp_mem pmClr
    (fun _ _ _ hP hQ => by rw [hP.1] at hQ; nomatch hQ.1)
    (fun _ _ _ h1 h2 => h1.2.1.symm.trans h2.2.1)
    (fun _ _ _ ⟨m1, m2, _, m4, _⟩ => by simp only [m1, m2, m4])
    (fun _ _ _ ⟨m1, m2, _⟩ => by simp only [m1, m2])
    hmeta3 (fun _ h => by simp [pmClr] at h)
    (fun _ h => by dsimp only [pmClr] at h; rw [hs2_p, hsl] at h; nomatch h.1)
  let sl' : Fin 23 → List Nat := fun c => if c = scFin then pre ++ suf else st.slabLists c
  refine ⟨sl', ?_⟩
  let st' : HeapState :=
    { st with hdr := hdr', slabHeads := sh', pages := pages3, slabLists := sl' }
  have hf := unlinkHdr_fields true st.hdr sc.toNat prev next
  have hsn_eq :
      (if prev = nilPage ∧ next = nilPage then
        st.hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 scFin.val)
       else st.hdr.slab_nonempty) = st'.hdr.slab_nonempty := by
    dsimp only [st', hdr', unlinkHdr, scFin]; split <;> rfl
  have hbn_eq : st.hdr.buddy_nonempty = st'.hdr.buddy_nonempty := hf.2.2.2.2.2.2.2.2.2.2 rfl |>.symm
  have hgeom : SameGeom st st' :=
    ⟨rfl, rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, rfl⟩
  have hsh'_len : sh'.length = Spec.numClasses := by dsimp only [sh']; split <;> simp [hsh_len]
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay hgeom hlen3 hbh_len hsh'_len
  rw [hsn_eq] at hfam_slab'; rw [hbn_eq] at hfam_buddy'
  have hbm' : st'.BuddyMetaWf := ⟨hbw3, hfam_buddy'.1, hfam_buddy'.2, hfam_slab'⟩
  have hall_meta : ∀ j, j < st.pages.length →
      (pages3.getD j default).state = (st.pages.getD j default).state ∧
      (pages3.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pages3.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pages3.getD j default).bm = (st.pages.getD j default).bm := fun j hj => by
    by_cases hjp : j = pidx.toNat
    · subst hjp; rw [hp3_self]; exact ⟨hs2_p, hsc2_p, hrp2_p, hbm2_p⟩
    · have ⟨m1, m2, m3, _, m5⟩ := hmeta3 j hj hjp; exact ⟨m1, m2, m3, m5⟩
  exact ⟨hlay', hbm', hgeom, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hlen3, hmeta3,
    by rw [hp3_self]; exact hs2_p.trans hsl, by rw [hp3_self]; exact hsc2_p,
    by rw [hp3_self]; exact hrp2_p, by rw [hp3_self], by rw [hp3_self]; exact hbm2_p, hfp3,
    allPagesCovered_of_same_meta hlen3 fun j hj =>
      let ⟨m1, m2, m3, _⟩ := hall_meta j hj; ⟨m1, m2, m3⟩,
    noFreeBuddies_of_same_meta hlen3 fun j hj =>
      let ⟨m1, m2, _⟩ := hall_meta j hj; ⟨m1, m2⟩,
    liveAt_congr (by unfold HeapState.dataBase; exact hf.2.2.2.1)
      (by unfold HeapState.dataEnd; exact hf.2.2.2.2.1) hlen3 hall_meta, hdata3⟩

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_unlink`. -/
theorem c0_slab_unlink_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_unlink.as) (m : Mem 64) (Q : Post c0_slab_unlink.rs) (X : XPost),
    c0SlabUnlinkSpec xs m Q X → Func.wp Γ c0_slab_unlink.body xs m Q X := by
  dsimp [c0_slab_unlink]
  rintro ⟨h, pidx, sc, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, R, hlay, hbm, hsc, hp_lt, hsl, hsc_pm, hfc_pos, hm, hQ⟩
  have hplen := layoutWf_pages_len hlay
  have hlen_max : st.pages.length ≤ maxPages := by have := layoutWf_numPages_le_max hlay; omega
  have hsh_len := layoutWf_slabHeads_len hlay
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  let scFin : Fin 23 := ⟨sc.toNat, hsc⟩
  have hp_mem : pidx.toNat ∈ st.slabLists scFin :=
    ((hbm.2.2.2.1 scFin).2.2.2 pidx.toNat).mpr ⟨hp_lt, hsl, hsc_pm, hfc_pos⟩
  let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
  let next := (st.pages[pidx.toNat]'hp_lt).next_page
  let pages2 := unlinkPages2 st.pages prev next
  let pmClr : C0PageMeta :=
    { pages2.getD pidx.toNat default with
      prev_page := nilPage, next_page := nilPage, free_cnt := 0#16 }
  let sh' := if prev ≠ nilPage then st.slabHeads else st.slabHeads.set sc.toNat next
  let hdr' := unlinkHdr true st.hdr sc.toNat prev next
  have hp_lt2 : pidx.toNat < pages2.length := by rw [unlinkPages2_len]; exact hp_lt
  have hm_init := heapMem_split_pageMeta hha hp_lt hm
  clear hm
  unfold Func.wp c0_slab_unlink_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine heapMem_unlink_wp_core Γ Q X true (hdr' := hdr') (bh' := st.buddyHeads) (sh' := sh')
        hp_lt hlen_max (hbm.2.2.2.1 scFin).1 (hbm.2.2.2.1 scFin).2.1 hp_mem hsc_sh hsc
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
                 run_pages := (pages2[pidx.toNat]'hp_lt2).run_pages
                 free_cnt := 0#16
                 state := (pages2[pidx.toNat]'hp_lt2).state
                 sc_or_ord := (pages2[pidx.toNat]'hp_lt2).sc_or_ord } : C0PageMeta) =
              pmClr := by
            dsimp only [pmClr, nilPage]; rw [getD_eq_getElem_pm pages2 hp_lt2]
          obtain ⟨sl', hlay', hbm', hgeom', hfp_hdr, hla_hdr, hlb_hdr, hlen3, hmeta3,
              hp3_sl, hp3_sc, hp3_rp, hp3_fc, hp3_bm, hfp3, hcov3, hnob3, hlive', hdata3⟩ :=
            slab_unlink_build_state hlay hbm hsc hp_lt hsl hsc_pm hfc_pos
          let pages3 := pages2.set pidx.toNat pmClr
          let st' : HeapState :=
            { st with hdr := hdr', slabHeads := sh', pages := pages3, slabLists := sl' }
          refine hQ st' m3 hlay' hbm' hgeom' hfp_hdr hla_hdr hlb_hdr hlen3 hmeta3
            hp3_sl hp3_sc hp3_rp hp3_fc hp3_bm hfp3 hcov3 hnob3 hlive' ?_
          rw [hpmClr_eq] at hm3
          have hdata_eq : dataPagesMem st.dataBase st.pages st.pages.length =
              (emp ⋆ dataPagesMem st.dataBase st'.pages st.pages.length) := by
            dsimp only [st']; rw [emp_sep, hdata3]
          have hfin := heapMem_finish_unlink (st := st) (st' := st') (Rrest := R) hp_lt2
            hha.symm hgeom'.2.2.2.2.1 hgeom'.2.2.2.2.2.1 hgeom'.2.2.2.2.2.2.1 rfl
            rfl hgeom'.2.2.2.2.2.2.2.1 rfl rfl rfl rfl rfl hlen3 hdata_eq hm3
          rwa [sep_emp] at hfin

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
