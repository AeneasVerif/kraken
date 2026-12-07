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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
meta import LeanQbe.T.Logic.C0Step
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

private theorem bv32_sw64_mul48_su (x : BitVec 32) :
    BitVec.setWidth 64 x * 48#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  rw [show (48 : Nat) % 2 ^ 64 = 48 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_shl_sc_eq_u (sc : BitVec 32) (hsc : sc.toNat < Spec.numClasses) :
    (1#64 : BitVec 64) <<< ((BitVec.setWidth 64 sc).toNat % 64) =
      1#64 <<< BitVec.ofNat 64 sc.toNat := by
  have h1 : (BitVec.setWidth 64 sc).toNat % 64 = sc.toNat := by
    rw [bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
  have h2 : (BitVec.ofNat 64 sc.toNat).toNat = sc.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
  rw [h1, BitVec.shiftLeft_eq', h2]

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
        prev_page := nilPage, next_page := nilPage, free_cnt := 0#16 }
    let pages3 := pages2.set pidx.toNat pmClr
    let sh' := if prev ≠ nilPage then st.slabHeads else st.slabHeads.set sc.toNat next
    let hdr' :=
      if prev = nilPage ∧ next = nilPage then
        C0HeapHdr.set_slab_nonempty st.hdr
          (st.hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 sc.toNat))
      else st.hdr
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
        (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
        (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
        (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
        (st'.pages.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
        (st'.pages.getD j default).bm = (st.pages.getD j default).bm) ∧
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
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlen_max : st.pages.length ≤ maxPages := by have := hlay.2.2.2.2.2.2.2.2.2.1; omega
  have hsh_len : st.slabHeads.length = Spec.numClasses := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hp_mem : pidx.toNat ∈ st.slabLists scFin :=
    ((hbm.2.2.2.1 scFin).2.2.2 pidx.toNat).mpr ⟨hp_lt, hsl, hsc_pm, hfc_pos⟩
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
      prev_page := nilPage, next_page := nilPage, free_cnt := 0#16 }
  let pages3 := pages2.set pidx.toNat pmClr
  let sh' := if prev ≠ nilPage then st.slabHeads else st.slabHeads.set sc.toNat next
  let hdr' :=
    if prev = nilPage ∧ next = nilPage then
      C0HeapHdr.set_slab_nonempty st.hdr
        (st.hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 sc.toNat))
    else st.hdr
  obtain ⟨pre, suf, _, hxs_eq, hnd_ps, hmem_ps, hdll3, _, hpn_nil, hdisj_pres⟩ :=
    PageDll.unlink hlen_max (hbm.2.2.2.1 scFin).1 (hbm.2.2.2.1 scFin).2.1 hp_mem pmClr
  have hlen1 : pages1.length = st.pages.length := by dsimp only [pages1]; split <;> simp
  have hlen2 : pages2.length = st.pages.length := by dsimp only [pages2]; split <;> simp [hlen1]
  have hlen3 : pages3.length = st.pages.length := by simp [pages3, hlen2]
  have hp_lt2 : pidx.toNat < pages2.length := by omega
  have hmeta1 : ∀ j,
      (pages1.getD j default).state = (st.pages.getD j default).state ∧
      (pages1.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pages1.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pages1.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
      (pages1.getD j default).bm = (st.pages.getD j default).bm := by
    intro j; dsimp only [pages1]; split
    · by_cases hjp : j = prev.toNat
      · subst hjp
        by_cases hlt : prev.toNat < st.pages.length
        · rw [getD_set_self_pm st.pages hlt]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [List.set_eq_of_length_le (by omega)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [getD_set_ne_pm st.pages hjp]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hmeta2 : ∀ j,
      (pages2.getD j default).state = (st.pages.getD j default).state ∧
      (pages2.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pages2.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pages2.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
      (pages2.getD j default).bm = (st.pages.getD j default).bm := by
    intro j; dsimp only [pages2]; split
    · by_cases hjn : j = next.toNat
      · subst hjn
        by_cases hlt : next.toNat < pages1.length
        · rw [getD_set_self_pm pages1 hlt]; exact hmeta1 next.toNat
        · rw [List.set_eq_of_length_le (by omega)]; exact hmeta1 next.toNat
      · rw [getD_set_ne_pm pages1 hjn]; exact hmeta1 j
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
  have ⟨hs2_p, hsc2_p, hrp2_p, _, hbm2_p⟩ := hmeta2 pidx.toNat
  have hswf_clr : SlabPageWf pmClr := by
    have hswf0 := (hbm.1 pidx.toNat hp_lt).2.2.2 hsl
    rcases hswf0 with ⟨h1, _, h3, h4⟩
    have hcnt2 := slabCount_ge_2 hsc
    refine ⟨by dsimp only [pmClr]; rw [hsc2_p]; exact h1,
      by dsimp only [pmClr]; rw [hsc2_p, hsc_pm]; simp; omega,
      by dsimp only [pmClr]; rw [hsc2_p, hbm2_p]; exact h3,
      by dsimp only [pmClr]; rw [hsc2_p, hbm2_p]; exact h4⟩
  have ⟨hbw3, _, _, hfp3_2⟩ := pagesBlockWf_set_slab_from_unit hbw2 hp_lt2 pmClr
    (Or.inl (hs2_p.trans hsl)) (hs2_p.trans hsl) hswf_clr
  have hfp1 : freePagesCount pages1 = freePagesCount st.pages := by
    dsimp only [pages1]; split
    · by_cases hlt : prev.toNat < st.pages.length
      · have h := freePagesCount_set st.pages hlt
          { st.pages.getD prev.toNat default with next_page := next }
        dsimp only at h; omega
      · rw [List.set_eq_of_length_le (by omega)]
    · rfl
  have hfp2 : freePagesCount pages2 = freePagesCount st.pages := by
    dsimp only [pages2]; split
    · by_cases hlt : next.toNat < pages1.length
      · have h := freePagesCount_set pages1 hlt
          { pages1.getD next.toNat default with prev_page := prev }
        dsimp only at h; omega
      · rw [List.set_eq_of_length_le (by omega)]; exact hfp1
    · exact hfp1
  have hfp3 : freePagesCount pages3 = freePagesCount st.pages := hfp3_2.trans hfp2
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
  have hdata3 : dataPagesMem st.dataBase pages3 st.pages.length =
      dataPagesMem st.dataBase st.pages st.pages.length := by
    rw [dataPagesMem_set_same_pageMem st.dataBase pages2 pmClr (by unfold pageMem; rfl) _, hdata2]
  let sl' : Fin 23 → List Nat := fun c => if c = scFin then pre ++ suf else st.slabLists c
  refine ⟨sl', ?_⟩
  let st' : HeapState :=
    { st with hdr := hdr', slabHeads := sh', pages := pages3, slabLists := sl' }
  have hhdr_fields :
      hdr'.pool_base = st.hdr.pool_base ∧ hdr'.pool_cap = st.hdr.pool_cap ∧
      hdr'.meta_ptr = st.hdr.meta_ptr ∧ hdr'.data_base = st.hdr.data_base ∧
      hdr'.data_end = st.hdr.data_end ∧ hdr'.buddy_nonempty = st.hdr.buddy_nonempty ∧
      hdr'.live_allocs = st.hdr.live_allocs ∧ hdr'.live_bytes = st.hdr.live_bytes ∧
      hdr'.num_pages = st.hdr.num_pages ∧ hdr'.free_pages = st.hdr.free_pages := by
    dsimp only [hdr']; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hgeom : SameGeom st st' :=
    ⟨rfl, rfl, hhdr_fields.1, hhdr_fields.2.1, hhdr_fields.2.2.1, hhdr_fields.2.2.2.1,
     hhdr_fields.2.2.2.2.1, hhdr_fields.2.2.2.2.2.2.2.2.1, rfl⟩
  have hsh'_len : sh'.length = Spec.numClasses := by dsimp only [sh']; split <;> simp [hsh_len]
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay hgeom hlen3 hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsh'_len
  have hp3_self : (pages3.getD pidx.toNat default) = pmClr :=
    getD_set_self_pm pages2 hp_lt2 pmClr
  have hbm' : st'.BuddyMetaWf := by
    refine ⟨hbw3, ?_, ?_, ?_, ?_⟩
    · intro k
      have hdisj_k : ∀ y ∈ st.buddyLists k, y ∉ st.slabLists scFin := by
        intro y hyk hys
        have ⟨_, hfr, _⟩ := ((hbm.2.1 k).2.2.2 y).mp hyk
        have ⟨_, hsl_y, _, _⟩ := ((hbm.2.2.2.1 scFin).2.2.2 y).mp hys
        rw [hfr] at hsl_y; nomatch hsl_y
      refine ⟨hdisj_pres (st.buddyLists k) _ hdisj_k (hbm.2.1 k).1,
        (hbm.2.1 k).2.1,
        (by change hdr'.buddy_nonempty.getLsbD k.val = _; rw [hhdr_fields.2.2.2.2.2.1]
            exact (hbm.2.1 k).2.2.1),
        fun j => ?_⟩
      simp only [st', hlen3]
      constructor
      · intro hjm
        have ⟨hjlt, hjfr, hjord⟩ := ((hbm.2.1 k).2.2.2 j).mp hjm
        have hjne : j ≠ pidx.toNat := fun heq => hdisj_k j hjm (heq ▸ hp_mem)
        have ⟨m1, m2, _, _, _⟩ := hmeta3 j hjlt hjne
        exact ⟨hjlt, m1.trans hjfr, by rw [m2]; exact hjord⟩
      · rintro ⟨hjlt, hjfr, hjord⟩
        have hjne : j ≠ pidx.toNat := fun heq => by
          subst heq; rw [hp3_self] at hjfr; dsimp only [pmClr] at hjfr
          rw [hs2_p, hsl] at hjfr; nomatch hjfr
        have ⟨m1, m2, _, _, _⟩ := hmeta3 j hjlt hjne
        exact ((hbm.2.1 k).2.2.2 j).mpr ⟨hjlt, m1 ▸ hjfr, by rw [← m2]; exact hjord⟩
    · intro k hk1 hk2
      change hdr'.buddy_nonempty.getLsbD k = false
      rw [hhdr_fields.2.2.2.2.2.1]; exact hbm.2.2.1 k hk1 hk2
    · intro c
      by_cases hceq : c = scFin
      · subst hceq
        have hhd_sc : sh'.getD sc.toNat nilPage =
            (if prev ≠ nilPage then st.slabHeads.getD sc.toNat nilPage else next) := by
          dsimp only [sh']; split
          · rfl
          · simp [List.getD_eq_getElem?_getD, hsc_sh]
        refine ⟨?_, by simp only [st', sl', ↓reduceIte]; exact hnd_ps, ?_, ?_⟩
        · simp only [st', sl', ↓reduceIte]
          change PageDll pages3 nilPage (sh'.getD sc.toNat nilPage) (pre ++ suf)
          rw [hhd_sc]; exact hdll3
        · simp only [st', sl', ↓reduceIte]
          change hdr'.slab_nonempty.getLsbD sc.toNat = decide (pre ++ suf ≠ [])
          dsimp only [hdr']; split
          · rename_i hpn
            have hempty : pre ++ suf = [] := hpn_nil.mp hpn
            rw [hempty]
            change (st.hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 sc.toNat)).getLsbD
              sc.toNat = decide ([] ≠ ([] : List Nat))
            rw [bv64_and_not_shl_getLsbD _ (by unfold Spec.numClasses at hsc; omega)
              sc.toNat (by unfold Spec.numClasses at hsc; omega)]
            simp
          · rename_i hnpn
            have hne_ps : pre ++ suf ≠ [] := fun h0 => hnpn (hpn_nil.mpr h0)
            have hne_old : st.slabLists scFin ≠ [] := fun h0 => by
              rw [h0] at hp_mem; nomatch hp_mem
            have hb_old := (hbm.2.2.2.1 scFin).2.2.1
            simp only [hne_old, ne_eq, not_false_eq_true, decide_true] at hb_old
            simp only [hne_ps, ne_eq, not_false_eq_true, decide_true]
            exact hb_old
        · intro j
          simp only [st', sl', ↓reduceIte, hlen3]
          rw [hmem_ps j]
          constructor
          · rintro ⟨hjm, hjne⟩
            have ⟨hjlt, hjsl, hjsc, hjfc⟩ := ((hbm.2.2.2.1 scFin).2.2.2 j).mp hjm
            have ⟨m1, m2, _, m4, _⟩ := hmeta3 j hjlt hjne
            exact ⟨hjlt, m1.trans hjsl, by rw [m2]; exact hjsc, by rw [m4]; exact hjfc⟩
          · rintro ⟨hjlt, hjsl, hjsc, hjfc⟩
            have hjne : j ≠ pidx.toNat := fun heq => by
              subst heq; rw [hp3_self] at hjfc; simp [pmClr] at hjfc
            have ⟨m1, m2, _, m4, _⟩ := hmeta3 j hjlt hjne
            exact ⟨((hbm.2.2.2.1 scFin).2.2.2 j).mpr
              ⟨hjlt, m1 ▸ hjsl, by rw [← m2]; exact hjsc, by rw [← m4]; exact hjfc⟩, hjne⟩
      · have hc_ne : c.val ≠ sc.toNat := fun heq => hceq (Fin.ext heq)
        have hhd_c : sh'.getD c.val nilPage = st.slabHeads.getD c.val nilPage := by
          dsimp only [sh']; split
          · rfl
          · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hc_ne)]
        have hdisj_c : ∀ y ∈ st.slabLists c, y ∉ st.slabLists scFin := by
          intro y hyc hys
          have ⟨_, _, hc_s, _⟩ := ((hbm.2.2.2.1 c).2.2.2 y).mp hyc
          have ⟨_, _, hs_s, _⟩ := ((hbm.2.2.2.1 scFin).2.2.2 y).mp hys
          exact hc_ne (hc_s.symm.trans hs_s)
        refine ⟨?_, by simp only [st', sl', hceq, ↓reduceIte]; exact (hbm.2.2.2.1 c).2.1, ?_, ?_⟩
        · simp only [st', sl', hceq, ↓reduceIte, hhd_c]
          exact hdisj_pres (st.slabLists c) _ hdisj_c (hbm.2.2.2.1 c).1
        · simp only [st', sl', hceq, ↓reduceIte]
          change hdr'.slab_nonempty.getLsbD c.val = decide (st.slabLists c ≠ [])
          dsimp only [hdr']; split
          · change (st.hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 sc.toNat)).getLsbD
              c.val = decide (st.slabLists c ≠ [])
            have hc64 : c.val < 64 := by have := c.isLt; omega
            rw [bv64_and_not_shl_getLsbD _ (by unfold Spec.numClasses at hsc; omega) c.val hc64,
              decide_eq_true hc_ne, Bool.and_true]
            exact (hbm.2.2.2.1 c).2.2.1
          · exact (hbm.2.2.2.1 c).2.2.1
        · intro j
          simp only [st', sl', hceq, ↓reduceIte, hlen3]
          constructor
          · intro hjm
            have ⟨hjlt, hjsl, hjsc, hjfc⟩ := ((hbm.2.2.2.1 c).2.2.2 j).mp hjm
            have hjne : j ≠ pidx.toNat := fun heq => hdisj_c j hjm (heq ▸ hp_mem)
            have ⟨m1, m2, _, m4, _⟩ := hmeta3 j hjlt hjne
            exact ⟨hjlt, m1.trans hjsl, by rw [m2]; exact hjsc, by rw [m4]; exact hjfc⟩
          · rintro ⟨hjlt, hjsl, hjsc, hjfc⟩
            have hjne : j ≠ pidx.toNat := fun heq => by
              subst heq; rw [hp3_self] at hjfc; simp [pmClr] at hjfc
            have ⟨m1, m2, _, m4, _⟩ := hmeta3 j hjlt hjne
            exact ((hbm.2.2.2.1 c).2.2.2 j).mpr
              ⟨hjlt, m1 ▸ hjsl, by rw [← m2]; exact hjsc, by rw [← m4]; exact hjfc⟩
    · intro k hk1 hk2
      change hdr'.slab_nonempty.getLsbD k = false
      dsimp only [hdr']; split
      · change (st.hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 sc.toNat)).getLsbD k = false
        rw [bv64_and_not_shl_getLsbD _ (by unfold Spec.numClasses at hsc; omega) k hk2,
          hbm.2.2.2.2 k hk1 hk2, Bool.false_and]
      · exact hbm.2.2.2.2 k hk1 hk2
  have hall_meta : ∀ j, j < st.pages.length →
      (pages3.getD j default).state = (st.pages.getD j default).state ∧
      (pages3.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pages3.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pages3.getD j default).bm = (st.pages.getD j default).bm := by
    intro j hj
    by_cases hjp : j = pidx.toNat
    · subst hjp; rw [hp3_self]; exact ⟨hs2_p, hsc2_p, hrp2_p, hbm2_p⟩
    · have ⟨m1, m2, m3, _, m5⟩ := hmeta3 j hj hjp; exact ⟨m1, m2, m3, m5⟩
  have hcov' : AllPagesCovered st.pages → AllPagesCovered pages3 := fun hcov j hj => by
    rw [hlen3] at hj
    obtain ⟨i, hile, hilt, hine, hispan⟩ := (hcov j hj).elim False.elim id
    have ⟨m1, m2, m3, _⟩ := hall_meta i hilt
    refine Or.inr ⟨i, hile, by omega, by rw [m1]; exact hine, ?_⟩
    unfold blockSpan at hispan ⊢; rw [m1, m2, m3]; exact hispan
  have hnob' : NoFreeBuddies st.pages → NoFreeBuddies pages3 := fun hnob => by
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth
    rw [hlen3] at hi hb
    have ⟨m1, m2, _, _⟩ := hall_meta i hi
    rw [m1] at hfr; rw [m2] at ho hb hboth
    have hb_lt : i ^^^ (1 <<< (st.pages.getD i default).sc_or_ord.toNat) < st.pages.length := by
      have : 0 < 1 <<< (st.pages.getD i default).sc_or_ord.toNat := by
        rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
      omega
    have ⟨b1, b2, _, _⟩ := hall_meta _ hb_lt
    rw [b1, b2] at hboth
    exact hnob i hi hfr ho hb hboth
  have hlive' : st'.liveAt = st.liveAt :=
    liveAt_congr (by unfold HeapState.dataBase; exact hhdr_fields.2.2.2.1)
      (by unfold HeapState.dataEnd; exact hhdr_fields.2.2.2.2.1) hlen3 hall_meta
  exact ⟨hlay', hbm', hgeom, hhdr_fields.2.2.2.2.2.2.2.2.2, hhdr_fields.2.2.2.2.2.2.1,
    hhdr_fields.2.2.2.2.2.2.2.1, hlen3, hmeta3,
    by rw [hp3_self]; exact hs2_p.trans hsl,
    by rw [hp3_self]; exact hsc2_p,
    by rw [hp3_self]; exact hrp2_p,
    by rw [hp3_self],
    by rw [hp3_self]; exact hbm2_p,
    hfp3, hcov', hnob', hlive', hdata3⟩

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_unlink`. -/
theorem c0_slab_unlink_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_unlink.as) (m : Mem 64) (Q : Post c0_slab_unlink.rs) (X : XPost),
    c0SlabUnlinkSpec xs m Q X → Func.wp Γ c0_slab_unlink.body xs m Q X := by
  dsimp [c0_slab_unlink]
  rintro ⟨h, pidx, sc, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, R, hlay, hbm, hsc, hp_lt, hsl, hsc_pm, hfc_pos, hm, hQ⟩
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlen_max : st.pages.length ≤ maxPages := by have := hlay.2.2.2.2.2.2.2.2.2.1; omega
  have hsh_len : st.slabHeads.length = Spec.numClasses := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  let scFin : Fin 23 := ⟨sc.toNat, hsc⟩
  have hp_mem : pidx.toNat ∈ st.slabLists scFin :=
    ((hbm.2.2.2.1 scFin).2.2.2 pidx.toNat).mpr ⟨hp_lt, hsl, hsc_pm, hfc_pos⟩
  obtain ⟨_, _, _, _, _, _, _, _, hprev_ne, _, hnext_ne⟩ :=
    PageDll.unlink_split hlen_max (hbm.2.2.2.1 scFin).1 (hbm.2.2.2.1 scFin).2.1 hp_mem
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
      prev_page := nilPage, next_page := nilPage, free_cnt := 0#16 }
  let pages3 := pages2.set pidx.toNat pmClr
  let sh' := if prev ≠ nilPage then st.slabHeads else st.slabHeads.set sc.toNat next
  let hdr' :=
    if prev = nilPage ∧ next = nilPage then
      C0HeapHdr.set_slab_nonempty st.hdr
        (st.hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 sc.toNat))
    else st.hdr
  have hlen1 : pages1.length = st.pages.length := by dsimp only [pages1]; split <;> simp
  have hlen2 : pages2.length = st.pages.length := by dsimp only [pages2]; split <;> simp [hlen1]
  have hp_lt2 : pidx.toNat < pages2.length := by omega
  have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
    bv32_sw64_mul48_su pidx
  unfold heapMem at hm
  rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
  unfold pageMetaCell at hm
  have hm_init :
      (bytes h st.hdr.toBytes ⋆
       bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidx * 48#64)
         (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
       (array (t := i32) (h + 176#64) st.slabHeads ⋆
        region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 80#64) st.buddyHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
        pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
          (st.pages.drop (pidx.toNat + 1)) ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆ R)) m := by
    rw [hmul_pidx]; unfold HeapState.metaAddr at hm ⊢; framecalc using hm
  clear hm
  unfold Func.wp c0_slab_unlink_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_keep :
          (bytes h st.hdr.toBytes ⋆
           array (t := i32) (h + 176#64) st.slabHeads ⋆
           pageMetaArray st.metaAddr st.pages ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 80#64) st.buddyHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase st.pages st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) m := by
        rw [pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt]
        rw [hmul_pidx] at hm_init
        unfold pageMetaCell; unfold HeapState.metaAddr at hm_init ⊢; framecalc using hm_init
      clear hm_init
      refine wp_join_state0 (α := Unit)
        (fun () m1 =>
          (bytes h hdr'.toBytes ⋆
           array (t := i32) (h + 176#64) sh' ⋆
           pageMetaArray st.metaAddr pages1 ⋆
           (region st.poolBase st.prefixPad ⋆
            array (t := i32) (h + 80#64) st.buddyHeads ⋆
            cell (t := i32) (h + 268#64) st.flags ⋆
            dataPagesMem st.dataBase st.pages st.pages.length ⋆
            region st.dataEnd st.tailSlack ⋆ R)) m1)
        ?_ ?_
      · intro _J1 () m1 hm1
        refine wp_join_state0 (α := Unit)
          (fun () m2 =>
            (bytes h hdr'.toBytes ⋆
             array (t := i32) (h + 176#64) sh' ⋆
             pageMetaArray st.metaAddr pages2 ⋆
             (region st.poolBase st.prefixPad ⋆
              array (t := i32) (h + 80#64) st.buddyHeads ⋆
              cell (t := i32) (h + 268#64) st.flags ⋆
              dataPagesMem st.dataBase st.pages st.pages.length ⋆
              region st.dataEnd st.tailSlack ⋆ R)) m2)
          ?_ ?_
        · intro _J2 () m2 hm2
          rw [pageMetaArray_split_mul st.metaAddr pages2 pidx.toNat hp_lt2] at hm2
          unfold pageMetaCell at hm2
          have hm_clr :
              (bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidx * 48#64)
                 (pages2[pidx.toNat]'hp_lt2).toBytes ⋆
               (bytes h hdr'.toBytes ⋆
                array (t := i32) (h + 176#64) sh' ⋆
                pageMetaArray st.metaAddr (pages2.take pidx.toNat) ⋆
                pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                  (pages2.drop (pidx.toNat + 1)) ⋆
                region st.poolBase st.prefixPad ⋆
                array (t := i32) (h + 80#64) st.buddyHeads ⋆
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
                     run_pages := (pages2[pidx.toNat]'hp_lt2).run_pages
                     free_cnt := 0#16
                     state := (pages2[pidx.toNat]'hp_lt2).state
                     sc_or_ord := (pages2[pidx.toNat]'hp_lt2).sc_or_ord } : C0PageMeta) =
                  pmClr := by
                dsimp only [pmClr, nilPage]; rw [getD_eq_getElem_pm pages2 hp_lt2]
              obtain ⟨sl', hlay', hbm', hgeom', hfp_hdr, hla_hdr, hlb_hdr, hlen3, hmeta3,
                  hp3_sl, hp3_sc, hp3_rp, hp3_fc, hp3_bm, hfp3, hcov3, hnob3, hlive', hdata3⟩ :=
                slab_unlink_build_state hlay hbm hsc hp_lt hsl hsc_pm hfc_pos
              let st' : HeapState :=
                { st with hdr := hdr', slabHeads := sh', pages := pages3, slabLists := sl' }
              refine hQ st' m3 hlay' hbm' hgeom' hfp_hdr hla_hdr hlb_hdr hlen3 hmeta3
                hp3_sl hp3_sc hp3_rp hp3_fc hp3_bm hfp3 hcov3 hnob3 hlive' ?_
              unfold heapMem
              have hha' : st'.hdrAddr = h := hha.symm
              have hma' : st'.metaAddr = st.metaAddr := by
                unfold HeapState.metaAddr; exact hgeom'.2.2.2.2.1
              have hdb' : st'.dataBase = st.dataBase := by
                unfold HeapState.dataBase; exact hgeom'.2.2.2.2.2.1
              have hde' : st'.dataEnd = st.dataEnd := by
                unfold HeapState.dataEnd; exact hgeom'.2.2.2.2.2.2.1
              have hts' : st'.tailSlack = st.tailSlack := by
                unfold HeapState.tailSlack HeapState.numPages HeapState.prefixPad
                rw [hgeom'.1, hgeom'.2.1, hgeom'.2.2.2.2.2.2.2.1]
              have hpp' : st'.prefixPad = st.prefixPad := rfl
              rw [hha', hma', hdb', hde', hts', hpp']
              dsimp only [st']
              rw [hlen3, hdata3, pageMetaArray_split_replace_mul st.metaAddr pages2 pmClr
                pidx.toNat hp_lt2]
              rw [hpmClr_eq, hmul_pidx] at hm3
              unfold pageMetaCell; unfold HeapState.metaAddr at hm3 ⊢; framecalc using hm3
        · intro J2 hJ2
          by_cases hnn : next = nilPage
          · have hp2_eq : pages2 = pages1 := by simp [pages2, hnn]
            have hnn_bv : (st.pages[pidx.toNat]'hp_lt).next_page = 0xFFFFFFFF#32 := hnn
            sym =>
              fsteps
              tactic => exact hJ2 () m1 (by rw [hp2_eq]; exact hm1)
          · obtain ⟨n, _, hn_lt, _, hnext_eq, _, _, _, _⟩ := hnext_ne hnn
            have hnn_bv : (st.pages[pidx.toNat]'hp_lt).next_page ≠ 0xFFFFFFFF#32 := hnn
            have hn_toNat : next.toNat = n := by
              change (st.pages[pidx.toNat]'hp_lt).next_page.toNat = n
              rw [hnext_eq]; exact ofNat32_toNat_of_le (by omega)
            have hn_lt1 : next.toNat < pages1.length := by omega
            have hmul_next : BitVec.setWidth 64 next * 48#64 = BitVec.ofNat 64 (48 * next.toNat) :=
              bv32_sw64_mul48_su next
            rw [pageMetaArray_split_mul st.metaAddr pages1 next.toNat hn_lt1] at hm1
            unfold pageMetaCell at hm1
            have hm_next :
                (bytes (st.hdr.meta_ptr + BitVec.setWidth 64 next * 48#64)
                   (pages1[next.toNat]'hn_lt1).toBytes ⋆
                 (bytes h hdr'.toBytes ⋆
                  array (t := i32) (h + 176#64) sh' ⋆
                  pageMetaArray st.metaAddr (pages1.take next.toNat) ⋆
                  pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * next.toNat + 48))
                    (pages1.drop (next.toNat + 1)) ⋆
                  region st.poolBase st.prefixPad ⋆
                  array (t := i32) (h + 80#64) st.buddyHeads ⋆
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
                  dsimp only [pages2]; rw [ite_eq_left hnn, getD_eq_getElem_pm pages1 hn_lt1]
                refine hJ2 () m2 ?_
                rw [hp2_eq, pageMetaArray_split_replace_mul st.metaAddr pages1 _ next.toNat hn_lt1]
                rw [hmul_next] at hm2
                unfold pageMetaCell; unfold HeapState.metaAddr at hm2 ⊢; framecalc using hm2
      · intro J1 hJ1
        by_cases hpn : prev = nilPage
        · have hp1_eq : pages1 = st.pages := by simp [pages1, hpn]
          have hsh1_eq : sh' = st.slabHeads.set sc.toNat next := by simp [sh', hpn]
          have hpn_bv : (st.pages[pidx.toNat]'hp_lt).prev_page = 0xFFFFFFFF#32 := hpn
          have hsc_lt23 : sc.toNat < 23 := hsc
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_sh pk pk_h _ hm_sh
              refine wp_join_state0 (α := Unit) (fun () m' => J1 () m')
                (fun _ () _ h => h) (fun J_in hJ_in => ?_)
              by_cases hnn : next = nilPage
              · have hnn_bv : (st.pages[pidx.toNat]'hp_lt).next_page = 0xFFFFFFFF#32 := hnn
                have hhdr1_eq : hdr' = C0HeapHdr.set_slab_nonempty st.hdr
                    (st.hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 sc.toNat)) := by
                  simp [hdr', hpn, hnn]
                sym =>
                  fsteps
                  tactic =>
                    rename_i m_ne hm_ne
                    refine hJ_in () m_ne (hJ1 () m_ne ?_)
                    rw [hp1_eq, hsh1_eq, hhdr1_eq]
                    rw [pk_h, bv64_shl_sc_eq_u sc hsc] at hm_ne
                    framecalc using hm_ne
              · have hnn_bv : (st.pages[pidx.toNat]'hp_lt).next_page ≠ 0xFFFFFFFF#32 := hnn
                have hhdr1_eq : hdr' = st.hdr := by simp [hdr', hnn]
                sym =>
                  fsteps
                  tactic =>
                    refine hJ_in () m_sh (hJ1 () m_sh ?_)
                    rw [hp1_eq, hsh1_eq, hhdr1_eq]
                    rw [pk_h] at hm_sh
                    framecalc using hm_sh
        · obtain ⟨_, p, hp_lt_p, _, hprev_eq, _, _, _, _⟩ := hprev_ne hpn
          have hpn_bv : (st.pages[pidx.toNat]'hp_lt).prev_page ≠ 0xFFFFFFFF#32 := hpn
          have hp_toNat : prev.toNat = p := by
            change (st.pages[pidx.toNat]'hp_lt).prev_page.toNat = p
            rw [hprev_eq]; exact ofNat32_toNat_of_le (by omega)
          have hp_lt_prev : prev.toNat < st.pages.length := by omega
          have hsh1_eq : sh' = st.slabHeads := by simp [sh', hpn]
          have hhdr1_eq : hdr' = st.hdr := by simp [hdr', hpn]
          have hmul_prev : BitVec.setWidth 64 prev * 48#64 = BitVec.ofNat 64 (48 * prev.toNat) :=
            bv32_sw64_mul48_su prev
          rw [pageMetaArray_split_mul st.metaAddr st.pages prev.toNat hp_lt_prev] at hm_keep
          unfold pageMetaCell at hm_keep
          have hm_prev :
              (bytes (st.hdr.meta_ptr + BitVec.setWidth 64 prev * 48#64)
                 (st.pages[prev.toNat]'hp_lt_prev).toBytes ⋆
               (bytes h st.hdr.toBytes ⋆
                array (t := i32) (h + 176#64) st.slabHeads ⋆
                pageMetaArray st.metaAddr (st.pages.take prev.toNat) ⋆
                pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * prev.toNat + 48))
                  (st.pages.drop (prev.toNat + 1)) ⋆
                region st.poolBase st.prefixPad ⋆
                array (t := i32) (h + 80#64) st.buddyHeads ⋆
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
                dsimp only [pages1]; rw [ite_eq_left hpn, getD_eq_getElem_pm st.pages hp_lt_prev]
              refine hJ1 () m1 ?_
              rw [hp1_eq, hsh1_eq, hhdr1_eq,
                pageMetaArray_split_replace_mul st.metaAddr st.pages _ prev.toNat hp_lt_prev]
              rw [hmul_prev] at hm1
              unfold pageMetaCell; unfold HeapState.metaAddr at hm1 ⊢; framecalc using hm1

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
