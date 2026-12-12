/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Buddy
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.Lib.Bitmap256
import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `c0_slab_free` (`Proofs/Slab/c0_slab_free.lean`)

Verifies `c0_slab_free_body` against `c0SlabFreeSpec` (`Γ`-parametric, `framecalc.check true`,
`<= std3`). Covers:
- Total rejection (`freeUnaligned`, `freeDouble`) when `liveAt p = none` without mutating state
- Division-free reciprocal slot recovery via `slabRecip_slot_iff`
- Full-page reclaim (`rem == cnt` -> `c0_slab_unlink` + clear to `pageInterior` + `c0_buddy_free`)
- Full-to-partial revival (`old_fc == 0` -> `c0_slab_push`) and in-place partial update.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.Alloc.Proofs.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

/-- Decode `st.liveAt (st.pageAddr pidx + po)` for a `pageSlab` descriptor `pidx`. -/
private theorem liveAt_slab_page_eq {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) {pidx po sc : Nat}
    (hp : pidx < st.numPages) (hpo : po < Spec.pageSize)
    (hsl : (st.pages.getD pidx default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx default).sc_or_ord.toNat = sc) :
    st.liveAt (st.pageAddr pidx + BitVec.ofNat 64 po) =
      if po % slabStride sc = 0 ∧ po / slabStride sc < slabCount sc ∧
         !(st.pages.getD pidx default).isSlotFree (po / slabStride sc) then
        some (slabStride sc)
      else none := by
  have hplen : st.pages.length = st.numPages := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpa := layoutWf_pageAddr_toNat hw (Nat.le_of_lt hp)
  have hde := layoutWf_dataEnd_toNat hw
  have htot := layoutWf_total_le_cap hw
  have hhdr := layoutWf_hdrAddr_toNat hw
  have hdb := layoutWf_dataBase_toNat hw
  have hcap := hw.2.2.1
  have hp_lt_end : pidx * Spec.pageSize + Spec.pageSize ≤ Spec.pageSize * st.numPages := by
    have h1 := Nat.mul_le_mul_right Spec.pageSize hp
    rw [Nat.succ_mul, Nat.mul_comm st.numPages Spec.pageSize] at h1; exact h1
  have hto : (st.pageAddr pidx + BitVec.ofNat 64 po).toNat =
      st.dataBase.toNat + pidx * Spec.pageSize + po := by
    rw [BitVec.toNat_add, hpa, BitVec.toNat_ofNat]
    unfold heapBytes metaBytes Spec.pageSize pageStride at *
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hde_lt : st.dataBase.toNat + pidx * Spec.pageSize + po < st.dataEnd.toNat := by
    rw [hde]; unfold Spec.pageSize at *; omega
  have hoff : (st.pageAddr pidx + BitVec.ofNat 64 po).toNat - st.dataBase.toNat =
      pidx * 4096 + po := by rw [hto]; unfold Spec.pageSize; omega
  have hidx_eq : ((st.pageAddr pidx + BitVec.ofNat 64 po).toNat - st.dataBase.toNat) >>>
      pageShift = pidx := by
    rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift Spec.pageSize at *; omega
  have hpo_eq : ((st.pageAddr pidx + BitVec.ofNat 64 po).toNat - st.dataBase.toNat) &&&
      pageMask = po := by
    rw [hoff]; unfold pageMask Spec.pageSize at *
    have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  unfold HeapState.liveAt
  rw [ite_eq_left (by rw [hto]; exact ⟨by omega, hde_lt⟩)]; dsimp only
  rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem (by omega : pidx < st.pages.length),
    ← getD_eq_getElem_pm st.pages (by omega)]
  dsimp only
  simp only [hsl, show pageSlab ≠ pageLarge by decide, false_and, ↓reduceIte, hsc_pm]

/-- Pure post-state lemma for the `rem == cnt` reclaim branch after `c0_slab_unlink` + clearing
`meta[pidx]` to `pageInterior` (preparing the preconditions of `c0BuddyFreeSpec`). -/
private theorem slab_free_reclaim_prep {h poolBase : BitVec 64} {poolCap : Nat}
    {st st2 : HeapState} {pidx sc slot : Nat}
    (hwf2 : st2.Wf h poolBase poolCap)
    (hsfb2_o : ∀ j, j < st2.pages.length → j ≠ pidx → (st2.pages.getD j default).state = pageSlab →
      (0 < (st2.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st2.pages.getD j default).bm ≠ 0#256))
    (hldy2 : LargeDyadicWf st2.pages)
    (hgeom2 : SameGeom st st2)
    (hsc : sc < Spec.numClasses) (hp_lt : pidx < st2.pages.length)
    (hsl2 : (st2.pages.getD pidx default).state = pageSlab)
    (hsc2 : (st2.pages.getD pidx default).sc_or_ord.toNat = sc)
    (hfc2 : (st2.pages.getD pidx default).free_cnt = 0#16)
    (hs_lt : slot < slabCount sc)
    (hlive_slot : (bmTo256 (st2.pages.getD pidx default).bm).getLsbD slot = false)
    (hfull : bmSet (c0ArrToBm (st2.pages.getD pidx default).bm) slot = bmInitLow (slabCount sc))
    (hlive2 : st2.liveAt = st.liveAt) :
    let pmInt : C0PageMeta :=
      { st2.pages[pidx]'hp_lt with
        bm := mkBm4 0#64 0#64 0#64 0#64, run_pages := 0#32, free_cnt := 0#16,
        state := pageInterior, sc_or_ord := 0#8 }
    let pages3 := st2.pages.set pidx pmInt
    let st3 : HeapState := { st2 with pages := pages3 }
    let p := st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)
    st3.LayoutWf h poolBase poolCap ∧
    st3.BuddyMetaWf ∧
    NoFreeBuddies st3.pages ∧
    st3.hdr.free_pages.toNat = freePagesCount st3.pages ∧
    st3.hdr.free_pages.toNat + 1 ≤ st3.numPages ∧
    SlabFreeBitWf st3.pages ∧
    LargeDyadicWf st3.pages ∧
    RangeUnclaimed (st3.pages.set pidx
      { st3.pages.getD pidx default with
        state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 })
      pidx 1 ∧
    CoveredOutside (st3.pages.set pidx
      { st3.pages.getD pidx default with
        state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 })
      (fun j => False ∨ (pidx ≤ j ∧ j < pidx + 1)) ∧
    st3.liveAt = st.liveAt.erase p ∧
    st3.liveAt.erase (st3.pageAddr pidx) = st.liveAt.erase p ∧
    (region p (slabStride sc) ⋆ dataPagesMem st2.dataBase st2.pages st2.pages.length) =
      (region (st3.pageAddr pidx) Spec.pageSize ⋆
        dataPagesMem st3.dataBase pages3 st2.pages.length) := by
  dsimp only
  have hlay2 := hwf2.1
  have hbm2 := hwf2.2.1
  have hplen2 := layoutWf_pages_len hlay2
  have hbh2 := layoutWf_buddyHeads_len hlay2
  have hsh2 := layoutWf_slabHeads_len hlay2
  let pmInt : C0PageMeta :=
    { st2.pages[pidx]'hp_lt with
      bm := mkBm4 0#64 0#64 0#64 0#64, run_pages := 0#32, free_cnt := 0#16,
      state := pageInterior, sc_or_ord := 0#8 }
  let pages3 := st2.pages.set pidx pmInt
  let st3 : HeapState := { st2 with pages := pages3 }
  have hlay3 : st3.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      List.length_set hbh2 hsh2
  have ⟨hbw3, hunc3⟩ := pagesBlockWf_clear_slab hbm2.1 hp_lt pmInt hsl2 rfl
  have hp_not_bl : ∀ k : Fin 24, pidx ∉ st2.buddyLists k := fun k hm => by
    have hf := ((hbm2.2.1 k).2.2.2 pidx).mp hm |>.2.1; rw [hsl2] at hf; nomatch hf
  have hp_not_sl : ∀ c : Fin 23, pidx ∉ st2.slabLists c := fun c hm => by
    have hpos := ((hbm2.2.2.2.1 c).2.2.2 pidx).mp hm |>.2.2.2; rw [hfc2] at hpos; simp at hpos
  have hbm3 : st3.BuddyMetaWf :=
    ⟨hbw3, fun k => ⟨PageDll.set_of_not_mem (hbm2.2.1 k).1 (hp_not_bl k) pmInt,
        (hbm2.2.1 k).2.1, (hbm2.2.1 k).2.2.1,
        buddyMem_preserved_of_meta List.length_set (hp_not_bl k)
          (fun j _ hne => by rw [getD_set_ne_pm st2.pages hne pmInt]; exact ⟨rfl, rfl⟩)
          (fun hfr => by rw [getD_set_self_pm st2.pages hp_lt pmInt] at hfr; nomatch hfr)
          (hbm2.2.1 k).2.2.2⟩,
      hbm2.2.2.1, fun c => ⟨PageDll.set_of_not_mem (hbm2.2.2.2.1 c).1 (hp_not_sl c) pmInt,
        (hbm2.2.2.2.1 c).2.1, (hbm2.2.2.2.1 c).2.2.1,
        slabMem_preserved_of_meta List.length_set (hp_not_sl c)
          (fun j _ hne => by rw [getD_set_ne_pm st2.pages hne pmInt]; exact ⟨rfl, rfl, rfl⟩)
          (fun hisl _ _ => by rw [getD_set_self_pm st2.pages hp_lt pmInt] at hisl; nomatch hisl)
          (hbm2.2.2.2.1 c).2.2.2⟩,
      hbm2.2.2.2.2⟩
  have hnob3 : NoFreeBuddies pages3 := by
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth; rcases hboth with ⟨hbf, hbo⟩
    rw [List.length_set] at hi hb
    have hine : i ≠ pidx := fun heq => by
      subst heq; rw [getD_set_self_pm st2.pages hp_lt pmInt] at hfr; nomatch hfr
    rw [getD_set_ne_pm st2.pages hine pmInt] at hfr ho hb hbf hbo
    have hbne : (i ^^^ (1 <<< (st2.pages.getD i default).sc_or_ord.toNat)) ≠ pidx := fun heq => by
      rw [heq, getD_set_self_pm st2.pages hp_lt pmInt] at hbf; nomatch hbf
    rw [getD_set_ne_pm st2.pages hbne pmInt] at hbf hbo
    exact hwf2.2.2.2.1 i hi hfr ho hb ⟨hbf, hbo⟩
  have hfp3 : freePagesCount pages3 = freePagesCount st2.pages := by
    have h := freePagesCount_set st2.pages hp_lt pmInt
    have hnf1 : (st2.pages.getD pidx default).state ≠ pageFree := by rw [hsl2]; decide
    have hnf2 : pmInt.state ≠ pageFree := by dsimp only [pmInt]; decide
    simp only [ite_eq_right hnf1, ite_eq_right hnf2, Nat.add_zero] at h; exact h
  have hfp_le : st2.hdr.free_pages.toNat + 1 ≤ st2.numPages := by
    have hle := free_plus_nonfree_le_length hbm2.1 hp_lt (Or.inr hsl2)
    have hsp : blockSpan (st2.pages.getD pidx default) = 1 := by
      unfold blockSpan
      rw [ite_eq_right (by rw [hsl2]; decide), ite_eq_right (by rw [hsl2]; decide),
        ite_eq_left hsl2]
    rw [hsp, hplen2] at hle; rw [hwf2.2.2.2.2]; exact hle
  have hsfb3 : SlabFreeBitWf pages3 := by
    intro j hj hslj; rw [List.length_set] at hj
    have hne : j ≠ pidx := fun heq => by
      subst heq; rw [getD_set_self_pm st2.pages hp_lt pmInt] at hslj; nomatch hslj
    rw [getD_set_ne_pm st2.pages hne pmInt] at hslj ⊢; exact hsfb2_o j hj hne hslj
  have hldy3 : LargeDyadicWf pages3 := by
    intro j hj hlgj; rw [List.length_set] at hj
    have hne : j ≠ pidx := fun heq => by
      subst heq; rw [getD_set_self_pm st2.pages hp_lt pmInt] at hlgj; nomatch hlgj
    rw [getD_set_ne_pm st2.pages hne pmInt] at hlgj ⊢; exact hldy2 j hj hlgj
  have hset_idem :
      pages3.set pidx { pages3.getD pidx default with
        state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 } = pages3 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      by_cases hkp : k = pidx
      · subst hkp; rw [List.getElem_set_self hk1, ← getD_eq_getElem_pm pages3 hk2]
        rw [getD_set_self_pm st2.pages hp_lt pmInt]
      · rw [List.getElem_set_ne (Ne.symm hkp) hk1]
  have hcov3 : CoveredOutside pages3 (fun j => False ∨ (pidx ≤ j ∧ j < pidx + 1)) := by
    intro j hj; rw [List.length_set] at hj
    by_cases hjp : pidx ≤ j ∧ j < pidx + 1
    · exact Or.inl (Or.inr hjp)
    · right
      obtain ⟨i, hile, hilt, hine, hispan⟩ := (hwf2.2.2.1 j hj).elim False.elim id
      have hne : i ≠ pidx := fun heq => by
        subst heq; unfold blockSpan at hispan
        rw [ite_eq_right (by rw [hsl2]; decide), ite_eq_right (by rw [hsl2]; decide),
          ite_eq_left hsl2] at hispan
        exact hjp ⟨hile, hispan⟩
      refine ⟨i, hile, by simp [pages3, hilt], ?_, ?_⟩
      · rw [getD_set_ne_pm st2.pages hne pmInt]; exact hine
      · rw [getD_set_ne_pm st2.pages hne pmInt]; exact hispan
  have hpa_eq : st2.pageAddr pidx = st.pageAddr pidx := by
    unfold HeapState.pageAddr HeapState.dataBase; rw [hgeom2.2.2.2.2.2.1]
  have hlive3 : st3.liveAt = st.liveAt.erase
      (st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)) := by
    rw [← hlive2, ← hpa_eq]
    exact liveAt_slab_reclaim_to_interior (st := st2) (st' := st3) hlay2 rfl rfl
      List.length_set (by omega) hsc hs_lt
      (fun j _ hne => by rw [getD_set_ne_pm st2.pages hne pmInt]; exact ⟨rfl, rfl, rfl, rfl⟩)
      hsl2 hsc2 hfull (by rw [getD_set_self_pm st2.pages hp_lt pmInt])
  have herase_pidx : st3.liveAt.erase (st3.pageAddr pidx) =
      st.liveAt.erase (st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)) := by
    have hnp3 : st3.numPages = st2.numPages := rfl
    have hnone3 : st3.liveAt (st3.pageAddr pidx) = none :=
      liveAt_pageAddr_of_nonlive hlay3 (by rw [hnp3, ← hplen2]; exact hp_lt)
        (by
          dsimp only [st3, pages3]
          rw [getD_set_self_pm st2.pages hp_lt pmInt]; dsimp only [pmInt]; decide)
        (by
          dsimp only [st3, pages3]
          rw [getD_set_self_pm st2.pages hp_lt pmInt]; dsimp only [pmInt]; decide)
    rw [← hlive3]
    funext q; by_cases hq : q = st3.pageAddr pidx
    · subst hq; simp [AllocMap.erase, hnone3]
    · simp [AllocMap.erase, hq]
  have hdata3 :
      (region (st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)) (slabStride sc) ⋆
        dataPagesMem st2.dataBase st2.pages st2.pages.length) =
      (region (st3.pageAddr pidx) Spec.pageSize ⋆
        dataPagesMem st3.dataBase pages3 st2.pages.length) := by
    have hd := dataPagesMem_set_slab_reclaim st2.dataBase st2.pages hp_lt pmInt hsl2
      (by omega) rfl (by rw [hsc2]; exact hs_lt) hlive_slot (by rw [hsc2]; exact hfull)
    rw [hsc2] at hd
    rw [← hpa_eq]; exact hd
  exact ⟨hlay3, hbm3, hnob3, by rw [hfp3]; exact hwf2.2.2.2.2, hfp_le, hsfb3, hldy3,
    by rw [hset_idem]; exact hunc3, by rw [hset_idem]; exact hcov3, hlive3, herase_pidx, hdata3⟩

/-- Pure post-state lemma for the `rem < cnt` non-reclaim branch of `c0_slab_free` after storing
`nw0..nw3` into `meta[pidx].bm[0..3]` (before `c0_slab_push` or `free_cnt` update). -/
private theorem slab_free_update_bm_prep {h poolBase : BitVec 64} {poolCap : Nat}
    {st : HeapState} {pidx sc slot : Nat}
    (hawf : AllocWf st h poolBase poolCap) (hsc : sc < Spec.numClasses)
    (hp_lt : pidx < st.pages.length)
    (hsl : (st.pages.getD pidx default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx default).sc_or_ord.toNat = sc)
    (hs_lt : slot < slabCount sc)
    (hlive_slot : (bmTo256 (st.pages.getD pidx default).bm).getLsbD slot = false)
    (hrem_lt : bmPopcount (bmSet (c0ArrToBm (st.pages.getD pidx default).bm) slot) < slabCount sc) :
    let pm0 := st.pages[pidx]'hp_lt
    let bmNew := mkBm4
      (pm0.bm.get 0 ||| bmBitMaskVal slot 0) (pm0.bm.get 1 ||| bmBitMaskVal slot 1)
      (pm0.bm.get 2 ||| bmBitMaskVal slot 2) (pm0.bm.get 3 ||| bmBitMaskVal slot 3)
    let pm1 : C0PageMeta := { pm0 with bm := bmNew }
    let pages1 := st.pages.set pidx pm1
    let st1 : HeapState := { st with pages := pages1 }
    let p := st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)
    st1.LayoutWf h poolBase poolCap ∧
    st1.BuddyMetaWf ∧
    AllPagesCovered st1.pages ∧
    NoFreeBuddies st1.pages ∧
    st1.hdr.free_pages.toNat = freePagesCount st1.pages ∧
    (∀ j, j < st1.pages.length → j ≠ pidx → (st1.pages.getD j default).state = pageSlab →
      (0 < (st1.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st1.pages.getD j default).bm ≠ 0#256)) ∧
    LargeDyadicWf st1.pages ∧
    0 < bmPopcount (c0ArrToBm bmNew) ∧
    bmPopcount (c0ArrToBm bmNew) < slabCount sc ∧
    bmTo256 bmNew ≠ 0#256 ∧
    st1.liveAt = st.liveAt.erase p ∧
    (region p (slabStride sc) ⋆ dataPagesMem st.dataBase st.pages st.pages.length) =
      dataPagesMem st.dataBase pages1 st.pages.length := by
  dsimp only
  have hwf := hawf.1
  have hlay := hwf.1
  have hbm := hwf.2.1
  have hplen := layoutWf_pages_len hlay
  have hbh := layoutWf_buddyHeads_len hlay
  have hsh := layoutWf_slabHeads_len hlay
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  have hcnt_le := slabCount_le_256 sc
  have hs256 : slot < 256 := by omega
  have hswf0 := (hbm.1 pidx hp_lt).2.2.2 hsl
  rcases hswf0 with ⟨_, hfc_lt, _, hup0⟩
  rw [hsc_pm] at hfc_lt hup0
  let pm0 := st.pages[pidx]'hp_lt
  let bmNew := mkBm4
    (pm0.bm.get 0 ||| bmBitMaskVal slot 0) (pm0.bm.get 1 ||| bmBitMaskVal slot 1)
    (pm0.bm.get 2 ||| bmBitMaskVal slot 2) (pm0.bm.get 3 ||| bmBitMaskVal slot 3)
  let pm1 : C0PageMeta := { pm0 with bm := bmNew }
  let pages1 := st.pages.set pidx pm1
  let st1 : HeapState := { st with pages := pages1 }
  have hbm_set : c0ArrToBm bmNew = bmSet (c0ArrToBm pm0.bm) slot :=
    c0ArrToBm_set_mask (pm0.bm.get 0) (pm0.bm.get 1) (pm0.bm.get 2) (pm0.bm.get 3) hs256
  have hup1 : ∀ s, slabCount sc ≤ s → s < 256 → bmIsSet (c0ArrToBm bmNew) s = false := by
    intro s hs1 hs2
    rw [hbm_set, bmIsSet_bmSet_ne _ (by omega), ← bmTo256_getLsbD]
    dsimp only [pm0]; rw [← hgd]
    exact hup0 s hs1 hs2
  have hpop_lt : bmPopcount (c0ArrToBm bmNew) < slabCount sc := by
    rw [hbm_set]; dsimp only [pm0]; rw [← hgd]; exact hrem_lt
  have hbm_ne0 : bmTo256 bmNew ≠ 0#256 := fun hz => by
    have hbit := congrArg (fun x : BitVec 256 => x.getLsbD slot) hz
    rw [bmTo256_getLsbD, hbm_set, bmIsSet_bmSet_self _ hs256] at hbit; simp at hbit
  have hpop_pos : 0 < bmPopcount (c0ArrToBm bmNew) :=
    Classical.byContradiction fun h0 => hbm_ne0 ((bmTo256_eq_zero_iff bmNew).mpr
      ((bmPopcount_eq_zero_iff _).mp (by omega)))
  obtain ⟨sLive, hsLive_lt, hsLive_f⟩ :=
    (bmPopcount_upper_zero hcnt_le hup1).2.1 hpop_lt
  have hswf1 : SlabPageWf pm1 := by
    have hsc1 : pm1.sc_or_ord.toNat = sc := by dsimp only [pm1, pm0]; rw [← hgd]; exact hsc_pm
    refine ⟨by omega, by dsimp only [pm1, pm0]; rw [hsc1, ← hgd]; exact hfc_lt,
      ⟨sLive, by rw [hsc1]; exact hsLive_lt, by rw [bmTo256_getLsbD]; exact hsLive_f⟩,
      fun s hs1 hs2 => by
        rw [bmTo256_getLsbD]; dsimp only [pm1]; rw [hsc1] at hs1; exact hup1 s hs1 hs2⟩
  have hlay1 : st1.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ List.length_set hbh hsh
  have ⟨hbw1, hcov1_i, hnob1_i, hfp1⟩ := pagesBlockWf_set_slab_from_unit hbm.1 hp_lt pm1
    (Or.inl hsl) (by dsimp only [pm1, pm0]; rw [← hgd]; exact hsl) hswf1
  have hbm1 : st1.BuddyMetaWf := by
    refine ⟨hbw1, ?_, hbm.2.2.1, ?_, hbm.2.2.2.2⟩
    · intro k
      refine ⟨PageDll.set_nonlink (hbm.2.1 k).1 (by rw [hgd]) (by rw [hgd]),
        (hbm.2.1 k).2.1, (hbm.2.1 k).2.2.1, fun i => ?_⟩
      simp only [st1, pages1, List.length_set]
      by_cases hi : i = pidx
      · subst hi; rw [getD_set_self_pm st.pages hp_lt pm1]
        have h1 := (hbm.2.1 k).2.2.2 i; rw [hgd] at h1; exact h1
      · rw [getD_set_ne_pm st.pages hi pm1]; exact (hbm.2.1 k).2.2.2 i
    · intro c
      refine ⟨PageDll.set_nonlink (hbm.2.2.2.1 c).1 (by rw [hgd]) (by rw [hgd]),
        (hbm.2.2.2.1 c).2.1, (hbm.2.2.2.1 c).2.2.1, fun i => ?_⟩
      simp only [st1, pages1, List.length_set]
      by_cases hi : i = pidx
      · subst hi; rw [getD_set_self_pm st.pages hp_lt pm1]
        have h1 := (hbm.2.2.2.1 c).2.2.2 i; rw [hgd] at h1; exact h1
      · rw [getD_set_ne_pm st.pages hi pm1]; exact (hbm.2.2.2.1 c).2.2.2 i
  have hsfb1_o : ∀ j, j < pages1.length → j ≠ pidx → (pages1.getD j default).state = pageSlab →
      (0 < (pages1.getD j default).free_cnt.toNat ↔
        bmTo256 (pages1.getD j default).bm ≠ 0#256) := by
    intro j hj hne hslj; rw [List.length_set] at hj
    rw [getD_set_ne_pm st.pages hne pm1] at hslj ⊢; exact hawf.2.1 j hj hslj
  have hldy1 : LargeDyadicWf pages1 := by
    intro j hj hlgj; rw [List.length_set] at hj
    have hne : j ≠ pidx := fun heq => by
      subst heq; rw [getD_set_self_pm st.pages hp_lt pm1] at hlgj
      dsimp only [pm1, pm0] at hlgj; rw [← hgd, hsl] at hlgj; nomatch hlgj
    rw [getD_set_ne_pm st.pages hne pm1] at hlgj ⊢; exact hawf.2.2 j hj hlgj
  have hlive1 : st1.liveAt =
      st.liveAt.erase (st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)) :=
    liveAt_slab_free_slot (st := st) (st' := st1) hlay rfl rfl List.length_set
      (by omega) hsc hs_lt
      (fun j _ hne => by rw [getD_set_ne_pm st.pages hne pm1]; exact ⟨rfl, rfl, rfl, rfl⟩)
      hsl hsc_pm
      (by rw [getD_set_self_pm st.pages hp_lt pm1]; dsimp only [pm1, pm0]; rw [← hgd]; exact hsl)
      (by rw [getD_set_self_pm st.pages hp_lt pm1]; dsimp only [pm1, pm0]; rw [← hgd]; exact hsc_pm)
      (by rw [getD_set_self_pm st.pages hp_lt pm1]; dsimp only [pm1]; rw [hgd]; exact hbm_set)
  have hdata1 :
      (region (st.pageAddr pidx + BitVec.ofNat 64 (slot * slabStride sc)) (slabStride sc) ⋆
        dataPagesMem st.dataBase st.pages st.pages.length) =
      dataPagesMem st.dataBase pages1 st.pages.length := by
    have hd := dataPagesMem_set_slab_put st.dataBase st.pages hp_lt pm1 hsl
      (by dsimp only [pm1, pm0]; rw [← hgd]; exact hsl)
      (by dsimp only [pm1, pm0]; rw [← hgd])
      (by rw [hsc_pm]; exact hs_lt) hlive_slot
      (by dsimp only [pm1]; rw [hgd]; exact hbm_set)
    rw [hsc_pm] at hd; exact hd
  exact ⟨hlay1, hbm1, hcov1_i hwf.2.2.1, hnob1_i hwf.2.2.2.1,
    by rw [hfp1]; exact hwf.2.2.2.2, hsfb1_o, hldy1, hpop_pos, hpop_lt, hbm_ne0, hlive1, hdata1⟩

/-- Pure post-state lemma for the `rem == cnt` reclaim branch after `c0_buddy_free`:
re-establishes `AllocWf st4` from `st` and `st2`. -/
private theorem slab_free_reclaim_allocWf {h poolBase : BitVec 64}
    {poolCap pidx scNat slotNat : Nat}
    {st st2 st3 st4 : HeapState} {p : BitVec 64}
    (hawf : AllocWf st h poolBase poolCap)
    (hwf2 : st2.Wf h poolBase poolCap) (hwf4 : st4.Wf h poolBase poolCap)
    (hgeom2 : SameGeom st st2) (hsame4 : st4.SameLayout st3)
    (hsl3_eq : st3.slabLists = st2.slabLists)
    (hnp3 : st3.numPages = st.numPages) (hdb3 : st3.dataBase = st.dataBase)
    (hp_np : pidx < st.numPages) (hsc : scNat < Spec.numClasses)
    (hs_lt : slotNat < slabCount scNat)
    (hpeq_p : st.pageAddr pidx + BitVec.ofNat 64 (slotNat * slabStride scNat) = p)
    (hsl : (st.pages.getD pidx default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx default).sc_or_ord.toNat = scNat)
    (hfull_bm : bmSet (c0ArrToBm (st.pages.getD pidx default).bm) slotNat =
      bmInitLow (slabCount scNat))
    (hsfb2_o : ∀ j, j < st2.pages.length → j ≠ pidx → (st2.pages.getD j default).state = pageSlab →
      (0 < (st2.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st2.pages.getD j default).bm ≠ 0#256))
    (hmeta2 : ∀ j, j < st.pages.length → j ≠ pidx →
      (st2.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st2.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st2.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st2.pages.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
      (st2.pages.getD j default).bm = (st.pages.getD j default).bm)
    (hlive2 : st2.liveAt = st.liveAt)
    (hlive4_eq : st4.liveAt = st.liveAt.erase p) :
    AllocWf st4 h poolBase poolCap := by
  have hlay := hawf.1.1; have hbm := hawf.1.2.1
  have hlay2 := hwf2.1; have hbm2 := hwf2.2.1
  have hlay4 := hwf4.1; have hbm4 := hwf4.2.1
  have hplen := layoutWf_pages_len hlay
  have hbh := layoutWf_buddyHeads_len hlay
  have hsh := layoutWf_slabHeads_len hlay
  have hplen2 : st2.pages.length = st2.numPages := hlay2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hplen4 : st4.pages.length = st4.numPages := hlay4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp2 : st2.numPages = st.numPages := by
    unfold HeapState.numPages; exact congrArg BitVec.toNat hgeom2.2.2.2.2.2.2.2.1
  have hnp4 : st4.numPages = st.numPages := by
    unfold HeapState.numPages
    rw [(sameLayout_symm hsame4).2.2.2.2.2.2.2.2.2.2.1]; exact hnp3
  have hdb4 : st4.dataBase = st.dataBase := by
    unfold HeapState.dataBase
    rw [(sameLayout_symm hsame4).2.2.2.2.2.1]; exact hdb3
  have hsl4 : st4.slabLists = st2.slabLists :=
    (sameLayout_symm hsame4).2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsl3_eq
  have hcnt_le := slabCount_le_256 scNat
  have hnot_sl4 : (st4.pages.getD pidx default).state ≠ pageSlab := by
    intro hsl4p
    have hswf4 := (hbm4.1 pidx (by omega)).2.2.2 hsl4p
    rcases hswf4 with ⟨hsc4, _, ⟨s0, hs0_lt, hs0_f⟩, _⟩
    let sc4 := (st4.pages.getD pidx default).sc_or_ord.toNat
    have hl4s : st4.liveAt (st4.pageAddr pidx + BitVec.ofNat 64 (s0 * slabStride sc4)) =
        some (slabStride sc4) := by
      rw [liveAt_at_slabSlot hlay4 (by omega) hsc4 hs0_lt hsl4p rfl]
      unfold C0PageMeta.isSlotFree; rw [hs0_f]; rfl
    rw [hlive4_eq] at hl4s
    have hne_p : st4.pageAddr pidx + BitVec.ofNat 64 (s0 * slabStride sc4) ≠ p := fun heq => by
      rw [heq, AllocMap.erase_self] at hl4s; nomatch hl4s
    rw [AllocMap.erase_ne _ hne_p] at hl4s
    have hpa4 : st4.pageAddr pidx = st.pageAddr pidx := by unfold HeapState.pageAddr; rw [hdb4]
    rw [hpa4] at hl4s hne_p
    have ⟨hfit4, _, _, _, _, _, _, _, _⟩ := layoutWf_slabSlot_toNat hlay hp_np hsc4 hs0_lt
    have hpo4_lt : s0 * slabStride sc4 < Spec.pageSize := by
      have hpos4 := slabStride_pos sc4; dsimp only [sc4] at hfit4 hpos4 ⊢
      unfold Spec.pageSize at hfit4 ⊢; omega
    rw [liveAt_slab_page_eq hlay hp_np hpo4_lt hsl hsc_pm] at hl4s
    split at hl4s
    · rename_i hc4
      have hs_ne : (s0 * slabStride sc4) / slabStride scNat ≠ slotNat := fun heq => by
        apply hne_p; rw [← hpeq_p]; congr 1
        have hd := Nat.div_add_mod' (s0 * slabStride sc4) (slabStride scNat)
        rw [heq, hc4.1, Nat.add_zero] at hd; rw [hd]
      have ht : (st.pages.getD pidx default).isSlotFree
          ((s0 * slabStride sc4) / slabStride scNat) = true := by
        unfold C0PageMeta.isSlotFree
        rw [bmTo256_getLsbD, ← bmIsSet_bmSet_ne _ (Ne.symm hs_ne), hfull_bm,
          bmIsSet_bmInitLow, Nat.min_eq_left hcnt_le, decide_eq_true hc4.2.1]
      rw [ht] at hc4; exact absurd hc4.2.2 (by decide)
    · nomatch hl4s
  have hsfb4 : SlabFreeBitWf st4.pages := by
    intro i hi hsl4i
    have hi_ne : i ≠ pidx := fun heq => hnot_sl4 (heq ▸ hsl4i)
    have hswf4 := (hbm4.1 i hi).2.2.2 hsl4i
    rcases hswf4 with ⟨hsc4, _, ⟨s0, hs0_lt, hs0_f⟩, hup4⟩
    let sc4 := (st4.pages.getD i default).sc_or_ord.toNat
    have hpa4 : st4.pageAddr i = st.pageAddr i := by unfold HeapState.pageAddr; rw [hdb4]
    have hpa2 : st2.pageAddr i = st.pageAddr i := by
      unfold HeapState.pageAddr HeapState.dataBase; exact congrArg (· + _) hgeom2.2.2.2.2.2.1
    have hne_p : ∀ s, s < slabCount sc4 →
        st4.pageAddr i + BitVec.ofNat 64 (s * slabStride sc4) ≠ p := by
      intro s hs heq
      have h1 := congrArg BitVec.toNat heq
      have ⟨hfit_s, hto_s, _, _, _, _, _, _, _⟩ :=
        layoutWf_slabSlot_toNat hlay4 (pidx := i) (by omega) hsc4 hs
      have ⟨hfit_p, hto_p, _, _, _, _, _, _, _⟩ :=
        layoutWf_slabSlot_toNat hlay (pidx := pidx) hp_np hsc hs_lt
      rw [hpeq_p] at hto_p; rw [hto_s, hdb4, hto_p] at h1
      have hpos4 := slabStride_pos sc4; have hposn := slabStride_pos scNat
      dsimp only [sc4] at hfit_s hto_s hpos4 h1
      unfold Spec.pageSize at hfit_s hfit_p h1; omega
    have hl4_0 : st4.liveAt (st4.pageAddr i + BitVec.ofNat 64 (s0 * slabStride sc4)) =
        some (slabStride sc4) := by
      rw [liveAt_at_slabSlot hlay4 (by omega) hsc4 hs0_lt hsl4i rfl]
      unfold C0PageMeta.isSlotFree; rw [hs0_f]; rfl
    have hl_0 : st.liveAt (st.pageAddr i + BitVec.ofNat 64 (s0 * slabStride sc4)) =
        some (slabStride sc4) := by
      rw [← hpa4, ← AllocMap.erase_ne st.liveAt (hne_p s0 hs0_lt), ← hlive4_eq]; exact hl4_0
    have ⟨hsl2i, hsc2i⟩ : (st2.pages.getD i default).state = pageSlab ∧
        (st2.pages.getD i default).sc_or_ord.toNat = sc4 := by
      have hhi2 : i < st.pages.length := by omega
      have ⟨m1, m2, _, _, _⟩ := hmeta2 i hhi2 hi_ne
      have ⟨hp_sl_st1, hp_sl_st2⟩ := pageSlab_of_liveAt_le_2048 hawf.1 (by omega) hsc4 hs0_lt hl_0
      exact ⟨m1.trans hp_sl_st1, by rw [m2]; exact hp_sl_st2⟩
    have hup2 := ((hbm2.1 i (by omega)).2.2.2 hsl2i).2.2.2
    rw [hsc2i] at hup2
    have hbm_eq4 : bmTo256 (st4.pages.getD i default).bm =
        bmTo256 (st2.pages.getD i default).bm := by
      apply BitVec.eq_of_getLsbD_eq; intro s hs256'
      by_cases hslt : s < slabCount sc4
      · have hl_eq : st4.liveAt (st4.pageAddr i + BitVec.ofNat 64 (s * slabStride sc4)) =
            st2.liveAt (st2.pageAddr i + BitVec.ofNat 64 (s * slabStride sc4)) := by
          rw [hlive4_eq, AllocMap.erase_ne _ (hne_p s hslt), hpa4, hpa2, hlive2]
        rw [liveAt_at_slabSlot hlay4 (by omega) hsc4 hslt hsl4i rfl,
          liveAt_at_slabSlot hlay2 (by omega) hsc4 hslt hsl2i hsc2i] at hl_eq
        unfold C0PageMeta.isSlotFree at hl_eq
        cases h1 : (bmTo256 (st4.pages.getD i default).bm).getLsbD s <;>
          cases h2 : (bmTo256 (st2.pages.getD i default).bm).getLsbD s <;> simp_all
      · have hge4 : slabCount (st4.pages.getD i default).sc_or_ord.toNat ≤ s := by
          dsimp only [sc4] at hslt; omega
        rw [hup4 s hge4 hs256', hup2 s hge4 hs256']
    have hfc_iff : 0 < (st4.pages.getD i default).free_cnt.toNat ↔
        0 < (st2.pages.getD i default).free_cnt.toNat := by
      have hmem4 := (hbm4.2.2.2.1 ⟨sc4, hsc4⟩).2.2.2 i
      have hmem2 := (hbm2.2.2.2.1 ⟨sc4, hsc4⟩).2.2.2 i
      constructor
      · intro hp'; have hm' := hmem4.mpr ⟨hi, hsl4i, rfl, hp'⟩
        rw [hsl4] at hm'; exact (hmem2.mp hm').2.2.2
      · intro hp2; have hm2 := hmem2.mpr ⟨by omega, hsl2i, hsc2i, hp2⟩
        rw [← hsl4] at hm2; exact (hmem4.mp hm2).2.2.2
    rw [hfc_iff, hbm_eq4]; exact hsfb2_o i (by omega) hi_ne hsl2i
  have hldy4 : LargeDyadicWf st4.pages := fun i hi hlg4 => by
    have hlb4 := (hbm4.1 i hi).2.2.1 hlg4
    have hpa4 : st4.pageAddr i = st.pageAddr i := by unfold HeapState.pageAddr; rw [hdb4]
    have hlive4_i := liveAt_pageAddr_of_large hlay4 hi hlg4
    rw [hlive4_eq] at hlive4_i
    have hne_p : st4.pageAddr i ≠ p := fun heq => by
      rw [heq, AllocMap.erase_self] at hlive4_i; nomatch hlive4_i
    rw [AllocMap.erase_ne _ hne_p, hpa4] at hlive4_i
    have ⟨hlo, hhi, hidx_eq, hpo_eq'⟩ := pageAddr_decode hlay (by omega : i < st.numPages)
    unfold HeapState.liveAt at hlive4_i
    rw [ite_eq_left ⟨hlo, hhi⟩] at hlive4_i; dsimp only at hlive4_i
    rw [hidx_eq, hpo_eq', List.getElem?_eq_getElem (by omega),
      ← getD_eq_getElem_pm st.pages (by omega)] at hlive4_i
    dsimp only at hlive4_i
    by_cases hlg0 : (st.pages.getD i default).state = pageLarge
    · rw [ite_eq_left ⟨hlg0, rfl⟩] at hlive4_i
      have hr_eq : (st.pages.getD i default).run_pages.toNat =
          (st4.pages.getD i default).run_pages.toNat := by
        have := Option.some.inj hlive4_i; unfold Spec.pageSize at this; omega
      obtain ⟨ord0, ho0, hr0, ha0⟩ := hawf.2.2 i (by omega) hlg0
      exact ⟨ord0, ho0, hr_eq ▸ hr0, ha0⟩
    · rw [ite_eq_right (fun h => hlg0 h.1)] at hlive4_i
      by_cases hsl0 : (st.pages.getD i default).state = pageSlab
      · rw [ite_eq_left hsl0] at hlive4_i; split at hlive4_i
        · have heq := Option.some.inj hlive4_i
          have := slabStride_le_2048 (st.pages.getD i default).sc_or_ord.toNat
          have := hlb4.1; unfold Spec.pageSize at heq; omega
        · nomatch hlive4_i
      · rw [ite_eq_right hsl0] at hlive4_i; nomatch hlive4_i
  exact ⟨hwf4, hsfb4, hldy4⟩

private theorem slab_free_slot_arith {po : BitVec 32} {scNat : Nat}
    (hpo_lt : po.toNat < Spec.pageSize) (hmod0 : po.toNat % 16 = 0)
    (hvalid_mul : (((po.toNat >>> 4) * slabRecip scNat) >>> 16) * slabStride scNat = po.toNat) :
    po &&& 15#32 = 0#32 ∧
    (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat =
      ((po.toNat >>> 4) * slabRecip scNat) >>> 16 ∧
    (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat ∧
    (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat ∧
    BitVec.setWidth 64 (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
      BitVec.ofNat 64 (slabStride scNat) = BitVec.setWidth 64 po := by
  have hpo_and15 : (po &&& 15#32).toNat = po.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hrec_eq : (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat =
      ((po.toNat >>> 4) * slabRecip scNat) >>> 16 := by
    have hq : (po >>> 4).toNat = po.toNat >>> 4 := BitVec.toNat_ushiftRight po 4
    have hq_lt : po.toNat >>> 4 < 256 := by
      rw [Nat.shiftRight_eq_div_pow]; unfold Spec.pageSize at hpo_lt; omega
    have hr_le := slabRecip_le_65536 scNat
    have hr_toNat : (BitVec.ofNat 32 (slabRecip scNat)).toNat = slabRecip scNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmul_lt : (po.toNat >>> 4) * slabRecip scNat < 2 ^ 32 := by
      have := Nat.mul_le_mul (show po.toNat >>> 4 ≤ 255 by omega) hr_le; omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hq, hr_toNat, Nat.mod_eq_of_lt hmul_lt]
  have hcnt_le := slabCount_le_256 scNat
  have hcnt_toNat : (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstr_toNat : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
    have := slabStride_le_2048 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.eq_of_toNat_eq (hpo_and15.trans hmod0), hrec_eq, hcnt_toNat, hstr_toNat, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hrec_eq, hstr_toNat,
    hvalid_mul, Nat.mod_eq_of_lt (by have := po.isLt; omega)]

private theorem slab_free_hit_zero {pm : C0PageMeta} {slotNat : Nat}
    (hs256 : slotNat < 256) (hlive : pm.isSlotFree slotNat = false) :
    (((pm.bm.get 0 &&& bmBitMaskVal slotNat 0) ||| (pm.bm.get 1 &&& bmBitMaskVal slotNat 1) |||
      (pm.bm.get 2 &&& bmBitMaskVal slotNat 2) ||| (pm.bm.get 3 &&& bmBitMaskVal slotNat 3))) =
    0#64 :=
  Classical.byContradiction fun hne => by
    have ht := (bmBitMaskVal_hit_iff _ _ _ _ hs256).mp hne
    have hf' : bmIsSet (c0ArrToBm pm.bm) slotNat = false := by rw [← bmTo256_getLsbD]; exact hlive
    change bmIsSet (c0ArrToBm pm.bm) slotNat = true at ht; rw [hf'] at ht; cases ht

private theorem slab_free_popcnt_set {pm : C0PageMeta} {slotNat : Nat} (hs256 : slotNat < 256) :
    let nw0 := pm.bm.get 0 ||| bmBitMaskVal slotNat 0
    let nw1 := pm.bm.get 1 ||| bmBitMaskVal slotNat 1
    let nw2 := pm.bm.get 2 ||| bmBitMaskVal slotNat 2
    let nw3 := pm.bm.get 3 ||| bmBitMaskVal slotNat 3
    (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop).toNat =
      bmPopcount (bmSet (c0ArrToBm pm.bm) slotNat) := by
  dsimp only
  have hbm_set :
      c0ArrToBm (mkBm4 (pm.bm.get 0 ||| bmBitMaskVal slotNat 0)
        (pm.bm.get 1 ||| bmBitMaskVal slotNat 1) (pm.bm.get 2 ||| bmBitMaskVal slotNat 2)
        (pm.bm.get 3 ||| bmBitMaskVal slotNat 3)) = bmSet (c0ArrToBm pm.bm) slotNat :=
    c0ArrToBm_set_mask (pm.bm.get 0) (pm.bm.get 1) (pm.bm.get 2) (pm.bm.get 3) hs256
  have h0 := popcnt64_le_64 (pm.bm.get 0 ||| bmBitMaskVal slotNat 0)
  have h1 := popcnt64_le_64 (pm.bm.get 1 ||| bmBitMaskVal slotNat 1)
  have h2 := popcnt64_le_64 (pm.bm.get 2 ||| bmBitMaskVal slotNat 2)
  have h3 := popcnt64_le_64 (pm.bm.get 3 ||| bmBitMaskVal slotNat 3)
  unfold popcnt64 at h0 h1 h2 h3
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ← hbm_set]; rfl

private theorem sep_swap12_sf (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sf_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rwa [sep_assoc] at h

private theorem sf_unsplit_pm {Hdr PM Pre BH SH Flg Take Drop Data Slack R' : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (Hdr ⋆ (PM ⋆ (Pre ⋆ BH ⋆ SH ⋆ Flg ⋆ Take ⋆ Drop ⋆ Data ⋆ Slack ⋆ R'))) m) :
    (Hdr ⋆ (Pre ⋆ BH ⋆ SH ⋆ Flg ⋆ (PM ⋆ (Take ⋆ Drop)) ⋆ Data ⋆ Slack ⋆ R')) m := by
  have h0 :
      (Hdr ⋆ (PM ⋆ (Pre ⋆ (BH ⋆ (SH ⋆ (Flg ⋆ (Take ⋆ (Drop ⋆ (Data ⋆ (Slack ⋆ R')))))))))) m :=
    by simpa only [sep_assoc] using hm
  rw [sep_swap12_sf PM Pre, sep_swap12_sf PM BH, sep_swap12_sf PM SH, sep_swap12_sf PM Flg] at h0
  simpa only [sep_assoc] using h0

private theorem sf_focus_pm_only {Pre Hdr BH SH Flg PM Take Drop Data Slack Reg R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : ((Pre ⋆ Hdr ⋆ BH ⋆ SH ⋆ Flg ⋆ (PM ⋆ (Take ⋆ Drop)) ⋆ Data ⋆ Slack) ⋆ (Reg ⋆ R)) m) :
    (PM ⋆ (Pre ⋆ Hdr ⋆ BH ⋆ SH ⋆ Flg ⋆ Take ⋆ Drop ⋆ Data ⋆ Slack ⋆ (Reg ⋆ R))) m := by
  have h0 :
      (Pre ⋆ (Hdr ⋆ (BH ⋆ (SH ⋆ (Flg ⋆ (PM ⋆ (Take ⋆ (Drop ⋆
        (Data ⋆ (Slack ⋆ (Reg ⋆ R))))))))))) m :=
    by simpa only [sep_assoc] using hm
  rw [sep_swap12_sf Flg PM, sep_swap12_sf SH PM, sep_swap12_sf BH PM,
    sep_swap12_sf Hdr PM, sep_swap12_sf Pre PM] at h0
  simpa only [sep_assoc] using h0

private theorem sf_repack_reclaim
    {PM Pre Hdr BH SH Flg Take Drop Data2 Data3 Slack RegSlot RegPage R : Mem 64 → Prop}
    {m : Mem 64}
    (hdata : (RegSlot ⋆ Data2) = (RegPage ⋆ Data3))
    (hm : (PM ⋆ (Pre ⋆ Hdr ⋆ BH ⋆ SH ⋆ Flg ⋆ Take ⋆ Drop ⋆ Data2 ⋆ Slack ⋆ (RegSlot ⋆ R))) m) :
    ((Pre ⋆ Hdr ⋆ BH ⋆ SH ⋆ Flg ⋆ (PM ⋆ (Take ⋆ Drop)) ⋆ Data3 ⋆ Slack) ⋆ RegPage ⋆ R) m := by
  have h0 :
      (PM ⋆ (Pre ⋆ (Hdr ⋆ (BH ⋆ (SH ⋆ (Flg ⋆ (Take ⋆ (Drop ⋆
        (Data2 ⋆ (Slack ⋆ (RegSlot ⋆ R)))))))))))
        m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_sf PM Pre, sep_swap12_sf PM Hdr, sep_swap12_sf PM BH,
    sep_swap12_sf PM SH, sep_swap12_sf PM Flg,
    sep_swap12_sf Slack RegSlot, sep_swap12_sf Data2 RegSlot, ← sep_assoc RegSlot Data2,
    hdata, sep_assoc RegPage Data3, sep_swap12_sf RegPage Data3, sep_swap12_sf RegPage Slack] at h0
  simpa only [sep_assoc] using h0

private theorem sf_repack_partial
    {Hdr1 PM Pre BH SH Flg Take Drop Data0 Data2 Slack RegSlot R : Mem 64 → Prop} {m : Mem 64}
    (hdata : (RegSlot ⋆ Data0) = Data2)
    (hm : (Hdr1 ⋆ (PM ⋆ (Pre ⋆ BH ⋆ SH ⋆ Flg ⋆ Take ⋆ Drop ⋆ Data0 ⋆ Slack ⋆ (RegSlot ⋆ R)))) m) :
    (Hdr1 ⋆ (Pre ⋆ BH ⋆ SH ⋆ Flg ⋆ (PM ⋆ (Take ⋆ Drop)) ⋆ Data2 ⋆ Slack ⋆ R)) m := by
  have h0 :
      (Hdr1 ⋆ (PM ⋆ (Pre ⋆ (BH ⋆ (SH ⋆ (Flg ⋆ (Take ⋆ (Drop ⋆
        (Data0 ⋆ (Slack ⋆ (RegSlot ⋆ R)))))))))))
        m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_sf PM Pre, sep_swap12_sf PM BH, sep_swap12_sf PM SH, sep_swap12_sf PM Flg,
    sep_swap12_sf Slack RegSlot, sep_swap12_sf Data0 RegSlot,
    ← sep_assoc RegSlot Data0, hdata] at h0
  simpa only [sep_assoc] using h0

private theorem sf_split_pm {h : BitVec 64} {st : HeapState} {pidx : BitVec 32}
    {R' : Mem 64 → Prop} {m : Mem 64}
    (hha : h = st.hdrAddr) (hp_lt : pidx.toNat < st.pages.length)
    (hm : (heapMem st ⋆ R') m) :
    ∃ Fl : Mem 64 → Prop,
      Fl = (region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 80#64) st.buddyHeads ⋆
        array (t := i32) (h + 176#64) st.slabHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
        pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
          (st.pages.drop (pidx.toNat + 1)) ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆ R') ∧
      (bytes h st.hdr.toBytes ⋆
       bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
         (st.pages[pidx.toNat]'hp_lt).toBytes ⋆ Fl) m := by
  refine ⟨_, rfl, ?_⟩
  have h0 := Lib.heapMem_split_pageMeta hha hp_lt hm
  rwa [bv32_sw64_mul48 pidx] at h0

private theorem sf_restore_heapMem {h : BitVec 64} {st : HeapState} {pidx : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hha : h = st.hdrAddr) (hp_lt : pidx.toNat < st.pages.length)
    (hm_f : (bytes h st.hdr.toBytes ⋆
      bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
        (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
      (region st.poolBase st.prefixPad ⋆
       array (t := i32) (h + 80#64) st.buddyHeads ⋆
       array (t := i32) (h + 176#64) st.slabHeads ⋆
       cell (t := i32) (h + 268#64) st.flags ⋆
       pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
       pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
         (st.pages.drop (pidx.toNat + 1)) ⋆
       dataPagesMem st.dataBase st.pages st.pages.length ⋆
       region st.dataEnd st.tailSlack ⋆ R)) m) :
    (heapMem st ⋆ R) m := by
  have h1 := sf_unsplit_pm (sf_assoc_r hm_f)
  have hpm : (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
      (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
      (pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
       pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
         (st.pages.drop (pidx.toNat + 1)))) =
      pageMetaArray st.metaAddr st.pages :=
    (pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt).symm
  rw [hpm] at h1
  exact heapMem_update_hdr hha ⟨rfl, rfl, rfl, rfl⟩ h1

private c0_subexpr! c0_slab_free_masks_sub from c0_slab_free_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! c0_slab_free_reclaim_sub from c0_slab_free_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT]

private c0_subexpr! c0_slab_free_partial_grp_sub from c0_slab_free_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]

/-- Reclaim tail (`rem == cnt`) starting at `c0_slab_unlink(h, pidx, sc)`. -/
private theorem c0_slab_free_reclaim_wp {Γ : Env}
    (hUnlink : Γ.Has "c0_slab_unlink" c0SlabUnlinkSpec)
    (hBuddyFree : Γ.Has "c0_buddy_free" c0BuddyFreeSpec)
    {h poolBase : BitVec 64} {pidx : BitVec 32} {poolCap scNat slotNat : Nat}
    {st st1 : HeapState} {pm0 : C0PageMeta} {p : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post c0_slab_free.rs} {X : XPost}
    (hawf : AllocWf st h poolBase poolCap) (hawf1 : AllocWf st1 h poolBase poolCap)
    (hlive1 : st1.liveAt = st.liveAt)
    (hp_np : pidx.toNat < st.numPages) (hp_lt : pidx.toNat < st.pages.length)
    (hgd : st.pages.getD pidx.toNat default = pm0)
    (hpm0_eq : st1.pages = st.pages) (hgeom1 : SameGeom st st1)
    (hsc : scNat < Spec.numClasses) (hvalid_lt : slotNat < slabCount scNat)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx.toNat default).sc_or_ord.toNat = scNat)
    (hsc_bv_toNat : (BitVec.setWidth 32 pm0.sc_or_ord).toNat = scNat)
    (hfc_pos : 0 < (st.pages.getD pidx.toNat default).free_cnt.toNat)
    (hlive_f : (st.pages.getD pidx.toNat default).isSlotFree slotNat = false)
    (hfull_bm : bmSet (c0ArrToBm pm0.bm) slotNat = bmInitLow (slabCount scNat))
    (hpeq_p : st.pageAddr pidx.toNat + BitVec.ofNat 64 (slotNat * slabStride scNat) = p)
    (hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat))
    (hm1_st : (heapMem st1 ⋆ (region p (slabStride scNat) ⋆ R)) m1)
    (hQ : ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p) ⋆ R) m' → Q (freeOk, ()) m') :
    wp Γ Q X (c0_slab_free_reclaim_sub h pidx st.hdr.meta_ptr
      (BitVec.setWidth 32 pm0.sc_or_ord)) m1 := by
  dsimp only [c0_slab_free_reclaim_sub]
  apply wp_call_of_spec; apply hUnlink; dsimp only [vals, Arg.val]
  refine ⟨poolBase, poolCap, st1, region p (slabStride scNat) ⋆ R,
    hawf1.1.1, hawf1.1.2.1,
    by rw [hsc_bv_toNat]; exact hsc, by rw [hpm0_eq]; exact hp_lt,
    by rw [hpm0_eq]; exact hsl,
    by rw [hsc_bv_toNat, hpm0_eq]; exact hsc_pm,
    by rw [hpm0_eq]; exact hfc_pos, hm1_st, ?_⟩
  intro st2 m2 hlay2 hbm2 hgeom2 hfp2_hdr _ _ hlen2 hmeta2
    hp2_sl hp2_sc _ hp2_fc hp2_bm hfp2_cnt hcov2 hnob2 hlive2 hm2
  rw [hpm0_eq] at hlen2 hmeta2 hp2_bm
  have hwf2 : st2.Wf h poolBase poolCap :=
    ⟨hlay2, hbm2, hcov2 hawf1.1.2.2.1, hnob2 hawf1.1.2.2.2.1,
      by rw [hfp2_hdr, hfp2_cnt]; exact hawf1.1.2.2.2.2⟩
  have hbm2_eq : (st2.pages.getD pidx.toNat default).bm = pm0.bm :=
    hp2_bm.trans (congrArg C0PageMeta.bm hgd)
  have hsfb2_o : ∀ j, j < st2.pages.length → j ≠ pidx.toNat →
      (st2.pages.getD j default).state = pageSlab →
      (0 < (st2.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st2.pages.getD j default).bm ≠ 0#256) := by
    intro j hj hjp hslj; rw [hlen2] at hj
    have ⟨m1', _, _, m4, m5⟩ := hmeta2 j hj hjp
    rw [m1'] at hslj; rw [m4, m5]; exact hawf.2.1 j hj hslj
  have hldy2 : LargeDyadicWf st2.pages := by
    intro j hj hlgj; rw [hlen2] at hj
    have hjp : j ≠ pidx.toNat := fun heq => by subst heq; rw [hp2_sl] at hlgj; nomatch hlgj
    have ⟨m1', _, m3, _, _⟩ := hmeta2 j hj hjp
    rw [m1'] at hlgj; rw [m3]; exact hawf.2.2 j hj hlgj
  have hp_lt2 : pidx.toNat < st2.pages.length := hlen2.symm ▸ hp_lt
  have hha2 : h = st2.hdrAddr := hlay2.2.2.2.2.1
  have hmeta2_eq : st2.hdr.meta_ptr = st.hdr.meta_ptr :=
    hgeom2.2.2.2.2.1.trans hgeom1.2.2.2.2.1
  unfold heapMem at hm2
  rw [← hha2, pageMetaArray_split_mul st2.metaAddr st2.pages pidx.toNat hp_lt2] at hm2
  unfold pageMetaCell at hm2
  have hm2_f :
      (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
         (st2.pages[pidx.toNat]'hp_lt2).toBytes ⋆
       (region st2.poolBase st2.prefixPad ⋆
        bytes h st2.hdr.toBytes ⋆
        array (t := i32) (h + 80#64) st2.buddyHeads ⋆
        array (t := i32) (h + 176#64) st2.slabHeads ⋆
        cell (t := i32) (h + 268#64) st2.flags ⋆
        pageMetaArray st2.metaAddr (st2.pages.take pidx.toNat) ⋆
        pageMetaArray (st2.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
          (st2.pages.drop (pidx.toNat + 1)) ⋆
        dataPagesMem st2.dataBase st2.pages st2.pages.length ⋆
        region st2.dataEnd st2.tailSlack ⋆
        (region p (slabStride scNat) ⋆ R))) m2 := by
    have h0 := sf_focus_pm_only hm2
    have hm_addr : st2.metaAddr = st.hdr.meta_ptr := hmeta2_eq
    conv at h0 => arg 1; arg 1; rw [hm_addr]
    exact h0
  clear hm2
  generalize hF2_eq :
    (region st2.poolBase st2.prefixPad ⋆
     bytes h st2.hdr.toBytes ⋆
     array (t := i32) (h + 80#64) st2.buddyHeads ⋆
     array (t := i32) (h + 176#64) st2.slabHeads ⋆
     cell (t := i32) (h + 268#64) st2.flags ⋆
     pageMetaArray st2.metaAddr (st2.pages.take pidx.toNat) ⋆
     pageMetaArray (st2.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
       (st2.pages.drop (pidx.toNat + 1)) ⋆
     dataPagesMem st2.dataBase st2.pages st2.pages.length ⋆
     region st2.dataEnd st2.tailSlack ⋆
     (region p (slabStride scNat) ⋆ R)) = F2 at hm2_f
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m3 hm3
      rw [← hF2_eq] at hm3
      have hgeom02 : SameGeom st st2 :=
        ⟨hgeom2.1.trans hgeom1.1, hgeom2.2.1.trans hgeom1.2.1,
         hgeom2.2.2.1.trans hgeom1.2.2.1, hgeom2.2.2.2.1.trans hgeom1.2.2.2.1,
         hmeta2_eq, hgeom2.2.2.2.2.2.1.trans hgeom1.2.2.2.2.2.1,
         hgeom2.2.2.2.2.2.2.1.trans hgeom1.2.2.2.2.2.2.1,
         hgeom2.2.2.2.2.2.2.2.1.trans hgeom1.2.2.2.2.2.2.2.1,
         hgeom2.2.2.2.2.2.2.2.2.trans hgeom1.2.2.2.2.2.2.2.2⟩
      have hprep := slab_free_reclaim_prep hwf2 hsfb2_o hldy2 hgeom02 hsc
        hp_lt2 hp2_sl (by rw [hp2_sc, hpm0_eq]; exact hsc_pm) hp2_fc hvalid_lt
        (by rw [hbm2_eq, ← hgd]; exact hlive_f)
        (by rw [hbm2_eq]; exact hfull_bm) (hlive2.trans hlive1)
      dsimp only at hprep
      rcases hprep with ⟨hlay3, hbm3, hnob3, hfp3, hfp3_le, hsfb3, hldy3,
        hunc3, hcov3, hlive3, herase3, hdata3⟩
      obtain ⟨pmInt, hpmIntDef⟩ : ∃ x : C0PageMeta, x =
        { st2.pages[pidx.toNat]'hp_lt2 with
          bm := mkBm4 0#64 0#64 0#64 0#64, run_pages := 0#32,
          free_cnt := 0#16, state := pageInterior, sc_or_ord := 0#8 } := ⟨_, rfl⟩
      obtain ⟨pages3, hpages3Def⟩ : ∃ xs, xs = st2.pages.set pidx.toNat pmInt := ⟨_, rfl⟩
      obtain ⟨st3, hst3Def⟩ : ∃ s : HeapState, s = { st2 with pages := pages3 } := ⟨_, rfl⟩
      rw [← hpmIntDef] at hlay3 hbm3 hnob3 hfp3 hfp3_le hsfb3 hldy3
      rw [← hpmIntDef] at hunc3 hcov3 hlive3 herase3 hdata3
      rw [← hpages3Def] at hlay3 hbm3 hnob3 hfp3 hfp3_le hsfb3 hldy3
      rw [← hpages3Def] at hunc3 hcov3 hlive3 herase3 hdata3
      rw [← hst3Def] at hlay3 hbm3 hfp3_le hlive3 herase3
      have hpm_eq :
          ({ bm := ((((st2.pages[pidx.toNat]'hp_lt2).bm.set 0 0#64).set 1
              0#64).set 2 0#64).set 3 0#64,
             next_page := (st2.pages[pidx.toNat]'hp_lt2).next_page,
             prev_page := (st2.pages[pidx.toNat]'hp_lt2).prev_page,
             run_pages := 0#32, free_cnt := 0#16,
             state := 0#8, sc_or_ord := 0#8 } : C0PageMeta) = pmInt := by
        rw [hpmIntDef]; dsimp only [pageInterior]; rw [c0Arr4_set_all]
      have hm3_st :
          (heapMem st3 ⋆ region (st3.pageAddr pidx.toNat) Spec.pageSize ⋆ R) m3 := by
        dsimp only at hm3; rw [hpm_eq, ← hmeta2_eq] at hm3
        rw [hpeq_p, ← hst3Def] at hdata3
        have hdb3 : st3.dataBase = st2.dataBase := by rw [hst3Def]; rfl
        rw [hdb3] at hdata3
        have hcomb := sf_repack_reclaim hdata3 hm3
        have hpm_join : (bytes (st2.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
            pmInt.toBytes ⋆
            (pageMetaArray st2.metaAddr (st2.pages.take pidx.toNat) ⋆
             pageMetaArray (st2.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
               (st2.pages.drop (pidx.toNat + 1)))) =
            pageMetaArray st2.metaAddr pages3 := by
          rw [hpages3Def]; exact (pageMetaArray_split_replace_mul st2.metaAddr st2.pages pmInt
            pidx.toNat hp_lt2).symm
        rw [hpm_join] at hcomb
        have hha3 : st3.hdrAddr = h := by rw [hst3Def]; exact hha2.symm
        have hpp3 : st3.prefixPad = st2.prefixPad := by rw [hst3Def]; rfl
        have hma3 : st3.metaAddr = st2.metaAddr := by rw [hst3Def]; rfl
        have hde3 : st3.dataEnd = st2.dataEnd := by rw [hst3Def]; rfl
        have hts3 : st3.tailSlack = st2.tailSlack := by rw [hst3Def]; rfl
        unfold heapMem
        rw [hha3, hpp3, hma3, hdb3, hde3, hts3]
        rw [show st3.poolBase = st2.poolBase by rw [hst3Def],
          show st3.hdr = st2.hdr by rw [hst3Def],
          show st3.buddyHeads = st2.buddyHeads by rw [hst3Def],
          show st3.slabHeads = st2.slabHeads by rw [hst3Def],
          show st3.flags = st2.flags by rw [hst3Def],
          show st3.pages = pages3 by rw [hst3Def],
          show pages3.length = st2.pages.length by rw [hpages3Def, List.length_set]]
        exact hcomb
      clear hm3
      have hnp3 : st3.numPages = st.numPages := by
        rw [hst3Def]; unfold HeapState.numPages
        exact congrArg BitVec.toNat hgeom02.2.2.2.2.2.2.2.1
      apply wp_call_of_spec; apply hBuddyFree; dsimp only [vals, Arg.val]
      refine ⟨poolBase, poolCap, st3, fun _ => False, R,
        hlay3, hbm3, by rw [hst3Def]; exact hnob3,
        by rw [hst3Def]; exact hfp3, by unfold numOrders; decide,
        Nat.mod_one _,
        by rw [hnp3, show (1 <<< (0 : BitVec 32).toNat) = 1 from rfl]; omega,
        by rw [hst3Def] at hfp3_le ⊢; exact hfp3_le,
        Or.inl (by rw [hst3Def, hpages3Def]; dsimp only
                   rw [getD_set_self_pm st2.pages hp_lt2 pmInt, hpmIntDef]),
        by rw [hst3Def]; exact hunc3, by rw [hst3Def]; exact hcov3,
        by rw [show (1 <<< (0 : BitVec 32).toNat) * Spec.pageSize =
            Spec.pageSize from Nat.one_mul _]; exact hm3_st, ?_⟩
      intro st4 m4 hlay4 hbm4 hnob4 hsame4 _ hfp4_cnt hcov4 _ hlive4 hm4
      have hwf4 : st4.Wf h poolBase poolCap := ⟨hlay4, hbm4, hcov4, hnob4, hfp4_cnt⟩
      rw [hpeq_p] at herase3
      have hlive4_eq : st4.liveAt = st.liveAt.erase p := hlive4.trans herase3
      have hawf4 : AllocWf st4 h poolBase poolCap :=
        slab_free_reclaim_allocWf hawf hwf2 hwf4 hgeom02 hsame4
          (by rw [hst3Def]) hnp3
          (by rw [hst3Def]; unfold HeapState.dataBase; exact hgeom02.2.2.2.2.2.1)
          hp_np hsc hvalid_lt hpeq_p hsl hsc_pm
          (by rwa [hgd]) hsfb2_o hmeta2
          (hlive2.trans hlive1) hlive4_eq
      sym =>
        fsteps
        tactic => exact sep_mono (fun _ hx => ⟨st4, hawf4, hlive4_eq, hx⟩) hm4

/-- Partial tail (`rem < cnt`) starting at the `if (old_fc == 0)` `Expr.group`. -/
private theorem c0_slab_free_partial_wp {Γ : Env}
    (hPush : Γ.Has "c0_slab_push" c0SlabPushSpec)
    {h poolBase : BitVec 64} {pidx : BitVec 32} {poolCap scNat slotNat : Nat}
    {st : HeapState} {pm0 : C0PageMeta} {bmNew : C0Arr (BitVec 64) 4}
    {hdr1 : C0HeapHdr} {remBv : BitVec 64} {p : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post c0_slab_free.rs} {X : XPost}
    (hawf : AllocWf st h poolBase poolCap)
    (hha : h = st.hdrAddr) (hp_lt : pidx.toNat < st.pages.length)
    (hgd : st.pages.getD pidx.toNat default = pm0)
    (hsc : scNat < Spec.numClasses) (hvalid_lt : slotNat < slabCount scNat)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx.toNat default).sc_or_ord.toNat = scNat)
    (hsc_bv_toNat : (BitVec.setWidth 32 pm0.sc_or_ord).toNat = scNat)
    (hlive_f : (st.pages.getD pidx.toNat default).isSlotFree slotNat = false)
    (hrem_lt0 : bmPopcount (bmSet (c0ArrToBm (st.pages.getD pidx.toNat default).bm) slotNat) <
      slabCount scNat)
    (hbmNewDef : bmNew = mkBm4 (pm0.bm.get 0 ||| bmBitMaskVal slotNat 0)
      (pm0.bm.get 1 ||| bmBitMaskVal slotNat 1)
      (pm0.bm.get 2 ||| bmBitMaskVal slotNat 2)
      (pm0.bm.get 3 ||| bmBitMaskVal slotNat 3))
    (hhdr1Def : hdr1 = C0HeapHdr.set_live_bytes
      (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64))
      (st.hdr.live_bytes - BitVec.ofNat 64 (slabStride scNat)))
    (hrem_toNat : remBv.toNat = bmPopcount (c0ArrToBm bmNew))
    (hpeq_p : st.pageAddr pidx.toNat + BitVec.ofNat 64 (slotNat * slabStride scNat) = p)
    (hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat))
    (hm2 : (bytes h hdr1.toBytes ⋆
      (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
        ({ pm0 with bm := bmNew } : C0PageMeta).toBytes ⋆
       (region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 80#64) st.buddyHeads ⋆
        array (t := i32) (h + 176#64) st.slabHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
        pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
          (st.pages.drop (pidx.toNat + 1)) ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆
        (region p (slabStride scNat) ⋆ R)))) m2)
    (hQ : ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p) ⋆ R) m' → Q (freeOk, ()) m') :
    wp Γ Q X (c0_slab_free_partial_grp_sub h pidx st.hdr.meta_ptr
      (BitVec.setWidth 32 pm0.sc_or_ord) remBv pm0.free_cnt) m2 := by
  have ⟨hawf1, hlive1⟩ := allocWf_update_telemetry hawf
    (st.hdr.live_allocs - 1#64) (st.hdr.live_bytes - BitVec.ofNat 64 (slabStride scNat))
  rw [← hhdr1Def] at hawf1 hlive1
  obtain ⟨st1, hst1Def⟩ : ∃ s : HeapState, s = { st with hdr := hdr1 } := ⟨_, rfl⟩
  rw [← hst1Def] at hawf1 hlive1
  have hprep := slab_free_update_bm_prep hawf1 hsc
    (by rw [hst1Def]; exact hp_lt) (by rw [hst1Def]; exact hsl)
    (by rw [hst1Def]; exact hsc_pm) hvalid_lt
    (by rw [hst1Def]; exact hlive_f) (by rw [hst1Def]; exact hrem_lt0)
  dsimp only at hprep
  have hst1_pages : st1.pages = st.pages := by rw [hst1Def]
  have hst1_db : st1.dataBase = st.dataBase := by rw [hst1Def, hhdr1Def]; rfl
  have hst1_get : st1.pages[pidx.toNat]'(by rw [hst1_pages]; exact hp_lt) = pm0 := by
    simp only [hst1_pages]; exact (getD_eq_getElem_pm st.pages hp_lt).symm.trans hgd
  rw [hst1_get, hst1_pages, hst1_db, ← hbmNewDef] at hprep
  have hst1_eq : ∀ pgs, ({ st1 with pages := pgs } : HeapState) =
      { st with hdr := hdr1, pages := pgs } := by
    intro pgs; rw [hst1Def]
  rw [hst1_eq] at hprep
  rcases hprep with ⟨hlay2, hbm2, hcov2, hnob2, hfp2, hsfb2_o, hldy2,
    hpop_pos, hpop_lt, hbm_ne0, hlive2, hdata2⟩
  obtain ⟨pm2, hpm2Def⟩ : ∃ x : C0PageMeta, x = { pm0 with bm := bmNew } := ⟨_, rfl⟩
  obtain ⟨pages2, hpages2Def⟩ : ∃ xs, xs = st.pages.set pidx.toNat pm2 := ⟨_, rfl⟩
  obtain ⟨st2, hst2Def⟩ : ∃ s : HeapState, s = { st with hdr := hdr1, pages := pages2 } := ⟨_, rfl⟩
  have hst1_pa : st1.pageAddr pidx.toNat = st.pageAddr pidx.toNat := by
    rw [hst1Def, hhdr1Def]; rfl
  have hst1_fp : st1.hdr.free_pages = st.hdr.free_pages := by
    rw [hst1Def, hhdr1Def]; rfl
  rw [← hpm2Def] at hm2 hlay2 hbm2 hcov2 hnob2 hfp2 hsfb2_o hldy2 hlive2 hdata2
  rw [← hpages2Def] at hlay2 hbm2 hcov2 hnob2 hfp2 hsfb2_o hldy2 hlive2 hdata2
  rw [hst1_pa] at hdata2 hlive2
  rw [hst1_fp] at hfp2
  rw [show ({ st with hdr := hdr1, pages := pages2 } : HeapState) = st2 from hst2Def.symm]
    at hlay2 hbm2 hlive2
  rw [hpeq_p] at hdata2
  have hcnt_le := slabCount_le_256 scNat
  dsimp only [c0_slab_free_partial_grp_sub]
  by_cases hfc0 : pm0.free_cnt = 0#16
  · have hm2_st : (heapMem st2 ⋆ R) m2 := by
      have hcomb := sf_repack_partial hdata2 hm2
      have hpm_join : (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat)) pm2.toBytes ⋆
          (pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
           pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
             (st.pages.drop (pidx.toNat + 1)))) =
          pageMetaArray st.metaAddr pages2 := by
        rw [hpages2Def]
        exact (pageMetaArray_split_replace_mul st.metaAddr st.pages pm2 pidx.toNat hp_lt).symm
      rw [hpm_join, ← show pages2.length = st.pages.length by rw [hpages2Def, List.length_set]]
        at hcomb
      have hupd := heapMem_update_hdr (st := { st with pages := pages2 }) (hdr' := hdr1)
        hha (by rw [hhdr1Def]; exact ⟨rfl, rfl, rfl, rfl⟩) hcomb
      rwa [← hst2Def] at hupd
    clear hm2
    have hrem32 : (BitVec.setWidth 32 remBv).toNat = bmPopcount (c0ArrToBm bmNew) := by
      rw [BitVec.toNat_setWidth, hrem_toNat, Nat.mod_eq_of_lt (Nat.lt_trans hpop_lt (by omega))]
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val]
        refine ⟨poolBase, poolCap, st2, R, hlay2, hbm2,
          by rw [hsc_bv_toNat]; exact hsc,
          by rw [hst2Def, hpages2Def, List.length_set]; exact hp_lt,
          by rw [hst2Def, hpages2Def]; dsimp only
             rw [getD_set_self_pm st.pages hp_lt pm2, hpm2Def]; dsimp only; rwa [← hgd],
          by rw [hsc_bv_toNat, hst2Def, hpages2Def]; dsimp only
             rw [getD_set_self_pm st.pages hp_lt pm2, hpm2Def]; dsimp only
             rw [← hgd]; exact hsc_pm,
          by rw [hst2Def, hpages2Def]; dsimp only
             rw [getD_set_self_pm st.pages hp_lt pm2, hpm2Def]; exact hfc0,
          by rw [hrem32]; exact hpop_pos,
          by rw [hsc_bv_toNat, hrem32]; exact hpop_lt,
          hm2_st, ?_⟩
        intro st3 m3 hlay3 hbm3 _ hfp3_hdr _ _ hlen3 hmeta3
          hp3_sl _ _ hp3_fc hp3_bm hfp3_cnt hcov3 hnob3 hlive3 hm3
        have hawf3 : AllocWf st3 h poolBase poolCap :=
          allocWf_post_slab_dll (bmPidx := bmNew) hlay3 hbm3 hfp3_hdr hlen3 hmeta3
            hp3_sl (by rw [hp3_bm, hst2Def, hpages2Def]; dsimp only
                       rw [getD_set_self_pm st.pages hp_lt pm2, hpm2Def])
            (by rw [hp3_fc, BitVec.toNat_ofNat, hrem32,
                  Nat.mod_eq_of_lt (Nat.lt_trans hpop_lt (by omega))]
                exact ⟨fun _ => hbm_ne0, fun _ => hpop_pos⟩)
            hfp3_cnt hcov3 hnob3 (by rw [hst2Def]; exact hcov2)
            (by rw [hst2Def]; exact hnob2) (by rw [hst2Def, hhdr1Def]; exact hfp2)
            (by rw [hst2Def]; exact hsfb2_o) (by rw [hst2Def]; exact hldy2)
        have hlive3_eq : st3.liveAt = st.liveAt.erase p := by
          rw [hlive3, hlive2, hlive1, hpeq_p]
        sym =>
          fsteps
          tactic => exact sep_mono (fun _ hx => ⟨st3, hawf3, hlive3_eq, hx⟩) hm3
  · have hfc_pos : 0 < pm0.free_cnt.toNat := by
      cases hc : pm0.free_cnt.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hc)) hfc0
      | succ _ => omega
    have hfc_ne32 : BitVec.setWidth 32 pm0.free_cnt ≠ 0#32 := fun hz =>
      hfc0 (BitVec.eq_of_toNat_eq (by
        have h1 := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans pm0.free_cnt.isLt (by decide))] at h1
        exact h1))
    generalize hF2 : (region st.poolBase st.prefixPad ⋆
      array (t := i32) (h + 80#64) st.buddyHeads ⋆
      array (t := i32) (h + 176#64) st.slabHeads ⋆
      cell (t := i32) (h + 268#64) st.flags ⋆
      pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
      pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
        (st.pages.drop (pidx.toNat + 1)) ⋆
      dataPagesMem st.dataBase st.pages st.pages.length ⋆
      region st.dataEnd st.tailSlack ⋆
      (region p (slabStride scNat) ⋆ R)) = F2 at hm2
    sym =>
      fsteps
      tactic =>
        rename_i m3 hm3
        rw [← hF2] at hm3
        obtain ⟨newFc, hnewFcDef⟩ : ∃ x : BitVec 16, x = BitVec.setWidth 16 remBv := ⟨_, rfl⟩
        have hfc_toNat : newFc.toNat = bmPopcount (c0ArrToBm bmNew) := by
          rw [hnewFcDef, BitVec.toNat_setWidth, hrem_toNat,
            Nat.mod_eq_of_lt (Nat.lt_trans hpop_lt (by omega))]
        obtain ⟨pm3, hpm3Def⟩ : ∃ x : C0PageMeta, x = { pm2 with free_cnt := newFc } := ⟨_, rfl⟩
        obtain ⟨pages3, hpages3Def⟩ : ∃ xs, xs = pages2.set pidx.toNat pm3 := ⟨_, rfl⟩
        obtain ⟨st3, hst3Def⟩ : ∃ s : HeapState, s = { st2 with pages := pages3 } := ⟨_, rfl⟩
        have hp_lt2 : pidx.toNat < st2.pages.length := by
          rw [hst2Def, hpages2Def]; dsimp only; rw [List.length_set]; exact hp_lt
        have hgd2 : st2.pages.getD pidx.toNat default = pm2 := by
          rw [hst2Def, hpages2Def]; exact getD_set_self_pm st.pages hp_lt pm2
        have ⟨hawf3, hlive3_s, hdata3⟩ :=
          slab_set_fc_preserve hlay2 hbm2 (by rw [hst2Def]; exact hcov2)
            (by rw [hst2Def]; exact hnob2) (by rw [hst2Def, hhdr1Def]; exact hfp2)
            (by rw [hst2Def]; exact hsfb2_o)
            (by rw [hst2Def]; exact hldy2) hp_lt2 hgd2 hpm2Def
            (by rwa [← hgd]) (by rw [← hgd]; exact hsc_pm)
            hfc_pos hfc_toNat hpop_pos hpop_lt hbm_ne0
        rw [← hpm3Def] at hawf3 hlive3_s hdata3
        rw [show st2.pages.set pidx.toNat pm3 = pages3 by rw [hst2Def]; exact hpages3Def.symm]
          at hawf3 hlive3_s hdata3
        rw [← hst3Def] at hawf3 hlive3_s
        have hlive3 : st3.liveAt = st.liveAt.erase p := by
          rw [hlive3_s, hlive2, hlive1, hpeq_p]
        have hpages3_eq : pages3 = st.pages.set pidx.toNat pm3 := by
          rw [hpages3Def, hpages2Def]; exact List.set_set _
        have hm3_st : (heapMem st3 ⋆ R) m3 := by
          rw [← hnewFcDef, ← hpm3Def] at hm3
          have hdata3' : (region p (slabStride scNat) ⋆
              dataPagesMem st.dataBase st.pages st.pages.length) =
              dataPagesMem st.dataBase pages3 st.pages.length := by
            have hd : dataPagesMem st.dataBase pages3 st.pages.length =
                dataPagesMem st.dataBase pages2 st.pages.length := by
              rw [hst2Def] at hdata3; dsimp only at hdata3
              rw [hhdr1Def] at hdata3; dsimp only [C0HeapHdr.set_live_bytes,
                C0HeapHdr.set_live_allocs, HeapState.dataBase] at hdata3 ⊢
              rw [hpages2Def, List.length_set, ← hpages2Def] at hdata3
              exact hdata3
            rw [hd]; exact hdata2
          have hcomb := sf_repack_partial hdata3' hm3
          have hpm_join : (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
              pm3.toBytes ⋆
              (pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
               pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                 (st.pages.drop (pidx.toNat + 1)))) =
              pageMetaArray st.metaAddr pages3 := by
            rw [hpages3_eq]
            exact (pageMetaArray_split_replace_mul st.metaAddr st.pages pm3 pidx.toNat hp_lt).symm
          rw [hpm_join, ← show pages3.length = st.pages.length by rw [hpages3_eq, List.length_set]]
            at hcomb
          have hupd := heapMem_update_hdr (st := { st with pages := pages3 }) (hdr' := hdr1)
            hha (by rw [hhdr1Def]; exact ⟨rfl, rfl, rfl, rfl⟩) hcomb
          have hst3_eq : ({ st with hdr := hdr1, pages := pages3 } : HeapState) = st3 := by
            rw [hst3Def, hst2Def]
          rwa [hst3_eq] at hupd
        exact sep_mono (fun _ hx => ⟨st3, hawf3, hlive3, hx⟩) hm3_st

/-- Shared bit-mask, double-free check, and telemetry/popcount dispatch for valid aligned slots. -/
private theorem c0_slab_free_masks_wp {Γ : Env}
    (hBitMask : Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec)
    (hUnlink : Γ.Has "c0_slab_unlink" c0SlabUnlinkSpec)
    (hBuddyFree : Γ.Has "c0_buddy_free" c0BuddyFreeSpec)
    (hPush : Γ.Has "c0_slab_push" c0SlabPushSpec)
    {h poolBase : BitVec 64} {pidx : BitVec 32} {poolCap scNat slotNat : Nat}
    {slotBv : BitVec 32} {st : HeapState} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post c0_slab_free.rs} {X : XPost}
    (hawf : AllocWf st h poolBase poolCap)
    (hp_np : pidx.toNat < st.numPages) (hp_lt : pidx.toNat < st.pages.length)
    (hha : h = st.hdrAddr)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx.toNat default).sc_or_ord.toNat = scNat)
    (hsc : scNat < Spec.numClasses)
    (hvalid_lt : slotNat < slabCount scNat)
    (hslot_toNat : slotBv.toNat = slotNat)
    (hsc_bv_toNat : (BitVec.setWidth 32 (st.pages[pidx.toNat]'hp_lt).sc_or_ord).toNat = scNat)
    (hcnt_toNat : (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat)
    (hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat))
    (hpeq_p : st.pageAddr pidx.toNat + BitVec.ofNat 64 (slotNat * slabStride scNat) = p)
    (hmatch : match st.liveAt p with
      | some cap => (heapMem st ⋆ region p cap ⋆ R) m ∧
          ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p) ⋆ R) m' → Q (freeOk, ()) m'
      | none => (heapMem st ⋆ R) m ∧
          ∀ err m', err ≠ freeOk →
            (AllocHeapInv h poolBase poolCap st.liveAt ⋆ R) m' → Q (err, ()) m')
    (hlive_slot_eq : st.liveAt p =
      if (st.pages.getD pidx.toNat default).isSlotFree slotNat then none
      else some (slabStride scNat)) :
    wp Γ Q X (c0_slab_free_masks_sub h pidx st.hdr.meta_ptr
      (BitVec.setWidth 32 (st.pages[pidx.toNat]'hp_lt).sc_or_ord)
      (BitVec.ofNat 64 (slabStride scNat)) (BitVec.ofNat 32 (slabCount scNat)) slotBv) m := by
  have hcnt_le := slabCount_le_256 scNat
  have hs256 : slotNat < 256 := by omega
  have hslot_lt256 : slotBv.toNat < 256 := hslot_toNat.symm ▸ hs256
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  obtain ⟨pm0, hpm0Def⟩ : ∃ x, x = st.pages[pidx.toNat]'hp_lt := ⟨_, rfl⟩
  rw [← hpm0Def] at hgd hsc_bv_toNat ⊢
  dsimp only [c0_slab_free_masks_sub]
  apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]; refine ⟨hslot_lt256, ?_⟩
  apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]; refine ⟨hslot_lt256, ?_⟩
  apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]; refine ⟨hslot_lt256, ?_⟩
  apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]; refine ⟨hslot_lt256, ?_⟩
  dsimp only
  rw [hslot_toNat, show (0 : BitVec 32).toNat = 0 from rfl,
    show (1 : BitVec 32).toNat = 1 from rfl, show (2 : BitVec 32).toNat = 2 from rfl,
    show (3 : BitVec 32).toNat = 3 from rfl]
  by_cases hfree : (st.pages.getD pidx.toNat default).isSlotFree slotNat = true
  · rw [hlive_slot_eq, ite_eq_left hfree] at hmatch
    rcases hmatch with ⟨hm, hQ⟩
    obtain ⟨Fl, hFl_eq, hm_f⟩ := sf_split_pm hha hp_lt hm; clear hm
    rw [← hpm0Def] at hm_f
    have hhit_ne :
        ((pm0.bm.get 0 &&& bmBitMaskVal slotNat 0) |||
         (pm0.bm.get 1 &&& bmBitMaskVal slotNat 1) |||
         (pm0.bm.get 2 &&& bmBitMaskVal slotNat 2) |||
         (pm0.bm.get 3 &&& bmBitMaskVal slotNat 3)) ≠ 0#64 := by
      refine (bmBitMaskVal_hit_iff _ _ _ _ hs256).mpr ?_
      have hf' : (bmTo256 pm0.bm).getLsbD slotNat = true := by rw [← hgd]; exact hfree
      rwa [bmTo256_getLsbD] at hf'
    sym =>
      fsteps
      · tactic => decide
      · tactic =>
          rw [hFl_eq, hpm0Def] at hm_f
          exact sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) (sf_restore_heapMem hha hp_lt hm_f)
  · have hlive_f : (st.pages.getD pidx.toNat default).isSlotFree slotNat = false := by
      cases hc : (st.pages.getD pidx.toNat default).isSlotFree slotNat <;> simp_all
    rw [hlive_slot_eq, ite_eq_right (by rw [hlive_f]; decide)] at hmatch
    rcases hmatch with ⟨hm, hQ⟩
    obtain ⟨Fl, hFl_eq, hm_f⟩ := sf_split_pm (R' := region p (slabStride scNat) ⋆ R)
      hha hp_lt (sf_assoc_r hm); clear hm
    rw [← hpm0Def] at hm_f
    have hhit_z := slab_free_hit_zero (pm := pm0) hs256 (by rw [← hgd]; exact hlive_f)
    obtain ⟨nw0, hnw0⟩ : ∃ w, w = pm0.bm.get 0 ||| bmBitMaskVal slotNat 0 := ⟨_, rfl⟩
    obtain ⟨nw1, hnw1⟩ : ∃ w, w = pm0.bm.get 1 ||| bmBitMaskVal slotNat 1 := ⟨_, rfl⟩
    obtain ⟨nw2, hnw2⟩ : ∃ w, w = pm0.bm.get 2 ||| bmBitMaskVal slotNat 2 := ⟨_, rfl⟩
    obtain ⟨nw3, hnw3⟩ : ∃ w, w = pm0.bm.get 3 ||| bmBitMaskVal slotNat 3 := ⟨_, rfl⟩
    obtain ⟨bmNew, hbmNewDef⟩ : ∃ b, b = mkBm4 nw0 nw1 nw2 nw3 := ⟨_, rfl⟩
    have hbm_set : c0ArrToBm bmNew = bmSet (c0ArrToBm pm0.bm) slotNat := by
      rw [hbmNewDef, hnw0, hnw1, hnw2, hnw3]
      exact c0ArrToBm_set_mask _ _ _ _ hs256
    have hrem_toNat : (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop).toNat =
        bmPopcount (bmSet (c0ArrToBm pm0.bm) slotNat) := by
      rw [hnw0, hnw1, hnw2, hnw3]; exact slab_free_popcnt_set (pm := pm0) hs256
    have hup0 := ((hawf.1.2.1.1 pidx.toNat hp_lt).2.2.2 hsl).2.2.2
    rw [hsc_pm] at hup0
    have hup_new : ∀ s, slabCount scNat ≤ s → s < 256 →
        bmIsSet (bmSet (c0ArrToBm pm0.bm) slotNat) s = false := fun s hs1 hs2 => by
      rw [bmIsSet_bmSet_ne _ (by omega), ← bmTo256_getLsbD, ← hgd]; exact hup0 s hs1 hs2
    have hrem_le := (bmPopcount_upper_zero hcnt_le hup_new).1
    obtain ⟨hdr1, hhdr1Def⟩ : ∃ hd, hd = C0HeapHdr.set_live_bytes
      (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64))
      (st.hdr.live_bytes - BitVec.ofNat 64 (slabStride scNat)) := ⟨_, rfl⟩
    by_cases hfull_cnt :
        bmPopcount (bmSet (c0ArrToBm pm0.bm) slotNat) = slabCount scNat
    · have hfull_eq : nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop =
          BitVec.setWidth 64 (BitVec.ofNat 32 (slabCount scNat)) := by
        apply BitVec.eq_of_toNat_eq
        rw [hrem_toNat, hfull_cnt, bv32_setWidth64_toNat, hcnt_toNat]
      rw [hnw0, hnw1, hnw2, hnw3] at hfull_eq
      have hfull_bm : bmSet (c0ArrToBm pm0.bm) slotNat = bmInitLow (slabCount scNat) :=
        (bmPopcount_upper_zero hcnt_le hup_new).2.2 hfull_cnt
      have hfc_pos : 0 < (st.pages.getD pidx.toNat default).free_cnt.toNat := by
        apply (hawf.2.1 pidx.toNat hp_lt hsl).mpr; intro hz
        have hbm0 : c0ArrToBm pm0.bm = bmZero :=
          (bmTo256_eq_zero_iff pm0.bm).mp (by rw [← hgd]; exact hz)
        rw [hbm0, bmPopcount_bmSet_of_false _ hs256 (bmIsSet_bmZero _),
          bmPopcount_zero] at hfull_cnt
        have := slabCount_ge_2 hsc; omega
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m1 hm1
          rw [hFl_eq, ← hhdr1Def, hpm0Def] at hm1
          have ⟨hawf1, hlive1⟩ := allocWf_update_telemetry hawf
            (st.hdr.live_allocs - 1#64) (st.hdr.live_bytes - BitVec.ofNat 64 (slabStride scNat))
          rw [← hhdr1Def] at hawf1 hlive1
          obtain ⟨st1, hst1Def⟩ : ∃ s : HeapState, s = { st with hdr := hdr1 } := ⟨_, rfl⟩
          rw [← hst1Def] at hawf1 hlive1
          have hm1_st : (heapMem st1 ⋆ (region p (slabStride scNat) ⋆ R)) m1 := by
            have h1 := sf_unsplit_pm hm1
            have hpm_eq : (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
                (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
                (pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
                 pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                   (st.pages.drop (pidx.toNat + 1)))) =
                pageMetaArray st.metaAddr st.pages :=
              (pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt).symm
            rw [hpm_eq] at h1
            have hupd := heapMem_update_hdr hha
              (by rw [hhdr1Def]; exact ⟨rfl, rfl, rfl, rfl⟩) h1
            rwa [← hst1Def] at hupd
          have hgeom1 : SameGeom st st1 := by
            rw [hst1Def, hhdr1Def]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact c0_slab_free_reclaim_wp hUnlink hBuddyFree hawf hawf1 hlive1
            hp_np hp_lt hgd (by rw [hst1Def]) hgeom1
            hsc hvalid_lt hsl hsc_pm hsc_bv_toNat hfc_pos hlive_f hfull_bm hpeq_p hmul_pidx
            hm1_st hQ
    · have hrem_lt : bmPopcount (bmSet (c0ArrToBm pm0.bm) slotNat) < slabCount scNat := by omega
      have hfull_ne : nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop ≠
          BitVec.setWidth 64 (BitVec.ofNat 32 (slabCount scNat)) := fun heq => by
        have h1 := congrArg BitVec.toNat heq
        rw [hrem_toNat, bv32_setWidth64_toNat, hcnt_toNat] at h1; omega
      rw [hnw0, hnw1, hnw2, hnw3] at hfull_ne
      have hpm2_eq :
          ({ bm := (((pm0.bm.set 0 (pm0.bm.get 0 ||| bmBitMaskVal slotNat 0)).set 1
              (pm0.bm.get 1 ||| bmBitMaskVal slotNat 1)).set 2
              (pm0.bm.get 2 ||| bmBitMaskVal slotNat 2)).set 3
              (pm0.bm.get 3 ||| bmBitMaskVal slotNat 3),
             next_page := pm0.next_page, prev_page := pm0.prev_page,
             run_pages := pm0.run_pages, free_cnt := pm0.free_cnt,
             state := pm0.state, sc_or_ord := pm0.sc_or_ord } : C0PageMeta) =
          { pm0 with bm := bmNew } := by
        rw [hbmNewDef, hnw0, hnw1, hnw2, hnw3, c0Arr4_set_all]
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m2 hm2
          dsimp only at hm2
          rw [hFl_eq, ← hhdr1Def, hpm2_eq] at hm2
          exact c0_slab_free_partial_wp hPush hawf hha hp_lt hgd hsc hvalid_lt hsl hsc_pm
            hsc_bv_toNat hlive_f (by rwa [hgd])
            (by rw [hbmNewDef, hnw0, hnw1, hnw2, hnw3]) hhdr1Def
            (by dsimp only; rw [← hnw0, ← hnw1, ← hnw2, ← hnw3, hrem_toNat, ← hbm_set])
            hpeq_p hmul_pidx hm2 hQ

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_free`. -/
theorem c0_slab_free_wp (Γ : Env)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hCount : Γ.Has "c0_slab_count" c0SlabCountSpec)
    (hRecip : Γ.Has "c0_slab_recip" c0SlabRecipSpec)
    (hBitMask : Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec)
    (hUnlink : Γ.Has "c0_slab_unlink" c0SlabUnlinkSpec)
    (hBuddyFree : Γ.Has "c0_buddy_free" c0BuddyFreeSpec)
    (hPush : Γ.Has "c0_slab_push" c0SlabPushSpec) :
    ∀ (xs : Tup Val c0_slab_free.as) (m : Mem 64) (Q : Post c0_slab_free.rs) (X : XPost),
    c0SlabFreeSpec xs m Q X → Func.wp Γ c0_slab_free.body xs m Q X := by
  dsimp [c0_slab_free]
  rintro ⟨h, pidx, po, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, st, R, hawf, hp_np, hpo_lt, hsl, hmatch⟩
  dsimp only at hmatch
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hplen := layoutWf_pages_len hlay
  have hp_lt : pidx.toNat < st.pages.length := by omega
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  obtain ⟨scNat, hscDef⟩ :
      ∃ k, k = (st.pages.getD pidx.toNat default).sc_or_ord.toNat := ⟨_, rfl⟩
  have hsc : scNat < Spec.numClasses := hscDef ▸ ((hbm.1 pidx.toNat hp_lt).2.2.2 hsl).1
  have hlive_eq := liveAt_slab_page_eq hlay hp_np hpo_lt hsl hscDef.symm
  obtain ⟨p, hpDef⟩ : ∃ q, q = st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat := ⟨_, rfl⟩
  rw [← hpDef] at hmatch hlive_eq
  have hpo_and15 : (po &&& 15#32).toNat = po.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  by_cases hmod16 : po.toNat % 16 ≠ 0
  · have hnone : st.liveAt p = none := by
      rw [hlive_eq]
      have hal := slabStride_align16 scNat
      have hne_mod : ¬(po.toNat % slabStride scNat = 0) := fun h0 => by
        have hmul_eq' : po.toNat = slabStride scNat * (po.toNat / slabStride scNat) := by
          have := Nat.div_add_mod po.toNat (slabStride scNat); omega
        exact hmod16 (by rw [hmul_eq', Nat.mul_mod, hal, Nat.zero_mul, Nat.zero_mod])
      rw [ite_eq_right (fun hc => hne_mod hc.1)]
    rw [hnone] at hmatch; rcases hmatch with ⟨hm, hQ⟩
    have hand_ne : po &&& 15#32 ≠ 0#32 := fun hz =>
      hmod16 (by have := congrArg BitVec.toNat hz; rwa [hpo_and15] at this)
    unfold Func.wp c0_slab_free_body
    sym =>
      fsteps
      · tactic => decide
      · tactic => exact sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) hm
  · have hmod0 : po.toNat % 16 = 0 := by omega
    obtain ⟨slotNat, hslotDef⟩ :
        ∃ k, k = ((po.toNat >>> 4) * slabRecip scNat) >>> 16 := ⟨_, rfl⟩
    have hand_eq : po &&& 15#32 = 0#32 := BitVec.eq_of_toNat_eq (hpo_and15.trans hmod0)
    have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
      bv32_sw64_mul48 pidx
    have hsc_bv_toNat : (BitVec.setWidth 32 (st.pages[pidx.toNat]'hp_lt).sc_or_ord).toNat =
        scNat := by
      rw [BitVec.toNat_setWidth, ← hgd, ← hscDef,
        Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
    have hrec_eq : (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat = slotNat := by
      have hq : (po >>> 4).toNat = po.toNat >>> 4 := BitVec.toNat_ushiftRight po 4
      have hq_lt : po.toNat >>> 4 < 256 := by
        rw [Nat.shiftRight_eq_div_pow]; unfold Spec.pageSize at hpo_lt; omega
      have hr_le := slabRecip_le_65536 scNat
      have hr_toNat : (BitVec.ofNat 32 (slabRecip scNat)).toNat = slabRecip scNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hmul_lt : (po.toNat >>> 4) * slabRecip scNat < 2 ^ 32 := by
        have := Nat.mul_le_mul (show po.toNat >>> 4 ≤ 255 by omega) hr_le; omega
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hq, hr_toNat, Nat.mod_eq_of_lt hmul_lt,
        ← hslotDef]
    have hcnt_toNat : (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat := by
      have := slabCount_le_256 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hstr_toNat : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
      have := slabStride_le_2048 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hvalid : slotNat < slabCount scNat ∧ slotNat * slabStride scNat = po.toNat
    · have hiff := (slabRecip_slot_iff hsc hpo_lt).mp
        ⟨hmod0, hslotDef ▸ hvalid.1, hslotDef ▸ hvalid.2⟩
      have hs_div : po.toNat / slabStride scNat = slotNat := by
        have := Nat.mul_div_cancel slotNat (slabStride_pos scNat); rwa [hvalid.2] at this
      have hlive_slot_eq : st.liveAt p =
          if (st.pages.getD pidx.toNat default).isSlotFree slotNat then none
          else some (slabStride scNat) := by
        rw [hlive_eq, hs_div]
        cases hc : (st.pages.getD pidx.toNat default).isSlotFree slotNat
        · rw [ite_eq_left ⟨hiff.1, hvalid.1, by simp⟩]; rfl
        · rw [ite_eq_right (by simp)]; rfl
      have hmul_bv :
          BitVec.setWidth 64 (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
            BitVec.ofNat 64 (slabStride scNat) = BitVec.setWidth 64 po := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hrec_eq, hstr_toNat,
          hvalid.2, Nat.mod_eq_of_lt (by have := po.isLt; omega)]
      have hpeq_p : st.pageAddr pidx.toNat + BitVec.ofNat 64 (slotNat * slabStride scNat) = p := by
        rw [hpDef, hvalid.2]
      have hm_hdr : ∃ R_all, (heapMem st ⋆ R_all) m := by
        cases hlp : st.liveAt p
        · rw [hlp] at hmatch; exact ⟨_, hmatch.1⟩
        · rw [hlp] at hmatch; exact ⟨_, sf_assoc_r hmatch.1⟩
      rcases hm_hdr with ⟨R_all, hm_all⟩
      obtain ⟨Fl0, hFl0_eq, hm_f0⟩ := sf_split_pm hha hp_lt hm_all; clear hm_all hFl0_eq
      unfold Func.wp c0_slab_free_body
      sym =>
        fsteps_nogrp
        ftactic =>
          clear hm_f0 Fl0 R_all
          apply wp_call_of_spec; apply hStride; dsimp only [vals, Arg.val, c0SlabStrideSpec]
          rw [hsc_bv_toNat]
          apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0SlabCountSpec]
          rw [hsc_bv_toNat]
          apply wp_call_of_spec; apply hRecip; dsimp only [vals, Arg.val, c0SlabRecipSpec]
          rw [hsc_bv_toNat]
          have hnot_ge_bv :
              ¬ (BitVec.ofNat 32 (slabCount scNat)).ule
                (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) = true := by
            rw [BitVec.ule, hcnt_toNat, hrec_eq]; simp [Nat.not_le.mpr hvalid.1]
          sym =>
            fsteps_nogrp
            ftactic =>
              exact c0_slab_free_masks_wp hBitMask hUnlink hBuddyFree hPush hawf
                hp_np hp_lt hha hsl hscDef.symm hsc hvalid.1 hrec_eq hsc_bv_toNat hcnt_toNat
                hmul_pidx hpeq_p hmatch hlive_slot_eq
    · have hnone : st.liveAt p = none := by
        rw [hlive_eq]
        have hnot := mt (slabRecip_slot_iff hsc hpo_lt).mpr
          (fun hc => hvalid ⟨hslotDef.symm ▸ hc.2.1, hslotDef.symm ▸ hc.2.2⟩)
        rw [ite_eq_right (fun hc => hnot ⟨hc.1, hc.2.1⟩)]
      rw [hnone] at hmatch; rcases hmatch with ⟨hm, hQ⟩
      obtain ⟨Fl, hFl_eq, hm_f⟩ := sf_split_pm hha hp_lt hm; clear hm
      unfold Func.wp c0_slab_free_body
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hStride; dsimp only [vals, Arg.val, c0SlabStrideSpec]
          rw [hsc_bv_toNat]
          apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0SlabCountSpec]
          rw [hsc_bv_toNat]
          apply wp_call_of_spec; apply hRecip; dsimp only [vals, Arg.val, c0SlabRecipSpec]
          rw [hsc_bv_toNat]
          sym =>
            fsteps_nogrp
            · ftactic => decide
            · ftactic =>
                rw [hFl_eq] at hm_f
                exact sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) (sf_restore_heapMem hha hp_lt hm_f)
            · ftactic => decide
            · ftactic =>
                rw [hFl_eq] at hm_f
                exact sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) (sf_restore_heapMem hha hp_lt hm_f)
            · ftactic =>
                rename_i hc_lt
                exfalso; apply hvalid
                change ¬(slabCount scNat % 2 ^ 32 ≤
                  (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat) at hc_lt
                rw [hrec_eq] at hc_lt
                have hcnt_le := slabCount_le_256 scNat
                have hlt_s : slotNat < slabCount scNat := by omega
                refine ⟨hlt_s, ?_⟩
                have h1 := congrArg BitVec.toNat hc
                change (BitVec.setWidth 64
                    (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
                    BitVec.ofNat 64 (slabStride scNat)).toNat =
                  (BitVec.setWidth 64 po).toNat at h1
                rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
                  hrec_eq, hstr_toNat] at h1
                have hlt64 : slotNat * slabStride scNat < 2 ^ 64 := by
                  have hmul := Nat.mul_le_mul (show slotNat ≤ 256 by omega)
                    (slabStride_le_2048 scNat)
                  omega
                rwa [Nat.mod_eq_of_lt hlt64] at h1

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
