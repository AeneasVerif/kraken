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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.C0Step
import Kraken.Separation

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

namespace LeanQbe.T.Std.Alloc.Proofs.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv32_sw64_mul48_sf (x : BitVec 32) :
    BitVec.setWidth 64 x * 48#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  rw [show (48 : Nat) % 2 ^ 64 = 48 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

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

/-- Helper: telemetry decrement preserves `AllocWf`, `liveAt`, and page metadata. -/
private theorem slab_free_dec_telemetry {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hawf : AllocWf st h poolBase poolCap) (stride : BitVec 64) :
    let hdr' := C0HeapHdr.set_live_bytes
      (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64)) (st.hdr.live_bytes - stride)
    let st' : HeapState := { st with hdr := hdr' }
    AllocWf st' h poolBase poolCap ∧ st'.liveAt = st.liveAt := by
  dsimp only
  let hdr' := C0HeapHdr.set_live_bytes
    (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64)) (st.hdr.live_bytes - stride)
  let st' : HeapState := { st with hdr := hdr' }
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hawf.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      hawf.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hawf.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨⟨⟨hlay', hawf.1.2.1, hawf.1.2.2.1, hawf.1.2.2.2.1, hawf.1.2.2.2.2⟩,
    hawf.2.1, hawf.2.2⟩, rfl⟩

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
  have hplen2 : st2.pages.length = st2.numPages := hlay2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let pmInt : C0PageMeta :=
    { st2.pages[pidx]'hp_lt with
      bm := mkBm4 0#64 0#64 0#64 0#64, run_pages := 0#32, free_cnt := 0#16,
      state := pageInterior, sc_or_ord := 0#8 }
  let pages3 := st2.pages.set pidx pmInt
  let st3 : HeapState := { st2 with pages := pages3 }
  have hlay3 : st3.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ List.length_set
      hlay2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlay2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ⟨hbw3, hunc3⟩ := pagesBlockWf_clear_slab hbm2.1 hp_lt pmInt hsl2 rfl
  have hp_not_bl : ∀ k : Fin 24, pidx ∉ st2.buddyLists k := fun k hm => by
    have hf := ((hbm2.2.1 k).2.2.2 pidx).mp hm |>.2.1; rw [hsl2] at hf; nomatch hf
  have hp_not_sl : ∀ c : Fin 23, pidx ∉ st2.slabLists c := fun c hm => by
    have hpos := ((hbm2.2.2.2.1 c).2.2.2 pidx).mp hm |>.2.2.2; rw [hfc2] at hpos; simp at hpos
  have hbm3 : st3.BuddyMetaWf := by
    refine ⟨hbw3, ?_, hbm2.2.2.1, ?_, hbm2.2.2.2.2⟩
    · intro k
      refine ⟨PageDll.set_of_not_mem (hbm2.2.1 k).1 (hp_not_bl k) pmInt,
        (hbm2.2.1 k).2.1, (hbm2.2.1 k).2.2.1, fun i => ?_⟩
      simp only [st3, pages3, List.length_set]
      constructor
      · intro hi; have hne : i ≠ pidx := fun heq => hp_not_bl k (heq ▸ hi)
        rw [getD_set_ne_pm st2.pages hne pmInt]; exact ((hbm2.2.1 k).2.2.2 i).mp hi
      · rintro ⟨hilt, hfr, hko⟩
        have hne : i ≠ pidx := fun heq => by
          subst heq; rw [getD_set_self_pm st2.pages hp_lt pmInt] at hfr; nomatch hfr
        rw [getD_set_ne_pm st2.pages hne pmInt] at hfr hko
        exact ((hbm2.2.1 k).2.2.2 i).mpr ⟨hilt, hfr, hko⟩
    · intro c
      refine ⟨PageDll.set_of_not_mem (hbm2.2.2.2.1 c).1 (hp_not_sl c) pmInt,
        (hbm2.2.2.2.1 c).2.1, (hbm2.2.2.2.1 c).2.2.1, fun i => ?_⟩
      simp only [st3, pages3, List.length_set]
      constructor
      · intro hi; have hne : i ≠ pidx := fun heq => hp_not_sl c (heq ▸ hi)
        rw [getD_set_ne_pm st2.pages hne pmInt]; exact ((hbm2.2.2.2.1 c).2.2.2 i).mp hi
      · rintro ⟨hilt, hisl, hisc, hifc⟩
        have hne : i ≠ pidx := fun heq => by
          subst heq; rw [getD_set_self_pm st2.pages hp_lt pmInt] at hisl; nomatch hisl
        rw [getD_set_ne_pm st2.pages hne pmInt] at hisl hisc hifc
        exact ((hbm2.2.2.2.1 c).2.2.2 i).mpr ⟨hilt, hisl, hisc, hifc⟩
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
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
    layoutWf_of_sameGeom hlay ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ List.length_set
      hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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

/-- Helper: reconstruct `heapMem { st with hdr := hdr' }` after telemetry update. -/
private theorem heapMem_update_hdr_sf {st : HeapState} {h : BitVec 64} {hdr' : C0HeapHdr}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hha : h = st.hdrAddr)
    (hgeom : hdr'.meta_ptr = st.hdr.meta_ptr ∧ hdr'.data_base = st.hdr.data_base ∧
      hdr'.data_end = st.hdr.data_end ∧ hdr'.num_pages = st.hdr.num_pages)
    (hm : (bytes h hdr'.toBytes ⋆
      (region st.poolBase st.prefixPad ⋆
       array (t := i32) (h + 80#64) st.buddyHeads ⋆
       array (t := i32) (h + 176#64) st.slabHeads ⋆
       cell (t := i32) (h + 268#64) st.flags ⋆
       pageMetaArray st.metaAddr st.pages ⋆
       dataPagesMem st.dataBase st.pages st.pages.length ⋆
       region st.dataEnd st.tailSlack ⋆ P)) m) :
    (heapMem { st with hdr := hdr' } ⋆ P) m := by
  let st' : HeapState := { st with hdr := hdr' }
  have hha' : st'.hdrAddr = h := hha.symm
  have hpp' : st'.prefixPad = st.prefixPad := rfl
  have hma' : st'.metaAddr = st.metaAddr := hgeom.1
  have hdb' : st'.dataBase = st.dataBase := hgeom.2.1
  have hde' : st'.dataEnd = st.dataEnd := hgeom.2.2.1
  have hts' : st'.tailSlack = st.tailSlack := by
    unfold HeapState.tailSlack HeapState.numPages; dsimp only [st']; rw [hpp', hgeom.2.2.2]
  change (heapMem st' ⋆ P) m
  unfold heapMem
  rw [hha', hpp', hma', hdb', hde', hts']
  dsimp only [st']; framecalc using hm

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
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
      have hp_sl_st : (st.pages.getD i default).state = pageSlab ∧
          (st.pages.getD i default).sc_or_ord.toNat = sc4 := by
        have ⟨_, _, hlo_s, hhi_s, _, _, _, hidx_s, hpo_s⟩ :=
          layoutWf_slabSlot_toNat hlay (pidx := i) (by omega) hsc4 hs0_lt
        unfold HeapState.liveAt at hl_0
        rw [ite_eq_left ⟨hlo_s, hhi_s⟩] at hl_0; dsimp only at hl_0
        rw [hidx_s, hpo_s, List.getElem?_eq_getElem hhi2, ← getD_eq_getElem_pm st.pages hhi2]
          at hl_0
        dsimp only at hl_0
        by_cases hlg_i : (st.pages.getD i default).state = pageLarge ∧ s0 * slabStride sc4 = 0
        · rw [ite_eq_left hlg_i] at hl_0
          have heq := Option.some.inj hl_0
          have hrp := ((hbm.1 i hhi2).2.2.1 hlg_i.1).1
          have := slabStride_le_2048 sc4; unfold Spec.pageSize at heq; omega
        · rw [ite_eq_right hlg_i] at hl_0
          by_cases hsl_i : (st.pages.getD i default).state = pageSlab
          · rw [ite_eq_left hsl_i] at hl_0
            split at hl_0
            · have heq := Option.some.inj hl_0
              exact ⟨hsl_i, slabStride_inj ((hbm.1 i hhi2).2.2.2 hsl_i).1 hsc4 heq⟩
            · nomatch hl_0
          · rw [ite_eq_right hsl_i] at hl_0; nomatch hl_0
      exact ⟨m1.trans hp_sl_st.1, by rw [m2]; exact hp_sl_st.2⟩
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
  have hldy4 : LargeDyadicWf st4.pages := by
    intro i hi hlg4
    have hlb4 := (hbm4.1 i hi).2.2.1 hlg4
    have hpa4 : st4.pageAddr i = st.pageAddr i := by unfold HeapState.pageAddr; rw [hdb4]
    have hlive4_i : st4.liveAt (st4.pageAddr i) =
        some ((st4.pages.getD i default).run_pages.toNat * Spec.pageSize) := by
      have hpa := layoutWf_pageAddr_toNat hlay4 (by omega : i ≤ st4.numPages)
      have hde4 := layoutWf_dataEnd_toNat hlay4
      unfold HeapState.liveAt
      rw [ite_eq_left (by rw [hpa, hde4]; unfold Spec.pageSize; omega)]; dsimp only
      have hoff : (st4.pageAddr i).toNat - st4.dataBase.toNat = i * 4096 := by
        rw [hpa]; unfold Spec.pageSize; omega
      have hidx_eq : ((st4.pageAddr i).toNat - st4.dataBase.toNat) >>> pageShift = i := by
        rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
      have hpo_eq' : ((st4.pageAddr i).toNat - st4.dataBase.toNat) &&& pageMask = 0 := by
        rw [hoff]; unfold pageMask
        have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [hidx_eq, hpo_eq', List.getElem?_eq_getElem hi, ← getD_eq_getElem_pm st4.pages hi]
      dsimp only; rw [ite_eq_left ⟨hlg4, rfl⟩]
    rw [hlive4_eq] at hlive4_i
    have hne_p : st4.pageAddr i ≠ p := fun heq => by
      rw [heq, AllocMap.erase_self] at hlive4_i; nomatch hlive4_i
    rw [AllocMap.erase_ne _ hne_p, hpa4] at hlive4_i
    have hpa := layoutWf_pageAddr_toNat hlay (by omega : i ≤ st.numPages)
    have hde0 := layoutWf_dataEnd_toNat hlay
    unfold HeapState.liveAt at hlive4_i
    rw [ite_eq_left (by rw [hpa, hde0]; unfold Spec.pageSize; omega)] at hlive4_i
    dsimp only at hlive4_i
    have hoff : (st.pageAddr i).toNat - st.dataBase.toNat = i * 4096 := by
      rw [hpa]; unfold Spec.pageSize; omega
    have hidx_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) >>> pageShift = i := by
      rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
    have hpo_eq' : ((st.pageAddr i).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
      rw [hoff]; unfold pageMask
      have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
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
      · rw [ite_eq_left hsl0] at hlive4_i
        split at hlive4_i
        · have heq := Option.some.inj hlive4_i
          have := slabStride_le_2048 (st.pages.getD i default).sc_or_ord.toNat
          have := hlb4.1; unfold Spec.pageSize at heq; omega
        · nomatch hlive4_i
      · rw [ite_eq_right hsl0] at hlive4_i; nomatch hlive4_i
  exact ⟨hwf4, hsfb4, hldy4⟩

/-- Pure post-state lemma for sub-branch B2 (`rem < cnt ∧ old_fc != 0`, setting `free_cnt`). -/
private theorem slab_free_partial_set_fc {h poolBase : BitVec 64} {poolCap pidx scNat : Nat}
    {st2 : HeapState} {pm0 pm2 : C0PageMeta} {bmNew : C0Arr (BitVec 64) 4} {newFc : BitVec 16}
    (hlay2 : st2.LayoutWf h poolBase poolCap) (hbm2 : st2.BuddyMetaWf)
    (hcov2 : AllPagesCovered st2.pages) (hnob2 : NoFreeBuddies st2.pages)
    (hfp2 : st2.hdr.free_pages.toNat = freePagesCount st2.pages)
    (hsfb2_o : ∀ j, j < st2.pages.length → j ≠ pidx → (st2.pages.getD j default).state = pageSlab →
      (0 < (st2.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st2.pages.getD j default).bm ≠ 0#256))
    (hldy2 : LargeDyadicWf st2.pages)
    (hp_lt2 : pidx < st2.pages.length)
    (hgd2 : st2.pages.getD pidx default = pm2)
    (hpm2_eq : pm2 = { pm0 with bm := bmNew })
    (hsl : pm0.state = pageSlab) (hsc_pm : pm0.sc_or_ord.toNat = scNat)
    (hfc_pos : 0 < pm0.free_cnt.toNat)
    (hfc_toNat : newFc.toNat = bmPopcount (c0ArrToBm bmNew))
    (hpop_pos : 0 < bmPopcount (c0ArrToBm bmNew))
    (hpop_lt : bmPopcount (c0ArrToBm bmNew) < slabCount scNat)
    (hbm_ne0 : bmTo256 bmNew ≠ 0#256) :
    let pm3 : C0PageMeta := { pm2 with free_cnt := newFc }
    let pages3 := st2.pages.set pidx pm3
    let st3 : HeapState := { st2 with pages := pages3 }
    AllocWf st3 h poolBase poolCap ∧
    st3.liveAt = st2.liveAt ∧
    dataPagesMem st2.dataBase pages3 st2.pages.length =
      dataPagesMem st2.dataBase st2.pages st2.pages.length := by
  dsimp only
  let pm3 : C0PageMeta := { pm2 with free_cnt := newFc }
  let pages3 := st2.pages.set pidx pm3
  let st3 : HeapState := { st2 with pages := pages3 }
  have hsl2 : pm2.state = pageSlab := by rw [hpm2_eq]; exact hsl
  have hsc2 : pm2.sc_or_ord.toNat = scNat := by rw [hpm2_eq]; exact hsc_pm
  have hfc2 : 0 < pm2.free_cnt.toNat := by rw [hpm2_eq]; exact hfc_pos
  have hswf3 : SlabPageWf pm3 := by
    have h0 := (hbm2.1 pidx hp_lt2).2.2.2 (by rw [hgd2]; exact hsl2)
    rw [hgd2] at h0
    refine ⟨h0.1, by dsimp only [pm3]; rw [hsc2, hfc_toNat]; exact hpop_lt, h0.2.2.1, h0.2.2.2⟩
  have ⟨hbw3, hcov3_i, hnob3_i, hfp3⟩ := pagesBlockWf_set_slab_from_unit hbm2.1 hp_lt2 pm3
    (Or.inl (by rw [hgd2]; exact hsl2)) (by dsimp only [pm3]; exact hsl2) hswf3
  have hlay3 : st3.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ List.length_set
      hlay2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlay2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hbm3 : st3.BuddyMetaWf := by
    refine ⟨hbw3, ?_, hbm2.2.2.1, ?_, hbm2.2.2.2.2⟩
    · intro k
      refine ⟨PageDll.set_nonlink (hbm2.2.1 k).1 (by rw [hgd2]) (by rw [hgd2]),
        (hbm2.2.1 k).2.1, (hbm2.2.1 k).2.2.1, fun i => ?_⟩
      simp only [st3, pages3, List.length_set]
      by_cases hi : i = pidx
      · subst hi; rw [getD_set_self_pm st2.pages hp_lt2 pm3]
        have h1 := (hbm2.2.1 k).2.2.2 i; rw [hgd2] at h1; exact h1
      · rw [getD_set_ne_pm st2.pages hi pm3]; exact (hbm2.2.1 k).2.2.2 i
    · intro c
      refine ⟨PageDll.set_nonlink (hbm2.2.2.2.1 c).1 (by rw [hgd2]) (by rw [hgd2]),
        (hbm2.2.2.2.1 c).2.1, (hbm2.2.2.2.1 c).2.2.1, fun i => ?_⟩
      simp only [st3, pages3, List.length_set]
      by_cases hi : i = pidx
      · subst hi; rw [getD_set_self_pm st2.pages hp_lt2 pm3]
        have h1 := (hbm2.2.2.2.1 c).2.2.2 i; rw [hgd2] at h1
        have hpos_iff : 0 < pm3.free_cnt.toNat ↔ 0 < pm2.free_cnt.toNat := by
          dsimp only [pm3]; rw [hfc_toNat]; exact ⟨fun _ => hfc2, fun _ => hpop_pos⟩
        simpa [pm3, hpos_iff] using h1
      · rw [getD_set_ne_pm st2.pages hi pm3]; exact (hbm2.2.2.2.1 c).2.2.2 i
  have hsfb3 : SlabFreeBitWf pages3 := by
    intro j hj hslj; rw [List.length_set] at hj
    by_cases hjp : j = pidx
    · subst hjp; rw [getD_set_self_pm st2.pages hp_lt2 pm3]
      dsimp only [pm3]; rw [hfc_toNat, hpm2_eq]; exact ⟨fun _ => hbm_ne0, fun _ => hpop_pos⟩
    · rw [getD_set_ne_pm st2.pages hjp pm3] at hslj ⊢; exact hsfb2_o j hj hjp hslj
  have hldy3 : LargeDyadicWf pages3 := by
    intro j hj hlgj; rw [List.length_set] at hj
    have hjp : j ≠ pidx := fun heq => by
      subst heq; rw [getD_set_self_pm st2.pages hp_lt2 pm3] at hlgj
      dsimp only [pm3] at hlgj; rw [hsl2] at hlgj; nomatch hlgj
    rw [getD_set_ne_pm st2.pages hjp pm3] at hlgj ⊢; exact hldy2 j hj hlgj
  have hlive3 : st3.liveAt = st2.liveAt :=
    liveAt_congr rfl rfl List.length_set (fun j _ => by
      by_cases hjp : j = pidx
      · subst hjp; rw [getD_set_self_pm st2.pages hp_lt2 pm3, hgd2]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [getD_set_ne_pm st2.pages hjp pm3]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hdata3 : dataPagesMem st2.dataBase pages3 st2.pages.length =
      dataPagesMem st2.dataBase st2.pages st2.pages.length :=
    dataPagesMem_set_same_pageMem st2.dataBase st2.pages pm3
      (by rw [hgd2]; unfold pageMem; rfl) _
  exact ⟨⟨⟨hlay3, hbm3, hcov3_i hcov2, hnob3_i hnob2, by rw [hfp3]; exact hfp2⟩, hsfb3, hldy3⟩,
    hlive3, hdata3⟩

/-- Double-free path of `c0_slab_free`: aligned valid slot already free (`isSlotFree = true`). -/
private theorem c0_slab_free_double_wp (Γ : Env)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hCount : Γ.Has "c0_slab_count" c0SlabCountSpec)
    (hRecip : Γ.Has "c0_slab_recip" c0SlabRecipSpec)
    (hBitMask : Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec)
    {h poolBase : BitVec 64} {pidx po : BitVec 32} {poolCap : Nat} {st : HeapState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post c0_slab_free.rs} {X : XPost}
    (hawf : AllocWf st h poolBase poolCap)
    (hp_np : pidx.toNat < st.numPages) (hpo_lt : po.toNat < Spec.pageSize)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hmod0 : po.toNat % 16 = 0)
    (hvalid : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
      slotNat < slabCount scNat ∧ slotNat * slabStride scNat = po.toNat)
    (hfree : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
      (st.pages.getD pidx.toNat default).isSlotFree slotNat = true)
    (hm : (heapMem st ⋆ R) m)
    (hQ : ∀ err m', err ≠ freeOk →
      (AllocHeapInv h poolBase poolCap st.liveAt ⋆ R) m' → Q (err, ()) m') :
    Func.wp Γ c0_slab_free.body (h, pidx, po, ()) m Q X := by
  dsimp only at hvalid hfree
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_lt : pidx.toNat < st.pages.length := by omega
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
  have hsc : scNat < Spec.numClasses := ((hbm.1 pidx.toNat hp_lt).2.2.2 hsl).1
  have hcnt_le := slabCount_le_256 scNat
  have hpo_and15 : (po &&& 15#32).toNat = po.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hand_eq : po &&& 15#32 = 0#32 := BitVec.eq_of_toNat_eq (hpo_and15.trans hmod0)
  have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
    bv32_sw64_mul48_sf pidx
  have hsc_bv_toNat :
      (BitVec.setWidth 32 (st.pages[pidx.toNat]'hp_lt).sc_or_ord).toNat = scNat := by
    rw [BitVec.toNat_setWidth, ← hgd, Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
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
  let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
  have hvalid_lt : slotNat < slabCount scNat := hvalid.1
  have hs256 : slotNat < 256 := by omega
  have hcnt_toNat : (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstr_toNat : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
    have := slabStride_le_2048 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold heapMem at hm
  rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
  unfold pageMetaCell at hm
  have hm_f :
      (bytes h st.hdr.toBytes ⋆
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
        region st.dataEnd st.tailSlack ⋆ R)) m := by
    unfold HeapState.metaAddr at hm ⊢; framecalc using hm
  clear hm
  have hhit_ne :
      (((st.pages[pidx.toNat]'hp_lt).bm.get 0 &&& bmBitMaskVal slotNat 0) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 1 &&& bmBitMaskVal slotNat 1) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 2 &&& bmBitMaskVal slotNat 2) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 3 &&& bmBitMaskVal slotNat 3)) ≠ 0#64 := by
    refine (bmBitMaskVal_hit_iff _ _ _ _ hs256).mpr ?_
    have hf' : (bmTo256 (st.pages[pidx.toNat]'hp_lt).bm).getLsbD slotNat = true := by
      rw [← hgd]; exact hfree
    rwa [bmTo256_getLsbD] at hf'
  have hmul_eq : BitVec.setWidth 64 (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
      BitVec.ofNat 64 (slabStride scNat) = BitVec.setWidth 64 po := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hrec_eq, hstr_toNat,
      hvalid.2, Nat.mod_eq_of_lt (by have := po.isLt; omega)]
  dsimp [c0_slab_free]; unfold Func.wp c0_slab_free_body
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
        ftactic =>
          have hslot_lt256 :
              ((po >>> (OfNat.ofNat 4 : Nat) * BitVec.ofNat 32 (slabRecip scNat)) >>>
                (OfNat.ofNat 16 : Nat)).toNat < 256 := by
            change (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat < 256
            rw [hrec_eq]; exact hs256
          have hslot_eq_nat :
              ((po >>> (OfNat.ofNat 4 : Nat) * BitVec.ofNat 32 (slabRecip scNat)) >>>
                (OfNat.ofNat 16 : Nat)).toNat = slotNat := hrec_eq
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          dsimp only
          rw [hslot_eq_nat, show (0 : BitVec 32).toNat = 0 from rfl,
            show (1 : BitVec 32).toNat = 1 from rfl,
            show (2 : BitVec 32).toNat = 2 from rfl,
            show (3 : BitVec 32).toNat = 3 from rfl]
          sym =>
            fsteps
            · tactic => decide
            · tactic =>
                refine sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) ?_
                unfold heapMem; rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages
                  pidx.toNat hp_lt]
                unfold pageMetaCell; unfold HeapState.metaAddr at hm_f ⊢; framecalc using hm_f

/-- Live-slot reclaim path of `c0_slab_free` (`rem == cnt`): unlinks slab page, clears to
`pageInterior`, and returns it via `c0_buddy_free(h, pidx, 0)`. -/
private theorem c0_slab_free_live_reclaim_wp (Γ : Env)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hCount : Γ.Has "c0_slab_count" c0SlabCountSpec)
    (hRecip : Γ.Has "c0_slab_recip" c0SlabRecipSpec)
    (hBitMask : Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec)
    (hUnlink : Γ.Has "c0_slab_unlink" c0SlabUnlinkSpec)
    (hBuddyFree : Γ.Has "c0_buddy_free" c0BuddyFreeSpec)
    {h poolBase : BitVec 64} {pidx po : BitVec 32} {poolCap : Nat} {st : HeapState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post c0_slab_free.rs} {X : XPost}
    (hawf : AllocWf st h poolBase poolCap)
    (hp_np : pidx.toNat < st.numPages) (hpo_lt : po.toNat < Spec.pageSize)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hmod0 : po.toNat % 16 = 0)
    (hvalid : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
      slotNat < slabCount scNat ∧ slotNat * slabStride scNat = po.toNat)
    (hlive_f : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
      (st.pages.getD pidx.toNat default).isSlotFree slotNat = false)
    (hfull_cnt : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
      bmPopcount (bmSet (c0ArrToBm (st.pages.getD pidx.toNat default).bm) slotNat) =
        slabCount scNat)
    (hm : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat
      (heapMem st ⋆ region p (slabStride scNat) ⋆ R) m)
    (hQ : let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat
      ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p) ⋆ R) m' → Q (freeOk, ()) m') :
    Func.wp Γ c0_slab_free.body (h, pidx, po, ()) m Q X := by
  dsimp only at hvalid hlive_f hfull_cnt hm hQ
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_lt : pidx.toNat < st.pages.length := by omega
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
  have hsc : scNat < Spec.numClasses := ((hbm.1 pidx.toNat hp_lt).2.2.2 hsl).1
  have hup0 := ((hbm.1 pidx.toNat hp_lt).2.2.2 hsl).2.2.2
  have hcnt2 := slabCount_ge_2 hsc
  have hcnt_le := slabCount_le_256 scNat
  let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat
  have hpo_and15 : (po &&& 15#32).toNat = po.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hand_eq : po &&& 15#32 = 0#32 := BitVec.eq_of_toNat_eq (hpo_and15.trans hmod0)
  have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
    bv32_sw64_mul48_sf pidx
  have hsc_bv_toNat :
      (BitVec.setWidth 32 (st.pages[pidx.toNat]'hp_lt).sc_or_ord).toNat = scNat := by
    rw [BitVec.toNat_setWidth, ← hgd, Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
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
  let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
  have hvalid_lt : slotNat < slabCount scNat := hvalid.1
  have hs256 : slotNat < 256 := by omega
  have hpo_eq : po.toNat = slotNat * slabStride scNat := hvalid.2.symm
  have hcnt_toNat : (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstr_toNat : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
    have := slabStride_le_2048 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold heapMem at hm
  rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
  unfold pageMetaCell at hm
  have hm_f :
      (bytes h st.hdr.toBytes ⋆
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
        region st.dataEnd st.tailSlack ⋆
        region p (slabStride scNat) ⋆ R)) m := by
    unfold HeapState.metaAddr at hm ⊢; framecalc using hm
  clear hm
  generalize hFl_eq :
    (region st.poolBase st.prefixPad ⋆
     array (t := i32) (h + 80#64) st.buddyHeads ⋆
     array (t := i32) (h + 176#64) st.slabHeads ⋆
     cell (t := i32) (h + 268#64) st.flags ⋆
     pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
     pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
       (st.pages.drop (pidx.toNat + 1)) ⋆
     dataPagesMem st.dataBase st.pages st.pages.length ⋆
     region st.dataEnd st.tailSlack ⋆
     region p (slabStride scNat) ⋆ R) = Fl at hm_f
  have hhit_z :
      (((st.pages[pidx.toNat]'hp_lt).bm.get 0 &&& bmBitMaskVal slotNat 0) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 1 &&& bmBitMaskVal slotNat 1) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 2 &&& bmBitMaskVal slotNat 2) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 3 &&& bmBitMaskVal slotNat 3)) = 0#64 := by
    exact Classical.byContradiction fun hne => by
      have ht := (bmBitMaskVal_hit_iff _ _ _ _ hs256).mp hne
      have hf' : bmIsSet (c0ArrToBm (st.pages[pidx.toNat]'hp_lt).bm) slotNat = false := by
        rw [← bmTo256_getLsbD, ← hgd]; exact hlive_f
      change bmIsSet (c0ArrToBm (st.pages[pidx.toNat]'hp_lt).bm) slotNat = true at ht
      rw [hf'] at ht; cases ht
  have hmul_eq : BitVec.setWidth 64 (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
      BitVec.ofNat 64 (slabStride scNat) = BitVec.setWidth 64 po := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hrec_eq, hstr_toNat,
      hvalid.2, Nat.mod_eq_of_lt (by have := po.isLt; omega)]
  let pm0 := st.pages[pidx.toNat]'hp_lt
  let nw0 := pm0.bm.get 0 ||| bmBitMaskVal slotNat 0
  let nw1 := pm0.bm.get 1 ||| bmBitMaskVal slotNat 1
  let nw2 := pm0.bm.get 2 ||| bmBitMaskVal slotNat 2
  let nw3 := pm0.bm.get 3 ||| bmBitMaskVal slotNat 3
  let bmNew := mkBm4 nw0 nw1 nw2 nw3
  have hbm_set : c0ArrToBm bmNew = bmSet (c0ArrToBm pm0.bm) slotNat :=
    c0ArrToBm_set_mask (pm0.bm.get 0) (pm0.bm.get 1) (pm0.bm.get 2) (pm0.bm.get 3) hs256
  have hrem_toNat : (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop).toNat =
      bmPopcount (bmSet (c0ArrToBm pm0.bm) slotNat) := by
    have h0 := popcnt64_le_64 nw0; have h1 := popcnt64_le_64 nw1
    have h2 := popcnt64_le_64 nw2; have h3 := popcnt64_le_64 nw3
    unfold popcnt64 at h0 h1 h2 h3
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← hbm_set]; rfl
  have hpop_eq : bmPopcount (bmSet (c0ArrToBm pm0.bm) slotNat) = slabCount scNat := by
    dsimp only [pm0]; rw [← hgd]; exact hfull_cnt
  have hfull_eq : nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop =
      BitVec.setWidth 64 (BitVec.ofNat 32 (slabCount scNat)) := by
    apply BitVec.eq_of_toNat_eq; rw [hrem_toNat, hpop_eq, bv32_setWidth64_toNat, hcnt_toNat]
  have hup_new : ∀ s, slabCount scNat ≤ s → s < 256 →
      bmIsSet (bmSet (c0ArrToBm pm0.bm) slotNat) s = false := fun s hs1 hs2 => by
    rw [bmIsSet_bmSet_ne _ (by omega), ← bmTo256_getLsbD]
    dsimp only [pm0]; rw [← hgd]; exact hup0 s hs1 hs2
  have hfull_bm : bmSet (c0ArrToBm pm0.bm) slotNat = bmInitLow (slabCount scNat) :=
    (bmPopcount_upper_zero hcnt_le hup_new).2.2 hpop_eq
  have hfc_pos : 0 < (st.pages.getD pidx.toNat default).free_cnt.toNat := by
    apply (hawf.2.1 pidx.toNat hp_lt hsl).mpr
    intro hz
    have hbm0 : c0ArrToBm pm0.bm = bmZero :=
      (bmTo256_eq_zero_iff pm0.bm).mp (by dsimp only [pm0]; rw [← hgd]; exact hz)
    rw [hbm0, bmPopcount_bmSet_of_false _ hs256 (bmIsSet_bmZero _), bmPopcount_zero] at hpop_eq
    omega
  dsimp [c0_slab_free]; unfold Func.wp c0_slab_free_body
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
        ftactic =>
          have hslot_lt256 :
              ((po >>> (OfNat.ofNat 4 : Nat) * BitVec.ofNat 32 (slabRecip scNat)) >>>
                (OfNat.ofNat 16 : Nat)).toNat < 256 := by
            change (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat < 256
            rw [hrec_eq]; exact hs256
          have hslot_eq_nat :
              ((po >>> (OfNat.ofNat 4 : Nat) * BitVec.ofNat 32 (slabRecip scNat)) >>>
                (OfNat.ofNat 16 : Nat)).toNat = slotNat := hrec_eq
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          dsimp only
          rw [hslot_eq_nat, show (0 : BitVec 32).toNat = 0 from rfl,
            show (1 : BitVec 32).toNat = 1 from rfl,
            show (2 : BitVec 32).toNat = 2 from rfl,
            show (3 : BitVec 32).toNat = 3 from rfl]
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m1 hm1
              rw [← hFl_eq] at hm1
              have ⟨hawf1, hlive1⟩ := slab_free_dec_telemetry hawf
                (BitVec.ofNat 64 (slabStride scNat))
              let hdr1 := C0HeapHdr.set_live_bytes
                (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64))
                (st.hdr.live_bytes - BitVec.ofNat 64 (slabStride scNat))
              let st1 : HeapState := { st with hdr := hdr1 }
              have hm1_st : (heapMem st1 ⋆ (region p (slabStride scNat) ⋆ R)) m1 := by
                have hm1' :
                    (bytes h hdr1.toBytes ⋆
                     (region st.poolBase st.prefixPad ⋆
                      array (t := i32) (h + 80#64) st.buddyHeads ⋆
                      array (t := i32) (h + 176#64) st.slabHeads ⋆
                      cell (t := i32) (h + 268#64) st.flags ⋆
                      pageMetaArray st.metaAddr st.pages ⋆
                      dataPagesMem st.dataBase st.pages st.pages.length ⋆
                      region st.dataEnd st.tailSlack ⋆
                      (region p (slabStride scNat) ⋆ R))) m1 := by
                  rw [pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt]
                  unfold pageMetaCell; unfold HeapState.metaAddr at hm1 ⊢
                  dsimp only [hdr1]; framecalc using hm1
                exact heapMem_update_hdr_sf hha ⟨rfl, rfl, rfl, rfl⟩ hm1'
              clear hm1
              apply wp_call_of_spec; apply hUnlink; dsimp only [vals, Arg.val]
              refine ⟨poolBase, poolCap, st1, region p (slabStride scNat) ⋆ R,
                hawf1.1.1, hawf1.1.2.1,
                by rw [hsc_bv_toNat]; exact hsc, hp_lt, hsl,
                by rw [hsc_bv_toNat], hfc_pos, hm1_st, ?_⟩
              intro st2 m2 hlay2 hbm2 hgeom2 hfp2_hdr _ _ hlen2 hmeta2
                hp2_sl hp2_sc _ hp2_fc hp2_bm hfp2_cnt hcov2 hnob2 hlive2 hm2
              have hwf2 : st2.Wf h poolBase poolCap :=
                ⟨hlay2, hbm2, hcov2 hawf1.1.2.2.1, hnob2 hawf1.1.2.2.2.1,
                  by rw [hfp2_hdr, hfp2_cnt]; exact hawf1.1.2.2.2.2⟩
              have hbm2_eq : (st2.pages.getD pidx.toNat default).bm = pm0.bm := by
                rw [hp2_bm]; dsimp only [st1, pm0]; rw [hgd]
              have hsfb2_o : ∀ j, j < st2.pages.length → j ≠ pidx.toNat →
                  (st2.pages.getD j default).state = pageSlab →
                  (0 < (st2.pages.getD j default).free_cnt.toNat ↔
                    bmTo256 (st2.pages.getD j default).bm ≠ 0#256) := by
                intro j hj hjp hslj; rw [hlen2] at hj
                have ⟨m1, _, _, m4, m5⟩ := hmeta2 j hj hjp
                rw [m1] at hslj; rw [m4, m5]; exact hawf1.2.1 j hj hslj
              have hldy2 : LargeDyadicWf st2.pages := by
                intro j hj hlgj; rw [hlen2] at hj
                have hjp : j ≠ pidx.toNat := fun heq => by
                  subst heq; rw [hp2_sl] at hlgj; nomatch hlgj
                have ⟨m1, _, m3, _, _⟩ := hmeta2 j hj hjp
                rw [m1] at hlgj; rw [m3]; exact hawf1.2.2 j hj hlgj
              have hp_lt2 : pidx.toNat < st2.pages.length := by rw [hlen2]; exact hp_lt
              have hha2 : h = st2.hdrAddr := hlay2.2.2.2.2.1
              have hmeta2_eq : st2.hdr.meta_ptr = st.hdr.meta_ptr := hgeom2.2.2.2.2.1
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
                    region p (slabStride scNat) ⋆ R)) m2 := by
                unfold HeapState.metaAddr at hm2 ⊢; rw [← hmeta2_eq]; framecalc using hm2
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
                 region p (slabStride scNat) ⋆ R) = F2 at hm2_f
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m3 hm3
                  rw [← hF2_eq] at hm3
                  have hprep := slab_free_reclaim_prep hwf2 hsfb2_o hldy2 hgeom2 hsc
                    hp_lt2 hp2_sl (by rw [hp2_sc]) hp2_fc hvalid.1
                    (by rw [hbm2_eq]; dsimp only [pm0]; rw [← hgd]; exact hlive_f)
                    (by rw [hbm2_eq]; exact hfull_bm) (hlive2.trans hlive1)
                  dsimp only at hprep
                  rcases hprep with ⟨hlay3, hbm3, hnob3, hfp3, hfp3_le, hsfb3, hldy3,
                    hunc3, hcov3, hlive3, herase3, hdata3⟩
                  let pmInt : C0PageMeta :=
                    { st2.pages[pidx.toNat]'hp_lt2 with
                      bm := mkBm4 0#64 0#64 0#64 0#64, run_pages := 0#32,
                      free_cnt := 0#16, state := pageInterior, sc_or_ord := 0#8 }
                  let pages3 := st2.pages.set pidx.toNat pmInt
                  let st3 : HeapState := { st2 with pages := pages3 }
                  have hpm_eq :
                      ({ bm := ((((st2.pages[pidx.toNat]'hp_lt2).bm.set 0 0#64).set 1
                          0#64).set 2 0#64).set 3 0#64,
                         next_page := (st2.pages[pidx.toNat]'hp_lt2).next_page,
                         prev_page := (st2.pages[pidx.toNat]'hp_lt2).prev_page,
                         run_pages := 0#32, free_cnt := 0#16,
                         state := 0#8, sc_or_ord := 0#8 } : C0PageMeta) = pmInt := by
                    dsimp only [pmInt, pageInterior]; rw [c0Arr4_set_all]
                  have hm3_st :
                      (heapMem st3 ⋆ region (st3.pageAddr pidx.toNat) Spec.pageSize ⋆ R) m3 := by
                    have hha3 : st3.hdrAddr = h := hha2.symm
                    have hpp3 : st3.prefixPad = st2.prefixPad := rfl
                    have hma3 : st3.metaAddr = st2.metaAddr := rfl
                    have hdb3 : st3.dataBase = st2.dataBase := rfl
                    have hde3 : st3.dataEnd = st2.dataEnd := rfl
                    have hts3 : st3.tailSlack = st2.tailSlack := rfl
                    unfold heapMem
                    rw [hha3, hpp3, hma3, hdb3, hde3, hts3]; dsimp only [st3]
                    rw [show pages3.length = st2.pages.length by exact List.length_set,
                      pageMetaArray_split_replace_mul st2.metaAddr st2.pages pmInt
                        pidx.toNat hp_lt2]
                    dsimp only at hm3; rw [hpm_eq, ← hmeta2_eq] at hm3
                    unfold pageMetaCell; unfold HeapState.metaAddr at hm3 ⊢
                    have hpeq_p : st1.pageAddr pidx.toNat +
                        BitVec.ofNat 64 (slotNat * slabStride scNat) = p := by
                      change
                        st.pageAddr pidx.toNat + BitVec.ofNat 64 (slotNat * slabStride scNat) = p
                      dsimp only [p]; rw [hpo_eq]
                    rw [hpeq_p] at hdata3
                    have hcomb :
                        ((region p (slabStride scNat) ⋆
                          dataPagesMem st2.dataBase st2.pages st2.pages.length) ⋆
                         (region st2.poolBase st2.prefixPad ⋆
                          bytes h st2.hdr.toBytes ⋆
                          array (t := i32) (h + 80#64) st2.buddyHeads ⋆
                          array (t := i32) (h + 176#64) st2.slabHeads ⋆
                          cell (t := i32) (h + 268#64) st2.flags ⋆
                          bytes (st2.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
                            pmInt.toBytes ⋆
                          pageMetaArray st2.hdr.meta_ptr (st2.pages.take pidx.toNat) ⋆
                          pageMetaArray
                            (st2.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                            (st2.pages.drop (pidx.toNat + 1)) ⋆
                          region st2.dataEnd st2.tailSlack ⋆ R)) m3 := by framecalc using hm3
                    rw [hdata3] at hcomb
                    framecalc using hcomb
                  clear hm3
                  have hnp3 : st3.numPages = st.numPages := by
                    unfold HeapState.numPages; exact congrArg BitVec.toNat hgeom2.2.2.2.2.2.2.2.1
                  apply wp_call_of_spec; apply hBuddyFree; dsimp only [vals, Arg.val]
                  refine ⟨poolBase, poolCap, st3, fun _ => False, R,
                    hlay3, hbm3, hnob3, hfp3, by unfold numOrders; decide,
                    Nat.mod_one _,
                    by rw [hnp3, show (1 <<< (0 : BitVec 32).toNat) = 1 from rfl]; omega,
                    hfp3_le,
                    Or.inl (by dsimp only [st3, pages3]
                               rw [getD_set_self_pm st2.pages hp_lt2 pmInt]),
                    hunc3, hcov3,
                    by rw [show (1 <<< (0 : BitVec 32).toNat) * Spec.pageSize =
                        Spec.pageSize from Nat.one_mul _]; exact hm3_st, ?_⟩
                  intro st4 m4 hlay4 hbm4 hnob4 hsame4 _ hfp4_cnt hcov4 _ hlive4 hm4
                  have hwf4 : st4.Wf h poolBase poolCap := ⟨hlay4, hbm4, hcov4, hnob4, hfp4_cnt⟩
                  have hpeq_p1 : st1.pageAddr pidx.toNat +
                      BitVec.ofNat 64 (slotNat * slabStride scNat) = p := by
                    change st.pageAddr pidx.toNat + BitVec.ofNat 64 (slotNat * slabStride scNat) = p
                    dsimp only [p]; rw [hpo_eq]
                  have hpeq_p : st.pageAddr pidx.toNat +
                      BitVec.ofNat 64 (slotNat * slabStride scNat) = p := by
                    dsimp only [p]; rw [hpo_eq]
                  have hlive4_eq : st4.liveAt = st.liveAt.erase p := by
                    rw [hlive4, herase3, hlive1, hpeq_p1]
                  have hawf4 : AllocWf st4 h poolBase poolCap :=
                    slab_free_reclaim_allocWf hawf hwf2 hwf4 hgeom2 hsame4 rfl hnp3
                      (by unfold HeapState.dataBase; exact hgeom2.2.2.2.2.2.1)
                      hp_np hsc hvalid.1 hpeq_p hsl rfl
                      (by dsimp only [pm0] at hfull_bm; rwa [← hgd] at hfull_bm) hsfb2_o hmeta2
                      (hlive2.trans hlive1) hlive4_eq
                  sym =>
                    fsteps
                    tactic =>
                      exact sep_mono (fun _ hx => ⟨st4, hawf4, hlive4_eq, hx⟩) hm4

/-- Live-slot non-reclaim path of `c0_slab_free` (`rem < cnt`): sets bitmap bit and either
pushes the revived page (`old_fc == 0`) or updates `free_cnt` (`old_fc != 0`). -/
private theorem c0_slab_free_live_partial_wp (Γ : Env)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hCount : Γ.Has "c0_slab_count" c0SlabCountSpec)
    (hRecip : Γ.Has "c0_slab_recip" c0SlabRecipSpec)
    (hBitMask : Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec)
    (hPush : Γ.Has "c0_slab_push" c0SlabPushSpec)
    {h poolBase : BitVec 64} {pidx po : BitVec 32} {poolCap : Nat} {st : HeapState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post c0_slab_free.rs} {X : XPost}
    (hawf : AllocWf st h poolBase poolCap)
    (hp_np : pidx.toNat < st.numPages) (hpo_lt : po.toNat < Spec.pageSize)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hmod0 : po.toNat % 16 = 0)
    (hvalid : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
      slotNat < slabCount scNat ∧ slotNat * slabStride scNat = po.toNat)
    (hlive_f : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
      (st.pages.getD pidx.toNat default).isSlotFree slotNat = false)
    (hrem_lt0 : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
      bmPopcount (bmSet (c0ArrToBm (st.pages.getD pidx.toNat default).bm) slotNat) <
        slabCount scNat)
    (hm : let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
      let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat
      (heapMem st ⋆ region p (slabStride scNat) ⋆ R) m)
    (hQ : let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat
      ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p) ⋆ R) m' → Q (freeOk, ()) m') :
    Func.wp Γ c0_slab_free.body (h, pidx, po, ()) m Q X := by
  dsimp only at hvalid hlive_f hrem_lt0 hm hQ
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_lt : pidx.toNat < st.pages.length := by omega
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
  have hsc : scNat < Spec.numClasses := ((hbm.1 pidx.toNat hp_lt).2.2.2 hsl).1
  have hcnt_le := slabCount_le_256 scNat
  let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat
  have hpo_and15 : (po &&& 15#32).toNat = po.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hand_eq : po &&& 15#32 = 0#32 := BitVec.eq_of_toNat_eq (hpo_and15.trans hmod0)
  have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
    bv32_sw64_mul48_sf pidx
  have hsc_bv_toNat :
      (BitVec.setWidth 32 (st.pages[pidx.toNat]'hp_lt).sc_or_ord).toNat = scNat := by
    rw [BitVec.toNat_setWidth, ← hgd, Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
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
  let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
  have hvalid_lt : slotNat < slabCount scNat := hvalid.1
  have hs256 : slotNat < 256 := by omega
  have hpo_eq : po.toNat = slotNat * slabStride scNat := hvalid.2.symm
  have hcnt_toNat : (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstr_toNat : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
    have := slabStride_le_2048 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold heapMem at hm
  rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
  unfold pageMetaCell at hm
  have hm_f :
      (bytes h st.hdr.toBytes ⋆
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
        region st.dataEnd st.tailSlack ⋆
        region p (slabStride scNat) ⋆ R)) m := by
    unfold HeapState.metaAddr at hm ⊢; framecalc using hm
  clear hm
  generalize hFl_eq :
    (region st.poolBase st.prefixPad ⋆
     array (t := i32) (h + 80#64) st.buddyHeads ⋆
     array (t := i32) (h + 176#64) st.slabHeads ⋆
     cell (t := i32) (h + 268#64) st.flags ⋆
     pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
     pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
       (st.pages.drop (pidx.toNat + 1)) ⋆
     dataPagesMem st.dataBase st.pages st.pages.length ⋆
     region st.dataEnd st.tailSlack ⋆
     region p (slabStride scNat) ⋆ R) = Fl at hm_f
  have hhit_z :
      (((st.pages[pidx.toNat]'hp_lt).bm.get 0 &&& bmBitMaskVal slotNat 0) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 1 &&& bmBitMaskVal slotNat 1) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 2 &&& bmBitMaskVal slotNat 2) |||
       ((st.pages[pidx.toNat]'hp_lt).bm.get 3 &&& bmBitMaskVal slotNat 3)) = 0#64 := by
    exact Classical.byContradiction fun hne => by
      have ht := (bmBitMaskVal_hit_iff _ _ _ _ hs256).mp hne
      have hf' : bmIsSet (c0ArrToBm (st.pages[pidx.toNat]'hp_lt).bm) slotNat = false := by
        rw [← bmTo256_getLsbD, ← hgd]; exact hlive_f
      change bmIsSet (c0ArrToBm (st.pages[pidx.toNat]'hp_lt).bm) slotNat = true at ht
      rw [hf'] at ht; cases ht
  have hmul_eq : BitVec.setWidth 64 (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
      BitVec.ofNat 64 (slabStride scNat) = BitVec.setWidth 64 po := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hrec_eq, hstr_toNat,
      hvalid.2, Nat.mod_eq_of_lt (by have := po.isLt; omega)]
  let pm0 := st.pages[pidx.toNat]'hp_lt
  let nw0 := pm0.bm.get 0 ||| bmBitMaskVal slotNat 0
  let nw1 := pm0.bm.get 1 ||| bmBitMaskVal slotNat 1
  let nw2 := pm0.bm.get 2 ||| bmBitMaskVal slotNat 2
  let nw3 := pm0.bm.get 3 ||| bmBitMaskVal slotNat 3
  let bmNew := mkBm4 nw0 nw1 nw2 nw3
  have hbm_set : c0ArrToBm bmNew = bmSet (c0ArrToBm pm0.bm) slotNat :=
    c0ArrToBm_set_mask (pm0.bm.get 0) (pm0.bm.get 1) (pm0.bm.get 2) (pm0.bm.get 3) hs256
  have hrem_toNat : (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop).toNat =
      bmPopcount (bmSet (c0ArrToBm pm0.bm) slotNat) := by
    have h0 := popcnt64_le_64 nw0; have h1 := popcnt64_le_64 nw1
    have h2 := popcnt64_le_64 nw2; have h3 := popcnt64_le_64 nw3
    unfold popcnt64 at h0 h1 h2 h3
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← hbm_set]; rfl
  have hrem_lt : bmPopcount (bmSet (c0ArrToBm pm0.bm) slotNat) < slabCount scNat := by
    dsimp only [pm0]; rw [← hgd]; exact hrem_lt0
  have hfull_ne : nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop ≠
      BitVec.setWidth 64 (BitVec.ofNat 32 (slabCount scNat)) := fun heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [hrem_toNat, bv32_setWidth64_toNat, hcnt_toNat] at h1; omega
  have ⟨hawf1, hlive1⟩ := slab_free_dec_telemetry hawf (BitVec.ofNat 64 (slabStride scNat))
  let hdr1 := C0HeapHdr.set_live_bytes
    (C0HeapHdr.set_live_allocs st.hdr (st.hdr.live_allocs - 1#64))
    (st.hdr.live_bytes - BitVec.ofNat 64 (slabStride scNat))
  let st1 : HeapState := { st with hdr := hdr1 }
  have hprep := slab_free_update_bm_prep hawf1 hsc hp_lt hsl rfl hvalid.1 hlive_f hrem_lt0
  dsimp only at hprep
  rcases hprep with ⟨hlay2, hbm2, hcov2, hnob2, hfp2, hsfb2_o, hldy2,
    hpop_pos, hpop_lt, hbm_ne0, hlive2, hdata2⟩
  let pm2 : C0PageMeta := { pm0 with bm := bmNew }
  let pages2 := st1.pages.set pidx.toNat pm2
  let st2 : HeapState := { st1 with pages := pages2 }
  have hpeq_p : st1.pageAddr pidx.toNat + BitVec.ofNat 64 (slotNat * slabStride scNat) = p := by
    change st.pageAddr pidx.toNat + BitVec.ofNat 64 (slotNat * slabStride scNat) = p
    dsimp only [p]; rw [hpo_eq]
  have hpm2_eq :
      ({ bm := (((pm0.bm.set 0 nw0).set 1 nw1).set 2 nw2).set 3 nw3,
         next_page := pm0.next_page, prev_page := pm0.prev_page,
         run_pages := pm0.run_pages, free_cnt := pm0.free_cnt,
         state := pm0.state, sc_or_ord := pm0.sc_or_ord } : C0PageMeta) =
      pm2 := by dsimp only [pm2, bmNew]; rw [c0Arr4_set_all]
  dsimp [c0_slab_free]; unfold Func.wp c0_slab_free_body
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
        ftactic =>
          have hslot_lt256 :
              ((po >>> (OfNat.ofNat 4 : Nat) * BitVec.ofNat 32 (slabRecip scNat)) >>>
                (OfNat.ofNat 16 : Nat)).toNat < 256 := by
            change (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat < 256
            rw [hrec_eq]; exact hs256
          have hslot_eq_nat :
              ((po >>> (OfNat.ofNat 4 : Nat) * BitVec.ofNat 32 (slabRecip scNat)) >>>
                (OfNat.ofNat 16 : Nat)).toNat = slotNat := hrec_eq
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hslot_lt256, ?_⟩
          dsimp only
          rw [hslot_eq_nat, show (0 : BitVec 32).toNat = 0 from rfl,
            show (1 : BitVec 32).toNat = 1 from rfl,
            show (2 : BitVec 32).toNat = 2 from rfl,
            show (3 : BitVec 32).toNat = 3 from rfl]
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m2 hm2
              by_cases hfc0 : pm0.free_cnt = 0#16
              · -- Sub-branch B1: was full (`old_fc == 0`) -> `c0_slab_push(h, pidx, sc, rem)`!
                rw [← hFl_eq] at hm2
                have hm2_st : (heapMem st2 ⋆ R) m2 := by
                  have hm2_1 :
                      (bytes h hdr1.toBytes ⋆
                       (region st.poolBase st.prefixPad ⋆
                        array (t := i32) (h + 80#64) st.buddyHeads ⋆
                        array (t := i32) (h + 176#64) st.slabHeads ⋆
                        cell (t := i32) (h + 268#64) st.flags ⋆
                        pageMetaArray st.metaAddr pages2 ⋆
                        dataPagesMem st.dataBase pages2 pages2.length ⋆
                        region st.dataEnd st.tailSlack ⋆ R)) m2 := by
                    rw [show pages2.length = st.pages.length by exact List.length_set,
                      pageMetaArray_split_replace_mul st.metaAddr st.pages pm2 pidx.toNat hp_lt]
                    dsimp only at hm2; rw [hpm2_eq] at hm2
                    unfold pageMetaCell; unfold HeapState.metaAddr at hm2 ⊢
                    have hcomb :
                        ((region p (slabStride scNat) ⋆
                          dataPagesMem st.dataBase st.pages st.pages.length) ⋆
                         (region st.poolBase st.prefixPad ⋆
                          bytes h hdr1.toBytes ⋆
                          array (t := i32) (h + 80#64) st.buddyHeads ⋆
                          array (t := i32) (h + 176#64) st.slabHeads ⋆
                          cell (t := i32) (h + 268#64) st.flags ⋆
                          bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
                            pm2.toBytes ⋆
                          pageMetaArray st.hdr.meta_ptr (st.pages.take pidx.toNat) ⋆
                          pageMetaArray
                            (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                            (st.pages.drop (pidx.toNat + 1)) ⋆
                          region st.dataEnd st.tailSlack ⋆ R)) m2 := by
                      dsimp only [hdr1]; framecalc using hm2
                    rw [hpeq_p] at hdata2
                    have hdb1 : st1.dataBase = st.dataBase := rfl
                    rw [hdb1] at hdata2
                    rw [hdata2] at hcomb
                    framecalc using hcomb
                  exact heapMem_update_hdr_sf (st := { st with pages := pages2 })
                    hha ⟨rfl, rfl, rfl, rfl⟩ hm2_1
                clear hm2
                have hrem32 : (BitVec.setWidth 32
                    (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop)).toNat =
                    bmPopcount (c0ArrToBm bmNew) := by
                  have hlt32 : bmPopcount (c0ArrToBm bmNew) < 2 ^ 32 :=
                    Nat.lt_trans hpop_lt (by omega)
                  rw [BitVec.toNat_setWidth, hrem_toNat, ← hbm_set, Nat.mod_eq_of_lt hlt32]
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val]
                    refine ⟨poolBase, poolCap, st2, R, hlay2, hbm2,
                      by rw [hsc_bv_toNat]; exact hsc,
                      by dsimp only [st2, pages2, st1]; rw [List.length_set]; exact hp_lt,
                      by dsimp only [st2, pages2, st1]; rw [getD_set_self_pm st.pages hp_lt pm2]
                         dsimp only [pm2, pm0]; rw [← hgd]; exact hsl,
                      by rw [hsc_bv_toNat]
                         dsimp only [st2, pages2, st1]; rw [getD_set_self_pm st.pages hp_lt pm2]
                         dsimp only [pm2, pm0]; rw [← hgd],
                      by dsimp only [st2, pages2, st1]; rw [getD_set_self_pm st.pages hp_lt pm2]
                         exact hfc0,
                      by rw [hrem32]; exact hpop_pos,
                      by rw [hsc_bv_toNat, hrem32]; exact hpop_lt,
                      hm2_st, ?_⟩
                    intro st3 m3 hlay3 hbm3 hgeom3 hfp3_hdr _ _ hlen3 hmeta3
                      hp3_sl _ _ hp3_fc hp3_bm hfp3_cnt hcov3 hnob3 hlive3 hm3
                    have hwf3 : st3.Wf h poolBase poolCap :=
                      ⟨hlay3, hbm3, hcov3 hcov2, hnob3 hnob2,
                        by rw [hfp3_hdr, hfp3_cnt]; exact hfp2⟩
                    have hsfb3 : SlabFreeBitWf st3.pages := by
                      intro j hj hslj; rw [hlen3] at hj
                      by_cases hjp : j = pidx.toNat
                      · subst hjp
                        have hlt16 : bmPopcount (c0ArrToBm bmNew) < 2 ^ 16 :=
                          Nat.lt_trans hpop_lt (by omega)
                        rw [hp3_fc, hp3_bm,
                          show (st2.pages.getD pidx.toNat default).bm = bmNew by
                            dsimp only [st2, pages2, st1]
                            rw [getD_set_self_pm st.pages hp_lt pm2],
                          BitVec.toNat_ofNat, hrem32, Nat.mod_eq_of_lt hlt16]
                        exact ⟨fun _ => hbm_ne0, fun _ => hpop_pos⟩
                      · have ⟨m1, _, _, m4, m5⟩ := hmeta3 j hj hjp
                        rw [m1] at hslj; rw [m4, m5]; exact hsfb2_o j hj hjp hslj
                    have hldy3 : LargeDyadicWf st3.pages := by
                      intro j hj hlgj; rw [hlen3] at hj
                      have hjp : j ≠ pidx.toNat := fun heq => by
                        subst heq; rw [hp3_sl] at hlgj; nomatch hlgj
                      have ⟨m1, _, m3, _, _⟩ := hmeta3 j hj hjp
                      rw [m1] at hlgj; rw [m3]; exact hldy2 j hj hlgj
                    have hlive3_eq : st3.liveAt = st.liveAt.erase p := by
                      rw [hlive3, hlive2, hlive1, hpeq_p]
                    sym =>
                      fsteps
                      tactic =>
                        exact sep_mono (fun _ hx => ⟨st3, ⟨hwf3, hsfb3, hldy3⟩, hlive3_eq, hx⟩) hm3
              · -- Sub-branch B2: already partial (`old_fc != 0`) -> update `free_cnt`!
                have hfc_pos : 0 < pm0.free_cnt.toNat := by
                  cases h : pm0.free_cnt.toNat with
                  | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hfc0
                  | succ _ => omega
                have hfc_ne32 : BitVec.setWidth 32 pm0.free_cnt ≠ 0#32 := fun hz =>
                  hfc0 (BitVec.eq_of_toNat_eq (by
                    have h1 := congrArg BitVec.toNat hz
                    rw [BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (Nat.lt_trans pm0.free_cnt.isLt (by decide))] at h1
                    exact h1))
                sym =>
                  fsteps
                  tactic =>
                    rename_i m3 hm3
                    rw [← hFl_eq] at hm3
                    let newFc : BitVec 16 :=
                      BitVec.setWidth 16 (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop)
                    have hfc_toNat : newFc.toNat = bmPopcount (c0ArrToBm bmNew) := by
                      dsimp only [newFc]
                      have hlt16 : bmPopcount (c0ArrToBm bmNew) < 2 ^ 16 :=
                        Nat.lt_trans hpop_lt (by omega)
                      rw [BitVec.toNat_setWidth, hrem_toNat, ← hbm_set, Nat.mod_eq_of_lt hlt16]
                    let pm3 : C0PageMeta := { pm2 with free_cnt := newFc }
                    let pages3 := pages2.set pidx.toNat pm3
                    let st3 : HeapState := { st2 with pages := pages3 }
                    have hp_lt2 : pidx.toNat < pages2.length := by rw [List.length_set]; exact hp_lt
                    have hgd2 : pages2.getD pidx.toNat default = pm2 :=
                      getD_set_self_pm st1.pages hp_lt pm2
                    have ⟨hawf3, hlive3_s, hdata3⟩ :=
                      slab_free_partial_set_fc hlay2 hbm2 hcov2 hnob2 hfp2 hsfb2_o hldy2
                        hp_lt2 hgd2 rfl
                        (by dsimp only [pm0]; rw [← hgd]; exact hsl)
                        (by dsimp only [pm0]; rw [← hgd])
                        hfc_pos hfc_toNat hpop_pos hpop_lt hbm_ne0
                    have hlive3 : st3.liveAt = st.liveAt.erase p := by
                      rw [hlive3_s, hlive2, hlive1, hpeq_p]
                    have hpages3_eq : pages3 = st.pages.set pidx.toNat pm3 := by
                      dsimp only [pages3, pages2, st1]; exact List.set_set _
                    have hpm3_eq :
                        ({ bm := (((pm0.bm.set 0 nw0).set 1 nw1).set 2 nw2).set 3 nw3,
                           next_page := pm0.next_page, prev_page := pm0.prev_page,
                           run_pages := pm0.run_pages, free_cnt := newFc,
                           state := pm0.state, sc_or_ord := pm0.sc_or_ord } :
                          C0PageMeta) = pm3 := by
                      dsimp only [pm3, pm2, bmNew]; rw [c0Arr4_set_all]
                    have hm3_st : (heapMem st3 ⋆ R) m3 := by
                      have hm3_1 :
                          (bytes h hdr1.toBytes ⋆
                           (region st.poolBase st.prefixPad ⋆
                            array (t := i32) (h + 80#64) st.buddyHeads ⋆
                            array (t := i32) (h + 176#64) st.slabHeads ⋆
                            cell (t := i32) (h + 268#64) st.flags ⋆
                            pageMetaArray st.metaAddr pages3 ⋆
                            dataPagesMem st.dataBase pages3 pages3.length ⋆
                            region st.dataEnd st.tailSlack ⋆ R)) m3 := by
                        rw [show pages3.length = st.pages.length by
                            rw [List.length_set, List.length_set],
                          show dataPagesMem st.dataBase pages3 st.pages.length =
                            dataPagesMem st.dataBase pages2 st.pages.length by
                            have hl2 : st2.pages.length = st.pages.length := List.length_set
                            have hdb2 : st2.dataBase = st.dataBase := rfl
                            rw [hl2, hdb2] at hdata3; exact hdata3,
                          hpages3_eq,
                          pageMetaArray_split_replace_mul st.metaAddr st.pages pm3 pidx.toNat hp_lt]
                        dsimp only at hm3; rw [hpm3_eq] at hm3
                        unfold pageMetaCell; unfold HeapState.metaAddr at hm3 ⊢
                        have hcomb :
                            ((region p (slabStride scNat) ⋆
                              dataPagesMem st.dataBase st.pages st.pages.length) ⋆
                             (region st.poolBase st.prefixPad ⋆
                              bytes h hdr1.toBytes ⋆
                              array (t := i32) (h + 80#64) st.buddyHeads ⋆
                              array (t := i32) (h + 176#64) st.slabHeads ⋆
                              cell (t := i32) (h + 268#64) st.flags ⋆
                              bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
                                pm3.toBytes ⋆
                              pageMetaArray st.hdr.meta_ptr (st.pages.take pidx.toNat) ⋆
                              pageMetaArray
                                (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                                (st.pages.drop (pidx.toNat + 1)) ⋆
                              region st.dataEnd st.tailSlack ⋆ R)) m3 := by
                          dsimp only [hdr1]; framecalc using hm3
                        rw [hpeq_p] at hdata2
                        have hdb1 : st1.dataBase = st.dataBase := rfl
                        rw [hdb1] at hdata2
                        rw [hdata2] at hcomb
                        framecalc using hcomb
                      exact heapMem_update_hdr_sf (st := { st with pages := pages3 })
                        hha ⟨rfl, rfl, rfl, rfl⟩ hm3_1
                    exact sep_mono (fun _ hx => ⟨st3, hawf3, hlive3, hx⟩) hm3_st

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
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_lt : pidx.toNat < st.pages.length := by omega
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  let scNat := (st.pages.getD pidx.toNat default).sc_or_ord.toNat
  have hsc : scNat < Spec.numClasses := ((hbm.1 pidx.toNat hp_lt).2.2.2 hsl).1
  have hcnt_le := slabCount_le_256 scNat
  have hlive_eq := liveAt_slab_page_eq hlay hp_np hpo_lt hsl rfl
  let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat
  have hpo_and15 : (po &&& 15#32).toNat = po.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  by_cases hmod16 : po.toNat % 16 ≠ 0
  · -- Unaligned offset (`(po & 15) != 0`): `liveAt p = none`!
    have hnone : st.liveAt p = none := by
      rw [hlive_eq]
      have hal := slabStride_align16 scNat
      have hne_mod : ¬(po.toNat % slabStride scNat = 0) := fun h0 => by
        have hmul_eq' : po.toNat = slabStride scNat * (po.toNat / slabStride scNat) := by
          have := Nat.div_add_mod po.toNat (slabStride scNat); omega
        have hm : po.toNat % 16 = 0 := by
          rw [hmul_eq', Nat.mul_mod, hal, Nat.zero_mul, Nat.zero_mod]
        exact hmod16 hm
      rw [ite_eq_right (fun h => hne_mod h.1)]
    rw [hnone] at hmatch; rcases hmatch with ⟨hm, hQ⟩
    have hand_ne : po &&& 15#32 ≠ 0#32 := fun hz =>
      hmod16 (by have := congrArg BitVec.toNat hz; rwa [hpo_and15] at this)
    unfold Func.wp c0_slab_free_body
    sym =>
      fsteps
      · tactic => decide
      · tactic => exact sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) hm
  · have hmod0 : po.toNat % 16 = 0 := by omega
    let slotNat := ((po.toNat >>> 4) * slabRecip scNat) >>> 16
    by_cases hvalid : slotNat < slabCount scNat ∧ slotNat * slabStride scNat = po.toNat
    · have hiff := (slabRecip_slot_iff hsc hpo_lt).mp ⟨hmod0, hvalid.1, hvalid.2⟩
      have hs_div : po.toNat / slabStride scNat = slotNat := by
        have := Nat.mul_div_cancel slotNat (slabStride_pos scNat); rwa [hvalid.2] at this
      by_cases hfree : (st.pages.getD pidx.toNat default).isSlotFree slotNat = true
      · have hnone : st.liveAt p = none := by
          rw [hlive_eq,
            ite_eq_right (fun h => by rw [hs_div, hfree] at h; exact absurd h.2.2 (by decide))]
        rw [hnone] at hmatch; rcases hmatch with ⟨hm, hQ⟩
        exact c0_slab_free_double_wp Γ hStride hCount hRecip hBitMask hawf hp_np hpo_lt hsl
          hmod0 hvalid hfree hm hQ
      · have hlive_f : (st.pages.getD pidx.toNat default).isSlotFree slotNat = false := by
          cases h : (st.pages.getD pidx.toNat default).isSlotFree slotNat <;> simp_all
        have hsome : st.liveAt p = some (slabStride scNat) := by
          rw [hlive_eq, ite_eq_left ⟨hiff.1, hiff.2, by rw [hs_div, hlive_f]; rfl⟩]
        rw [hsome] at hmatch; rcases hmatch with ⟨hm, hQ⟩
        have hup0 := ((hbm.1 pidx.toNat hp_lt).2.2.2 hsl).2.2.2
        have hvalid_lt : slotNat < slabCount scNat := hvalid.1
        have hup_new : ∀ s, slabCount scNat ≤ s → s < 256 →
            bmIsSet (bmSet (c0ArrToBm (st.pages.getD pidx.toNat default).bm) slotNat) s = false :=
          fun s hs1 hs2 => by
            rw [bmIsSet_bmSet_ne _ (by omega), ← bmTo256_getLsbD]; exact hup0 s hs1 hs2
        have hrem_le := (bmPopcount_upper_zero hcnt_le hup_new).1
        by_cases hfull_cnt :
            bmPopcount (bmSet (c0ArrToBm (st.pages.getD pidx.toNat default).bm) slotNat) =
              slabCount scNat
        · exact c0_slab_free_live_reclaim_wp Γ hStride hCount hRecip hBitMask hUnlink hBuddyFree
            hawf hp_np hpo_lt hsl hmod0 hvalid hlive_f hfull_cnt hm hQ
        · exact c0_slab_free_live_partial_wp Γ hStride hCount hRecip hBitMask hPush
            hawf hp_np hpo_lt hsl hmod0 hvalid hlive_f
            (by dsimp only [slotNat, scNat] at hrem_le hfull_cnt ⊢; omega) hm hQ
    · -- Invalid slot offset (`slot >= cnt || slot * stride != po`): `liveAt p = none`!
      have hand_eq : po &&& 15#32 = 0#32 := BitVec.eq_of_toNat_eq (hpo_and15.trans hmod0)
      have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
        bv32_sw64_mul48_sf pidx
      have hsc_bv_toNat : (BitVec.setWidth 32 (st.pages[pidx.toNat]'hp_lt).sc_or_ord).toNat =
          scNat := by
        rw [BitVec.toNat_setWidth, ← hgd,
          Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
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
      have hstr_toNat : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
        have := slabStride_le_2048 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnone : st.liveAt p = none := by
        rw [hlive_eq]
        have hnot := mt (slabRecip_slot_iff hsc hpo_lt).mpr (fun h => hvalid ⟨h.2.1, h.2.2⟩)
        rw [ite_eq_right (fun h => hnot ⟨h.1, h.2.1⟩)]
      rw [hnone] at hmatch; rcases hmatch with ⟨hm, hQ⟩
      unfold heapMem at hm
      rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
      unfold pageMetaCell at hm
      have hm_f :
          (bytes h st.hdr.toBytes ⋆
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
            region st.dataEnd st.tailSlack ⋆ R)) m := by
        unfold HeapState.metaAddr at hm ⊢; framecalc using hm
      clear hm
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
                refine sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) ?_
                unfold heapMem; rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages
                  pidx.toNat hp_lt]
                unfold pageMetaCell; unfold HeapState.metaAddr at hm_f ⊢; framecalc using hm_f
            · ftactic => decide
            · ftactic =>
                refine sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) ?_
                unfold heapMem; rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages
                  pidx.toNat hp_lt]
                unfold pageMetaCell; unfold HeapState.metaAddr at hm_f ⊢; framecalc using hm_f
            · ftactic =>
                rename_i hc_lt
                exfalso; apply hvalid
                change ¬(slabCount scNat % 2 ^ 32 ≤
                  (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat) at hc_lt
                rw [hrec_eq] at hc_lt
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
