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

private theorem bv32_sw64_mul48_sp (x : BitVec 32) :
    BitVec.setWidth 64 x * 48#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  rw [show (48 : Nat) % 2 ^ 64 = 48 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem bv16_setWidth_eq (x : BitVec 32) :
    BitVec.setWidth 16 x = BitVec.ofNat 16 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem bv64_shl_sc_eq (sc : BitVec 32) (hsc : sc.toNat < Spec.numClasses) :
    (1#64 : BitVec 64) <<< ((BitVec.setWidth 64 sc).toNat % 64) =
      1#64 <<< BitVec.ofNat 64 sc.toNat := by
  have h1 : (BitVec.setWidth 64 sc).toNat % 64 = sc.toNat := by
    rw [bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
  have h2 : (BitVec.ofNat 64 sc.toNat).toNat = sc.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
  rw [h1, BitVec.shiftLeft_eq', h2]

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
  have hsh_len : st.slabHeads.length = Spec.numClasses :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hpidx_not_bl : ∀ k : Fin 24, pidx.toNat ∉ st.buddyLists k := fun k hm => by
    have hf := ((hbm.2.1 k).2.2.2 pidx.toNat).mp hm |>.2.1
    rw [hsl] at hf; nomatch hf
  have hpidx_not_sl : ∀ c : Fin 23, pidx.toNat ∉ st.slabLists c := fun c hm => by
    have hpos := ((hbm.2.2.2.1 c).2.2.2 pidx.toNat).mp hm |>.2.2.2
    rw [hfc0] at hpos; simp at hpos
  have hgeom : SameGeom st st' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay hgeom hFlen hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by rw [List.length_set, hsh_len])
  have hbm' : st'.BuddyMetaWf := by
    refine ⟨hFbw, ?_, hbm.2.2.1, ?_, ?_⟩
    · intro k
      refine ⟨hFbud k, (hbm.2.1 k).2.1, (hbm.2.1 k).2.2.1, fun i => ?_⟩
      simp only [st', hFlen]
      constructor
      · intro hi
        have hne : i ≠ pidx.toNat := fun heq => hpidx_not_bl k (heq ▸ hi)
        have ⟨hilt, hfr, hko⟩ := ((hbm.2.1 k).2.2.2 i).mp hi
        have ⟨m1, m2, _, _, _⟩ := hFmeta i hilt hne
        exact ⟨hilt, m1.trans hfr, by rw [m2]; exact hko⟩
      · rintro ⟨hilt, hfr, hko⟩
        have hne : i ≠ pidx.toNat := fun heq => by subst heq; rw [hFst] at hfr; nomatch hfr
        have ⟨m1, m2, _, _, _⟩ := hFmeta i hilt hne
        exact ((hbm.2.1 k).2.2.2 i).mpr ⟨hilt, m1 ▸ hfr, by rw [← m2]; exact hko⟩
    · intro c
      by_cases hceq : c = scFin
      · subst hceq
        have hgd_sh : sh'.getD sc.toNat nilPage = pidx := by
          simp [sh', List.getD_eq_getElem?_getD, hsc_sh]
        have hne_cons : pidx.toNat :: st.slabLists scFin ≠ [] := List.cons_ne_nil _ _
        refine ⟨?_,
          by
            simpa [st', sl'] using
              List.nodup_cons.mpr ⟨hpidx_not_sl scFin, (hbm.2.2.2.1 scFin).2.1⟩,
          ?_, ?_⟩
        · dsimp only [st', sl', scFin]; rw [ite_eq_left rfl, hgd_sh]; exact hFdll
        · simp only [st', hdr', sl', scFin, ↓reduceIte]
          change (st.hdr.slab_nonempty ||| (1#64 <<< BitVec.ofNat 64 sc.toNat)).getLsbD
              sc.toNat = decide (pidx.toNat :: st.slabLists scFin ≠ [])
          rw [bv64_or_shl_getLsbD _ (by unfold Spec.numClasses at hsc; omega)
            sc.toNat (by unfold Spec.numClasses at hsc; omega)]
          simp [hne_cons]
        · intro i
          simp only [st', sl', ↓reduceIte, List.mem_cons, hFlen]
          constructor
          · rintro (rfl | him)
            · exact ⟨hp_lt, hFst, by rw [hFsc]; exact hsc_pm,
                by rw [hFfc, bv16_ofNat_toNat_fc hfc_lt]; exact hfc_pos⟩
            · have ⟨hilt, hisl, hisc, hfc⟩ := ((hbm.2.2.2.1 scFin).2.2.2 i).mp him
              have hine : i ≠ pidx.toNat := fun heq => hpidx_not_sl scFin (heq ▸ him)
              have ⟨m1, m2, _, m4, _⟩ := hFmeta i hilt hine
              exact ⟨hilt, m1.trans hisl, by rw [m2]; exact hisc, by rw [m4]; exact hfc⟩
          · rintro ⟨hilt, hisl, hisc, hfc⟩
            by_cases hieq : i = pidx.toNat
            · exact Or.inl hieq
            · have ⟨m1, m2, _, m4, _⟩ := hFmeta i hilt hieq
              exact Or.inr (((hbm.2.2.2.1 scFin).2.2.2 i).mpr
                ⟨hilt, m1 ▸ hisl, by rw [← m2]; exact hisc, by rw [← m4]; exact hfc⟩)
      · have hc_ne : c.val ≠ sc.toNat := fun heq => hceq (Fin.ext heq)
        have hgd_sh : sh'.getD c.val nilPage = st.slabHeads.getD c.val nilPage := by
          simp [sh', List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hc_ne)]
        refine ⟨?_, by simpa [st', sl', hceq] using (hbm.2.2.2.1 c).2.1, ?_, ?_⟩
        · dsimp only [st', sl']; rw [ite_eq_right hceq, hgd_sh]; exact hFother_sl c hceq
        · simp only [st', hdr', sl', hceq, ↓reduceIte]
          change (st.hdr.slab_nonempty ||| (1#64 <<< BitVec.ofNat 64 sc.toNat)).getLsbD
              c.val = decide (st.slabLists c ≠ [])
          have hc64 : c.val < 64 := by have := c.isLt; omega
          rw [bv64_or_shl_getLsbD _ (by unfold Spec.numClasses at hsc; omega) c.val hc64,
            decide_eq_false hc_ne, Bool.or_false]
          exact (hbm.2.2.2.1 c).2.2.1
        · intro i
          simp only [st', sl', hceq, ↓reduceIte, hFlen]
          constructor
          · intro him
            have ⟨hilt, hisl, hisc, hfc⟩ := ((hbm.2.2.2.1 c).2.2.2 i).mp him
            have hine : i ≠ pidx.toNat := fun heq => hpidx_not_sl c (heq ▸ him)
            have ⟨m1, m2, _, m4, _⟩ := hFmeta i hilt hine
            exact ⟨hilt, m1.trans hisl, by rw [m2]; exact hisc, by rw [m4]; exact hfc⟩
          · rintro ⟨hilt, hisl, hisc, hfc⟩
            have hine : i ≠ pidx.toNat := fun heq => by
              subst heq; rw [hFsc, hsc_pm] at hisc; exact hc_ne hisc.symm
            have ⟨m1, m2, _, m4, _⟩ := hFmeta i hilt hine
            exact ((hbm.2.2.2.1 c).2.2.2 i).mpr
              ⟨hilt, m1 ▸ hisl, by rw [← m2]; exact hisc, by rw [← m4]; exact hfc⟩
    · intro k hk1 hk2
      change (st.hdr.slab_nonempty ||| (1#64 <<< BitVec.ofNat 64 sc.toNat)).getLsbD k = false
      rw [bv64_or_shl_getLsbD _ (by unfold Spec.numClasses at hsc; omega) k hk2,
        decide_eq_false (by omega), Bool.or_false]
      exact hbm.2.2.2.2 k hk1 hk2
  have hall_meta : ∀ j, j < st.pages.length →
      (pagesF.getD j default).state = (st.pages.getD j default).state ∧
      (pagesF.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (pagesF.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (pagesF.getD j default).bm = (st.pages.getD j default).bm := by
    intro j hj
    by_cases hjp : j = pidx.toNat
    · subst hjp; exact ⟨hFst.trans hsl.symm, hFsc, hFrp, hFbm⟩
    · have ⟨m1, m2, m3, _, m5⟩ := hFmeta j hj hjp; exact ⟨m1, m2, m3, m5⟩
  have hcov' : AllPagesCovered st.pages → AllPagesCovered pagesF := fun hcov j hj => by
    rw [hFlen] at hj
    obtain ⟨i, hile, hilt, hine, hispan⟩ := (hcov j hj).elim False.elim id
    have ⟨m1, m2, m3, _⟩ := hall_meta i hilt
    refine Or.inr ⟨i, hile, by omega, by rw [m1]; exact hine, ?_⟩
    unfold blockSpan at hispan ⊢; rw [m1, m2, m3]; exact hispan
  have hnob' : NoFreeBuddies st.pages → NoFreeBuddies pagesF := fun hnob => by
    dsimp only [NoFreeBuddies]
    intro i hi hfr ho hb hboth
    rw [hFlen] at hi hb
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
    liveAt_congr rfl rfl hFlen hall_meta
  exact ⟨hlay', hbm', hgeom, hcov', hnob', hlive'⟩

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_push`. -/
theorem c0_slab_push_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_push.as) (m : Mem 64) (Q : Post c0_slab_push.rs) (X : XPost),
    c0SlabPushSpec xs m Q X → Func.wp Γ c0_slab_push.body xs m Q X := by
  dsimp [c0_slab_push]
  rintro ⟨h, pidx, sc, freeCnt, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, st, R, hlay, hbm, hsc, hp_lt, hsl, hsc_pm, hfc0, hfc_pos, hfc_lt, hm, hQ⟩
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp_max : st.numPages ≤ maxPages := hlay.2.2.2.2.2.2.2.2.2.1
  have hlen_max : st.pages.length ≤ maxPages := by omega
  have hsh_len : st.slabHeads.length = Spec.numClasses :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hpidx_not_bl : ∀ k : Fin 24, pidx.toNat ∉ st.buddyLists k := fun k hm => by
    have hf := ((hbm.2.1 k).2.2.2 pidx.toNat).mp hm |>.2.1
    rw [hsl] at hf; nomatch hf
  have hpidx_not_sl : ∀ c : Fin 23, pidx.toNat ∉ st.slabLists c := fun c hm => by
    have hpos := ((hbm.2.2.2.1 c).2.2.2 pidx.toNat).mp hm |>.2.2.2
    rw [hfc0] at hpos; simp at hpos
  let scFin : Fin 23 := ⟨sc.toNat, hsc⟩
  have hdll_sc : PageDll st.pages nilPage (st.slabHeads.getD sc.toNat nilPage)
      (st.slabLists scFin) := (hbm.2.2.2.1 scFin).1
  have hnd_sc : (st.slabLists scFin).Nodup := (hbm.2.2.2.1 scFin).2.1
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
  have hmul48 : BitVec.setWidth 64 pidx * 48#64 = BitVec.ofNat 64 (48 * pidx.toNat) :=
    bv32_sw64_mul48_sp pidx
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
            have hha' : st'.hdrAddr = h := hha.symm
            have hma' : st'.metaAddr = st.metaAddr := rfl
            have hdb' : st'.dataBase = st.dataBase := rfl
            have hde' : st'.dataEnd = st.dataEnd := rfl
            have hts' : st'.tailSlack = st.tailSlack := rfl
            have hpp' : st'.prefixPad = st.prefixPad := rfl
            rw [hha', hma', hdb', hde', hts', hpp']
            dsimp only [st', sh', hdr']
            rw [hFlen]
            rw [pk_h, bv64_shl_sc_eq sc hsc] at hm3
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
        · have hne' : st.slabHeads.getD sc.toNat nilPage ≠ nilPage := by rwa [← hold_eq]
          obtain ⟨old, rest, hold_lt, hsl_eq, hhd_eq, _, _⟩ := PageDll.hd_ne_nil hdll_sc hne'
          have hold_toNat : (st.slabHeads[sc.toNat]'hsc_sh).toNat = old := by
            rw [hold_eq, hhd_eq]; exact ofNat32_toNat_of_le (by omega)
          have hp1_len : pages1.length = st.pages.length := by simp [pages1]
          have hold_lt1 : old < pages1.length := by omega
          have hold_ne_pidx : old ≠ pidx.toNat := fun heq => by
            subst heq; exact hpidx_not_sl scFin (by rw [hsl_eq]; exact List.mem_cons_self)
          have hm_p1_sp := hm_p1
          rw [pageMetaArray_split_mul st.metaAddr pages1 old hold_lt1] at hm_p1_sp
          unfold pageMetaCell at hm_p1_sp
          have hmul_old : BitVec.setWidth 64 (st.slabHeads[sc.toNat]'hsc_sh) * 48#64 =
              BitVec.ofNat 64 (48 * old) := by
            rw [bv32_sw64_mul48_sp, hold_toNat]
          have hm_old :
              (bytes (st.hdr.meta_ptr +
                BitVec.setWidth 64 (st.slabHeads[sc.toNat]'hsc_sh) * 48#64)
                 (pages1[old]'hold_lt1).toBytes ⋆
                (bytes h st.hdr.toBytes ⋆
                 array (t := i32) (h + 176#64) st.slabHeads ⋆
                 pageMetaArray st.metaAddr (pages1.take old) ⋆
                 pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * old + 48))
                   (pages1.drop (old + 1)) ⋆
                 region st.poolBase st.prefixPad ⋆
                 array (t := i32) (h + 80#64) st.buddyHeads ⋆
                 cell (t := i32) (h + 268#64) st.flags ⋆
                 dataPagesMem st.dataBase st.pages st.pages.length ⋆
                 region st.dataEnd st.tailSlack ⋆ R)) m1 := by
            rw [hmul_old]; unfold HeapState.metaAddr at hm_p1_sp ⊢; framecalc using hm_p1_sp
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
              have hdll2_sc : PageDll pages2 nilPage pidx
                  (pidx.toNat :: st.slabLists scFin) := by
                rw [hsl_eq] at hdll_sc hnd_sc ⊢
                have hnot : pidx.toNat ∉ old :: rest := by
                  rw [← hsl_eq]; exact hpidx_not_sl scFin
                have hp_cons := PageDll.push_cons hdll_sc hnd_sc hp_lt hnot pmNew rfl hold_eq
                simpa [pages2, pages1, hpmOld_eq, hpidx_ofNat] using hp_cons
              have hold_not_other : ∀ c : Fin 23, c ≠ scFin → old ∉ st.slabLists c := by
                intro c hcne hmem
                have ⟨_, _, hc_sc, _⟩ := ((hbm.2.2.2.1 c).2.2.2 old).mp hmem
                have ⟨_, _, ho_sc, _⟩ := ((hbm.2.2.2.1 scFin).2.2.2 old).mp
                  (by rw [hsl_eq]; exact List.mem_cons_self)
                exact hcne (Fin.ext (by omega))
              have hold_not_bud : ∀ k : Fin 24, old ∉ st.buddyLists k := by
                intro k hmem
                have ⟨_, hfr, _⟩ := ((hbm.2.1 k).2.2.2 old).mp hmem
                have ⟨_, hsl_o, _, _⟩ := ((hbm.2.2.2.1 scFin).2.2.2 old).mp
                  (by rw [hsl_eq]; exact List.mem_cons_self)
                rw [hsl_o] at hfr; nomatch hfr
              have hfp2 : freePagesCount pages2 = freePagesCount st.pages := by
                have h := freePagesCount_set pages1 hold_lt1 pmOld'
                rw [hgd_old] at h
                have : freePagesCount pages2 = freePagesCount pages1 := by
                  dsimp only [pages2, pmOld'] at h ⊢; omega
                rw [this, hfp1]
              have hdata2 : dataPagesMem st.dataBase pages2 st.pages.length =
                  dataPagesMem st.dataBase st.pages st.pages.length := by
                have hsame_pm : pageMem st.dataBase old pmOld' =
                    pageMem st.dataBase old (pages1.getD old default) := by
                  rw [hgd_old]; unfold pageMem; rfl
                rw [dataPagesMem_set_same_pageMem st.dataBase pages1 pmOld' hsame_pm, hdata1]
              refine hJ pages2 m2 ⟨by simp [pages2, pages1], hbw2, hdll2_sc, ?_, ?_, hfp2,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro c hcne
                have h1 := PageDll.set_of_not_mem (hbm.2.2.2.1 c).1 (hpidx_not_sl c) pmNew
                exact PageDll.set_of_not_mem h1 (hold_not_other c hcne) pmOld'
              · intro k
                have h1 := PageDll.set_of_not_mem (hbm.2.1 k).1 (hpidx_not_bl k) pmNew
                exact PageDll.set_of_not_mem h1 (hold_not_bud k) pmOld'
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
                  getD_set_self_pm st.pages hp_lt pmNew]; dsimp only [pmNew]
                rw [← hgd_pidx]; exact hsl
              · rw [getD_set_ne_pm pages1 (Ne.symm hold_ne_pidx) pmOld',
                  getD_set_self_pm st.pages hp_lt pmNew]; dsimp only [pmNew]; rw [← hgd_pidx]
              · rw [getD_set_ne_pm pages1 (Ne.symm hold_ne_pidx) pmOld',
                  getD_set_self_pm st.pages hp_lt pmNew]; dsimp only [pmNew]; rw [← hgd_pidx]
              · rw [getD_set_ne_pm pages1 (Ne.symm hold_ne_pidx) pmOld',
                  getD_set_self_pm st.pages hp_lt pmNew]
              · rw [getD_set_ne_pm pages1 (Ne.symm hold_ne_pidx) pmOld',
                  getD_set_self_pm st.pages hp_lt pmNew]; dsimp only [pmNew]; rw [← hgd_pidx]
              · rw [hmul_old] at hm2
                rw [hdata2, pageMetaArray_split_replace_mul st.metaAddr pages1 pmOld' old hold_lt1]
                unfold pageMetaCell; unfold HeapState.metaAddr at hm2 ⊢; framecalc using hm2

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
