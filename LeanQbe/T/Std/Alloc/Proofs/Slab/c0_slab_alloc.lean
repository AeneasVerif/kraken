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
import LeanQbe.T.Logic.FrameCalc.Std.Join
meta import LeanQbe.T.Logic.C0Step
import Kraken.Separation

/-!
# WP Soundness Proof for `c0_slab_alloc` (`Proofs/Slab/c0_slab_alloc.lean`)

Verifies `c0_slab_alloc_body` against `c0SlabAllocSpec` (`Γ`-parametric, `framecalc.check true`,
`<= std3`). Handles both the slow path (allocating a fresh `4 KiB` page via `c0_buddy_alloc(h, 0)`
and initializing slot `0` live) and the `O(1)` fast path (`c0_bm_first_bit` + `c0_popcnt64`).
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

private theorem bv32_sw64_mul48_sa (x : BitVec 32) :
    BitVec.setWidth 64 x * 48#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  rw [show (48 : Nat) % 2 ^ 64 = 48 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem pm_toBytes_bm_word (pm : C0PageMeta) (k : Fin 4) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * k.val) pm.toBytes))) =
      pm.bm.get k := by
  rcases pm with ⟨⟨l, hl⟩, np, pp, rp, fc, st, sc⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hl
  unfold C0PageMeta.toBytes c0ArrToBytes c0ScalarToBytes C0Arr.get
  dsimp only
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  have hlen : ∀ (w : BitVec 64), (Int.toBytes 8 w.toInt).length = 8 := fun w =>
    Int.toBytes_length 8 w.toInt
  have htake : ∀ (xs ys : List UInt8), xs.length = 8 → List.take 8 (xs ++ ys) = xs :=
    fun xs ys hx => by rw [List.take_append_of_le_length (by omega), ← hx, List.take_length]
  have hdrop : ∀ (xs ys : List UInt8) (n : Nat), xs.length = 8 → 8 ≤ n →
      List.drop n (xs ++ ys) = List.drop (n - 8) ys := fun xs ys n hx hn => by
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hx]
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    change BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 0 _))) = w0
    rw [List.drop_zero, List.append_assoc, List.append_assoc, List.append_assoc,
      htake _ _ (hlen w0)]
    exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl w0
  | 1, _ =>
    change BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 8 _))) = w1
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      hdrop _ _ 8 (hlen w0) (Nat.le_refl 8), Nat.sub_self, List.drop_zero, htake _ _ (hlen w1)]
    exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl w1
  | 2, _ =>
    change BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 16 _))) = w2
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      hdrop _ _ 16 (hlen w0) (by decide), show (16 - 8 : Nat) = 8 from rfl,
      hdrop _ _ 8 (hlen w1) (Nat.le_refl 8), Nat.sub_self, List.drop_zero,
      List.append_assoc, htake _ _ (hlen w2)]
    exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl w2
  | 3, _ =>
    change BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 24 _))) = w3
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      hdrop _ _ 24 (hlen w0) (by decide), show (24 - 8 : Nat) = 16 from rfl,
      hdrop _ _ 16 (hlen w1) (by decide), show (16 - 8 : Nat) = 8 from rfl,
      List.append_assoc, hdrop _ _ 8 (hlen w2) (Nat.le_refl 8), Nat.sub_self, List.drop_zero,
      htake _ _ (hlen w3)]
    exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl w3

private theorem free_pages_zero_of_all_buddy_empty {st : HeapState} {h poolBase : BitVec 64}
    {poolCap : Nat} (hwf : st.Wf h poolBase poolCap)
    (hall : ∀ k : Fin 24, st.buddyLists k = []) :
    st.hdr.free_pages.toNat = 0 := by
  rw [hwf.2.2.2.2]
  have hno_free : ∀ i, i < st.pages.length → (st.pages.getD i default).state ≠ pageFree := by
    intro i hi hfr
    have ho := ((hwf.2.1.1 i hi).2.1 hfr).1
    have hmem : i ∈ st.buddyLists ⟨_, ho⟩ :=
      ((hwf.2.1.2.1 ⟨_, ho⟩).2.2.2 i).mpr ⟨hi, hfr, rfl⟩
    rw [hall ⟨_, ho⟩] at hmem; nomatch hmem
  have haux : ∀ (xs : List C0PageMeta),
      (∀ i, i < xs.length → (xs.getD i default).state ≠ pageFree) →
      freePagesCount xs = 0 := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hnf
      have h0 : x.state ≠ pageFree := hnf 0 (by simp)
      unfold freePagesCount
      simp only [List.map_cons, List.sum_cons, ite_eq_right h0, Nat.zero_add]
      exact ih (fun i hi => by simpa using hnf (i + 1) (by simp; omega))
  exact haux st.pages hno_free

/-- Pure state-prep lemma for the slow path of `c0_slab_alloc` (fresh page from `c0_buddy_alloc`
converted to `PAGE_SLAB` with `free_cnt = 0` ready for `c0_slab_push`). -/
private theorem slab_alloc_fresh_prep {h poolBase : BitVec 64} {poolCap : Nat}
    {st st1 : HeapState} {pidx sc : BitVec 32}
    (hawf1 : AllocWf st1 h poolBase poolCap) (hsame1 : st1.SameLayout st)
    (hsc : sc.toNat < Spec.numClasses) (hp_lt : pidx.toNat < st1.pages.length)
    (hlg1 : (st1.pages.getD pidx.toNat default).state = pageLarge)
    (hrp1 : (st1.pages.getD pidx.toNat default).run_pages = 1#32)
    (hnone : st.liveAt (st.pageAddr pidx.toNat) = none)
    (hlive1 : st1.liveAt = st.liveAt.insert (st.pageAddr pidx.toNat) pageSize) :
    let cnt := slabCount sc.toNat
    let bmNew := mkBm4 (slabInitWordVal cnt 0 &&& ~~~1#64) (slabInitWordVal cnt 64)
      (slabInitWordVal cnt 128) (slabInitWordVal cnt 192)
    let pmNew : C0PageMeta :=
      { st1.pages[pidx.toNat]'hp_lt with
        bm := bmNew, run_pages := 0#32, free_cnt := 0#16,
        state := pageSlab, sc_or_ord := BitVec.ofNat 8 sc.toNat }
    let pages2 := st1.pages.set pidx.toNat pmNew
    let st2 : HeapState := { st1 with pages := pages2 }
    st2.LayoutWf h poolBase poolCap ∧
    st2.BuddyMetaWf ∧
    AllPagesCovered st2.pages ∧
    NoFreeBuddies st2.pages ∧
    st2.hdr.free_pages.toNat = freePagesCount st2.pages ∧
    (∀ j, j < st2.pages.length → j ≠ pidx.toNat → (st2.pages.getD j default).state = pageSlab →
      (0 < (st2.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st2.pages.getD j default).bm ≠ 0#256)) ∧
    LargeDyadicWf st2.pages ∧
    bmTo256 pmNew.bm ≠ 0#256 ∧
    st2.liveAt = st.liveAt.insert (st.pageAddr pidx.toNat) (slabStride sc.toNat) ∧
    (region (st.pageAddr pidx.toNat) pageSize ⋆
      dataPagesMem st1.dataBase st1.pages st1.pages.length) =
      (region (st.pageAddr pidx.toNat) (slabStride sc.toNat) ⋆
        dataPagesMem st1.dataBase pages2 st1.pages.length) := by
  dsimp only
  have hwf1 := hawf1.1
  have hlay1 := hwf1.1
  have hbm1 := hwf1.2.1
  have hplen1 : st1.pages.length = st1.numPages := hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcnt2 := slabCount_ge_2 hsc
  have hcnt_le := slabCount_le_256 sc.toNat
  have hsc8 : (BitVec.ofNat 8 sc.toNat).toNat = sc.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
  let cnt := slabCount sc.toNat
  let bmNew := mkBm4 (slabInitWordVal cnt 0 &&& ~~~1#64) (slabInitWordVal cnt 64)
    (slabInitWordVal cnt 128) (slabInitWordVal cnt 192)
  let pmNew : C0PageMeta :=
    { st1.pages[pidx.toNat]'hp_lt with
      bm := bmNew, run_pages := 0#32, free_cnt := 0#16,
      state := pageSlab, sc_or_ord := BitVec.ofNat 8 sc.toNat }
  let pages2 := st1.pages.set pidx.toNat pmNew
  let st2 : HeapState := { st1 with pages := pages2 }
  have hbm_eq : c0ArrToBm pmNew.bm = bmClear (bmInitLow cnt) 0 := c0ArrToBm_init_fresh hcnt2
  have hswf : SlabPageWf pmNew := by
    refine ⟨by dsimp only [pmNew]; rw [hsc8]; exact hsc,
      by dsimp only [pmNew]; rw [hsc8]; simp; omega,
      ⟨0, by dsimp only [pmNew]; rw [hsc8]; omega,
        by rw [bmTo256_getLsbD, hbm_eq, bmIsSet_bmClear_self]⟩,
      fun s hs1 hs2 => by
        rw [bmTo256_getLsbD, hbm_eq]
        dsimp only [pmNew] at hs1; rw [hsc8] at hs1
        rw [bmIsSet_bmClear_ne _ (by omega), bmIsSet_bmInitLow, Nat.min_eq_left hcnt_le,
          decide_eq_false (by omega)]⟩
  have hbm_ne0 : bmTo256 pmNew.bm ≠ 0#256 := by
    intro hz
    have hbit := congrArg (fun x : BitVec 256 => x.getLsbD 1) hz
    rw [bmTo256_getLsbD, hbm_eq, bmIsSet_bmClear_ne _ (by decide), bmIsSet_bmInitLow,
      Nat.min_eq_left hcnt_le, decide_eq_true (by omega)] at hbit
    simp at hbit
  have hgeom2 : SameGeom st1 st2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlay2 : st2.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay1 hgeom2 List.length_set
      hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ⟨hbw2, hcov2_imp, hnob2_imp, hfp2⟩ := pagesBlockWf_set_slab_from_unit hbm1.1 hp_lt pmNew
    (Or.inr ⟨hlg1, by rw [hrp1]; rfl⟩) rfl hswf
  have hp_not_bl : ∀ k : Fin 24, pidx.toNat ∉ st1.buddyLists k := fun k hm => by
    have hf := ((hbm1.2.1 k).2.2.2 pidx.toNat).mp hm |>.2.1
    rw [hlg1] at hf; nomatch hf
  have hp_not_sl : ∀ c : Fin 23, pidx.toNat ∉ st1.slabLists c := fun c hm => by
    have hs := ((hbm1.2.2.2.1 c).2.2.2 pidx.toNat).mp hm |>.2.1
    rw [hlg1] at hs; nomatch hs
  have hbm2 : st2.BuddyMetaWf := by
    refine ⟨hbw2, ?_, hbm1.2.2.1, ?_, hbm1.2.2.2.2⟩
    · intro k
      refine ⟨PageDll.set_of_not_mem (hbm1.2.1 k).1 (hp_not_bl k) pmNew,
        (hbm1.2.1 k).2.1, (hbm1.2.1 k).2.2.1, fun i => ?_⟩
      simp only [st2, pages2, List.length_set]
      constructor
      · intro hi
        have hne : i ≠ pidx.toNat := fun heq => hp_not_bl k (heq ▸ hi)
        rw [getD_set_ne_pm st1.pages hne pmNew]; exact ((hbm1.2.1 k).2.2.2 i).mp hi
      · rintro ⟨hilt, hfr, hko⟩
        have hne : i ≠ pidx.toNat := fun heq => by
          subst heq; rw [getD_set_self_pm st1.pages hp_lt pmNew] at hfr; nomatch hfr
        rw [getD_set_ne_pm st1.pages hne pmNew] at hfr hko
        exact ((hbm1.2.1 k).2.2.2 i).mpr ⟨hilt, hfr, hko⟩
    · intro c
      refine ⟨PageDll.set_of_not_mem (hbm1.2.2.2.1 c).1 (hp_not_sl c) pmNew,
        (hbm1.2.2.2.1 c).2.1, (hbm1.2.2.2.1 c).2.2.1, fun i => ?_⟩
      simp only [st2, pages2, List.length_set]
      constructor
      · intro hi
        have hne : i ≠ pidx.toNat := fun heq => hp_not_sl c (heq ▸ hi)
        rw [getD_set_ne_pm st1.pages hne pmNew]; exact ((hbm1.2.2.2.1 c).2.2.2 i).mp hi
      · rintro ⟨hilt, hisl, hisc, hifc⟩
        have hne : i ≠ pidx.toNat := fun heq => by
          subst heq; rw [getD_set_self_pm st1.pages hp_lt pmNew] at hifc; simp [pmNew] at hifc
        rw [getD_set_ne_pm st1.pages hne pmNew] at hisl hisc hifc
        exact ((hbm1.2.2.2.1 c).2.2.2 i).mpr ⟨hilt, hisl, hisc, hifc⟩
  have hsfb_other : ∀ j, j < pages2.length → j ≠ pidx.toNat →
      (pages2.getD j default).state = pageSlab →
      (0 < (pages2.getD j default).free_cnt.toNat ↔
        bmTo256 (pages2.getD j default).bm ≠ 0#256) := by
    intro j hj hne hslj
    rw [List.length_set] at hj
    rw [getD_set_ne_pm st1.pages hne pmNew] at hslj ⊢
    exact hawf1.2.1 j hj hslj
  have hldy2 : LargeDyadicWf pages2 := by
    intro j hj hlgj
    rw [List.length_set] at hj
    have hne : j ≠ pidx.toNat := fun heq => by
      subst heq; rw [getD_set_self_pm st1.pages hp_lt pmNew] at hlgj; nomatch hlgj
    rw [getD_set_ne_pm st1.pages hne pmNew] at hlgj ⊢
    exact hawf1.2.2 j hj hlgj
  have hpa_eq : st1.pageAddr pidx.toNat = st.pageAddr pidx.toNat := by
    unfold HeapState.pageAddr HeapState.dataBase; rw [(sameLayout_symm hsame1).2.2.2.2.2.1]
  have hlive2 : st2.liveAt = st.liveAt.insert (st.pageAddr pidx.toNat) (slabStride sc.toNat) := by
    have hl := liveAt_slab_fresh_from_large (st := st1) (st' := st2) hlay1 rfl rfl
      List.length_set (by omega) hsc
      (fun j _ hne => by rw [getD_set_ne_pm st1.pages hne pmNew]; exact ⟨rfl, rfl, rfl, rfl⟩)
      hlg1 (by rw [getD_set_self_pm st1.pages hp_lt pmNew])
      (by rw [getD_set_self_pm st1.pages hp_lt pmNew]; exact hsc8)
      (by rw [getD_set_self_pm st1.pages hp_lt pmNew]; exact hbm_eq)
    rw [hl, hpa_eq, hlive1, AllocMap.erase_insert_of_none hnone]
  have hdata2 : (region (st.pageAddr pidx.toNat) pageSize ⋆
      dataPagesMem st1.dataBase st1.pages st1.pages.length) =
      (region (st.pageAddr pidx.toNat) (slabStride sc.toNat) ⋆
        dataPagesMem st1.dataBase pages2 st1.pages.length) := by
    rw [← hpa_eq, dataPagesMem_focus st1.dataBase st1.pages hp_lt,
      dataPagesMem_focus st1.dataBase pages2 hp_lt,
      getD_set_self_pm st1.pages hp_lt pmNew,
      dataPagesExcl_congr st1.dataBase st1.pages pages2 pidx.toNat st1.pages.length
        (fun j _ hne => by rw [getD_set_ne_pm st1.pages hne pmNew]),
      pageMem_of_large st1.dataBase pidx.toNat hlg1, emp_sep]
    have hsp := pageMem_slab_fresh_split st1.dataBase pidx.toNat (pm := pmNew) rfl
      (by dsimp only [pmNew]; rw [hsc8]; exact hsc)
      (by dsimp only [pmNew]; rw [hsc8]; exact hbm_eq)
    dsimp only [pmNew] at hsp
    rw [hsc8] at hsp
    unfold HeapState.pageAddr
    rw [hsp]; ac_rfl
  exact ⟨hlay2, hbm2, hcov2_imp hwf1.2.2.1, hnob2_imp hwf1.2.2.2.1,
    by rw [hfp2]; exact hwf1.2.2.2.2, hsfb_other, hldy2, hbm_ne0, hlive2, hdata2⟩

/-- Pure state-prep lemma for the fast path of `c0_slab_alloc` (clearing `slot` in `meta[pidx].bm`,
leaving `free_cnt` unchanged so `BuddyMetaWf` holds before `c0_slab_unlink` or `free_cnt` write). -/
private theorem slab_alloc_fast_prep {h poolBase : BitVec 64} {poolCap : Nat}
    {st : HeapState} {pidx sc slot : BitVec 32}
    (hawf : AllocWf st h poolBase poolCap) (hsc : sc.toNat < Spec.numClasses)
    (hp_lt : pidx.toNat < st.pages.length)
    (hsl : (st.pages.getD pidx.toNat default).state = pageSlab)
    (hsc_pm : (st.pages.getD pidx.toNat default).sc_or_ord.toNat = sc.toNat)
    (_hfc_pos : 0 < (st.pages.getD pidx.toNat default).free_cnt.toNat)
    (hs256 : slot.toNat < 256)
    (hfree : (bmTo256 (st.pages.getD pidx.toNat default).bm).getLsbD slot.toNat = true) :
    let pm0 := st.pages[pidx.toNat]'hp_lt
    let bmNew := mkBm4
      (pm0.bm.get 0 &&& ~~~bmBitMaskVal slot.toNat 0)
      (pm0.bm.get 1 &&& ~~~bmBitMaskVal slot.toNat 1)
      (pm0.bm.get 2 &&& ~~~bmBitMaskVal slot.toNat 2)
      (pm0.bm.get 3 &&& ~~~bmBitMaskVal slot.toNat 3)
    let pm1 : C0PageMeta := { pm0 with bm := bmNew }
    let pages1 := st.pages.set pidx.toNat pm1
    let st1 : HeapState := { st with pages := pages1 }
    let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 (slot.toNat * slabStride sc.toNat)
    slot.toNat < slabCount sc.toNat ∧
    st1.LayoutWf h poolBase poolCap ∧
    st1.BuddyMetaWf ∧
    AllPagesCovered st1.pages ∧
    NoFreeBuddies st1.pages ∧
    st1.hdr.free_pages.toNat = freePagesCount st1.pages ∧
    (∀ j, j < st1.pages.length → j ≠ pidx.toNat → (st1.pages.getD j default).state = pageSlab →
      (0 < (st1.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st1.pages.getD j default).bm ≠ 0#256)) ∧
    LargeDyadicWf st1.pages ∧
    c0ArrToBm bmNew = bmClear (c0ArrToBm pm0.bm) slot.toNat ∧
    (∀ s, slabCount sc.toNat ≤ s → s < 256 → bmIsSet (c0ArrToBm bmNew) s = false) ∧
    bmPopcount (c0ArrToBm bmNew) < slabCount sc.toNat ∧
    p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + slabStride sc.toNat < 2 ^ 64 ∧
    st.liveAt p = none ∧
    st1.liveAt = st.liveAt.insert p (slabStride sc.toNat) ∧
    dataPagesMem st.dataBase st.pages st.pages.length =
      (region p (slabStride sc.toNat) ⋆ dataPagesMem st.dataBase pages1 st.pages.length) := by
  dsimp only
  have hwf := hawf.1
  have hlay := hwf.1
  have hbm := hwf.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  have hswf0 := (hbm.1 pidx.toNat hp_lt).2.2.2 hsl
  rcases hswf0 with ⟨_, hfc_lt, _, hup0⟩
  rw [hsc_pm] at hfc_lt hup0
  have hslot_lt : slot.toNat < slabCount sc.toNat :=
    Classical.byContradiction fun hge => by
      have hf := hup0 slot.toNat (by omega) hs256
      rw [hf] at hfree; nomatch hfree
  let pm0 := st.pages[pidx.toNat]'hp_lt
  let bmNew := mkBm4
    (pm0.bm.get 0 &&& ~~~bmBitMaskVal slot.toNat 0)
    (pm0.bm.get 1 &&& ~~~bmBitMaskVal slot.toNat 1)
    (pm0.bm.get 2 &&& ~~~bmBitMaskVal slot.toNat 2)
    (pm0.bm.get 3 &&& ~~~bmBitMaskVal slot.toNat 3)
  let pm1 : C0PageMeta := { pm0 with bm := bmNew }
  let pages1 := st.pages.set pidx.toNat pm1
  let st1 : HeapState := { st with pages := pages1 }
  have hbm_clr : c0ArrToBm bmNew = bmClear (c0ArrToBm pm0.bm) slot.toNat :=
    c0ArrToBm_clear_mask (pm0.bm.get 0) (pm0.bm.get 1) (pm0.bm.get 2) (pm0.bm.get 3) hs256
  have hup1 : ∀ s, slabCount sc.toNat ≤ s → s < 256 → bmIsSet (c0ArrToBm bmNew) s = false := by
    intro s hs1 hs2
    rw [hbm_clr, bmIsSet_bmClear_ne _ (by omega), ← bmTo256_getLsbD]
    dsimp only [pm0]; rw [← hgd]
    exact hup0 s hs1 hs2
  have hpop_lt : bmPopcount (c0ArrToBm bmNew) < slabCount sc.toNat := by
    have hle := (bmPopcount_upper_zero (slabCount_le_256 sc.toNat) hup1).1
    exact Classical.byContradiction fun hge => by
      have heq : bmPopcount (c0ArrToBm bmNew) = slabCount sc.toNat := by omega
      have hfull := (bmPopcount_upper_zero (slabCount_le_256 sc.toNat) hup1).2.2 heq
      have hbit := congrArg (fun b => bmIsSet b slot.toNat) hfull
      rw [hbm_clr, bmIsSet_bmClear_self, bmIsSet_bmInitLow,
        Nat.min_eq_left (slabCount_le_256 sc.toNat), decide_eq_true hslot_lt] at hbit
      cases hbit
  have hswf1 : SlabPageWf pm1 := by
    have hsc1 : pm1.sc_or_ord.toNat = sc.toNat := by dsimp only [pm1, pm0]; rw [← hgd]; exact hsc_pm
    refine ⟨by omega, by dsimp only [pm1, pm0]; rw [hsc1, ← hgd]; exact hfc_lt,
      ⟨slot.toNat, by rw [hsc1]; exact hslot_lt,
        by rw [bmTo256_getLsbD]; dsimp only [pm1]; rw [hbm_clr, bmIsSet_bmClear_self]⟩,
      fun s hs1 hs2 => by
        rw [bmTo256_getLsbD]; dsimp only [pm1]; rw [hsc1] at hs1; exact hup1 s hs1 hs2⟩
  have hgeom1 : SameGeom st st1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlay1 : st1.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay hgeom1 List.length_set
      hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ⟨hbw1, hcov1_imp, hnob1_imp, hfp1⟩ := pagesBlockWf_set_slab_from_unit hbm.1 hp_lt pm1
    (Or.inl hsl) (by dsimp only [pm1, pm0]; rw [← hgd]; exact hsl) hswf1
  have hbm1 : st1.BuddyMetaWf := by
    refine ⟨hbw1, ?_, hbm.2.2.1, ?_, hbm.2.2.2.2⟩
    · intro k
      refine ⟨PageDll.set_nonlink (hbm.2.1 k).1 (by rw [hgd]) (by rw [hgd]),
        (hbm.2.1 k).2.1, (hbm.2.1 k).2.2.1, fun i => ?_⟩
      simp only [st1, pages1, List.length_set]
      by_cases hi : i = pidx.toNat
      · subst hi; rw [getD_set_self_pm st.pages hp_lt pm1]
        have heq_s : pm1.state = (st.pages.getD pidx.toNat default).state := by
          dsimp only [pm1, pm0]; rw [hgd]
        have heq_o : pm1.sc_or_ord = (st.pages.getD pidx.toNat default).sc_or_ord := by
          dsimp only [pm1, pm0]; rw [hgd]
        rw [heq_s, heq_o]; exact (hbm.2.1 k).2.2.2 pidx.toNat
      · rw [getD_set_ne_pm st.pages hi pm1]; exact (hbm.2.1 k).2.2.2 i
    · intro c
      refine ⟨PageDll.set_nonlink (hbm.2.2.2.1 c).1 (by rw [hgd]) (by rw [hgd]),
        (hbm.2.2.2.1 c).2.1, (hbm.2.2.2.1 c).2.2.1, fun i => ?_⟩
      simp only [st1, pages1, List.length_set]
      by_cases hi : i = pidx.toNat
      · subst hi; rw [getD_set_self_pm st.pages hp_lt pm1]
        have heq_s : pm1.state = (st.pages.getD pidx.toNat default).state := by
          dsimp only [pm1, pm0]; rw [hgd]
        have heq_o : pm1.sc_or_ord = (st.pages.getD pidx.toNat default).sc_or_ord := by
          dsimp only [pm1, pm0]; rw [hgd]
        have heq_f : pm1.free_cnt = (st.pages.getD pidx.toNat default).free_cnt := by
          dsimp only [pm1, pm0]; rw [hgd]
        rw [heq_s, heq_o, heq_f]; exact (hbm.2.2.2.1 c).2.2.2 pidx.toNat
      · rw [getD_set_ne_pm st.pages hi pm1]; exact (hbm.2.2.2.1 c).2.2.2 i
  have hsfb_other : ∀ j, j < pages1.length → j ≠ pidx.toNat →
      (pages1.getD j default).state = pageSlab →
      (0 < (pages1.getD j default).free_cnt.toNat ↔
        bmTo256 (pages1.getD j default).bm ≠ 0#256) := by
    intro j hj hne hslj; rw [List.length_set] at hj
    rw [getD_set_ne_pm st.pages hne pm1] at hslj ⊢; exact hawf.2.1 j hj hslj
  have hldy1 : LargeDyadicWf pages1 := by
    intro j hj hlgj; rw [List.length_set] at hj
    have hne : j ≠ pidx.toNat := fun heq => by
      subst heq; rw [getD_set_self_pm st.pages hp_lt pm1] at hlgj
      dsimp only [pm1, pm0] at hlgj; rw [← hgd, hsl] at hlgj; nomatch hlgj
    rw [getD_set_ne_pm st.pages hne pm1] at hlgj ⊢; exact hawf.2.2 j hj hlgj
  have ⟨_, _, _, _, hpnz, hpal, hpfit, _, _⟩ :=
    layoutWf_slabSlot_toNat hlay (pidx := pidx.toNat) (by omega) hsc hslot_lt
  have hlive_none : st.liveAt (st.pageAddr pidx.toNat +
      BitVec.ofNat 64 (slot.toNat * slabStride sc.toNat)) = none := by
    rw [liveAt_at_slabSlot hlay (by omega) hsc hslot_lt hsl hsc_pm]
    unfold C0PageMeta.isSlotFree; rw [hfree]; rfl
  have hlive1 : st1.liveAt = st.liveAt.insert
      (st.pageAddr pidx.toNat + BitVec.ofNat 64 (slot.toNat * slabStride sc.toNat))
      (slabStride sc.toNat) :=
    liveAt_slab_alloc_slot (st := st) (st' := st1) hlay rfl rfl List.length_set
      (by omega) hsc hslot_lt
      (fun j _ hne => by rw [getD_set_ne_pm st.pages hne pm1]; exact ⟨rfl, rfl, rfl, rfl⟩)
      hsl hsc_pm
      (by rw [getD_set_self_pm st.pages hp_lt pm1]; dsimp only [pm1, pm0]; rw [← hgd]; exact hsl)
      (by rw [getD_set_self_pm st.pages hp_lt pm1]; dsimp only [pm1, pm0]; rw [← hgd]; exact hsc_pm)
      (by rw [getD_set_self_pm st.pages hp_lt pm1]; dsimp only [pm1]; rw [hgd]; exact hbm_clr)
  have hdata1 : dataPagesMem st.dataBase st.pages st.pages.length =
      (region (st.pageAddr pidx.toNat + BitVec.ofNat 64 (slot.toNat * slabStride sc.toNat))
          (slabStride sc.toNat) ⋆
       dataPagesMem st.dataBase pages1 st.pages.length) := by
    have hd := dataPagesMem_set_slab_take st.dataBase st.pages hp_lt pm1 hsl
      (by dsimp only [pm1, pm0]; rw [← hgd]; exact hsl)
      (by dsimp only [pm1, pm0]; rw [← hgd])
      (by rw [hsc_pm]; exact hslot_lt) hfree
      (by dsimp only [pm1]; rw [hgd]; exact hbm_clr)
    rw [hsc_pm] at hd; exact hd
  exact ⟨hslot_lt, hlay1, hbm1, hcov1_imp hwf.2.2.1, hnob1_imp hwf.2.2.2.1,
    by rw [hfp1]; exact hwf.2.2.2.2, hsfb_other, hldy1, hbm_clr, hup1, hpop_lt,
    hpnz, hpal, hpfit, hlive_none, hlive1, hdata1⟩

/-- Helper: updating telemetry fields `live_allocs`/`live_bytes` on `C0HeapHdr` preserves `AllocWf`,
`liveAt`, and `heapMem`. -/
private theorem allocWf_update_telemetry {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hawf : AllocWf st h poolBase poolCap) (la lb : BitVec 64) :
    let hdr' := C0HeapHdr.set_live_bytes (C0HeapHdr.set_live_allocs st.hdr la) lb
    let st' : HeapState := { st with hdr := hdr' }
    AllocWf st' h poolBase poolCap ∧ st'.liveAt = st.liveAt := by
  dsimp only
  let hdr' := C0HeapHdr.set_live_bytes (C0HeapHdr.set_live_allocs st.hdr la) lb
  let st' : HeapState := { st with hdr := hdr' }
  have hgeom : SameGeom st st' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlay' : st'.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hawf.1.1 hgeom rfl hawf.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hawf.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨⟨⟨hlay', hawf.1.2.1, hawf.1.2.2.1, hawf.1.2.2.2.1, hawf.1.2.2.2.2⟩,
    hawf.2.1, hawf.2.2⟩, rfl⟩

/-- Pure post-state helper for `c0_slab_alloc` fast path when `rem != 0` (updates `free_cnt`). -/
private theorem slab_alloc_fast_set_fc {h poolBase : BitVec 64} {poolCap : Nat}
    {st st1 : HeapState} {pidx sc : BitVec 32} {pm0 pm1 : C0PageMeta} {bmNew : C0Arr (BitVec 64) 4}
    {newFc : BitVec 16}
    (hlay1 : st1.LayoutWf h poolBase poolCap) (hbm1 : st1.BuddyMetaWf)
    (hcov1 : AllPagesCovered st1.pages) (hnob1 : NoFreeBuddies st1.pages)
    (hfp1 : st1.hdr.free_pages.toNat = freePagesCount st1.pages)
    (hsfb1_o : ∀ j, j < st1.pages.length → j ≠ pidx.toNat →
      (st1.pages.getD j default).state = pageSlab →
      (0 < (st1.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st1.pages.getD j default).bm ≠ 0#256))
    (hldy1 : LargeDyadicWf st1.pages)
    (hgeom1 : SameGeom st st1)
    (hp_lt1 : pidx.toNat < st1.pages.length)
    (hgd1 : st1.pages.getD pidx.toNat default = pm1)
    (hpm1_eq : pm1 = { pm0 with bm := bmNew })
    (hsl_p : pm0.state = pageSlab) (hsc_pm : pm0.sc_or_ord.toNat = sc.toNat)
    (hfc_pos : 0 < pm0.free_cnt.toNat)
    (hfc_toNat : newFc.toNat = bmPopcount (c0ArrToBm bmNew))
    (hpop_pos : 0 < bmPopcount (c0ArrToBm bmNew))
    (hpop_lt : bmPopcount (c0ArrToBm bmNew) < slabCount sc.toNat)
    (hbm_ne0 : bmTo256 bmNew ≠ 0#256) :
    let pm2 : C0PageMeta := { pm1 with free_cnt := newFc }
    let pages2 := st1.pages.set pidx.toNat pm2
    let st2 : HeapState := { st1 with pages := pages2 }
    AllocWf st2 h poolBase poolCap ∧
    SameGeom st st2 ∧
    st2.liveAt = st1.liveAt ∧
    dataPagesMem st1.dataBase pages2 st1.pages.length =
      dataPagesMem st1.dataBase st1.pages st1.pages.length := by
  dsimp only
  let pm2 : C0PageMeta := { pm1 with free_cnt := newFc }
  let pages2 := st1.pages.set pidx.toNat pm2
  let st2 : HeapState := { st1 with pages := pages2 }
  have hsl1 : pm1.state = pageSlab := by rw [hpm1_eq]; exact hsl_p
  have hsc1 : pm1.sc_or_ord.toNat = sc.toNat := by rw [hpm1_eq]; exact hsc_pm
  have hfc1 : 0 < pm1.free_cnt.toNat := by rw [hpm1_eq]; exact hfc_pos
  have hswf2 : SlabPageWf pm2 := by
    have h0 := (hbm1.1 pidx.toNat hp_lt1).2.2.2 (by rw [hgd1]; exact hsl1)
    rw [hgd1] at h0
    refine ⟨h0.1, by dsimp only [pm2]; rw [hsc1, hfc_toNat]; exact hpop_lt, h0.2.2.1, h0.2.2.2⟩
  have ⟨hbw2, hcov2_i, hnob2_i, hfp2⟩ := pagesBlockWf_set_slab_from_unit hbm1.1 hp_lt1 pm2
    (Or.inl (by rw [hgd1]; exact hsl1)) (by dsimp only [pm2]; exact hsl1) hswf2
  have hlay2 : st2.LayoutWf h poolBase poolCap :=
    layoutWf_of_sameGeom hlay1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ List.length_set
      hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hbm2 : st2.BuddyMetaWf := by
    refine ⟨hbw2, ?_, hbm1.2.2.1, ?_, hbm1.2.2.2.2⟩
    · intro k
      refine ⟨PageDll.set_nonlink (hbm1.2.1 k).1 (by rw [hgd1]) (by rw [hgd1]),
        (hbm1.2.1 k).2.1, (hbm1.2.1 k).2.2.1, fun i => ?_⟩
      simp only [st2, pages2, List.length_set]
      by_cases hi : i = pidx.toNat
      · subst hi; rw [getD_set_self_pm st1.pages hp_lt1 pm2]
        have h1 := (hbm1.2.1 k).2.2.2 pidx.toNat; rw [hgd1] at h1; exact h1
      · rw [getD_set_ne_pm st1.pages hi pm2]; exact (hbm1.2.1 k).2.2.2 i
    · intro c
      refine ⟨PageDll.set_nonlink (hbm1.2.2.2.1 c).1 (by rw [hgd1]) (by rw [hgd1]),
        (hbm1.2.2.2.1 c).2.1, (hbm1.2.2.2.1 c).2.2.1, fun i => ?_⟩
      simp only [st2, pages2, List.length_set]
      by_cases hi : i = pidx.toNat
      · subst hi; rw [getD_set_self_pm st1.pages hp_lt1 pm2]
        have h1 := (hbm1.2.2.2.1 c).2.2.2 pidx.toNat; rw [hgd1] at h1
        have hpos_iff : 0 < pm2.free_cnt.toNat ↔ 0 < pm1.free_cnt.toNat := by
          dsimp only [pm2]; rw [hfc_toNat]; exact ⟨fun _ => hfc1, fun _ => hpop_pos⟩
        simpa [pm2, hpos_iff] using h1
      · rw [getD_set_ne_pm st1.pages hi pm2]; exact (hbm1.2.2.2.1 c).2.2.2 i
  have hsfb2 : SlabFreeBitWf pages2 := by
    intro j hj hslj; rw [List.length_set] at hj
    by_cases hjp : j = pidx.toNat
    · subst hjp; rw [getD_set_self_pm st1.pages hp_lt1 pm2]
      dsimp only [pm2]; rw [hfc_toNat, hpm1_eq]
      exact ⟨fun _ => hbm_ne0, fun _ => hpop_pos⟩
    · rw [getD_set_ne_pm st1.pages hjp pm2] at hslj ⊢; exact hsfb1_o j hj hjp hslj
  have hldy2 : LargeDyadicWf pages2 := by
    intro j hj hlgj; rw [List.length_set] at hj
    have hjp : j ≠ pidx.toNat := fun heq => by
      subst heq; rw [getD_set_self_pm st1.pages hp_lt1 pm2] at hlgj
      dsimp only [pm2] at hlgj; rw [hsl1] at hlgj; nomatch hlgj
    rw [getD_set_ne_pm st1.pages hjp pm2] at hlgj ⊢; exact hldy1 j hj hlgj
  have hlive2 : st2.liveAt = st1.liveAt :=
    liveAt_congr rfl rfl List.length_set (fun j _ => by
      by_cases hjp : j = pidx.toNat
      · subst hjp; rw [getD_set_self_pm st1.pages hp_lt1 pm2, hgd1]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [getD_set_ne_pm st1.pages hjp pm2]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hdata2 : dataPagesMem st1.dataBase pages2 st1.pages.length =
      dataPagesMem st1.dataBase st1.pages st1.pages.length :=
    dataPagesMem_set_same_pageMem st1.dataBase st1.pages pm2
      (by rw [hgd1]; unfold pageMem; rfl) _
  exact ⟨⟨⟨hlay2, hbm2, hcov2_i hcov1, hnob2_i hnob1, by rw [hfp2]; exact hfp1⟩, hsfb2, hldy2⟩,
    hgeom1, hlive2, hdata2⟩

/-- Pure post-state helper after `c0_slab_push` / `c0_slab_unlink` preserving `AllocWf`. -/
private theorem slab_alloc_post_dll {h poolBase : BitVec 64} {poolCap : Nat}
    {st2 st3 : HeapState} {pidx : Nat} {bmPidx : C0Arr (BitVec 64) 4}
    (hlay3 : st3.LayoutWf h poolBase poolCap) (hbm3 : st3.BuddyMetaWf)
    (hfp3_hdr : st3.hdr.free_pages = st2.hdr.free_pages)
    (hlen3 : st3.pages.length = st2.pages.length)
    (hmeta3 : ∀ j, j < st2.pages.length → j ≠ pidx →
      (st3.pages.getD j default).state = (st2.pages.getD j default).state ∧
      (st3.pages.getD j default).sc_or_ord = (st2.pages.getD j default).sc_or_ord ∧
      (st3.pages.getD j default).run_pages = (st2.pages.getD j default).run_pages ∧
      (st3.pages.getD j default).free_cnt = (st2.pages.getD j default).free_cnt ∧
      (st3.pages.getD j default).bm = (st2.pages.getD j default).bm)
    (hp3_sl : (st3.pages.getD pidx default).state = pageSlab)
    (hp3_bm : (st3.pages.getD pidx default).bm = bmPidx)
    (hp3_iff : 0 < (st3.pages.getD pidx default).free_cnt.toNat ↔ bmTo256 bmPidx ≠ 0#256)
    (hfp3_cnt : freePagesCount st3.pages = freePagesCount st2.pages)
    (hcov3 : AllPagesCovered st2.pages → AllPagesCovered st3.pages)
    (hnob3 : NoFreeBuddies st2.pages → NoFreeBuddies st3.pages)
    (hcov2 : AllPagesCovered st2.pages) (hnob2 : NoFreeBuddies st2.pages)
    (hfp2 : st2.hdr.free_pages.toNat = freePagesCount st2.pages)
    (hsfb2_o : ∀ j, j < st2.pages.length → j ≠ pidx →
      (st2.pages.getD j default).state = pageSlab →
      (0 < (st2.pages.getD j default).free_cnt.toNat ↔
        bmTo256 (st2.pages.getD j default).bm ≠ 0#256))
    (hldy2 : LargeDyadicWf st2.pages) :
    AllocWf st3 h poolBase poolCap := by
  have hwf3 : st3.Wf h poolBase poolCap :=
    ⟨hlay3, hbm3, hcov3 hcov2, hnob3 hnob2, by rw [hfp3_hdr, hfp3_cnt]; exact hfp2⟩
  have hsfb3 : SlabFreeBitWf st3.pages := by
    intro j hj hslj; rw [hlen3] at hj
    by_cases hjp : j = pidx
    · subst hjp; rw [hp3_bm]; exact hp3_iff
    · have ⟨m1, _, _, m4, m5⟩ := hmeta3 j hj hjp
      rw [m1] at hslj; rw [m4, m5]; exact hsfb2_o j hj hjp hslj
  have hldy3 : LargeDyadicWf st3.pages := by
    intro j hj hlgj; rw [hlen3] at hj
    have hjp : j ≠ pidx := fun heq => by subst heq; rw [hp3_sl] at hlgj; nomatch hlgj
    have ⟨m1, _, m3, _, _⟩ := hmeta3 j hj hjp
    rw [m1] at hlgj; rw [m3]; exact hldy2 j hj hlgj
  exact ⟨hwf3, hsfb3, hldy3⟩

/-- Helper: reconstruct `heapMem { st with hdr := hdr' }` after telemetry update. -/
private theorem heapMem_update_hdr {st : HeapState} {h : BitVec 64} {hdr' : C0HeapHdr}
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
    unfold HeapState.tailSlack HeapState.numPages; dsimp only [st']
    rw [hpp', hgeom.2.2.2]
  change (heapMem st' ⋆ P) m
  unfold heapMem
  rw [hha', hpp', hma', hdb', hde', hts']
  dsimp only [st']; framecalc using hm

/-- Slow path of `c0_slab_alloc`: `slab_head[sc] == NIL` -> fresh 4 KiB page from buddy. -/
private theorem c0_slab_alloc_slow_wp (Γ : Env)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hBuddyAlloc : Γ.Has "c0_buddy_alloc" c0BuddyAllocSpec)
    (hCount : Γ.Has "c0_slab_count" c0SlabCountSpec)
    (hInitWord : Γ.Has "c0_slab_init_word" c0SlabInitWordSpec)
    (hPush : Γ.Has "c0_slab_push" c0SlabPushSpec)
    {h poolBase : BitVec 64} {sc : BitVec 32} {poolCap : Nat} {st : HeapState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post c0_slab_alloc.rs} {X : XPost}
    (hawf : AllocWf st h poolBase poolCap) (hsc : sc.toNat < Spec.numClasses)
    (hnil : st.slabHeads.getD sc.toNat nilPage = nilPage)
    (hm : (heapMem st ⋆ R) m)
    (hQ : ∀ p m',
      ((p = 0#64 ∧
        (∃ st' : HeapState, AllocWf st' h poolBase poolCap ∧ st'.liveAt = st.liveAt ∧
          st'.hdr.free_pages.toNat = 0) ∧
        (AllocHeapInv h poolBase poolCap st.liveAt ⋆ R) m') ∨
       (p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + slabStride sc.toNat < 2 ^ 64 ∧
        st.liveAt p = none ∧
        (AllocHeapInv h poolBase poolCap (st.liveAt.insert p (slabStride sc.toNat)) ⋆
          region p (slabStride sc.toNat) ⋆ R) m')) → Q (p, ()) m') :
    Func.wp Γ c0_slab_alloc.body (h, sc, ()) m Q X := by
  have hwf := hawf.1; have hlay := hwf.1
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hsh_len : st.slabHeads.length = Spec.numClasses := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hsc_lt23 : sc.toNat < 23 := hsc
  have hcnt2 := slabCount_ge_2 hsc
  have hcnt_le := slabCount_le_256 sc.toNat
  have hnil_bv : st.slabHeads[sc.toNat]'hsc_sh = 0xFFFFFFFF#32 := by
    have : st.slabHeads[sc.toNat]'hsc_sh = st.slabHeads.getD sc.toNat nilPage := by
      simp [List.getD_eq_getElem?_getD, hsc_sh]
    rw [this, hnil]; rfl
  have hm_u :
      (bytes h st.hdr.toBytes ⋆
       array (t := i32) (h + 176#64) st.slabHeads ⋆
       (region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + 80#64) st.buddyHeads ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        pageMetaArray st.metaAddr st.pages ⋆
        dataPagesMem st.dataBase st.pages st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆ R)) m := by
    unfold heapMem at hm; rw [← hha] at hm; framecalc using hm
  clear hm
  dsimp [c0_slab_alloc]
  unfold Func.wp c0_slab_alloc_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hStride; dsimp only [vals, Arg.val, c0SlabStrideSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hBuddyAlloc; dsimp only [vals, Arg.val]
          refine ⟨poolBase, poolCap, st, R, hwf,
            by unfold heapMem; rw [← hha]; framecalc using hm_u, ?_⟩
          intro pidx m1 hres
          rcases hres with ⟨rfl, hfail, hm1⟩ |
              ⟨st1, hp_ne, _, hp_lt, _, _, hwf1, hsame1, _, hlg1, _, hrp1, hnone, hlive1, hm1⟩
          · -- OOM from `c0_buddy_alloc(h, 0)`!
            have hfp0 : st.hdr.free_pages.toNat = 0 := by
              rcases hfail with h24 | hall
              · unfold numOrders at h24; simp at h24
              · exact free_pages_zero_of_all_buddy_empty hwf (fun k => hall k (Nat.zero_le _))
            sym =>
              fsteps
              tactic =>
                refine Or.inl ⟨rfl, ⟨st, hawf, rfl, hfp0⟩, ?_⟩
                exact sep_mono (fun _ hx => ⟨st, hawf, rfl, hx⟩) hm1
          · -- Fresh 4 KiB page `pidx` acquired!
            have hlay1 := hwf1.1
            have hplen1 : st1.pages.length = st1.numPages := hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hnp1 : st1.numPages = st.numPages := by
              unfold HeapState.numPages; rw [(sameLayout_symm hsame1).2.2.2.2.2.2.2.2.2.2.1]
            have hp_lt1 : pidx.toNat < st1.pages.length := by omega
            have hsh0 : (1 <<< (0 : BitVec 32).toNat) = 1 := rfl
            rw [hsh0, Nat.one_mul] at hlive1 hm1
            rw [hsh0] at hrp1
            have hawf1 : AllocWf st1 h poolBase poolCap :=
              allocWf_of_buddy_alloc hawf hwf1 hsame1 (ord := 0) (by unfold numOrders; decide)
                hp_lt (Nat.mod_one _) hlg1 hrp1
                (by rw [show (1 <<< 0) * pageSize = pageSize from Nat.one_mul _]; exact hlive1)
            have hha1 : h = st1.hdrAddr := hlay1.2.2.2.2.1
            have hmeta_eq1 : st1.hdr.meta_ptr = st.hdr.meta_ptr :=
              (sameLayout_symm hsame1).2.2.2.2.1
            sym =>
              fsteps_nogrp
              · ftactic => exact absurd hc hp_ne
              · ftactic =>
                  apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0SlabCountSpec]
                  apply wp_call_of_spec; apply hInitWord
                  dsimp only [vals, Arg.val, c0SlabInitWordSpec]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hInitWord
                      dsimp only [vals, Arg.val, c0SlabInitWordSpec]
                      apply wp_call_of_spec; apply hInitWord
                      dsimp only [vals, Arg.val, c0SlabInitWordSpec]
                      apply wp_call_of_spec; apply hInitWord
                      dsimp only [vals, Arg.val, c0SlabInitWordSpec]
                      have hcnt_toNat : (BitVec.ofNat 32 (slabCount sc.toNat)).toNat =
                          slabCount sc.toNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hmul_pidx : BitVec.setWidth 64 pidx * 48#64 =
                          BitVec.ofNat 64 (48 * pidx.toNat) := bv32_sw64_mul48_sa pidx
                      unfold heapMem at hm1
                      rw [← hha1, pageMetaArray_split_mul st1.metaAddr st1.pages pidx.toNat
                        hp_lt1] at hm1
                      unfold pageMetaCell at hm1
                      have hm1_f :
                          (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
                             (st1.pages[pidx.toNat]'hp_lt1).toBytes ⋆
                           (bytes h st1.hdr.toBytes ⋆
                            region st1.poolBase st1.prefixPad ⋆
                            array (t := i32) (h + 80#64) st1.buddyHeads ⋆
                            array (t := i32) (h + 176#64) st1.slabHeads ⋆
                            cell (t := i32) (h + 268#64) st1.flags ⋆
                            pageMetaArray st1.metaAddr (st1.pages.take pidx.toNat) ⋆
                            pageMetaArray
                              (st1.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                              (st1.pages.drop (pidx.toNat + 1)) ⋆
                            dataPagesMem st1.dataBase st1.pages st1.pages.length ⋆
                            region st1.dataEnd st1.tailSlack ⋆
                            region (st.pageAddr pidx.toNat) pageSize ⋆ R)) m1 := by
                        unfold HeapState.metaAddr at hm1 ⊢; rw [← hmeta_eq1]; framecalc using hm1
                      clear hm1
                      generalize hF1_eq :
                        (bytes h st1.hdr.toBytes ⋆
                         region st1.poolBase st1.prefixPad ⋆
                         array (t := i32) (h + 80#64) st1.buddyHeads ⋆
                         array (t := i32) (h + 176#64) st1.slabHeads ⋆
                         cell (t := i32) (h + 268#64) st1.flags ⋆
                         pageMetaArray st1.metaAddr (st1.pages.take pidx.toNat) ⋆
                         pageMetaArray
                           (st1.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                           (st1.pages.drop (pidx.toNat + 1)) ⋆
                         dataPagesMem st1.dataBase st1.pages st1.pages.length ⋆
                         region st1.dataEnd st1.tailSlack ⋆
                         region (st.pageAddr pidx.toNat) pageSize ⋆ R) = F1 at hm1_f
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m2 hm2
                          rw [← hF1_eq] at hm2
                          have hprep := slab_alloc_fresh_prep hawf1 hsame1 hsc hp_lt1
                            hlg1 hrp1 hnone hlive1
                          dsimp only at hprep
                          rcases hprep with ⟨hlay2, hbm2, hcov2, hnob2, hfp2, hsfb2_o, hldy2,
                            hbm2_ne0, hlive2, hdata2⟩
                          let cnt := slabCount sc.toNat
                          let bmNew := mkBm4 (slabInitWordVal cnt 0 &&& ~~~1#64)
                            (slabInitWordVal cnt 64) (slabInitWordVal cnt 128)
                            (slabInitWordVal cnt 192)
                          let pmNew : C0PageMeta :=
                            { st1.pages[pidx.toNat]'hp_lt1 with
                              bm := bmNew, run_pages := 0#32, free_cnt := 0#16,
                              state := pageSlab, sc_or_ord := BitVec.ofNat 8 sc.toNat }
                          let pages2 := st1.pages.set pidx.toNat pmNew
                          let st2 : HeapState := { st1 with pages := pages2 }
                          have hpm_eq :
                              ({ bm := ((((st1.pages[pidx.toNat]'hp_lt1).bm.set 0
                                    (slabInitWordVal
                                      (BitVec.ofNat 32 (slabCount sc.toNat)).toNat 0 &&&
                                      ~~~1#64)).set 1
                                    (slabInitWordVal
                                      (BitVec.ofNat 32 (slabCount sc.toNat)).toNat 64)).set 2
                                    (slabInitWordVal
                                      (BitVec.ofNat 32 (slabCount sc.toNat)).toNat 128)).set 3
                                    (slabInitWordVal
                                      (BitVec.ofNat 32 (slabCount sc.toNat)).toNat 192),
                                 next_page := (st1.pages[pidx.toNat]'hp_lt1).next_page,
                                 prev_page := (st1.pages[pidx.toNat]'hp_lt1).prev_page,
                                 run_pages := 0#32, free_cnt := 0#16,
                                 state := 3#8, sc_or_ord := BitVec.setWidth 8 sc } :
                                C0PageMeta) = pmNew := by
                            dsimp only [pmNew, pageSlab, bmNew, cnt]
                            rw [hcnt_toNat, c0Arr4_set_all,
                              show BitVec.setWidth 8 sc = BitVec.ofNat 8 sc.toNat by
                                apply BitVec.eq_of_toNat_eq
                                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]]
                          have hm2_st :
                              (heapMem st2 ⋆
                                (region (st.pageAddr pidx.toNat) (slabStride sc.toNat) ⋆
                                  R)) m2 := by
                            have hha2 : st2.hdrAddr = h := hha1.symm
                            have hpp2 : st2.prefixPad = st1.prefixPad := rfl
                            have hma2 : st2.metaAddr = st1.metaAddr := rfl
                            have hdb2 : st2.dataBase = st1.dataBase := rfl
                            have hde2 : st2.dataEnd = st1.dataEnd := rfl
                            have hts2 : st2.tailSlack = st1.tailSlack := rfl
                            unfold heapMem
                            rw [hha2, hpp2, hma2, hdb2, hde2, hts2]
                            dsimp only [st2]
                            rw [show pages2.length = st1.pages.length by exact List.length_set,
                              pageMetaArray_split_replace_mul st1.metaAddr st1.pages pmNew
                                pidx.toNat hp_lt1]
                            dsimp only at hm2
                            have hbm_m0 : 18446744073709551614#64 = ~~~1#64 := rfl
                            rw [hbm_m0] at hm2
                            rw [hpm_eq] at hm2
                            unfold pageMetaCell; unfold HeapState.metaAddr at hm2 ⊢
                            rw [hmeta_eq1] at hm2
                            have hcomb :
                                ((region (st.pageAddr pidx.toNat) pageSize ⋆
                                  dataPagesMem st1.dataBase st1.pages st1.pages.length) ⋆
                                 (region st1.poolBase st1.prefixPad ⋆
                                  bytes h st1.hdr.toBytes ⋆
                                  array (t := i32) (h + 80#64) st1.buddyHeads ⋆
                                  array (t := i32) (h + 176#64) st1.slabHeads ⋆
                                  cell (t := i32) (h + 268#64) st1.flags ⋆
                                  bytes (st1.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
                                    pmNew.toBytes ⋆
                                  pageMetaArray st1.hdr.meta_ptr (st1.pages.take pidx.toNat) ⋆
                                  pageMetaArray
                                    (st1.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
                                    (st1.pages.drop (pidx.toNat + 1)) ⋆
                                  region st1.dataEnd st1.tailSlack ⋆ R)) m2 := by
                              framecalc using hm2
                            rw [hdata2] at hcomb
                            framecalc using hcomb
                          clear hm2
                          have hfc_sub :
                              (BitVec.ofNat 32 (slabCount sc.toNat) - (1 : BitVec 32)).toNat =
                              slabCount sc.toNat - 1 := by
                            rw [BitVec.toNat_sub_of_le (by
                              rw [BitVec.le_def, hcnt_toNat]; simp; omega), hcnt_toNat]; rfl
                          have hsc8 : (BitVec.ofNat 8 sc.toNat).toNat = sc.toNat := by
                            rw [BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by unfold Spec.numClasses at hsc; omega)]
                          apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val]
                          refine ⟨poolBase, poolCap, st2,
                            region (st.pageAddr pidx.toNat) (slabStride sc.toNat) ⋆ R,
                            hlay2, hbm2, hsc,
                            by dsimp only [st2, pages2]; rw [List.length_set]; exact hp_lt1,
                            by
                              dsimp only [st2, pages2]
                              rw [getD_set_self_pm st1.pages hp_lt1 pmNew],
                            by
                              dsimp only [st2, pages2]
                              rw [getD_set_self_pm st1.pages hp_lt1 pmNew]; exact hsc8,
                            by
                              dsimp only [st2, pages2]
                              rw [getD_set_self_pm st1.pages hp_lt1 pmNew],
                            by rw [hfc_sub]; omega, by rw [hfc_sub]; omega, hm2_st, ?_⟩
                          intro st3 m3 hlay3 hbm3 hgeom3 hfp3_hdr _ _ hlen3 hmeta3
                            hp3_sl hp3_sc _ hp3_fc hp3_bm hfp3_cnt hcov3 hnob3 hlive3 hm3
                          have hawf3 : AllocWf st3 h poolBase poolCap :=
                            slab_alloc_post_dll (bmPidx := pmNew.bm) hlay3 hbm3 hfp3_hdr hlen3
                              hmeta3 hp3_sl
                              (hp3_bm.trans (by
                                dsimp only [st2, pages2]
                                rw [getD_set_self_pm st1.pages hp_lt1 pmNew]))
                              (by rw [hp3_fc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                    hfc_sub]
                                  exact ⟨fun _ => hbm2_ne0, fun _ => by omega⟩)
                              hfp3_cnt hcov3 hnob3 hcov2 hnob2 hfp2 hsfb2_o hldy2
                          have hha3 : h = st3.hdrAddr := hlay3.2.2.2.2.1
                          have hm3_hdr :
                              (bytes h st3.hdr.toBytes ⋆
                               (region st3.poolBase st3.prefixPad ⋆
                                array (t := i32) (h + 80#64) st3.buddyHeads ⋆
                                array (t := i32) (h + 176#64) st3.slabHeads ⋆
                                cell (t := i32) (h + 268#64) st3.flags ⋆
                                pageMetaArray st3.metaAddr st3.pages ⋆
                                dataPagesMem st3.dataBase st3.pages st3.pages.length ⋆
                                region st3.dataEnd st3.tailSlack ⋆
                                region (st.pageAddr pidx.toNat) (slabStride sc.toNat) ⋆ R)) m3 := by
                            unfold heapMem at hm3; rw [← hha3] at hm3; framecalc using hm3
                          clear hm3
                          have hret_eq :
                              st3.hdr.data_base + (BitVec.setWidth 64 pidx <<< 12) =
                                st.pageAddr pidx.toNat := by
                            have hdb3 : st3.hdr.data_base = st.hdr.data_base :=
                              hgeom3.2.2.2.2.2.1.trans (sameLayout_symm hsame1).2.2.2.2.2.1
                            rw [hdb3]; unfold HeapState.pageAddr HeapState.dataBase pageSize
                            congr 1; apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
                              Nat.shiftLeft_eq]
                          have ⟨_, _, _, _, hpnz, hpal, hpfit, _, _⟩ :=
                            layoutWf_slabSlot_toNat hlay hp_lt hsc
                              (by omega : 0 < slabCount sc.toNat)
                          rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl,
                            BitVec.add_zero] at hpnz hpal hpfit
                          sym =>
                            fsteps
                            tactic =>
                              rename_i m4 hm4
                              have ⟨hawf4, hlive4⟩ := allocWf_update_telemetry hawf3
                                (st3.hdr.live_allocs + 1#64)
                                (st3.hdr.live_bytes + BitVec.ofNat 64 (slabStride sc.toNat))
                              let hdr4 := C0HeapHdr.set_live_bytes
                                (C0HeapHdr.set_live_allocs st3.hdr (st3.hdr.live_allocs + 1#64))
                                (st3.hdr.live_bytes + BitVec.ofNat 64 (slabStride sc.toNat))
                              let st4 : HeapState := { st3 with hdr := hdr4 }
                              rw [hret_eq]
                              refine Or.inr ⟨hpnz, hpal, hpfit, hnone, ?_⟩
                              have hlive4_eq : st4.liveAt =
                                  st.liveAt.insert (st.pageAddr pidx.toNat)
                                    (slabStride sc.toNat) :=
                                hlive4.trans (hlive3.trans hlive2)
                              have hm4_st :
                                  (heapMem st4 ⋆
                                    (region (st.pageAddr pidx.toNat) (slabStride sc.toNat) ⋆
                                     R)) m4 :=
                                heapMem_update_hdr hha3 ⟨rfl, rfl, rfl, rfl⟩ (by
                                  dsimp only [hdr4]; framecalc using hm4)
                              have hm4_inv :
                                  (AllocHeapInv h poolBase poolCap
                                    (st.liveAt.insert (st.pageAddr pidx.toNat)
                                      (slabStride sc.toNat)) ⋆
                                   (region (st.pageAddr pidx.toNat) (slabStride sc.toNat) ⋆
                                    R)) m4 :=
                                sep_mono (fun _ hx => ⟨st4, hawf4, hlive4_eq, hx⟩) hm4_st
                              exact sep_cast hm4_inv (by ac_rfl)

/-- Fast path of `c0_slab_alloc`: `slab_head[sc] != NIL` -> pop 1 bit via `c0_bm_first_bit`. -/
private theorem c0_slab_alloc_fast_wp (Γ : Env)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hFirstBit : Γ.Has "c0_bm_first_bit" c0BmFirstBitSpec)
    (hBitMask : Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec)
    (hUnlink : Γ.Has "c0_slab_unlink" c0SlabUnlinkSpec)
    {h poolBase : BitVec 64} {sc : BitVec 32} {poolCap : Nat} {st : HeapState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post c0_slab_alloc.rs} {X : XPost}
    (hawf : AllocWf st h poolBase poolCap) (hsc : sc.toNat < Spec.numClasses)
    (hne : st.slabHeads.getD sc.toNat nilPage ≠ nilPage)
    (hm : (heapMem st ⋆ R) m)
    (hQ : ∀ p m',
      ((p = 0#64 ∧
        (∃ st' : HeapState, AllocWf st' h poolBase poolCap ∧ st'.liveAt = st.liveAt ∧
          st'.hdr.free_pages.toNat = 0) ∧
        (AllocHeapInv h poolBase poolCap st.liveAt ⋆ R) m') ∨
       (p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + slabStride sc.toNat < 2 ^ 64 ∧
        st.liveAt p = none ∧
        (AllocHeapInv h poolBase poolCap (st.liveAt.insert p (slabStride sc.toNat)) ⋆
          region p (slabStride sc.toNat) ⋆ R) m')) → Q (p, ()) m') :
    Func.wp Γ c0_slab_alloc.body (h, sc, ()) m Q X := by
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlen_max : st.pages.length ≤ maxPages := by have := hlay.2.2.2.2.2.2.2.2.2.1; omega
  have hsh_len : st.slabHeads.length = Spec.numClasses := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsc_sh : sc.toNat < st.slabHeads.length := by omega
  have hsc_lt23 : sc.toNat < 23 := hsc
  have hcnt_le := slabCount_le_256 sc.toNat
  have hstr_toNat : (BitVec.ofNat 64 (slabStride sc.toNat)).toNat = slabStride sc.toNat := by
    have := slabStride_le_2048 sc.toNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let pidx0 := st.slabHeads[sc.toNat]'hsc_sh
  have hold_eq : st.slabHeads[sc.toNat]'hsc_sh = st.slabHeads.getD sc.toNat nilPage := by
    simp [List.getD_eq_getElem?_getD, hsc_sh]
  have hne_bv : st.slabHeads[sc.toNat]'hsc_sh ≠ 0xFFFFFFFF#32 := by rw [hold_eq]; exact hne
  let scFin : Fin 23 := ⟨sc.toNat, hsc⟩
  obtain ⟨p0, _, hp0_lt, hsl_eq, hhd_eq, _, _⟩ := PageDll.hd_ne_nil (hbm.2.2.2.1 scFin).1 hne
  have hp0_toNat : pidx0.toNat = p0 := by
    dsimp only [pidx0]; rw [hold_eq, hhd_eq]; exact ofNat32_toNat_of_le (by omega)
  have hp_lt : pidx0.toNat < st.pages.length := by omega
  have hp0_mem : p0 ∈ st.slabLists scFin := by rw [hsl_eq]; exact List.mem_cons_self
  have ⟨_, hsl_p, hsc_pm, hfc_pos⟩ := ((hbm.2.2.2.1 scFin).2.2.2 p0).mp hp0_mem
  dsimp only [scFin] at hsc_pm
  rw [← hp0_toNat] at hsl_p hsc_pm hfc_pos
  have hbm_ne0 : bmTo256 (st.pages.getD pidx0.toNat default).bm ≠ 0#256 :=
    (hawf.2.1 pidx0.toNat hp_lt hsl_p).mp hfc_pos
  have hgd_p := getD_eq_getElem_pm st.pages hp_lt
  have hwords_ne :
      (st.pages[pidx0.toNat]'hp_lt).bm.get 0 ≠ 0#64 ∨
      (st.pages[pidx0.toNat]'hp_lt).bm.get 1 ≠ 0#64 ∨
      (st.pages[pidx0.toNat]'hp_lt).bm.get 2 ≠ 0#64 ∨
      (st.pages[pidx0.toNat]'hp_lt).bm.get 3 ≠ 0#64 :=
    (bmTo256_ne_zero_iff_words _).mp (hgd_p ▸ hbm_ne0)
  have hmul_pidx : BitVec.setWidth 64 pidx0 * 48#64 =
      BitVec.ofNat 64 (48 * pidx0.toNat) := bv32_sw64_mul48_sa pidx0
  have hm_pm :
      (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx0.toNat))
         (st.pages[pidx0.toNat]'hp_lt).toBytes ⋆
       (bytes h st.hdr.toBytes ⋆
        array (t := i32) (h + 176#64) st.slabHeads ⋆
        (region st.poolBase st.prefixPad ⋆
         array (t := i32) (h + 80#64) st.buddyHeads ⋆
         cell (t := i32) (h + 268#64) st.flags ⋆
         pageMetaArray st.metaAddr (st.pages.take pidx0.toNat) ⋆
         pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx0.toNat + 48))
           (st.pages.drop (pidx0.toNat + 1)) ⋆
         dataPagesMem st.dataBase st.pages st.pages.length ⋆
         region st.dataEnd st.tailSlack ⋆ R))) m := by
    unfold heapMem at hm
    rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx0.toNat hp_lt] at hm
    unfold pageMetaCell at hm; unfold HeapState.metaAddr at hm ⊢
    exact sep_cast hm (by ac_rfl)
  clear hm
  generalize hFp_eq :
    (region st.poolBase st.prefixPad ⋆
     array (t := i32) (h + 80#64) st.buddyHeads ⋆
     cell (t := i32) (h + 268#64) st.flags ⋆
     pageMetaArray st.metaAddr (st.pages.take pidx0.toNat) ⋆
     pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx0.toNat + 48))
       (st.pages.drop (pidx0.toNat + 1)) ⋆
     dataPagesMem st.dataBase st.pages st.pages.length ⋆
     region st.dataEnd st.tailSlack ⋆ R) = Fp at hm_pm
  have hm_pm' :
      (bytes h st.hdr.toBytes ⋆
       array (t := i32) (h + 176#64) st.slabHeads ⋆
       bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx0.toNat))
         (st.pages[pidx0.toNat]'hp_lt).toBytes ⋆ Fp) m :=
    sep_cast hm_pm (by ac_rfl)
  clear hm_pm
  dsimp [c0_slab_alloc]
  unfold Func.wp c0_slab_alloc_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hStride; dsimp only [vals, Arg.val, c0SlabStrideSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i ld1 ld2 ld3
          have hld1 : ld1 = (st.pages[pidx0.toNat]'hp_lt).bm.get 1 := by
            dsimp only [ld1]; rw [Nat.add_sub_cancel_left]
            exact pm_toBytes_bm_word (st.pages[pidx0.toNat]'hp_lt) 1
          have hld2 : ld2 = (st.pages[pidx0.toNat]'hp_lt).bm.get 2 := by
            dsimp only [ld2]; rw [Nat.add_sub_cancel_left]
            exact pm_toBytes_bm_word (st.pages[pidx0.toNat]'hp_lt) 2
          have hld3 : ld3 = (st.pages[pidx0.toNat]'hp_lt).bm.get 3 := by
            dsimp only [ld3]; rw [Nat.add_sub_cancel_left]
            exact pm_toBytes_bm_word (st.pages[pidx0.toNat]'hp_lt) 3
          rw [hld1, hld2, hld3]
          apply wp_call_of_spec; apply hFirstBit; dsimp only [vals, Arg.val]
          refine ⟨hwords_ne, fun slot hs256 hbit_t => ?_⟩
          have hbm_list : (⟨[(st.pages[pidx0.toNat]'hp_lt).bm.get 0,
              (st.pages[pidx0.toNat]'hp_lt).bm.get 1,
              (st.pages[pidx0.toNat]'hp_lt).bm.get 2,
              (st.pages[pidx0.toNat]'hp_lt).bm.get 3], rfl⟩ : C0Arr (BitVec 64) 4) =
              (st.pages[pidx0.toNat]'hp_lt).bm := by
            apply C0Arr.ext
            rcases (st.pages[pidx0.toNat]'hp_lt).bm with ⟨l, hl⟩
            rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hl
            rfl
          rw [hbm_list, ← hgd_p] at hbit_t
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hs256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hs256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hs256, ?_⟩
          apply wp_call_of_spec; apply hBitMask; dsimp only [vals, Arg.val]
          refine ⟨hs256, ?_⟩
          dsimp only [lift1, lift2]
          rw [show (0 : BitVec 32).toNat = 0 from rfl,
            show (1 : BitVec 32).toNat = 1 from rfl,
            show (2 : BitVec 32).toNat = 2 from rfl,
            show (3 : BitVec 32).toNat = 3 from rfl]
          have hm_pm_store :
              (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx0.toNat))
                 (st.pages[pidx0.toNat]'hp_lt).toBytes ⋆
               (bytes h st.hdr.toBytes ⋆
                array (t := i32) (h + 176#64) st.slabHeads ⋆ Fp)) m :=
            sep_cast hm_pm' (by ac_rfl)
          clear hm_pm'
          generalize hFp2_eq :
            (bytes h st.hdr.toBytes ⋆
             array (t := i32) (h + 176#64) st.slabHeads ⋆ Fp) = Fp2 at hm_pm_store
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m1 hm1
              rw [← hFp2_eq, ← hFp_eq] at hm1
              have hprep := slab_alloc_fast_prep hawf hsc hp_lt hsl_p hsc_pm
                hfc_pos hs256 hbit_t
              dsimp only at hprep
              rcases hprep with ⟨hslot_lt, hlay1, hbm1, hcov1, hnob1, hfp1,
                hsfb1_o, hldy1, hbm_clr, hup1, hpop_lt, hpnz, hpal, hpfit,
                hlive_none, hlive1, hdata1⟩
              let pm0 := st.pages[pidx0.toNat]'hp_lt
              let nw0 := pm0.bm.get 0 &&& ~~~bmBitMaskVal slot.toNat 0
              let nw1 := pm0.bm.get 1 &&& ~~~bmBitMaskVal slot.toNat 1
              let nw2 := pm0.bm.get 2 &&& ~~~bmBitMaskVal slot.toNat 2
              let nw3 := pm0.bm.get 3 &&& ~~~bmBitMaskVal slot.toNat 3
              let bmNew := mkBm4 nw0 nw1 nw2 nw3
              let pm1 : C0PageMeta := { pm0 with bm := bmNew }
              let pages1 := st.pages.set pidx0.toNat pm1
              let st1 : HeapState := { st with pages := pages1 }
              let p := st.pageAddr pidx0.toNat +
                BitVec.ofNat 64 (slot.toNat * slabStride sc.toNat)
              have hrem_toNat : (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop).toNat =
                  bmPopcount (c0ArrToBm bmNew) := by
                have h0 := popcnt64_le_64 nw0
                have h1 := popcnt64_le_64 nw1
                have h2 := popcnt64_le_64 nw2
                have h3 := popcnt64_le_64 nw3
                unfold popcnt64 at h0 h1 h2 h3
                rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
                rfl
              have hpm1_eq :
                  ({ bm := (((pm0.bm.set 0 nw0).set 1 nw1).set 2 nw2).set 3 nw3,
                     next_page := pm0.next_page, prev_page := pm0.prev_page,
                     run_pages := pm0.run_pages, free_cnt := pm0.free_cnt,
                     state := pm0.state, sc_or_ord := pm0.sc_or_ord } :
                    C0PageMeta) = pm1 := by
                dsimp only [pm1, bmNew]; rw [c0Arr4_set_all]
              have hm1_st : (heapMem st1 ⋆ region p (slabStride sc.toNat) ⋆ R) m1 := by
                have hha1 : st1.hdrAddr = h := hha.symm
                have hpp1 : st1.prefixPad = st.prefixPad := rfl
                have hma1 : st1.metaAddr = st.metaAddr := rfl
                have hdb1 : st1.dataBase = st.dataBase := rfl
                have hde1 : st1.dataEnd = st.dataEnd := rfl
                have hts1 : st1.tailSlack = st.tailSlack := rfl
                unfold heapMem
                rw [hha1, hpp1, hma1, hdb1, hde1, hts1]; dsimp only [st1]
                rw [show pages1.length = st.pages.length by exact List.length_set,
                  pageMetaArray_split_replace_mul st.metaAddr st.pages pm1
                    pidx0.toNat hp_lt]
                dsimp only [lift1, lift2] at hm1
                rw [hpm1_eq, hdata1] at hm1
                unfold pageMetaCell; unfold HeapState.metaAddr at hm1 ⊢
                framecalc using hm1
              clear hm1 hFp_eq hFp2_eq hm_pm_store hbm_list hwords_ne
              -- Join `if (rem == 0) c0_slab_unlink else meta[pidx].free_cnt = rem`.
              refine wp_join_state0 (α := HeapState)
                (fun st2 m2 =>
                  AllocWf st2 h poolBase poolCap ∧
                  SameGeom st st2 ∧
                  st2.liveAt = st.liveAt.insert p (slabStride sc.toNat) ∧
                  (heapMem st2 ⋆ region p (slabStride sc.toNat) ⋆ R) m2)
                ?_ ?_
              · intro _J st2 m2 ⟨hawf2, hgeom2, hlive2, hm2⟩
                have hha2 : h = st2.hdrAddr := hawf2.1.1.2.2.2.2.1
                have hm2_hdr :
                    (bytes h st2.hdr.toBytes ⋆
                     (region st2.poolBase st2.prefixPad ⋆
                      array (t := i32) (h + 80#64) st2.buddyHeads ⋆
                      array (t := i32) (h + 176#64) st2.slabHeads ⋆
                      cell (t := i32) (h + 268#64) st2.flags ⋆
                      pageMetaArray st2.metaAddr st2.pages ⋆
                      dataPagesMem st2.dataBase st2.pages st2.pages.length ⋆
                      region st2.dataEnd st2.tailSlack ⋆
                      region p (slabStride sc.toNat) ⋆ R)) m2 := by
                  unfold heapMem at hm2; rw [← hha2] at hm2; exact sep_cast hm2 (by ac_rfl)
                clear hm2
                generalize hFm2_eq :
                  (region st2.poolBase st2.prefixPad ⋆
                   array (t := i32) (h + 80#64) st2.buddyHeads ⋆
                   array (t := i32) (h + 176#64) st2.slabHeads ⋆
                   cell (t := i32) (h + 268#64) st2.flags ⋆
                   pageMetaArray st2.metaAddr st2.pages ⋆
                   dataPagesMem st2.dataBase st2.pages st2.pages.length ⋆
                   region st2.dataEnd st2.tailSlack ⋆
                   region p (slabStride sc.toNat) ⋆ R) = Fm2 at hm2_hdr
                have hret_eq :
                    st2.hdr.data_base + (BitVec.setWidth 64 pidx0 <<< 12) +
                      BitVec.setWidth 64 slot *
                        BitVec.ofNat 64 (slabStride sc.toNat) = p := by
                  dsimp only [p]
                  rw [hgeom2.2.2.2.2.2.1]
                  unfold HeapState.pageAddr HeapState.dataBase pageSize
                  have h1 : BitVec.setWidth 64 pidx0 <<< 12 =
                      BitVec.ofNat 64 (pidx0.toNat * 4096) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat,
                      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
                  have h2 : BitVec.setWidth 64 slot * BitVec.ofNat 64 (slabStride sc.toNat) =
                      BitVec.ofNat 64 (slot.toNat * slabStride sc.toNat) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, hstr_toNat, BitVec.toNat_ofNat]
                  rw [h1, h2]
                sym =>
                  fsteps
                  tactic =>
                    rename_i m3 hm3
                    rw [← hFm2_eq] at hm3
                    have ⟨hawf3, hlive3⟩ := allocWf_update_telemetry hawf2
                      (st2.hdr.live_allocs + 1#64)
                      (st2.hdr.live_bytes + BitVec.ofNat 64 (slabStride sc.toNat))
                    let hdr3 := C0HeapHdr.set_live_bytes
                      (C0HeapHdr.set_live_allocs st2.hdr
                        (st2.hdr.live_allocs + 1#64))
                      (st2.hdr.live_bytes + BitVec.ofNat 64 (slabStride sc.toNat))
                    let st3 : HeapState := { st2 with hdr := hdr3 }
                    rw [hret_eq]
                    refine Or.inr ⟨hpnz, hpal, hpfit, hlive_none, ?_⟩
                    have hm3_st :
                        (heapMem st3 ⋆ (region p (slabStride sc.toNat) ⋆ R)) m3 :=
                      heapMem_update_hdr hha2 ⟨rfl, rfl, rfl, rfl⟩ (by
                        dsimp only [hdr3]; exact sep_cast hm3 (by ac_rfl))
                    have hm3_inv :
                        (AllocHeapInv h poolBase poolCap
                          (st.liveAt.insert p (slabStride sc.toNat)) ⋆
                         (region p (slabStride sc.toNat) ⋆ R)) m3 :=
                      sep_mono (fun _ hx => ⟨st3, hawf3, hlive3.trans hlive2, hx⟩) hm3_st
                    exact sep_cast hm3_inv (by ac_rfl)
              · intro J hJ
                by_cases hrem0 : nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop = 0#64
                · have hpop0 : bmPopcount (c0ArrToBm bmNew) = 0 := by
                    rw [← hrem_toNat, hrem0]; rfl
                  have hbm0 : bmTo256 bmNew = 0#256 :=
                    (bmTo256_eq_zero_iff bmNew).mpr
                      ((bmPopcount_eq_zero_iff _).mp hpop0)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hUnlink
                      dsimp only [vals, Arg.val]
                      refine ⟨poolBase, poolCap, st1,
                        region p (slabStride sc.toNat) ⋆ R,
                        hlay1, hbm1, hsc,
                        by dsimp only [st1, pages1]; rw [List.length_set]; exact hp_lt,
                        by rw [show st1.pages = pages1 from rfl,
                            getD_set_self_pm st.pages hp_lt pm1]
                           dsimp only [pm1, pm0]; rw [← hgd_p]; exact hsl_p,
                        by rw [show st1.pages = pages1 from rfl,
                            getD_set_self_pm st.pages hp_lt pm1]
                           dsimp only [pm1, pm0]; rw [← hgd_p]; exact hsc_pm,
                        by rw [show st1.pages = pages1 from rfl,
                            getD_set_self_pm st.pages hp_lt pm1]
                           dsimp only [pm1, pm0]; rw [← hgd_p]; exact hfc_pos,
                        sep_cast hm1_st (by ac_rfl), ?_⟩
                      intro st2 m2 hlay2 hbm2 hgeom2 hfp2_hdr _ _ hlen2 hmeta2
                        hp2_sl _ _ hp2_fc hp2_bm hfp2_cnt hcov2 hnob2 hlive2 hm2
                      have hawf2 : AllocWf st2 h poolBase poolCap :=
                        slab_alloc_post_dll (bmPidx := bmNew) hlay2 hbm2 hfp2_hdr hlen2 hmeta2
                          hp2_sl (hp2_bm.trans (by
                            dsimp only [st1, pages1]
                            rw [getD_set_self_pm st.pages hp_lt pm1]))
                          (by rw [hp2_fc, hbm0]; simp)
                          hfp2_cnt hcov2 hnob2 hcov1 hnob1 hfp1 hsfb1_o hldy1
                      sym =>
                        fsteps
                        tactic =>
                          exact hJ st2 m2 ⟨hawf2, hgeom2,
                            hlive2.trans hlive1, sep_cast hm2 (by ac_rfl)⟩
                · have hpop_pos : 0 < bmPopcount (c0ArrToBm bmNew) := by
                    rw [← hrem_toNat]
                    cases h : (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop).toNat with
                    | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hrem0
                    | succ _ => omega
                  have hbm_ne0' : bmTo256 bmNew ≠ 0#256 := fun hz => by
                    have h0 := (bmPopcount_eq_zero_iff _).mpr
                      ((bmTo256_eq_zero_iff bmNew).mp hz)
                    omega
                  have hp_lt1 : pidx0.toNat < pages1.length := by rw [List.length_set]; exact hp_lt
                  unfold heapMem at hm1_st
                  have hha1' : st1.hdrAddr = h := hha.symm
                  have hpp1' : st1.prefixPad = st.prefixPad := rfl
                  have hma1' : st1.metaAddr = st.metaAddr := rfl
                  have hdb1' : st1.dataBase = st.dataBase := rfl
                  have hde1' : st1.dataEnd = st.dataEnd := rfl
                  have hts1' : st1.tailSlack = st.tailSlack := rfl
                  rw [hha1', hpp1', hma1', hdb1', hde1', hts1'] at hm1_st
                  dsimp only [st1] at hm1_st
                  rw [pageMetaArray_split_mul st.metaAddr pages1 pidx0.toNat hp_lt1] at hm1_st
                  unfold pageMetaCell at hm1_st
                  have hm1_fc :
                      (bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx0.toNat))
                         (pages1[pidx0.toNat]'hp_lt1).toBytes ⋆
                       (region st.poolBase st.prefixPad ⋆
                        bytes h st.hdr.toBytes ⋆
                        array (t := i32) (h + 80#64) st.buddyHeads ⋆
                        array (t := i32) (h + 176#64) st.slabHeads ⋆
                        cell (t := i32) (h + 268#64) st.flags ⋆
                        pageMetaArray st.metaAddr (pages1.take pidx0.toNat) ⋆
                        pageMetaArray
                          (st.metaAddr + BitVec.ofNat 64 (48 * pidx0.toNat + 48))
                          (pages1.drop (pidx0.toNat + 1)) ⋆
                        dataPagesMem st.dataBase pages1 st.pages.length ⋆
                        region st.dataEnd st.tailSlack ⋆
                        region p (slabStride sc.toNat) ⋆ R)) m1 := by
                    rw [show pages1.length = st.pages.length by exact List.length_set] at hm1_st
                    unfold HeapState.metaAddr at hm1_st ⊢; exact sep_cast hm1_st (by ac_rfl)
                  clear hm1_st
                  generalize hFfc_eq :
                    (region st.poolBase st.prefixPad ⋆
                     bytes h st.hdr.toBytes ⋆
                     array (t := i32) (h + 80#64) st.buddyHeads ⋆
                     array (t := i32) (h + 176#64) st.slabHeads ⋆
                     cell (t := i32) (h + 268#64) st.flags ⋆
                     pageMetaArray st.metaAddr (pages1.take pidx0.toNat) ⋆
                     pageMetaArray
                       (st.metaAddr + BitVec.ofNat 64 (48 * pidx0.toNat + 48))
                       (pages1.drop (pidx0.toNat + 1)) ⋆
                     dataPagesMem st.dataBase pages1 st.pages.length ⋆
                     region st.dataEnd st.tailSlack ⋆
                     region p (slabStride sc.toNat) ⋆ R) = Ffc at hm1_fc
                  sym =>
                    fsteps
                    tactic =>
                      rename_i m2 hm2
                      rw [← hFfc_eq] at hm2
                      let newFc : BitVec 16 :=
                        BitVec.setWidth 16 (nw0.cpop + nw1.cpop + nw2.cpop + nw3.cpop)
                      have hfc_toNat : newFc.toNat = bmPopcount (c0ArrToBm bmNew) := by
                        dsimp only [newFc]
                        have hlt16 : bmPopcount (c0ArrToBm bmNew) < 2 ^ 16 :=
                          Nat.lt_trans hpop_lt (by omega)
                        rw [BitVec.toNat_setWidth, hrem_toNat, Nat.mod_eq_of_lt hlt16]
                      let pm2 : C0PageMeta := { pm1 with free_cnt := newFc }
                      let pages2 := pages1.set pidx0.toNat pm2
                      let st2 : HeapState := { st1 with pages := pages2 }
                      have hget1 : pages1[pidx0.toNat]'hp_lt1 = pm1 :=
                        List.getElem_set_self hp_lt1
                      have hgd1 : pages1.getD pidx0.toNat default = pm1 :=
                        (getD_eq_getElem_pm pages1 hp_lt1).trans hget1
                      have ⟨hawf2, hgeom2, hlive2, hdata2⟩ :=
                        slab_alloc_fast_set_fc hlay1 hbm1 hcov1 hnob1 hfp1
                          hsfb1_o hldy1
                          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                          hp_lt1 hgd1 rfl
                          (by dsimp only [pm0]; rw [← hgd_p]; exact hsl_p)
                          (by dsimp only [pm0]; rw [← hgd_p]; exact hsc_pm)
                          (by dsimp only [pm0]; rw [← hgd_p]; exact hfc_pos)
                          hfc_toNat hpop_pos hpop_lt hbm_ne0'
                      refine hJ st2 m2 ⟨hawf2, hgeom2, hlive2.trans hlive1, ?_⟩
                      have hha2 : st2.hdrAddr = h := hha.symm
                      have hpp2 : st2.prefixPad = st.prefixPad := rfl
                      have hma2 : st2.metaAddr = st.metaAddr := rfl
                      have hdb2 : st2.dataBase = st.dataBase := rfl
                      have hde2 : st2.dataEnd = st.dataEnd := rfl
                      have hts2 : st2.tailSlack = st.tailSlack := rfl
                      unfold heapMem
                      rw [hha2, hpp2, hma2, hdb2, hde2, hts2]; dsimp only [st2]
                      rw [show pages2.length = st.pages.length by
                          rw [List.length_set, List.length_set],
                        show dataPagesMem st.dataBase pages2 st.pages.length =
                          dataPagesMem st.dataBase pages1 st.pages.length by
                          have hl1 : st1.pages.length = st.pages.length := List.length_set
                          have hdb1 : st1.dataBase = st.dataBase := rfl
                          rw [hl1, hdb1] at hdata2; exact hdata2,
                        pageMetaArray_split_replace_mul st.metaAddr pages1
                          pm2 pidx0.toNat hp_lt1]
                      rw [hget1] at hm2
                      unfold pageMetaCell; unfold HeapState.metaAddr at hm2 ⊢
                      framecalc using hm2

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_alloc`. -/
theorem c0_slab_alloc_wp (Γ : Env)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hBuddyAlloc : Γ.Has "c0_buddy_alloc" c0BuddyAllocSpec)
    (hCount : Γ.Has "c0_slab_count" c0SlabCountSpec)
    (hInitWord : Γ.Has "c0_slab_init_word" c0SlabInitWordSpec)
    (hPush : Γ.Has "c0_slab_push" c0SlabPushSpec)
    (hFirstBit : Γ.Has "c0_bm_first_bit" c0BmFirstBitSpec)
    (hBitMask : Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec)
    (hUnlink : Γ.Has "c0_slab_unlink" c0SlabUnlinkSpec) :
    ∀ (xs : Tup Val c0_slab_alloc.as) (m : Mem 64) (Q : Post c0_slab_alloc.rs) (X : XPost),
    c0SlabAllocSpec xs m Q X → Func.wp Γ c0_slab_alloc.body xs m Q X := by
  dsimp [c0_slab_alloc]
  rintro ⟨h, sc, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hsc, hm_inv, hQ⟩
  rcases sep_ex_l.mp hm_inv with ⟨st, hm_s⟩
  rcases sep_pure_l.mp hm_s with ⟨hawf, hm_s⟩
  rcases sep_pure_l.mp hm_s with ⟨hlive_eq, hm⟩
  subst hlive_eq
  by_cases hnil : st.slabHeads.getD sc.toNat nilPage = nilPage
  · exact c0_slab_alloc_slow_wp Γ hStride hBuddyAlloc hCount hInitWord hPush hawf hsc hnil hm hQ
  · exact c0_slab_alloc_fast_wp Γ hStride hFirstBit hBitMask hUnlink hawf hsc hnil hm hQ

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
