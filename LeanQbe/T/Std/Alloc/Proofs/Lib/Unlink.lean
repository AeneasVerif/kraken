/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
public import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import Kraken.Separation

/-!
# Shared Doubly-Linked List Unlink Pure & WP Helpers (`Proofs/Lib/Unlink.lean`)

Factors the common pure `C0PageMeta` / `PageDll` / `BuddyMetaWf` preservation proofs and WP
separation-logic stepping shared between `c0_buddy_unlink` (Phase 1a) and `c0_slab_unlink`
(Phase 1b).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Spec
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Neighbor Relinking, `DllFamilyWf`, & Header Updates -/

/-- The 5 metadata/payload-shape fields preserved across neighbor relinking. -/
@[expose] def Meta5Eq (a b : C0PageMeta) : Prop :=
  a.state = b.state ∧ a.sc_or_ord = b.sc_or_ord ∧ a.run_pages = b.run_pages ∧
  a.free_cnt = b.free_cnt ∧ a.bm = b.bm

/-- Step 1 of C0 DLL unlink: update `meta[prev].next_page := next` when `prev ≠ nilPage`. -/
@[expose] noncomputable def unlinkPages1 (pages : List C0PageMeta) (prev next : BitVec 32) :
    List C0PageMeta :=
  if prev ≠ nilPage then
    pages.set prev.toNat { pages.getD prev.toNat default with next_page := next }
  else pages

/-- Step 2 of C0 DLL unlink: update `pages1[next].prev_page := prev` when `next ≠ nilPage`. -/
@[expose] noncomputable def unlinkPages2 (pages : List C0PageMeta) (prev next : BitVec 32) :
    List C0PageMeta :=
  let pages1 := unlinkPages1 pages prev next
  if next ≠ nilPage then
    pages1.set next.toNat { pages1.getD next.toNat default with prev_page := prev }
  else pages1

/-- Updated heap header after DLL unlink (`buddy_nonempty` vs `slab_nonempty`). -/
@[expose] noncomputable def unlinkHdr (isSlab : Bool) (hdr : C0HeapHdr) (idx : Nat)
    (prev next : BitVec 32) : C0HeapHdr :=
  if prev = nilPage ∧ next = nilPage then
    if isSlab then
      hdr.set_slab_nonempty (hdr.slab_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 idx))
    else
      hdr.set_buddy_nonempty (hdr.buddy_nonempty &&& ~~~(1#64 <<< BitVec.ofNat 64 idx))
  else hdr

theorem unlinkPages1_len (pages : List C0PageMeta) (prev next : BitVec 32) :
    (unlinkPages1 pages prev next).length = pages.length := by
  dsimp only [unlinkPages1]; split <;> simp

theorem unlinkPages2_len (pages : List C0PageMeta) (prev next : BitVec 32) :
    (unlinkPages2 pages prev next).length = pages.length := by
  dsimp only [unlinkPages2]; split <;> simp [unlinkPages1_len]

private theorem set_link_props (dataBase : BitVec 64) (len : Nat) {pages : List C0PageMeta}
    (hbw : PagesBlockWf pages) (idx : Nat) (pm : C0PageMeta)
    (hm5 : Meta5Eq pm (pages.getD idx default))
    (hpm : pageMem dataBase idx pm = pageMem dataBase idx (pages.getD idx default)) :
    let ps := pages.set idx pm
    (∀ j, Meta5Eq (ps.getD j default) (pages.getD j default)) ∧
    PagesBlockWf ps ∧
    freePagesCount ps = freePagesCount pages ∧
    dataPagesMem dataBase ps len = dataPagesMem dataBase pages len :=
  ⟨fun j => meta5_set_same pm hm5.1 hm5.2.1 hm5.2.2.1 hm5.2.2.2.1 hm5.2.2.2.2 j,
   PagesBlockWf.set_same_meta hbw pm hm5.1 hm5.2.1 hm5.2.2.1 hm5.2.2.2.1 hm5.2.2.2.2,
   freePagesCount_set_same_state pm hm5.1 hm5.2.1,
   dataPagesMem_set_same_pageMem dataBase pages pm hpm len⟩

theorem unlinkPages2_props (dataBase : BitVec 64) {pages : List C0PageMeta}
    (hbw : PagesBlockWf pages) (prev next : BitVec 32) :
    let pages2 := unlinkPages2 pages prev next
    (∀ j, Meta5Eq (pages2.getD j default) (pages.getD j default)) ∧
    PagesBlockWf pages2 ∧
    freePagesCount pages2 = freePagesCount pages ∧
    dataPagesMem dataBase pages2 pages.length = dataPagesMem dataBase pages pages.length := by
  have p1 : (∀ j, Meta5Eq ((unlinkPages1 pages prev next).getD j default) (pages.getD j default)) ∧
      PagesBlockWf (unlinkPages1 pages prev next) ∧
      freePagesCount (unlinkPages1 pages prev next) = freePagesCount pages ∧
      dataPagesMem dataBase (unlinkPages1 pages prev next) pages.length =
        dataPagesMem dataBase pages pages.length := by
    dsimp only [unlinkPages1]; split
    · exact set_link_props dataBase pages.length hbw prev.toNat
        { pages.getD prev.toNat default with next_page := next } ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
    · exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, hbw, rfl, rfl⟩
  dsimp only [unlinkPages2]; split
  · obtain ⟨m2, hbw2, hfp2, hd2⟩ := set_link_props dataBase pages.length p1.2.1 next.toNat
      { (unlinkPages1 pages prev next).getD next.toNat default with prev_page := prev }
      ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
    refine ⟨fun j => ?_, hbw2, hfp2.trans p1.2.2.1, hd2.trans p1.2.2.2⟩
    have ⟨a1, a2, a3, a4, a5⟩ := m2 j; have ⟨b1, b2, b3, b4, b5⟩ := p1.1 j
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩
  · exact p1

theorem pages3_meta5_ne {pages2 pages : List C0PageMeta} {pidx : Nat} (pmClr : C0PageMeta)
    (hmeta2 : ∀ j, Meta5Eq (pages2.getD j default) (pages.getD j default)) :
    ∀ j, j < pages.length → j ≠ pidx →
      Meta5Eq ((pages2.set pidx pmClr).getD j default) (pages.getD j default) := fun j _ hne => by
  dsimp only [Meta5Eq] at hmeta2 ⊢; rw [getD_set_ne_pm pages2 hne pmClr]; exact hmeta2 j

theorem unlinkHdr_fields (isSlab : Bool) (hdr : C0HeapHdr) (idx : Nat) (prev next : BitVec 32) :
    let hdr' := unlinkHdr isSlab hdr idx prev next
    hdr'.pool_base = hdr.pool_base ∧ hdr'.pool_cap = hdr.pool_cap ∧
    hdr'.meta_ptr = hdr.meta_ptr ∧ hdr'.data_base = hdr.data_base ∧
    hdr'.data_end = hdr.data_end ∧ hdr'.live_allocs = hdr.live_allocs ∧
    hdr'.live_bytes = hdr.live_bytes ∧ hdr'.num_pages = hdr.num_pages ∧
    hdr'.free_pages = hdr.free_pages ∧
    (isSlab = false → hdr'.slab_nonempty = hdr.slab_nonempty) ∧
    (isSlab = true → hdr'.buddy_nonempty = hdr.buddy_nonempty) := by
  dsimp only [unlinkHdr]
  cases isSlab <;> split <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun h => by first | exact Bool.noConfusion h | rfl,
      fun h => by first | exact Bool.noConfusion h | rfl⟩

/-- Generic `PageDll` + bitmask family well-formedness parameterized by cell predicate `P`. -/
@[expose] def DllFamilyWf {N : Nat} (pages : List C0PageMeta) (nonempty : BitVec 64)
    (heads : List (BitVec 32)) (lists : Fin N → List Nat)
    (P : C0PageMeta → Nat → Prop) : Prop :=
  (∀ k : Fin N,
    PageDll pages nilPage (heads.getD k.val nilPage) (lists k) ∧
    (lists k).Nodup ∧
    nonempty.getLsbD k.val = decide (lists k ≠ []) ∧
    (∀ i, i ∈ lists k ↔ i < pages.length ∧ P (pages.getD i default) k.val)) ∧
  (∀ k, N ≤ k → k < 64 → nonempty.getLsbD k = false)

/-- Update active and inactive `DllFamilyWf` across unlinking `pidx` from `idxFin` with `pmClr`. -/
theorem dllFamily_unlink_pair {N M : Nat} {pages : List C0PageMeta} {ne1 ne2 : BitVec 64}
    {heads1 heads2 : List (BitVec 32)} {lists1 : Fin N → List Nat} {lists2 : Fin M → List Nat}
    {P : C0PageMeta → Nat → Prop} {Q : C0PageMeta → Nat → Prop}
    (hfam1 : DllFamilyWf pages ne1 heads1 lists1 P)
    (hfam2 : DllFamilyWf pages ne2 heads2 lists2 Q)
    (hN64 : N ≤ 64) (hlen_h1 : heads1.length = N) (hlen_max : pages.length ≤ maxPages)
    {pidx : BitVec 32} (hp_lt : pidx.toNat < pages.length) (idxFin : Fin N)
    (hp_mem : pidx.toNat ∈ lists1 idxFin) (pmClr : C0PageMeta)
    (hPQ_disj : ∀ pm k1 k2, P pm k1 → Q pm k2 → False)
    (hP_disj : ∀ pm k1 k2, P pm k1 → P pm k2 → k1 = k2)
    (hP_meta : ∀ pm1 pm2 k, Meta5Eq pm1 pm2 → (P pm1 k ↔ P pm2 k))
    (hQ_meta : ∀ pm1 pm2 c, Meta5Eq pm1 pm2 → (Q pm1 c ↔ Q pm2 c))
    (hmeta3 : ∀ j, j < pages.length → j ≠ pidx.toNat →
      Meta5Eq (((unlinkPages2 pages (pages[pidx.toNat]'hp_lt).prev_page
        (pages[pidx.toNat]'hp_lt).next_page).set pidx.toNat pmClr).getD j default)
        (pages.getD j default))
    (hp3_notP : ∀ k : Fin N, ¬P pmClr k.val)
    (hp3_notQ : ∀ c : Fin M, ¬Q pmClr c.val) :
    let prev := (pages[pidx.toNat]'hp_lt).prev_page
    let next := (pages[pidx.toNat]'hp_lt).next_page
    let pages3 := (unlinkPages2 pages prev next).set pidx.toNat pmClr
    let heads1' := if prev ≠ nilPage then heads1 else heads1.set idxFin.val next
    let ne1' :=
      if prev = nilPage ∧ next = nilPage then ne1 &&& ~~~(1#64 <<< BitVec.ofNat 64 idxFin.val)
      else ne1
    ∃ pre suf,
      lists1 idxFin = pre ++ pidx.toNat :: suf ∧
      DllFamilyWf pages3 ne1' heads1' (fun k => if k = idxFin then pre ++ suf else lists1 k) P ∧
      DllFamilyWf pages3 ne2 heads2 lists2 Q := by
  dsimp only
  let prev := (pages[pidx.toNat]'hp_lt).prev_page
  let next := (pages[pidx.toNat]'hp_lt).next_page
  let pages2 := unlinkPages2 pages prev next
  let pages3 := pages2.set pidx.toNat pmClr
  let heads1' := if prev ≠ nilPage then heads1 else heads1.set idxFin.val next
  let ne1' :=
    if prev = nilPage ∧ next = nilPage then ne1 &&& ~~~(1#64 <<< BitVec.ofNat 64 idxFin.val)
    else ne1
  have hp_lt2 : pidx.toNat < pages2.length := by rw [unlinkPages2_len]; exact hp_lt
  have hlen3 : pages3.length = pages.length := by simp [pages3, pages2, unlinkPages2_len]
  have hp3_self : pages3.getD pidx.toNat default = pmClr := getD_set_self_pm pages2 hp_lt2 pmClr
  have idx_lt : idxFin.val < 64 := Nat.lt_of_lt_of_le idxFin.isLt hN64
  obtain ⟨pre, suf, _, hsplit, hnd_ps, hmem_ps, hdll3, _, hpn_nil, hdisj_pres⟩ :=
    PageDll.unlink hlen_max (hfam1.1 idxFin).1 (hfam1.1 idxFin).2.1 hp_mem pmClr
  refine ⟨pre, suf, hsplit, ⟨fun k => ?_, fun k hk1 hk2 => ?_⟩, ⟨fun c => ?_, hfam2.2⟩⟩
  · by_cases hkeq : k = idxFin
    · refine ⟨by
        simp only [hkeq, ↓reduceIte]
        by_cases hpn : (pages[pidx.toNat]'hp_lt).prev_page = nilPage <;>
          simpa [pages3, pages2, unlinkPages2, unlinkPages1, hpn,
            List.getD_eq_getElem?_getD, hlen_h1] using hdll3,
        by simp only [hkeq, ↓reduceIte]; exact hnd_ps, ?_, fun j => ?_⟩
      · simp only [hkeq, ↓reduceIte]; change ne1'.getLsbD idxFin.val = decide (pre ++ suf ≠ [])
        dsimp only [ne1']; split
        · rename_i hpn; rw [hpn_nil.mp hpn, bv64_and_not_shl_getLsbD _ idx_lt idxFin.val idx_lt]
          simp
        · rename_i hnpn
          have hne_ps : pre ++ suf ≠ [] := fun h0 => hnpn (hpn_nil.mpr h0)
          have hne_old : lists1 idxFin ≠ [] := fun h0 => by rw [h0] at hp_mem; nomatch hp_mem
          simpa [hne_old, hne_ps] using (hfam1.1 idxFin).2.2.1
      · simp only [hkeq, ↓reduceIte]; rw [hlen3, hmem_ps j]; constructor
        · rintro ⟨hjm, hjne⟩
          have ⟨hjlt, hjP⟩ := ((hfam1.1 idxFin).2.2.2 j).mp hjm
          exact ⟨hjlt, (hP_meta _ _ idxFin.val (hmeta3 j hjlt hjne)).mpr hjP⟩
        · rintro ⟨hjlt, hjP⟩
          have hjne : j ≠ pidx.toNat := fun heq => by
            subst heq; rw [hp3_self] at hjP; exact hp3_notP idxFin hjP
          exact ⟨((hfam1.1 idxFin).2.2.2 j).mpr
            ⟨hjlt, (hP_meta _ _ idxFin.val (hmeta3 j hjlt hjne)).mp hjP⟩, hjne⟩
    · have hk_ne : k.val ≠ idxFin.val := fun heq => hkeq (Fin.ext heq)
      have hk_lt : k.val < 64 := Nat.lt_of_lt_of_le k.isLt hN64
      have hhd_k : heads1'.getD k.val nilPage = heads1.getD k.val nilPage := by
        dsimp only [heads1']; split
        · rfl
        · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk_ne)]
      have hdisj_k : ∀ y ∈ lists1 k, y ∉ lists1 idxFin := fun y hyk hyo =>
        hk_ne (hP_disj _ _ _ ((hfam1.1 k).2.2.2 y |>.mp hyk).2
          ((hfam1.1 idxFin).2.2.2 y |>.mp hyo).2)
      refine ⟨by
        simp only [hkeq, ↓reduceIte]; rw [hhd_k]; exact hdisj_pres _ _ hdisj_k (hfam1.1 k).1,
        by simp only [hkeq, ↓reduceIte]; exact (hfam1.1 k).2.1, ?_, fun j => ?_⟩
      · simp only [hkeq, ↓reduceIte]; change ne1'.getLsbD k.val = decide (lists1 k ≠ [])
        dsimp only [ne1']; split
        · rw [bv64_and_not_shl_getLsbD _ idx_lt k.val hk_lt, decide_eq_true hk_ne, Bool.and_true]
          exact (hfam1.1 k).2.2.1
        · exact (hfam1.1 k).2.2.1
      · simp only [hkeq, ↓reduceIte]; rw [hlen3]; constructor
        · intro hjm; have ⟨hjlt, hjP⟩ := ((hfam1.1 k).2.2.2 j).mp hjm
          exact ⟨hjlt, (hP_meta _ _ k.val
            (hmeta3 j hjlt (fun heq => hdisj_k j hjm (heq ▸ hp_mem)))).mpr hjP⟩
        · rintro ⟨hjlt, hjP⟩
          have hjne : j ≠ pidx.toNat := fun heq => by
            subst heq; rw [hp3_self] at hjP; exact hp3_notP k hjP
          exact ((hfam1.1 k).2.2.2 j).mpr ⟨hjlt, (hP_meta _ _ k.val (hmeta3 j hjlt hjne)).mp hjP⟩
  · change ne1'.getLsbD k = false; dsimp only [ne1']; split
    · rw [bv64_and_not_shl_getLsbD _ idx_lt k hk2, hfam1.2 k hk1 hk2, Bool.false_and]
    · exact hfam1.2 k hk1 hk2
  · have hdisj_c : ∀ y ∈ lists2 c, y ∉ lists1 idxFin := fun y hyc hyo =>
      hPQ_disj _ _ _ ((hfam1.1 idxFin).2.2.2 y |>.mp hyo).2 ((hfam2.1 c).2.2.2 y |>.mp hyc).2
    refine ⟨hdisj_pres _ _ hdisj_c (hfam2.1 c).1, (hfam2.1 c).2.1, (hfam2.1 c).2.2.1, fun j => by
      rw [hlen3]; constructor
      · intro hjm; have ⟨hjlt, hjQ⟩ := ((hfam2.1 c).2.2.2 j).mp hjm
        exact ⟨hjlt, (hQ_meta _ _ c.val
          (hmeta3 j hjlt (fun heq => hdisj_c j hjm (heq ▸ hp_mem)))).mpr hjQ⟩
      · rintro ⟨hjlt, hjQ⟩
        have hjne : j ≠ pidx.toNat := fun heq => by
          subst heq; rw [hp3_self] at hjQ; exact hp3_notQ c hjQ
        exact ((hfam2.1 c).2.2.2 j).mpr ⟨hjlt, (hQ_meta _ _ c.val (hmeta3 j hjlt hjne)).mp hjQ⟩⟩

/-- Update active and inactive `DllFamilyWf` across pushing `pidx` to the head of `idxFin`. -/
theorem dllFamily_push_pair {N M : Nat} {pages pagesF : List C0PageMeta} {ne1 ne2 : BitVec 64}
    {heads1 heads2 : List (BitVec 32)} {lists1 : Fin N → List Nat} {lists2 : Fin M → List Nat}
    {P Q : C0PageMeta → Nat → Prop} (hfam1 : DllFamilyWf pages ne1 heads1 lists1 P)
    (hfam2 : DllFamilyWf pages ne2 heads2 lists2 Q) (hN64 : N ≤ 64)
    {pidx : BitVec 32} (hp_lt : pidx.toNat < pages.length) (idxFin : Fin N)
    (hidx_heads : idxFin.val < heads1.length) (hlenF : pagesF.length = pages.length)
    (hFdll : PageDll pagesF nilPage pidx (pidx.toNat :: lists1 idxFin))
    (hFother : ∀ k : Fin N, k ≠ idxFin →
      PageDll pagesF nilPage (heads1.getD k.val nilPage) (lists1 k))
    (hF2 : ∀ c : Fin M, PageDll pagesF nilPage (heads2.getD c.val nilPage) (lists2 c))
    (hp_not1 : ∀ k : Fin N, pidx.toNat ∉ lists1 k) (hp_not2 : ∀ c : Fin M, pidx.toNat ∉ lists2 c)
    (hP_disj : ∀ pm k1 k2, P pm k1 → P pm k2 → k1 = k2)
    (hP_meta : ∀ pm1 pm2 k, Meta5Eq pm1 pm2 → (P pm1 k ↔ P pm2 k))
    (hQ_meta : ∀ pm1 pm2 c, Meta5Eq pm1 pm2 → (Q pm1 c ↔ Q pm2 c))
    (hmetaF : ∀ j, j < pages.length → j ≠ pidx.toNat →
      Meta5Eq (pagesF.getD j default) (pages.getD j default))
    (hp_P : P (pagesF.getD pidx.toNat default) idxFin.val)
    (hp_notQ : ∀ c : Fin M, ¬Q (pagesF.getD pidx.toNat default) c.val) :
    let heads1' := heads1.set idxFin.val pidx
    let ne1' := ne1 ||| (1#64 <<< BitVec.ofNat 64 idxFin.val)
    DllFamilyWf pagesF ne1' heads1'
      (fun k => if k = idxFin then pidx.toNat :: lists1 k else lists1 k) P ∧
    DllFamilyWf pagesF ne2 heads2 lists2 Q := by
  have idx_lt : idxFin.val < 64 := Nat.lt_of_lt_of_le idxFin.isLt hN64
  let heads1' := heads1.set idxFin.val pidx
  refine ⟨⟨fun k => ?_, fun k hk1 hk2 => ?_⟩, ⟨fun c => ?_, hfam2.2⟩⟩
  · by_cases hkeq : k = idxFin
    · subst hkeq
      have hgd : heads1'.getD k.val nilPage = pidx := by
        simp [heads1', List.getD_eq_getElem?_getD, hidx_heads]
      refine ⟨by
          dsimp only; rw [ite_eq_left rfl]
          change PageDll pagesF nilPage (heads1'.getD k.val nilPage) _; rw [hgd]; exact hFdll,
        by simpa using List.nodup_cons.mpr ⟨hp_not1 k, (hfam1.1 k).2.1⟩, ?_, fun i => ?_⟩
      · simp only [↓reduceIte, bv64_or_shl_getLsbD _ idx_lt k.val idx_lt]; simp
      · simp only [↓reduceIte, List.mem_cons, hlenF]; constructor
        · rintro (rfl | him)
          · exact ⟨hp_lt, hp_P⟩
          · have ⟨hilt, hiP⟩ := ((hfam1.1 k).2.2.2 i).mp him
            exact ⟨hilt, (hP_meta _ _ k.val
              (hmetaF i hilt (fun heq => hp_not1 k (heq ▸ him)))).mpr hiP⟩
        · rintro ⟨hilt, hiP⟩
          by_cases hieq : i = pidx.toNat
          · exact Or.inl hieq
          · exact Or.inr (((hfam1.1 k).2.2.2 i).mpr
              ⟨hilt, (hP_meta _ _ k.val (hmetaF i hilt hieq)).mp hiP⟩)
    · have hk_ne : k.val ≠ idxFin.val := fun heq => hkeq (Fin.ext heq)
      have hk_lt : k.val < 64 := Nat.lt_of_lt_of_le k.isLt hN64
      have hgd : heads1'.getD k.val nilPage = heads1.getD k.val nilPage := by
        simp [heads1', List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk_ne)]
      refine ⟨by
          dsimp only; rw [ite_eq_right hkeq]
          change PageDll pagesF nilPage (heads1'.getD k.val nilPage) _
          rw [hgd]; exact hFother k hkeq,
        by simpa [hkeq] using (hfam1.1 k).2.1, ?_, fun i => ?_⟩
      · simp only [hkeq, ↓reduceIte, bv64_or_shl_getLsbD _ idx_lt k.val hk_lt,
          decide_eq_false hk_ne, Bool.or_false]; exact (hfam1.1 k).2.2.1
      · simp only [hkeq, ↓reduceIte, hlenF]; constructor
        · intro him; have ⟨hilt, hiP⟩ := ((hfam1.1 k).2.2.2 i).mp him
          exact ⟨hilt, (hP_meta _ _ k.val (hmetaF i hilt (fun heq => hp_not1 k (heq ▸ him)))).mpr
            hiP⟩
        · rintro ⟨hilt, hiP⟩
          have hine : i ≠ pidx.toNat := fun heq => by
            subst heq; exact hk_ne (hP_disj _ _ _ hiP hp_P)
          exact ((hfam1.1 k).2.2.2 i).mpr ⟨hilt, (hP_meta _ _ k.val (hmetaF i hilt hine)).mp hiP⟩
  · rw [bv64_or_shl_getLsbD _ idx_lt k hk2, decide_eq_false (by omega), Bool.or_false]
    exact hfam1.2 k hk1 hk2
  · refine ⟨hF2 c, (hfam2.1 c).2.1, (hfam2.1 c).2.2.1, fun i => by
      rw [hlenF]; constructor
      · intro him; have ⟨hilt, hiQ⟩ := ((hfam2.1 c).2.2.2 i).mp him
        exact ⟨hilt, (hQ_meta _ _ c.val (hmetaF i hilt (fun heq => hp_not2 c (heq ▸ him)))).mpr
          hiQ⟩
      · rintro ⟨hilt, hiQ⟩
        have hine : i ≠ pidx.toNat := fun heq => by subst heq; exact hp_notQ c hiQ
        exact ((hfam2.1 c).2.2.2 i).mpr ⟨hilt, (hQ_meta _ _ c.val (hmetaF i hilt hine)).mp hiQ⟩⟩


/-! ## 2. Shared QBE Unlink AST Shapes & WP Branch Proofs -/

/-- Shared QBE AST fragment setting `meta[cellIdx].{next_page|prev_page} = val`. -/
@[expose] def setMetaLinkExpr (metaPtr : BitVec 64) (cellIdx val : BitVec 32) (off : BitVec 64)
    (J : Cont []) : Expr Val Cont [] :=
  .let_ ⟨OpCode.zext 32 64, (Arg.var cellIdx, ())⟩ fun p =>
    .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 48, ())⟩ fun p =>
      .let_ ⟨OpCode.add i64, (Arg.var metaPtr, Arg.var p.fst, ())⟩ fun p =>
        .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm off, ())⟩ fun p =>
          .store (t := i32) (Arg.var val) (Arg.var p.fst) (.jump J ())

/-- QBE AST of `if (next != C0_NIL_PAGE) { meta[next].prev_page = prev; }`. -/
@[expose] def unlinkNextExpr (metaPtr : BitVec 64) (prev next : BitVec 32) (J : Cont []) :
    Expr Val Cont [] :=
  .let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var next, Arg.imm 4294967295, ())⟩ fun p =>
    .jnz (Arg.var p.fst) (setMetaLinkExpr metaPtr next prev 36#64 J) (.jump J ())

/-- QBE AST of `if (prev != NIL) { meta[prev].next_page = next; } else { ... }`. -/
@[expose] def unlinkPrevExpr (h : BitVec 64) (idx : BitVec 32) (metaPtr : BitVec 64)
    (prev next : BitVec 32) (headOff neOff : BitVec 64) (J : Cont []) : Expr Val Cont [] :=
  .let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var prev, Arg.imm 4294967295, ())⟩ fun p =>
    .jnz (Arg.var p.fst) (setMetaLinkExpr metaPtr prev next 32#64 J)
      (.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm headOff, ())⟩ fun p =>
        .let_ ⟨OpCode.zext 32 64, (Arg.var idx, ())⟩ fun p_1 =>
          .let_ ⟨OpCode.mul i64, (Arg.var p_1.fst, Arg.imm 4, ())⟩ fun p_2 =>
            .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p_2.fst, ())⟩ fun p =>
              .store (t := i32) (Arg.var next) (Arg.var p.fst)
                (.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => .jump J ()) Blocks.nil)
                  fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      (Arg.var next, Arg.imm 4294967295, ())⟩ fun p =>
                    .jnz (Arg.var p.fst)
                      (.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm neOff, ())⟩ fun p =>
                        .load i64 (Arg.var p.fst) fun ld =>
                          .let_ ⟨OpCode.zext 32 64, (Arg.var idx, ())⟩ fun p =>
                            .let_ ⟨OpCode.shl i64, (Arg.imm 1, Arg.var p.fst, ())⟩ fun p =>
                              .let_ ⟨OpCode.not i64, (Arg.var p.fst, ())⟩ fun p =>
                                .let_ ⟨OpCode.and i64, (Arg.var ld, Arg.var p.fst, ())⟩ fun p =>
                                  .let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm neOff, ())⟩ fun p_3 =>
                                    .store (t := i64) (Arg.var p.fst) (Arg.var p_3.fst)
                                      (.jump Js.fst ()))
                      (.jump Js.fst ())))

private theorem wp_setMetaLink (Γ : Env) (Q : Post []) (X : XPost) (J : Cont [])
    (isPrevField : Bool) {metaAddr : BitVec 64} {cellIdx val : BitVec 32}
    {pages : List C0PageMeta} {Rfix : Mem 64 → Prop} {m : Mem 64}
    (hlt : cellIdx.toNat < pages.length)
    (hm : (pageMetaArray metaAddr pages ⋆ Rfix) m)
    (hJ : ∀ (_ : Unit) m',
      let pm := pages[cellIdx.toNat]'hlt
      let pm' := if isPrevField then { pm with prev_page := val } else { pm with next_page := val }
      (pageMetaArray metaAddr (pages.set cellIdx.toNat pm') ⋆ Rfix) m' → J () m') :
    wp Γ Q X (setMetaLinkExpr metaAddr cellIdx val (if isPrevField then 36#64 else 32#64) J)
      m := by
  have hmul : BitVec.setWidth 64 cellIdx * 48#64 = BitVec.ofNat 64 (48 * cellIdx.toNat) :=
    bv32_sw64_mul48 cellIdx
  rw [pageMetaArray_split_mul metaAddr pages cellIdx.toNat hlt] at hm
  unfold pageMetaCell at hm
  have hm_cell :
      (bytes (metaAddr + BitVec.setWidth 64 cellIdx * 48#64) (pages[cellIdx.toNat]'hlt).toBytes ⋆
       (pageMetaArray metaAddr (pages.take cellIdx.toNat) ⋆
        pageMetaArray (metaAddr + BitVec.ofNat 64 (48 * cellIdx.toNat + 48))
          (pages.drop (cellIdx.toNat + 1)) ⋆ Rfix)) m := by rw [hmul]; framecalc using hm
  clear hm
  dsimp only [setMetaLinkExpr]
  cases isPrevField <;> try simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    sym => fsteps; tactic =>
      rename_i m' hm'
      refine hJ () m' ?_
      rw [pageMetaArray_split_replace_mul metaAddr pages _ cellIdx.toNat hlt]
      rw [hmul] at hm'; unfold pageMetaCell; framecalc using hm'

private theorem wp_unlink_next_branch (Γ : Env) (Q : Post []) (X : XPost) (J : Cont [])
    {metaAddr : BitVec 64} {prev next : BitVec 32} {pages1 : List C0PageMeta}
    {Rfix : Mem 64 → Prop} {m1 : Mem 64}
    (hnext_lt : next ≠ nilPage → next.toNat < pages1.length)
    (hm1 : (pageMetaArray metaAddr pages1 ⋆ Rfix) m1)
    (hJ : ∀ (_ : Unit) m2,
      (pageMetaArray metaAddr (if next ≠ nilPage then
        pages1.set next.toNat { pages1.getD next.toNat default with prev_page := prev }
        else pages1) ⋆ Rfix) m2 → J () m2) :
    wp Γ Q X (unlinkNextExpr metaAddr prev next J) m1 := by
  dsimp only [unlinkNextExpr]
  by_cases hnn : next = nilPage
  · have hnn_bv : next = 0xFFFFFFFF#32 := hnn
    sym => fsteps; tactic => exact hJ () m1 (by simp [hnn]; exact hm1)
  · have hn_lt1 : next.toNat < pages1.length := hnext_lt hnn
    have hnn_bv : next ≠ 0xFFFFFFFF#32 := hnn
    sym => fsteps_nogrp; ftactic =>
      refine wp_setMetaLink Γ Q X J true hn_lt1 hm1 fun () m2 hm2 => hJ () m2 ?_
      rw [ite_eq_left hnn, getD_eq_getElem_pm pages1 hn_lt1]; exact hm2

private theorem wp_unlink_prev_branch (Γ : Env) (Q : Post []) (X : XPost) (J : Cont [])
    (isSlab : Bool) (h metaAddr : BitVec 64) (idx prev next : BitVec 32)
    (hdr : C0HeapHdr) (heads : List (BitVec 32)) (pages : List C0PageMeta)
    {Rrest : Mem 64 → Prop} {m : Mem 64}
    (hprev_lt : prev ≠ nilPage → prev.toNat < pages.length)
    (hidx_heads : idx.toNat < heads.length)
    (hidx_lt : idx.toNat < (if isSlab then 23 else 24))
    (hm : (bytes h hdr.toBytes ⋆
      array (t := i32) (h + if isSlab then 176#64 else 80#64) heads ⋆
      pageMetaArray metaAddr pages ⋆ Rrest) m)
    (hJ : ∀ (_ : Unit) m1,
      (bytes h (unlinkHdr isSlab hdr idx.toNat prev next).toBytes ⋆
       array (t := i32) (h + if isSlab then 176#64 else 80#64)
         (if prev ≠ nilPage then heads else heads.set idx.toNat next) ⋆
       pageMetaArray metaAddr (unlinkPages1 pages prev next) ⋆ Rrest) m1 → J () m1) :
    wp Γ Q X
      (unlinkPrevExpr h idx metaAddr prev next
        (if isSlab then 176#64 else 80#64) (if isSlab then 48#64 else 40#64) J) m := by
  dsimp only [unlinkPrevExpr]
  by_cases hpn : prev = nilPage
  · have hp1_eq : unlinkPages1 pages prev next = pages := by simp [unlinkPages1, hpn]
    have hheads1_eq : (if prev ≠ nilPage then heads else heads.set idx.toNat next) =
        heads.set idx.toNat next := by simp [hpn]
    have hpn_bv : prev = 0xFFFFFFFF#32 := hpn
    cases isSlab <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidx_lt hm hJ ⊢
    all_goals
      sym => fsteps_nogrp; ftactic =>
        rename_i m_hd pk pk_h _ hm_hd
        refine wp_join_state0 (α := Unit) (fun () m' => J () m')
          (fun _ () _ h => h) (fun J_in hJ_in => ?_)
        by_cases hnn : next = nilPage
        · have hnn_bv : next = 0xFFFFFFFF#32 := hnn
          sym => fsteps; tactic =>
            rename_i m_ne hm_ne
            refine hJ_in () m_ne (hJ () m_ne ?_)
            rw [hp1_eq, hheads1_eq]
            simp only [unlinkHdr, hpn, hnn, ↓reduceIte, and_self, Bool.false_eq_true]
            rw [pk_h, bv64_shl_small_eq (by omega)] at hm_ne; framecalc using hm_ne
        · have hnn_bv : next ≠ 0xFFFFFFFF#32 := hnn
          sym => fsteps; tactic =>
            refine hJ_in () m_hd (hJ () m_hd ?_)
            simp only [unlinkHdr, hnn, and_false, ↓reduceIte, hp1_eq, hheads1_eq]
            rw [pk_h] at hm_hd; framecalc using hm_hd
  · have hp_lt_prev : prev.toNat < pages.length := hprev_lt hpn
    have hpn_bv : prev ≠ 0xFFFFFFFF#32 := hpn
    sym => fsteps_nogrp; ftactic =>
      refine wp_setMetaLink Γ Q X J false hp_lt_prev
        (Rfix := bytes h hdr.toBytes ⋆
          array (t := i32) (h + if isSlab then 176#64 else 80#64) heads ⋆ Rrest)
        (sep_cast hm (by ac_rfl)) fun () m1 hm1 => hJ () m1 ?_
      have hp1_eq : unlinkPages1 pages prev next =
          pages.set prev.toNat { pages[prev.toNat]'hp_lt_prev with next_page := next } := by
        dsimp only [unlinkPages1]; rw [ite_eq_left hpn, getD_eq_getElem_pm pages hp_lt_prev]
      rw [hp1_eq]; simp only [unlinkHdr, hpn, false_and, ↓reduceIte, not_false_eq_true]
      framecalc using hm1

/-- Shared frame remainder outside `hdr` and `meta[pidx]` during DLL unlink. -/
@[expose] def unlinkRest (st : HeapState) (h : BitVec 64) (pidx : BitVec 32)
    (pages : List C0PageMeta) (bh sh : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  region st.poolBase st.prefixPad ⋆ array (t := i32) (h + 80#64) bh ⋆
  array (t := i32) (h + 176#64) sh ⋆ cell (t := i32) (h + 268#64) st.flags ⋆
  pageMetaArray st.metaAddr (pages.take pidx.toNat) ⋆
  pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
    (pages.drop (pidx.toNat + 1)) ⋆
  dataPagesMem st.dataBase st.pages st.pages.length ⋆ region st.dataEnd st.tailSlack ⋆ R

/-- Combined WP driver from post-load `hm_init` through `prev`/`next` joins to `kClear`. -/
theorem heapMem_unlink_wp_core (Γ : Env) (Q : Post []) (X : XPost) (isSlab : Bool)
    {st : HeapState} {h : BitVec 64} {pidx idx : BitVec 32} {lists : List Nat}
    {hdr' : C0HeapHdr} {bh' sh' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hp_lt : pidx.toNat < st.pages.length) (hlen_max : st.pages.length ≤ maxPages)
    (hdll : PageDll st.pages nilPage
      ((if isSlab then st.slabHeads else st.buddyHeads).getD idx.toNat nilPage) lists)
    (hnd : lists.Nodup) (hp_mem : pidx.toNat ∈ lists)
    (hidx_heads : idx.toNat < (if isSlab then st.slabHeads else st.buddyHeads).length)
    (hidx_lt : idx.toNat < (if isSlab then 23 else 24))
    (hhdr' : hdr' = unlinkHdr isSlab st.hdr idx.toNat
      (st.pages[pidx.toNat]'hp_lt).prev_page (st.pages[pidx.toNat]'hp_lt).next_page)
    (hbh' : bh' =
      if isSlab then st.buddyHeads
      else if (st.pages[pidx.toNat]'hp_lt).prev_page ≠ nilPage then st.buddyHeads
      else st.buddyHeads.set idx.toNat (st.pages[pidx.toNat]'hp_lt).next_page)
    (hsh' : sh' =
      if isSlab then
        (if (st.pages[pidx.toNat]'hp_lt).prev_page ≠ nilPage then st.slabHeads
         else st.slabHeads.set idx.toNat (st.pages[pidx.toNat]'hp_lt).next_page)
      else st.slabHeads)
    (hm_init : (bytes h st.hdr.toBytes ⋆
      bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidx * 48#64)
        (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
      unlinkRest st h pidx st.pages st.buddyHeads st.slabHeads R) m)
    (kClear : Expr Val Cont [])
    (hkClear : ∀ m2,
      let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
      let next := (st.pages[pidx.toNat]'hp_lt).next_page
      let pages2 := unlinkPages2 st.pages prev next
      let hp_lt2 : pidx.toNat < pages2.length := by
        simpa [pages2, unlinkPages2_len] using hp_lt
      (bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidx * 48#64)
         (pages2[pidx.toNat]'hp_lt2).toBytes ⋆
       bytes h hdr'.toBytes ⋆ unlinkRest st h pidx pages2 bh' sh' R) m2 →
      wp Γ Q X kClear m2) :
    let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
    let next := (st.pages[pidx.toNat]'hp_lt).next_page
    wp Γ Q X
      (.group (fun _Js => Blocks.cons (fun _ =>
        .group (fun _Js2 => Blocks.cons (fun _ => kClear) Blocks.nil)
          fun Js2 => unlinkNextExpr st.hdr.meta_ptr prev next Js2.fst) Blocks.nil)
        fun Js => unlinkPrevExpr h idx st.hdr.meta_ptr prev next
          (if isSlab then 176#64 else 80#64) (if isSlab then 48#64 else 40#64) Js.fst)
      m := by
  let prev := (st.pages[pidx.toNat]'hp_lt).prev_page
  let next := (st.pages[pidx.toNat]'hp_lt).next_page
  let headOff : BitVec 64 := if isSlab then 176#64 else 80#64
  let otherOff : BitVec 64 := if isSlab then 80#64 else 176#64
  let heads := if isSlab then st.slabHeads else st.buddyHeads
  let otherHeads := if isSlab then st.buddyHeads else st.slabHeads
  let heads' := if prev ≠ nilPage then heads else heads.set idx.toNat next
  let pages1 := unlinkPages1 st.pages prev next
  let pages2 := unlinkPages2 st.pages prev next
  have hp_lt2 : pidx.toNat < pages2.length := by rw [unlinkPages2_len]; exact hp_lt
  obtain ⟨_, _, _, _, _, _, _, _, hprev_ne, _, hnext_ne⟩ :=
    PageDll.unlink_split hlen_max hdll hnd hp_mem
  have hprev_lt : prev ≠ nilPage → prev.toNat < st.pages.length := fun hpn =>
    let ⟨_, p, hp_p, _, hpeq, _, _, _, _⟩ := hprev_ne hpn
    by have : prev.toNat = p := by
         dsimp only [prev]; rw [hpeq]; exact ofNat32_toNat_of_le (by omega)
       omega
  have hnext_lt : next ≠ nilPage → next.toNat < pages1.length := fun hnn =>
    let ⟨n, _, hn_lt, _, hneq, _, _, _, _⟩ := hnext_ne hnn
    by have : next.toNat = n := by
         dsimp only [next]; rw [hneq]; exact ofNat32_toNat_of_le (by omega)
       rw [unlinkPages1_len]; omega
  let Rrest : Mem 64 → Prop :=
    region st.poolBase st.prefixPad ⋆ array (t := i32) (h + otherOff) otherHeads ⋆
    cell (t := i32) (h + 268#64) st.flags ⋆ dataPagesMem st.dataBase st.pages st.pages.length ⋆
    region st.dataEnd st.tailSlack ⋆ R
  have hm_keep : (bytes h st.hdr.toBytes ⋆ array (t := i32) (h + headOff) heads ⋆
      pageMetaArray st.hdr.meta_ptr st.pages ⋆ Rrest) m := by
    rw [bv32_sw64_mul48 pidx] at hm_init
    rw [pageMetaArray_split_mul st.hdr.meta_ptr st.pages pidx.toNat hp_lt]
    unfold pageMetaCell; unfold unlinkRest HeapState.metaAddr at hm_init
    cases isSlab <;> simp only [Bool.false_eq_true, ↓reduceIte, headOff, otherOff, heads,
      otherHeads, Rrest] <;> framecalc using hm_init
  refine wp_join_state0 (α := Unit)
    (fun () m1 => (bytes h hdr'.toBytes ⋆ array (t := i32) (h + headOff) heads' ⋆
      pageMetaArray st.hdr.meta_ptr pages1 ⋆ Rrest) m1) ?_ ?_
  · intro _J1 () m1 hm1
    refine wp_join_state0 (α := Unit)
      (fun () m2 => (bytes h hdr'.toBytes ⋆ array (t := i32) (h + headOff) heads' ⋆
        pageMetaArray st.hdr.meta_ptr pages2 ⋆ Rrest) m2) ?_ ?_
    · intro _J2 () m2 hm2
      rw [pageMetaArray_split_mul st.hdr.meta_ptr pages2 pidx.toNat hp_lt2] at hm2
      unfold pageMetaCell at hm2; refine hkClear m2 ?_; rw [bv32_sw64_mul48 pidx]
      unfold unlinkRest HeapState.metaAddr
      cases isSlab <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbh' hsh' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, headOff, otherOff, heads,
          otherHeads, heads', hbh', hsh', Rrest] at hm2 ⊢ <;> framecalc using hm2
    · intro J2 hJ2
      refine wp_unlink_next_branch Γ Q X J2
        (Rfix := bytes h hdr'.toBytes ⋆ array (t := i32) (h + headOff) heads' ⋆ Rrest)
        hnext_lt (sep_cast hm1 (by ac_rfl)) fun () m2 hm2 => hJ2 () m2 (sep_cast hm2 (by ac_rfl))
  · intro J1 hJ1
    refine wp_unlink_prev_branch Γ Q X J1 isSlab h st.hdr.meta_ptr idx prev next st.hdr heads
      st.pages hprev_lt hidx_heads hidx_lt hm_keep fun () m1 hm1 =>
        hJ1 () m1 (by rw [hhdr']; exact hm1)

/-- Pack updated `bytes (meta_ptr + pidx * 48) pmClr.toBytes` back into `heapMem st' ⋆ R'`. -/
theorem heapMem_finish_unlink {st st' : HeapState} {h : BitVec 64} {pidx : BitVec 32}
    {pages2 : List C0PageMeta} {pmClr : C0PageMeta} {bh' sh' : List (BitVec 32)}
    {Rdata Rrest : Mem 64 → Prop} {m3 : Mem 64}
    (hp_lt2 : pidx.toNat < pages2.length)
    (hha' : st'.hdrAddr = h) (hma' : st'.metaAddr = st.hdr.meta_ptr)
    (hdb' : st'.dataBase = st.dataBase) (hde' : st'.dataEnd = st.dataEnd)
    (hpp' : st'.prefixPad = st.prefixPad)
    (hpc' : st'.poolCap = st.poolCap)
    (hnp_hdr : st'.hdr.num_pages = st.hdr.num_pages)
    (hpb' : st'.poolBase = st.poolBase) (hfl' : st'.flags = st.flags)
    (hbh' : st'.buddyHeads = bh') (hsh' : st'.slabHeads = sh')
    (hp' : st'.pages = pages2.set pidx.toNat pmClr)
    (hlen' : st'.pages.length = st.pages.length)
    (hdata_eq : dataPagesMem st.dataBase st.pages st.pages.length =
      (Rdata ⋆ dataPagesMem st.dataBase st'.pages st.pages.length))
    (hm3 : (bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidx * 48#64) pmClr.toBytes ⋆
      (bytes h st'.hdr.toBytes ⋆ unlinkRest st h pidx pages2 bh' sh' Rrest)) m3) :
    (heapMem st' ⋆ Rdata ⋆ Rrest) m3 := by
  have hts' : st'.tailSlack = st.tailSlack := by
    unfold HeapState.tailSlack HeapState.numPages HeapState.prefixPad
    rw [hpb', hpc', hnp_hdr]
  unfold heapMem; unfold unlinkRest HeapState.metaAddr at hm3
  rw [hha', hma', hdb', hde', hpp', hts', hpb', hfl', hbh', hsh', hlen', hp',
    pageMetaArray_split_replace_mul st.hdr.meta_ptr pages2 pmClr pidx.toNat hp_lt2]
  rw [bv32_sw64_mul48 pidx, hdata_eq, hp'] at hm3
  unfold pageMetaCell
  framecalc using hm3

/-- Unpack a non-nil list head before `meta[old].prev_page := pidx` in `c0_{buddy,slab}_push`. -/
theorem push_hd_ne_focus {pages : List C0PageMeta} {heads : List (BitVec 32)} {idx : Nat}
    {list : List Nat} {pidx : BitVec 32} (hlen_max : pages.length ≤ maxPages)
    (hidx : idx < heads.length)
    (hdll : PageDll pages nilPage (heads.getD idx nilPage) list)
    (hp_not : pidx.toNat ∉ list) (pmNew : C0PageMeta)
    (hne : heads[idx]'hidx ≠ nilPage) :
    ∃ old rest, old < (pages.set pidx.toNat pmNew).length ∧ old ≠ pidx.toNat ∧
      list = old :: rest ∧ (heads[idx]'hidx).toNat = old ∧
      BitVec.setWidth 64 (heads[idx]'hidx) * 48#64 = BitVec.ofNat 64 (48 * old) := by
  have helem : heads[idx]'hidx = heads.getD idx nilPage := by
    simp [List.getD_eq_getElem?_getD, hidx]
  obtain ⟨old, rest, hold_lt, hleq, hhdeq, _, _⟩ := PageDll.hd_ne_nil hdll (by rwa [← helem])
  have hto : (heads[idx]'hidx).toNat = old := by
    rw [helem, hhdeq]; exact ofNat32_toNat_of_le (by omega)
  exact ⟨old, rest, by simp [hold_lt], fun h => by subst h; exact hp_not (hleq ▸ .head _),
    hleq, hto, by rw [bv32_sw64_mul48, hto]⟩

/-- Shared `pages2` invariants after updating `meta[old].prev_page := pidx` on non-nil push. -/
theorem push_cons_pages2 {pages : List C0PageMeta} (dataBase : BitVec 64) {N1 N2 : Nat}
    {ne1 ne2 : BitVec 64} {heads1 heads2 : List (BitVec 32)}
    {fam1 : Fin N1 → List Nat} {fam2 : Fin N2 → List Nat}
    {P1 P2 : C0PageMeta → Nat → Prop} (i1 : Fin N1) (hi1 : i1.val < heads1.length)
    (hfam1 : ∀ k : Fin N1,
      PageDll pages nilPage (heads1.getD k.val nilPage) (fam1 k) ∧ (fam1 k).Nodup ∧
        ne1.getLsbD k.val = decide (fam1 k ≠ []) ∧
        ∀ j, j ∈ fam1 k ↔ j < pages.length ∧ P1 (pages.getD j default) k.val)
    (hfam2 : ∀ k : Fin N2,
      PageDll pages nilPage (heads2.getD k.val nilPage) (fam2 k) ∧ (fam2 k).Nodup ∧
        ne2.getLsbD k.val = decide (fam2 k ≠ []) ∧
        ∀ j, j ∈ fam2 k ↔ j < pages.length ∧ P2 (pages.getD j default) k.val)
    (hP1_inj : ∀ j k1 k2, P1 (pages.getD j default) k1 → P1 (pages.getD j default) k2 → k1 = k2)
    (hP12_disj : ∀ j k1 k2, P1 (pages.getD j default) k1 → P2 (pages.getD j default) k2 → False)
    {pidx : BitVec 32} (hp_lt : pidx.toNat < pages.length)
    (hp_not1 : ∀ k, pidx.toNat ∉ fam1 k) (hp_not2 : ∀ k, pidx.toNat ∉ fam2 k)
    (pmNew : C0PageMeta) (hprev : pmNew.prev_page = nilPage)
    (hnext : pmNew.next_page = heads1[i1.val]'hi1)
    {old : Nat} {rest : List Nat} (hold_lt : old < (pages.set pidx.toNat pmNew).length)
    (hold_ne : old ≠ pidx.toNat) (hl_eq : fam1 i1 = old :: rest)
    (hbw1 : PagesBlockWf (pages.set pidx.toNat pmNew)) :
    let pages1 := pages.set pidx.toNat pmNew
    let pmOld' : C0PageMeta := { pages1[old]'hold_lt with prev_page := pidx }
    let pages2 := pages1.set old pmOld'
    pages2.length = pages.length ∧ PagesBlockWf pages2 ∧
    PageDll pages2 nilPage pidx (pidx.toNat :: fam1 i1) ∧
    (∀ k : Fin N1, k ≠ i1 → PageDll pages2 nilPage (heads1.getD k.val nilPage) (fam1 k)) ∧
    (∀ k : Fin N2, PageDll pages2 nilPage (heads2.getD k.val nilPage) (fam2 k)) ∧
    freePagesCount pages2 = freePagesCount pages1 ∧
    dataPagesMem dataBase pages2 pages.length = dataPagesMem dataBase pages1 pages.length ∧
    (∀ j, j ≠ pidx.toNat → Meta5Eq (pages2.getD j default) (pages.getD j default)) ∧
    pages2.getD pidx.toNat default = pmNew := by
  intro pages1 pmOld' pages2
  have hgd : pages1.getD old default = pages1[old]'hold_lt := getD_eq_getElem_pm pages1 hold_lt
  have hpidx_ofNat : BitVec.ofNat 32 pidx.toNat = pidx := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have helem : heads1[i1.val]'hi1 = heads1.getD i1.val nilPage := by
    simp [List.getD_eq_getElem?_getD, hi1]
  have hold_not1 : ∀ k : Fin N1, k ≠ i1 → old ∉ fam1 k := fun k hne hm => hne <| Fin.ext <|
    hP1_inj old k.val i1.val (((hfam1 k).2.2.2 old).mp hm).2
      (((hfam1 i1).2.2.2 old).mp (hl_eq ▸ .head _)).2
  have hold_not2 : ∀ k : Fin N2, old ∉ fam2 k := fun k hm => hP12_disj old i1.val k.val
    (((hfam1 i1).2.2.2 old).mp (hl_eq ▸ .head _)).2 (((hfam2 k).2.2.2 old).mp hm).2
  have hpm_eq : pmOld' =
      { pages1.getD old default with prev_page := BitVec.ofNat 32 pidx.toNat } := by
    dsimp only [pmOld']; rw [hgd, hpidx_ofNat]
  have hm5 := fun j => meta5_set_same (pages := pages1) (idx := old) pmOld'
    (by rw [hgd]) (by rw [hgd]) (by rw [hgd]) (by rw [hgd]) (by rw [hgd]) j
  exact ⟨by simp [pages2, pages1],
    PagesBlockWf.set_same_meta hbw1 pmOld' (by rw [hgd]) (by rw [hgd]) (by rw [hgd])
      (by rw [hgd]) (by rw [hgd]),
    by simpa [pages2, pages1, hl_eq, hpm_eq, hpidx_ofNat] using
      PageDll.push_cons (hl_eq ▸ (hfam1 i1).1) (hl_eq ▸ (hfam1 i1).2.1) hp_lt
        (hl_eq ▸ hp_not1 i1) pmNew hprev (hnext.trans helem),
    fun k hkne => PageDll.set_of_not_mem
      (PageDll.set_of_not_mem (hfam1 k).1 (hp_not1 k) pmNew) (hold_not1 k hkne) pmOld',
    fun k => PageDll.set_of_not_mem
      (PageDll.set_of_not_mem (hfam2 k).1 (hp_not2 k) pmNew) (hold_not2 k) pmOld',
    freePagesCount_set_same_state pmOld' (by rw [hgd]) (by rw [hgd]),
    dataPagesMem_set_same_pageMem dataBase pages1 pmOld' (by rw [hgd]; unfold pageMem; rfl) _,
    fun j hj => by have := hm5 j; rwa [getD_set_ne_pm pages hj pmNew] at this,
    by rw [getD_set_ne_pm pages1 (Ne.symm hold_ne) pmOld', getD_set_self_pm pages hp_lt pmNew]⟩

end

end LeanQbe.T.Std.Alloc.Proofs.Lib
