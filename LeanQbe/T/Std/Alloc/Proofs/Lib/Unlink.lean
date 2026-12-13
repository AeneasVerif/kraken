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
# Shared Doubly-Linked List Push/Unlink & Freelist Helpers (`Proofs/Lib/Unlink.lean`)

Factors the common pure `C0PageMeta` / `PageDll` / `BuddyMetaWf` / `NoFreeBuddies` /
`CoveredOutside` preservation proofs and WP separation-logic stepping shared across
`Proofs/Buddy/*`, `Proofs/Slab/*`, `BuddyCert`, and `AllocCert`.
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

/-- Step of C0 DLL push: set `pages[pidx] := pmNew`, then link `pages1[oldHead].prev_page`. -/
@[expose] noncomputable def pushPages2 (pages : List C0PageMeta) (pidx oldHead : BitVec 32)
    (pmNew : C0PageMeta) : List C0PageMeta :=
  let pages1 := pages.set pidx.toNat pmNew
  if oldHead ≠ nilPage then
    pages1.set oldHead.toNat { pages1.getD oldHead.toNat default with prev_page := pidx }
  else pages1

/-- Updated heap header after DLL push (`buddy_nonempty` vs `slab_nonempty`). -/
@[expose] noncomputable def pushHdr (isSlab : Bool) (hdr : C0HeapHdr) (idx : Nat) : C0HeapHdr :=
  if isSlab then
    hdr.set_slab_nonempty (hdr.slab_nonempty ||| (1#64 <<< BitVec.ofNat 64 idx))
  else
    hdr.set_buddy_nonempty (hdr.buddy_nonempty ||| (1#64 <<< BitVec.ofNat 64 idx))

private theorem unlinkPages1_len (pages : List C0PageMeta) (prev next : BitVec 32) :
    (unlinkPages1 pages prev next).length = pages.length := by
  dsimp only [unlinkPages1]; split <;> simp

theorem unlinkPages2_len (pages : List C0PageMeta) (prev next : BitVec 32) :
    (unlinkPages2 pages prev next).length = pages.length := by
  dsimp only [unlinkPages2]; split <;> simp [unlinkPages1_len]

theorem pushPages2_len (pages : List C0PageMeta) (pidx oldHead : BitVec 32) (pmNew : C0PageMeta) :
    (pushPages2 pages pidx oldHead pmNew).length = pages.length := by
  dsimp only [pushPages2]; split <;> simp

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

/-- Combined pure `pushPages2` + `DllFamilyWf` transition across both empty and non-empty lists. -/
theorem dllFamily_push_full {N M : Nat} (dataBase : BitVec 64) {pages : List C0PageMeta}
    {ne1 ne2 : BitVec 64} {heads1 heads2 : List (BitVec 32)}
    {lists1 : Fin N → List Nat} {lists2 : Fin M → List Nat}
    {P Q : C0PageMeta → Nat → Prop} (hfam1 : DllFamilyWf pages ne1 heads1 lists1 P)
    (hfam2 : DllFamilyWf pages ne2 heads2 lists2 Q)
    (hN64 : N ≤ 64) (hlen_max : pages.length ≤ maxPages)
    {pidx : BitVec 32} (hp_lt : pidx.toNat < pages.length) (idxFin : Fin N)
    (hidx_heads : idxFin.val < heads1.length)
    (hp_not1 : ∀ k : Fin N, pidx.toNat ∉ lists1 k) (hp_not2 : ∀ c : Fin M, pidx.toNat ∉ lists2 c)
    (hP_disj : ∀ pm k1 k2, P pm k1 → P pm k2 → k1 = k2)
    (hPQ_disj : ∀ pm k1 k2, P pm k1 → Q pm k2 → False)
    (hP_meta : ∀ pm1 pm2 k, Meta5Eq pm1 pm2 → (P pm1 k ↔ P pm2 k))
    (hQ_meta : ∀ pm1 pm2 c, Meta5Eq pm1 pm2 → (Q pm1 c ↔ Q pm2 c))
    (pmNew : C0PageMeta) (hprev : pmNew.prev_page = nilPage)
    (hnext : pmNew.next_page = heads1[idxFin.val]'hidx_heads)
    (hbw1 : PagesBlockWf (pages.set pidx.toNat pmNew))
    (hp_P : P pmNew idxFin.val) (hp_notQ : ∀ c : Fin M, ¬Q pmNew c.val) :
    let oldHead := heads1[idxFin.val]'hidx_heads
    let pages2 := pushPages2 pages pidx oldHead pmNew
    let heads1' := heads1.set idxFin.val pidx
    let ne1' := ne1 ||| (1#64 <<< BitVec.ofNat 64 idxFin.val)
    pages2.length = pages.length ∧
    PagesBlockWf pages2 ∧
    freePagesCount pages2 = freePagesCount (pages.set pidx.toNat pmNew) ∧
    dataPagesMem dataBase pages2 pages.length =
      dataPagesMem dataBase (pages.set pidx.toNat pmNew) pages.length ∧
    (∀ j, j < pages.length → j ≠ pidx.toNat →
      Meta5Eq (pages2.getD j default) (pages.getD j default)) ∧
    pages2.getD pidx.toNat default = pmNew ∧
    DllFamilyWf pages2 ne1' heads1'
      (fun k => if k = idxFin then pidx.toNat :: lists1 k else lists1 k) P ∧
    DllFamilyWf pages2 ne2 heads2 lists2 Q := by
  dsimp only
  let oldHead := heads1[idxFin.val]'hidx_heads
  let pages1 := pages.set pidx.toNat pmNew
  let pages2 := pushPages2 pages pidx oldHead pmNew
  have helem : oldHead = heads1.getD idxFin.val nilPage := by
    simp [oldHead, List.getD_eq_getElem?_getD, hidx_heads]
  have hpidx_ofNat : BitVec.ofNat 32 pidx.toNat = pidx := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcore :
      pages2.length = pages.length ∧ PagesBlockWf pages2 ∧
      PageDll pages2 nilPage pidx (pidx.toNat :: lists1 idxFin) ∧
      (∀ k : Fin N, k ≠ idxFin → PageDll pages2 nilPage (heads1.getD k.val nilPage) (lists1 k)) ∧
      (∀ c : Fin M, PageDll pages2 nilPage (heads2.getD c.val nilPage) (lists2 c)) ∧
      freePagesCount pages2 = freePagesCount pages1 ∧
      dataPagesMem dataBase pages2 pages.length = dataPagesMem dataBase pages1 pages.length ∧
      (∀ j, j < pages.length → j ≠ pidx.toNat →
        Meta5Eq (pages2.getD j default) (pages.getD j default)) ∧
      pages2.getD pidx.toNat default = pmNew := by
    by_cases hnil : oldHead = nilPage
    · have hp2_eq : pages2 = pages1 := by simp [pages2, pages1, pushPages2, hnil]
      have hl0 : lists1 idxFin = [] :=
        (PageDll.hd_eq_nil_iff hlen_max (hfam1.1 idxFin).1).mp (helem.symm.trans hnil)
      rw [hp2_eq]
      refine ⟨by simp [pages1], hbw1, ?_,
        fun k _ => PageDll.set_of_not_mem (hfam1.1 k).1 (hp_not1 k) pmNew,
        fun c => PageDll.set_of_not_mem (hfam2.1 c).1 (hp_not2 c) pmNew,
        rfl, rfl, fun j _ hne => by
          rw [getD_set_ne_pm pages hne pmNew]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
        getD_set_self_pm pages hp_lt pmNew⟩
      have hp_nil := PageDll.push_nil hp_lt pmNew hprev (hnext.trans hnil)
      rw [hpidx_ofNat] at hp_nil; rwa [hl0]
    · obtain ⟨old, rest, hold_lt0, hl_eq, hhdeq, _, _⟩ :=
        PageDll.hd_ne_nil (hfam1.1 idxFin).1 (helem ▸ hnil)
      have hto : oldHead.toNat = old := by
        rw [helem, hhdeq]; exact ofNat32_toNat_of_le (by omega)
      have hold_lt1 : old < pages1.length := by simp [pages1, hold_lt0]
      have hold_ne : old ≠ pidx.toNat := fun h => by subst h; exact hp_not1 idxFin (hl_eq ▸ .head _)
      let pmOld' : C0PageMeta := { pages1.getD old default with prev_page := pidx }
      have hp2_eq : pages2 = pages1.set old pmOld' := by
        dsimp only [pages2, pushPages2]; rw [ite_eq_left hnil, hto]
      have hold_not1 : ∀ k : Fin N, k ≠ idxFin → old ∉ lists1 k := fun k hne hm =>
        hne <| Fin.ext <| hP_disj _ k.val idxFin.val (((hfam1.1 k).2.2.2 old).mp hm).2
          (((hfam1.1 idxFin).2.2.2 old).mp (hl_eq ▸ .head _)).2
      have hold_not2 : ∀ c : Fin M, old ∉ lists2 c := fun c hm =>
        hPQ_disj _ idxFin.val c.val (((hfam1.1 idxFin).2.2.2 old).mp (hl_eq ▸ .head _)).2
          (((hfam2.1 c).2.2.2 old).mp hm).2
      have ⟨m2, hbw2, hfp2, hd2⟩ := set_link_props dataBase pages.length hbw1 old pmOld'
        ⟨rfl, rfl, rfl, rfl, rfl⟩ (by unfold pageMem; rfl)
      rw [hp2_eq]
      refine ⟨by simp [pages1], hbw2, ?_,
        fun k hkne => PageDll.set_of_not_mem
          (PageDll.set_of_not_mem (hfam1.1 k).1 (hp_not1 k) pmNew) (hold_not1 k hkne) pmOld',
        fun c => PageDll.set_of_not_mem
          (PageDll.set_of_not_mem (hfam2.1 c).1 (hp_not2 c) pmNew) (hold_not2 c) pmOld',
        hfp2, hd2,
        fun j _ hj => by have := m2 j; rwa [getD_set_ne_pm pages hj pmNew] at this,
        by rw [getD_set_ne_pm pages1 (Ne.symm hold_ne) pmOld',
             getD_set_self_pm pages hp_lt pmNew]⟩
      simpa [pages1, pmOld', hl_eq, hpidx_ofNat] using
        PageDll.push_cons (hl_eq ▸ (hfam1.1 idxFin).1) (hl_eq ▸ (hfam1.1 idxFin).2.1) hp_lt
          (hl_eq ▸ hp_not1 idxFin) pmNew hprev (hnext.trans helem)
  rcases hcore with ⟨hlen2, hbw2, hdll2, hother2, hfam2_dll, hfp2, hdata2, hmeta2, hp2_self⟩
  have ⟨hf1', hf2'⟩ := dllFamily_push_pair hfam1 hfam2 hN64 hp_lt idxFin hidx_heads hlen2
    hdll2 hother2 hfam2_dll hp_not1 hp_not2 hP_disj hP_meta hQ_meta hmeta2
    (hp2_self ▸ hp_P) (fun c => hp2_self ▸ hp_notQ c)
  exact ⟨hlen2, hbw2, hfp2, hdata2, hmeta2, hp2_self, hf1', hf2'⟩


/-! ## 2. Shared QBE Unlink & Push AST Shapes & WP Branch Proofs -/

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

/-- Shared QBE AST tail of `c0_{buddy,slab}_push` starting at `if (old_head != C0_NIL_PAGE)`. -/
@[expose] def pushTailExpr (h : BitVec 64) (pidx idx : BitVec 32) (metaPtr : BitVec 64)
    (oldHead : BitVec 32) (headOff neOff : BitVec 64) : Expr Val Cont [] :=
  .group
    (fun _ =>
      Blocks.cons
        (fun _ =>
          .let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm headOff, ())⟩ fun p =>
            .let_ ⟨OpCode.zext 32 64, (Arg.var idx, ())⟩ fun p_1 =>
              .let_ ⟨OpCode.mul i64, (Arg.var p_1.fst, Arg.imm 4, ())⟩ fun p_2 =>
                .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p_2.fst, ())⟩ fun p =>
                  .store (t := i32) (Arg.var pidx) (Arg.var p.fst)
                    (.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm neOff, ())⟩ fun p =>
                      .load i64 (Arg.var p.fst) fun ld =>
                        .let_ ⟨OpCode.zext 32 64, (Arg.var idx, ())⟩ fun p =>
                          .let_ ⟨OpCode.shl i64, (Arg.imm 1, Arg.var p.fst, ())⟩ fun p =>
                            .let_ ⟨OpCode.or i64, (Arg.var ld, Arg.var p.fst, ())⟩ fun p =>
                              .let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm neOff, ())⟩ fun p_3 =>
                                .store (t := i64) (Arg.var p.fst) (Arg.var p_3.fst) (.ret ())))
        Blocks.nil)
    fun Js => unlinkNextExpr metaPtr pidx oldHead Js.fst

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
        (by fperm hm) fun () m1 hm1 => hJ () m1 ?_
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
        hnext_lt (by fperm hm1) fun () m2 hm2 => hJ2 () m2 (by fperm hm2)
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

/-- Split `(heapMem st ⋆ P) m` for `c0_{buddy,slab}_push` entry (`hdr`, `heads`, `meta[pidx]`). -/
theorem heapMem_split_push (isSlab : Bool) {st : HeapState} {h : BitVec 64} {pidx : BitVec 32}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hha : h = st.hdrAddr) (hp_lt : pidx.toNat < st.pages.length)
    (hm : (heapMem st ⋆ P) m) :
    (bytes h st.hdr.toBytes ⋆
     array (t := i32) (h + if isSlab then 176#64 else 80#64)
       (if isSlab then st.slabHeads else st.buddyHeads) ⋆
     bytes (st.hdr.meta_ptr + BitVec.ofNat 64 (48 * pidx.toNat))
       (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
     (region st.poolBase st.prefixPad ⋆
      array (t := i32) (h + if isSlab then 80#64 else 176#64)
        (if isSlab then st.buddyHeads else st.slabHeads) ⋆
      cell (t := i32) (h + 268#64) st.flags ⋆
      pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
      pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
        (st.pages.drop (pidx.toNat + 1)) ⋆
      dataPagesMem st.dataBase st.pages st.pages.length ⋆
      region st.dataEnd st.tailSlack ⋆ P)) m := by
  have h0 := heapMem_split_pageMeta hha hp_lt hm
  rw [bv32_sw64_mul48 pidx] at h0
  cases isSlab <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> framecalc using h0

/-- Combined WP driver for `pushTailExpr` (`if (old_head != NIL)` + head/bitmask store + pack). -/
theorem heapMem_push_wp_core (Γ : Env) (Q : Post []) (X : XPost) (isSlab : Bool)
    {st : HeapState} {h : BitVec 64} {pidx idx : BitVec 32} {list : List Nat}
    {pmNew : C0PageMeta} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hlen_max : st.pages.length ≤ maxPages)
    (hidx_heads : idx.toNat < (if isSlab then st.slabHeads else st.buddyHeads).length)
    (hidx_lt : idx.toNat < (if isSlab then 23 else 24))
    (hdll : PageDll st.pages nilPage
      ((if isSlab then st.slabHeads else st.buddyHeads).getD idx.toNat nilPage) list)
    (hm_p1 : (bytes h st.hdr.toBytes ⋆
      array (t := i32) (h + if isSlab then 176#64 else 80#64)
        (if isSlab then st.slabHeads else st.buddyHeads) ⋆
      pageMetaArray st.hdr.meta_ptr (st.pages.set pidx.toNat pmNew) ⋆
      (region st.poolBase st.prefixPad ⋆
       array (t := i32) (h + if isSlab then 80#64 else 176#64)
         (if isSlab then st.buddyHeads else st.slabHeads) ⋆
       cell (t := i32) (h + 268#64) st.flags ⋆
       dataPagesMem st.dataBase (st.pages.set pidx.toNat pmNew) st.pages.length ⋆
       region st.dataEnd st.tailSlack ⋆ R)) m1)
    (hQ : ∀ m3,
      let heads := if isSlab then st.slabHeads else st.buddyHeads
      let oldHead := heads[idx.toNat]'hidx_heads
      let pages2 := pushPages2 st.pages pidx oldHead pmNew
      (bytes h (pushHdr isSlab st.hdr idx.toNat).toBytes ⋆
       array (t := i32) (h + if isSlab then 176#64 else 80#64) (heads.set idx.toNat pidx) ⋆
       pageMetaArray st.hdr.meta_ptr pages2 ⋆
       (region st.poolBase st.prefixPad ⋆
        array (t := i32) (h + if isSlab then 80#64 else 176#64)
          (if isSlab then st.buddyHeads else st.slabHeads) ⋆
        cell (t := i32) (h + 268#64) st.flags ⋆
        dataPagesMem st.dataBase pages2 st.pages.length ⋆
        region st.dataEnd st.tailSlack ⋆ R)) m3 →
      Q () m3) :
    wp Γ Q X
      (pushTailExpr h pidx idx st.hdr.meta_ptr
        ((if isSlab then st.slabHeads else st.buddyHeads)[idx.toNat]'hidx_heads)
        (if isSlab then 176#64 else 80#64) (if isSlab then 48#64 else 40#64)) m1 := by
  let heads := if isSlab then st.slabHeads else st.buddyHeads
  let otherHeads := if isSlab then st.buddyHeads else st.slabHeads
  let headOff : BitVec 64 := if isSlab then 176#64 else 80#64
  let otherOff : BitVec 64 := if isSlab then 80#64 else 176#64
  let oldHead := heads[idx.toNat]'hidx_heads
  let pages1 := st.pages.set pidx.toNat pmNew
  let pages2 := pushPages2 st.pages pidx oldHead pmNew
  have hold_lt : oldHead ≠ nilPage → oldHead.toNat < pages1.length := fun hne => by
    have helem : oldHead = heads.getD idx.toNat nilPage := by
      simp [oldHead, heads, List.getD_eq_getElem?_getD, hidx_heads]
    obtain ⟨old, _, hlt0, _, hhdeq, _, _⟩ := PageDll.hd_ne_nil hdll (helem ▸ hne)
    have hto : oldHead.toNat = old := by
      rw [helem, hhdeq]; exact ofNat32_toNat_of_le (by omega)
    simp [pages1, hto, hlt0]
  have hdata2 : dataPagesMem st.dataBase pages2 st.pages.length =
      dataPagesMem st.dataBase pages1 st.pages.length := by
    dsimp only [pages2, pushPages2]; split
    · exact dataPagesMem_set_same_pageMem st.dataBase pages1 _ (by unfold pageMem; rfl) _
    · rfl
  let Rtail : Mem 64 → Prop :=
    region st.poolBase st.prefixPad ⋆ array (t := i32) (h + otherOff) otherHeads ⋆
    cell (t := i32) (h + 268#64) st.flags ⋆ dataPagesMem st.dataBase pages1 st.pages.length ⋆
    region st.dataEnd st.tailSlack ⋆ R
  dsimp only [pushTailExpr]
  refine wp_join_state0 (α := Unit)
    (fun () m2 =>
      (bytes h st.hdr.toBytes ⋆ array (t := i32) (h + headOff) heads ⋆
       pageMetaArray st.hdr.meta_ptr pages2 ⋆ Rtail) m2) ?_ ?_
  · intro _J () m2 hm2
    dsimp only [Rtail] at hm2
    rw [← hdata2] at hm2
    cases isSlab <;>
      simp only [Bool.false_eq_true, ↓reduceIte, heads, otherHeads, headOff, otherOff]
        at hidx_heads hidx_lt hm2 hQ ⊢
    all_goals
      sym => fsteps; tactic =>
        rename_i _ pk pk_h _ _ _ hm3
        dsimp only [pushHdr]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [pk_h, bv64_shl_small_eq (by omega)] at hm3
        framecalc using hm3
  · intro J hJ
    refine wp_unlink_next_branch Γ Q X J (prev := pidx) (next := oldHead) (pages1 := pages1)
      (Rfix := bytes h st.hdr.toBytes ⋆ array (t := i32) (h + headOff) heads ⋆ Rtail)
      hold_lt (by dsimp only [heads, otherHeads, headOff, otherOff, pages1, Rtail]; fperm hm_p1)
      fun () m2 hm2 => hJ () m2 ?_
    change (bytes h st.hdr.toBytes ⋆ array (t := i32) (h + headOff) heads ⋆
      pageMetaArray st.hdr.meta_ptr pages2 ⋆ Rtail) m2
    dsimp only [pages2, pushPages2]
    fperm hm2

/-- Pack `heapMem_push_wp_core` post-memory directly into `(heapMem st' ⋆ R) m3`. -/
theorem heapMem_finish_push (isSlab : Bool) {st st' : HeapState} {h : BitVec 64}
    {pidx idx : BitVec 32} {pages2 : List C0PageMeta} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hha' : st'.hdrAddr = h) (hma' : st'.metaAddr = st.hdr.meta_ptr)
    (hdb' : st'.dataBase = st.dataBase) (hde' : st'.dataEnd = st.dataEnd)
    (hpp' : st'.prefixPad = st.prefixPad) (hts' : st'.tailSlack = st.tailSlack)
    (hpb' : st'.poolBase = st.poolBase) (hfl' : st'.flags = st.flags)
    (hhdr' : st'.hdr = pushHdr isSlab st.hdr idx.toNat)
    (hbh' : st'.buddyHeads =
      if isSlab then st.buddyHeads else st.buddyHeads.set idx.toNat pidx)
    (hsh' : st'.slabHeads =
      if isSlab then st.slabHeads.set idx.toNat pidx else st.slabHeads)
    (hp' : st'.pages = pages2) (hlen2 : pages2.length = st.pages.length)
    (hm3 : (bytes h (pushHdr isSlab st.hdr idx.toNat).toBytes ⋆
      array (t := i32) (h + if isSlab then 176#64 else 80#64)
        ((if isSlab then st.slabHeads else st.buddyHeads).set idx.toNat pidx) ⋆
      pageMetaArray st.hdr.meta_ptr pages2 ⋆
      (region st.poolBase st.prefixPad ⋆
       array (t := i32) (h + if isSlab then 80#64 else 176#64)
         (if isSlab then st.buddyHeads else st.slabHeads) ⋆
       cell (t := i32) (h + 268#64) st.flags ⋆
       dataPagesMem st.dataBase pages2 st.pages.length ⋆
       region st.dataEnd st.tailSlack ⋆ R)) m3) :
    (heapMem st' ⋆ R) m3 := by
  unfold heapMem
  rw [hha', hma', hdb', hde', hpp', hts', hpb', hfl', hhdr', hbh', hsh', hp', hlen2]
  cases isSlab <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm3 ⊢ <;> framecalc using hm3


/-! ## 3. Shared `BuddyMetaWf`, `NoFreeBuddies`, `CoveredOutside`, & State Helpers -/

/-- `BuddyMetaWf` preservation when updating an unlinked page (`state ≠ pageFree`, not active slab)
to another unlinked descriptor (`state ≠ pageFree`, not active slab). -/
theorem BuddyMetaWf.set_unlinked {st : HeapState} {hdr' : C0HeapHdr} {pidx : Nat}
    {pm : C0PageMeta} (hbm : st.BuddyMetaWf) (hp_lt : pidx < st.pages.length)
    (hbw' : PagesBlockWf (st.pages.set pidx pm))
    (hbn : hdr'.buddy_nonempty = st.hdr.buddy_nonempty)
    (hsn : hdr'.slab_nonempty = st.hdr.slab_nonempty)
    (hold_nf : (st.pages.getD pidx default).state ≠ pageFree)
    (hold_ns : (st.pages.getD pidx default).state ≠ pageSlab ∨
      (st.pages.getD pidx default).free_cnt = 0#16)
    (hnew_nf : pm.state ≠ pageFree)
    (hnew_ns : pm.state ≠ pageSlab ∨ pm.free_cnt = 0#16) :
    ({ st with hdr := hdr', pages := st.pages.set pidx pm } : HeapState).BuddyMetaWf := by
  have hp_not_bl : ∀ k : Fin 24, pidx ∉ st.buddyLists k := fun k hm =>
    hold_nf (((hbm.2.1 k).2.2.2 pidx).mp hm).2.1
  have hp_not_sl : ∀ c : Fin 23, pidx ∉ st.slabLists c := fun c hm => by
    have ⟨_, hsl, _, hfc⟩ := ((hbm.2.2.2.1 c).2.2.2 pidx).mp hm
    rcases hold_ns with hns | hfc0
    · exact hns hsl
    · rw [hfc0] at hfc; simp at hfc
  refine ⟨hbw', fun k => ⟨PageDll.set_of_not_mem (hbm.2.1 k).1 (hp_not_bl k) pm,
      (hbm.2.1 k).2.1, by dsimp only; rw [hbn]; exact (hbm.2.1 k).2.2.1,
      buddyMem_preserved_of_meta List.length_set (hp_not_bl k)
        (fun j _ hne => by rw [getD_set_ne_pm st.pages hne pm]; exact ⟨rfl, rfl⟩)
        (fun hfr => by rw [getD_set_self_pm st.pages hp_lt pm] at hfr; exact absurd hfr hnew_nf)
        (hbm.2.1 k).2.2.2⟩,
    fun k hk1 hk2 => by dsimp only; rw [hbn]; exact hbm.2.2.1 k hk1 hk2,
    fun c => ⟨PageDll.set_of_not_mem (hbm.2.2.2.1 c).1 (hp_not_sl c) pm,
      (hbm.2.2.2.1 c).2.1, by dsimp only; rw [hsn]; exact (hbm.2.2.2.1 c).2.2.1,
      slabMem_preserved_of_meta List.length_set (hp_not_sl c)
        (fun j _ hne => by rw [getD_set_ne_pm st.pages hne pm]; exact ⟨rfl, rfl, rfl⟩)
        (fun hsl _ hfc => by
          rw [getD_set_self_pm st.pages hp_lt pm] at hsl hfc
          rcases hnew_ns with hns | hfc0
          · exact hns hsl
          · rw [hfc0] at hfc; simp at hfc)
        (hbm.2.2.2.1 c).2.2.2⟩,
    fun k hk1 hk2 => by dsimp only; rw [hsn]; exact hbm.2.2.2.2 k hk1 hk2⟩

/-- `BuddyMetaWf` preservation when updating only `bm` on `st.pages[pidx]`. -/
theorem BuddyMetaWf.set_bm {st : HeapState} {pidx : Nat} {bmNew : C0Arr (BitVec 64) 4}
    (hbm : st.BuddyMetaWf) (hp_lt : pidx < st.pages.length)
    (hbw' : PagesBlockWf (st.pages.set pidx { st.pages[pidx]'hp_lt with bm := bmNew })) :
    ({ st with pages := st.pages.set pidx { st.pages[pidx]'hp_lt with bm := bmNew } } :
      HeapState).BuddyMetaWf := by
  let pm1 : C0PageMeta := { st.pages[pidx]'hp_lt with bm := bmNew }
  have hgd := getD_eq_getElem_pm st.pages hp_lt
  refine ⟨hbw',
    fun k => ⟨PageDll.set_nonlink (hbm.2.1 k).1 (by rw [hgd]) (by rw [hgd]),
      (hbm.2.1 k).2.1, (hbm.2.1 k).2.2.1, fun i => ?_⟩,
    hbm.2.2.1,
    fun c => ⟨PageDll.set_nonlink (hbm.2.2.2.1 c).1 (by rw [hgd]) (by rw [hgd]),
      (hbm.2.2.2.1 c).2.1, (hbm.2.2.2.1 c).2.2.1, fun i => ?_⟩,
    hbm.2.2.2.2⟩
  · simp only [List.length_set]
    by_cases hi : i = pidx
    · subst hi; rw [getD_set_self_pm st.pages hp_lt pm1]
      have h1 := (hbm.2.1 k).2.2.2 i; rw [hgd] at h1; exact h1
    · rw [getD_set_ne_pm st.pages hi pm1]; exact (hbm.2.1 k).2.2.2 i
  · simp only [List.length_set]
    by_cases hi : i = pidx
    · subst hi; rw [getD_set_self_pm st.pages hp_lt pm1]
      have h1 := (hbm.2.2.2.1 c).2.2.2 i; rw [hgd] at h1; exact h1
    · rw [getD_set_ne_pm st.pages hi pm1]; exact (hbm.2.2.2.1 c).2.2.2 i

/-- `NoFreeBuddies` is preserved whenever only page `pidx` changes and `pages'[pidx]` is not
`pageFree`. -/
theorem NoFreeBuddies.of_nonfree_change {pages pages' : List C0PageMeta} {pidx : Nat}
    (hnob : NoFreeBuddies pages) (hlen : pages'.length = pages.length)
    (hnew_nf : (pages'.getD pidx default).state ≠ pageFree)
    (hother : ∀ j, j < pages.length → j ≠ pidx →
      (pages'.getD j default).state = (pages.getD j default).state ∧
      (pages'.getD j default).sc_or_ord = (pages.getD j default).sc_or_ord) :
    NoFreeBuddies pages' := by
  dsimp only [NoFreeBuddies]
  intro i hi hfr ho hb ⟨hbf, hbo⟩
  rw [hlen] at hi hb
  have hine : i ≠ pidx := fun heq => hnew_nf (heq ▸ hfr)
  have ⟨ms, mo⟩ := hother i hi hine
  rw [ms] at hfr; rw [mo] at ho hb hbf hbo
  have hbne : (i ^^^ (1 <<< (pages.getD i default).sc_or_ord.toNat)) ≠ pidx := fun heq =>
    hnew_nf (heq ▸ hbf)
  have hb_lt : i ^^^ (1 <<< (pages.getD i default).sc_or_ord.toNat) < pages.length := by
    have : 0 < 1 <<< (pages.getD i default).sc_or_ord.toNat := by
      rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
    omega
  have ⟨bs, bo⟩ := hother _ hb_lt hbne
  rw [bs] at hbf; rw [bo] at hbo
  exact hnob i hi hfr ho hb ⟨hbf, hbo⟩

/-- Unclaiming a block `[pidx, pidx + span)` from `AllPagesCovered` yields `CoveredOutside`
for that exact span. -/
theorem CoveredOutside.of_unclaim_block {pages pages' : List C0PageMeta} {pidx span : Nat}
    (hcov : AllPagesCovered pages) (hlen : pages'.length = pages.length)
    (hspan : blockSpan (pages.getD pidx default) = span)
    (hother : ∀ j, j < pages.length → j ≠ pidx →
      (pages'.getD j default).state = (pages.getD j default).state ∧
      (pages'.getD j default).sc_or_ord = (pages.getD j default).sc_or_ord ∧
      (pages'.getD j default).run_pages = (pages.getD j default).run_pages) :
    CoveredOutside pages' (fun j => pidx ≤ j ∧ j < pidx + span) := by
  intro j hj
  rw [hlen] at hj
  by_cases hin : pidx ≤ j ∧ j < pidx + span
  · exact Or.inl hin
  · right
    obtain ⟨i, hile, hilt, hine, hispan⟩ := (hcov j hj).elim False.elim id
    have hne : i ≠ pidx := fun heq => by subst heq; rw [hspan] at hispan; exact hin ⟨hile, hispan⟩
    have ⟨ms, mo, mr⟩ := hother i hilt hne
    refine ⟨i, hile, by rw [hlen]; exact hilt, by rw [ms]; exact hine, ?_⟩
    unfold blockSpan at hispan ⊢; rw [ms, mo, mr]; exact hispan

/-- `False ∨ ...` variant of `CoveredOutside.of_unclaim_block` matching `c0BuddyFreeSpec`. -/
theorem CoveredOutside.of_unclaim_block_or_false {pages pages' : List C0PageMeta} {pidx span : Nat}
    (hcov : AllPagesCovered pages) (hlen : pages'.length = pages.length)
    (hspan : blockSpan (pages.getD pidx default) = span)
    (hother : ∀ j, j < pages.length → j ≠ pidx →
      (pages'.getD j default).state = (pages.getD j default).state ∧
      (pages'.getD j default).sc_or_ord = (pages.getD j default).sc_or_ord ∧
      (pages'.getD j default).run_pages = (pages.getD j default).run_pages) :
    CoveredOutside pages' (fun j => False ∨ (pidx ≤ j ∧ j < pidx + span)) := fun j hj =>
  (CoveredOutside.of_unclaim_block hcov hlen hspan hother j hj).imp Or.inr id

/-- Updating a non-`pageFree` descriptor to another non-`pageFree` descriptor preserves
`freePagesCount`. -/
theorem freePagesCount_set_nonfree {pages : List C0PageMeta} {pidx : Nat}
    (hp_lt : pidx < pages.length) (pm : C0PageMeta)
    (hold_nf : (pages.getD pidx default).state ≠ pageFree) (hnew_nf : pm.state ≠ pageFree) :
    freePagesCount (pages.set pidx pm) = freePagesCount pages := by
  have h := freePagesCount_set pages hp_lt pm
  simp only [ite_eq_right hold_nf, ite_eq_right hnew_nf, Nat.add_zero] at h
  exact h

/-- Exhaustive 4-state `C0PageMeta.state` classification (`≤ 3`) without `bv_omega`. -/
theorem pageState_cases {s : BitVec 8} (hle : s.toNat ≤ 3) :
    s = pageInterior ∨ s = pageFree ∨ s = pageLarge ∨ s = pageSlab := by
  rcases (by omega : s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3) with h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))

/-- Any valid page descriptor state `≤ 3` excluding `pageInterior`, `pageLarge`, and `pageSlab`
is `pageFree`. -/
theorem pageState_eq_free {s : BitVec 8} (hle : s.toNat ≤ 3)
    (hne0 : s ≠ pageInterior) (hne2 : s ≠ pageLarge) (hne3 : s ≠ pageSlab) : s = pageFree := by
  rcases pageState_cases hle with h | h | h | h
  · exact absurd h hne0
  · exact h
  · exact absurd h hne2
  · exact absurd h hne3

end

end LeanQbe.T.Std.Alloc.Proofs.Lib
