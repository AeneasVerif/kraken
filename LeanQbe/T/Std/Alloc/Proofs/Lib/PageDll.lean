/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Spec.Base

/-!
# Out-of-Band `u32` Index Doubly-Linked List & Bitmask Lemmas (`Proofs/Lib/PageDll.lean`)

Pure lemmas governing the out-of-band `C0PageMeta` index DLL (`PageDll`) and `u64` non-empty
order bitmasks (`buddy_nonempty`):
- `PageDll` bounds, head/nil equivalence, frame preservation under disjoint or non-link updates
- `PageDll.push_nil`, `PageDll.push_cons`
- `PageDll.unlink_split`, `PageDll.unlink` (all 4 `prev`/`next` cases + disjoint list preservation)
- `buddy_nonempty` bit set, bit clear, shift-zero characterization, and `c0_ctz64` order lookup.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Proofs.Lib

open LeanQbe.T.Std.Alloc.Spec

public section

/-! ## 1. `u32` Page Index & `nilPage` Helpers -/

theorem ofNat32_toNat_of_lt {i : Nat} (hi : i < 2 ^ 32) :
    (BitVec.ofNat 32 i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem ofNat32_toNat_of_le {i : Nat} (hi : i ≤ maxPages) :
    (BitVec.ofNat 32 i).toNat = i :=
  ofNat32_toNat_of_lt (by unfold maxPages at hi; omega)

theorem ofNat32_ne_nilPage {i : Nat} (hi : i ≤ maxPages) :
    BitVec.ofNat 32 i ≠ nilPage := by
  intro h
  have hto := congrArg BitVec.toNat h
  rw [ofNat32_toNat_of_le hi] at hto
  unfold maxPages at hi
  unfold nilPage at hto
  have hnil : (0xFFFFFFFF#32 : BitVec 32).toNat = 0xFFFFFFFF := rfl
  omega

theorem ofNat32_inj {i j : Nat} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32)
    (h : BitVec.ofNat 32 i = BitVec.ofNat 32 j) : i = j := by
  have hto := congrArg BitVec.toNat h
  rwa [ofNat32_toNat_of_lt hi, ofNat32_toNat_of_lt hj] at hto

theorem getD_eq_getElem_pm (pages : List C0PageMeta) {i : Nat} (hi : i < pages.length) :
    pages.getD i default = pages[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_self_pm (pages : List C0PageMeta) {i : Nat} (hi : i < pages.length)
    (pm : C0PageMeta) : (pages.set i pm).getD i default = pm := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_ne_pm (pages : List C0PageMeta) {i j : Nat} (hne : j ≠ i) (pm : C0PageMeta) :
    (pages.set i pm).getD j default = pages.getD j default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem list_eq_append_singleton_of_getLast?_eq_some {α : Type} :
    ∀ {l : List α} {x : α}, l.getLast? = some x → ∃ l', l = l' ++ [x]
  | [], _, h => nomatch h
  | [a], x, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact ⟨[], by simp [h]⟩
  | a :: b :: rest, x, h => by
    simp only [List.getLast?_cons_cons] at h
    obtain ⟨l', hl'⟩ := list_eq_append_singleton_of_getLast?_eq_some h
    exact ⟨a :: l', by simp [hl']⟩

/-! ## 2. Basic `PageDll` Properties & Frame Invariance -/

theorem PageDll.mem_lt {pages : List C0PageMeta} {prev hd : BitVec 32} {xs : List Nat}
    (h : PageDll pages prev hd xs) : ∀ {i : Nat}, i ∈ xs → i < pages.length := by
  induction xs generalizing prev hd with
  | nil => intro _ hm; nomatch hm
  | cons a rest ih =>
    rcases h with ⟨ha, _, _, hrest⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · exact ha
    · exact ih hrest hm

theorem PageDll.hd_eq_nil_iff {pages : List C0PageMeta} {prev hd : BitVec 32} {xs : List Nat}
    (hlen : pages.length ≤ maxPages) (h : PageDll pages prev hd xs) :
    hd = nilPage ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => h⟩
  | cons a rest =>
    rcases h with ⟨ha, rfl, _, _⟩
    exact ⟨fun heq => absurd heq (ofNat32_ne_nilPage (by omega)), fun hnil => nomatch hnil⟩

theorem PageDll.hd_ne_nil {pages : List C0PageMeta} {prev hd : BitVec 32} {xs : List Nat}
    (h : PageDll pages prev hd xs) (hne : hd ≠ nilPage) :
    ∃ (i : Nat) (rest : List Nat) (hi : i < pages.length),
      xs = i :: rest ∧ hd = BitVec.ofNat 32 i ∧
      (pages[i]'hi).prev_page = prev ∧
      PageDll pages (BitVec.ofNat 32 i) (pages[i]'hi).next_page rest := by
  cases xs with
  | nil => exact absurd h hne
  | cons a rest =>
    rcases h with ⟨ha, hhd, hprev, hrest⟩
    exact ⟨a, rest, ha, rfl, hhd, hprev, hrest⟩

theorem PageDll.set_of_not_mem {pages : List C0PageMeta} {prev hd : BitVec 32} {xs : List Nat}
    (h : PageDll pages prev hd xs) {j : Nat} (hj : j ∉ xs) (pm : C0PageMeta) :
    PageDll (pages.set j pm) prev hd xs := by
  induction xs generalizing prev hd with
  | nil => exact h
  | cons a rest ih =>
    rcases h with ⟨ha, hhd, hprev, hrest⟩
    have hne : j ≠ a := fun heq => hj (heq ▸ List.mem_cons_self)
    have hnot : j ∉ rest := fun hm => hj (List.mem_cons_of_mem _ hm)
    have ha' : a < (pages.set j pm).length := by simp [ha]
    have hget : (pages.set j pm)[a]'ha' = pages[a]'ha := List.getElem_set_ne hne ha'
    refine ⟨ha', hhd, ?_, ?_⟩
    · rw [hget]; exact hprev
    · rw [hget]; exact ih hrest hnot

theorem PageDll.set_nonlink {pages : List C0PageMeta} {prev hd : BitVec 32} {xs : List Nat}
    (h : PageDll pages prev hd xs) {j : Nat} {pm : C0PageMeta}
    (hprev : pm.prev_page = (pages.getD j default).prev_page)
    (hnext : pm.next_page = (pages.getD j default).next_page) :
    PageDll (pages.set j pm) prev hd xs := by
  induction xs generalizing prev hd with
  | nil => exact h
  | cons a rest ih =>
    rcases h with ⟨ha, hhd, hpa, hrest⟩
    have ha' : a < (pages.set j pm).length := by simp [ha]
    by_cases hja : j = a
    · subst hja
      have hget : (pages.set j pm)[j]'ha' = pm := List.getElem_set_self ha'
      have hgd : pages.getD j default = pages[j]'ha := getD_eq_getElem_pm pages ha
      refine ⟨ha', hhd, ?_, ?_⟩
      · rw [hget, hprev, hgd]; exact hpa
      · rw [hget, hnext, hgd]; exact ih hrest
    · have hget : (pages.set j pm)[a]'ha' = pages[a]'ha := List.getElem_set_ne hja ha'
      refine ⟨ha', hhd, ?_, ?_⟩
      · rw [hget]; exact hpa
      · rw [hget]; exact ih hrest

/-! ## 3. `PageDll` Push -/

theorem PageDll.push_nil {pages : List C0PageMeta} {i : Nat} (hi : i < pages.length)
    (pmI : C0PageMeta) (hprev : pmI.prev_page = nilPage) (hnext : pmI.next_page = nilPage) :
    PageDll (pages.set i pmI) nilPage (BitVec.ofNat 32 i) [i] := by
  have hi' : i < (pages.set i pmI).length := by simp [hi]
  refine ⟨hi', rfl, ?_, ?_⟩
  · rw [List.getElem_set_self hi']; exact hprev
  · rw [List.getElem_set_self hi']; exact hnext

theorem PageDll.push_cons {pages : List C0PageMeta} {hd : BitVec 32} {old : Nat} {rest : List Nat}
    (h : PageDll pages nilPage hd (old :: rest)) (hnodup : (old :: rest).Nodup)
    {i : Nat} (hi : i < pages.length) (hnot : i ∉ old :: rest)
    (pmI : C0PageMeta) (hprev : pmI.prev_page = nilPage) (hnext : pmI.next_page = hd) :
    let pages1 := pages.set i pmI
    let pages2 := pages1.set old { pages1.getD old default with prev_page := BitVec.ofNat 32 i }
    PageDll pages2 nilPage (BitVec.ofNat 32 i) (i :: old :: rest) := by
  intro pages1 pages2
  rcases h with ⟨hold, hhd, _, hrest⟩
  have hne : i ≠ old := fun heq => hnot (heq ▸ List.mem_cons_self)
  have hnot_rest : i ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
  have hold_not_rest : old ∉ rest := (List.nodup_cons.mp hnodup).1
  have hi1 : i < pages1.length := by simp [pages1, hi]
  have hold1 : old < pages1.length := by simp [pages1, hold]
  have hi2 : i < pages2.length := by simp [pages2, hi1]
  have hold2 : old < pages2.length := by simp [pages2, hold1]
  have hget_i : pages2[i]'hi2 = pmI := by
    change (pages1.set old _)[i]'hi2 = pmI
    rw [List.getElem_set_ne (Ne.symm hne) hi2]
    exact List.getElem_set_self hi1
  have hget_old : pages2[old]'hold2 =
      { pages1.getD old default with prev_page := BitVec.ofNat 32 i } :=
    List.getElem_set_self hold2
  have hgd_old : pages1.getD old default = pages[old]'hold := by
    rw [getD_eq_getElem_pm pages1 hold1]
    exact List.getElem_set_ne hne hold1
  refine ⟨hi2, rfl, ?_, ?_⟩
  · rw [hget_i]; exact hprev
  · rw [hget_i, hnext, hhd]
    refine ⟨hold2, rfl, ?_, ?_⟩
    · rw [hget_old]
    · rw [hget_old, hgd_old]
      have h1 := PageDll.set_of_not_mem hrest hnot_rest pmI
      exact PageDll.set_of_not_mem h1 hold_not_rest _

/-! ## 4. `PageDll` Append / Split & Unlink (All 4 Cases) -/

private theorem PageDll.append_split {pages : List C0PageMeta} {prev hd : BitVec 32}
    {pre suf : List Nat} (h : PageDll pages prev hd (pre ++ suf)) :
    match pre.getLast? with
    | none => pre = [] ∧ PageDll pages prev hd suf
    | some p =>
        ∃ hp : p < pages.length, PageDll pages (BitVec.ofNat 32 p) (pages[p]'hp).next_page suf := by
  induction pre generalizing prev hd with
  | nil => exact ⟨rfl, h⟩
  | cons a as ih =>
    cases as with
    | nil =>
      rcases h with ⟨ha, _, _, hrest⟩
      exact ⟨ha, hrest⟩
    | cons b bs =>
      rcases h with ⟨_, _, _, hrest⟩
      simpa using ih hrest

/-- Extract structural predecessor/successor metadata for any node `i ∈ xs` in a nodup `PageDll`. -/
theorem PageDll.unlink_split {pages : List C0PageMeta} {hd : BitVec 32} {xs : List Nat}
    (hlen : pages.length ≤ maxPages) (h : PageDll pages nilPage hd xs) (hnodup : xs.Nodup)
    {i : Nat} (hi : i ∈ xs) :
    ∃ (pre suf : List Nat) (hilt : i < pages.length),
      xs = pre ++ i :: suf ∧
      i ∉ pre ∧ i ∉ suf ∧ (pre ++ suf).Nodup ∧
      (let prev := (pages[i]'hilt).prev_page
       let next := (pages[i]'hilt).next_page
       (prev = nilPage → pre = [] ∧ hd = BitVec.ofNat 32 i) ∧
       (prev ≠ nilPage →
          ∃ (pre' : List Nat) (p : Nat) (hp : p < pages.length),
            pre = pre' ++ [p] ∧ prev = BitVec.ofNat 32 p ∧
            p ≠ i ∧ p ∉ pre' ∧ p ∉ suf ∧
            (pages[p]'hp).next_page = BitVec.ofNat 32 i) ∧
       (next = nilPage → suf = []) ∧
       (next ≠ nilPage →
          ∃ (n : Nat) (suf' : List Nat) (hn : n < pages.length),
            suf = n :: suf' ∧ next = BitVec.ofNat 32 n ∧
            n ≠ i ∧ n ∉ pre ∧ n ∉ suf' ∧
            (pages[n]'hn).prev_page = BitVec.ofNat 32 i)) := by
  obtain ⟨pre, suf, hxs⟩ := List.append_of_mem hi
  subst hxs
  have hnd_app := List.nodup_append.mp hnodup
  have hnd_pre := hnd_app.1
  have hnd_cons := List.nodup_cons.mp hnd_app.2.1
  have hdisj := hnd_app.2.2
  have hi_not_pre : i ∉ pre := fun hp => hdisj i hp i List.mem_cons_self rfl
  have hi_not_suf : i ∉ suf := hnd_cons.1
  have hnd_ps : (pre ++ suf).Nodup :=
    List.nodup_append.mpr ⟨hnd_pre, hnd_cons.2, fun a ha b hb =>
      hdisj a ha b (List.mem_cons_of_mem _ hb)⟩
  have hsp := PageDll.append_split h
  cases hlast : pre.getLast? with
  | none =>
    rw [hlast] at hsp
    rcases hsp with ⟨rfl, hiDll⟩
    rcases hiDll with ⟨hilt, hhd, hprev_eq, hsufDll⟩
    refine ⟨[], suf, hilt, rfl, hi_not_pre, hi_not_suf, hnd_ps, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨rfl, hhd⟩
    · intro hne; exact absurd hprev_eq hne
    · intro hnext_nil; exact (PageDll.hd_eq_nil_iff hlen hsufDll).mp hnext_nil
    · intro hnext_ne
      obtain ⟨n, suf', hn, hsuf, hnext_eq, hn_prev, _⟩ := PageDll.hd_ne_nil hsufDll hnext_ne
      subst hsuf
      have hn_ne_i : n ≠ i := fun heq => hi_not_suf (heq ▸ List.mem_cons_self)
      have hn_not_suf' : n ∉ suf' := (List.nodup_cons.mp hnd_cons.2).1
      exact ⟨n, suf', hn, rfl, hnext_eq, hn_ne_i, by simp, hn_not_suf', hn_prev⟩
  | some p =>
    rw [hlast] at hsp
    rcases hsp with ⟨hp, hiDll⟩
    rcases hiDll with ⟨hilt, hp_next, hprev_eq, hsufDll⟩
    obtain ⟨pre', hpre_eq⟩ := list_eq_append_singleton_of_getLast?_eq_some hlast
    have hp_mem_pre : p ∈ pre := by rw [hpre_eq]; simp
    have hp_ne_i : p ≠ i := fun heq => hi_not_pre (heq ▸ hp_mem_pre)
    have hnd_pre' := hnd_pre
    rw [hpre_eq] at hnd_pre'
    have hp_not_pre' : p ∉ pre' := by
      have := (List.nodup_append.mp hnd_pre').2.2
      intro hm; exact this p hm p List.mem_cons_self rfl
    have hp_not_suf : p ∉ suf := fun hm => hdisj p hp_mem_pre p (List.mem_cons_of_mem _ hm) rfl
    have hprev_ne : (pages[i]'hilt).prev_page ≠ nilPage := by
      rw [hprev_eq]; exact ofNat32_ne_nilPage (by omega)
    refine ⟨pre, suf, hilt, rfl, hi_not_pre, hi_not_suf, hnd_ps, ?_, ?_, ?_, ?_⟩
    · intro hnil; exact absurd hnil hprev_ne
    · intro _
      exact ⟨pre', p, hp, hpre_eq, hprev_eq, hp_ne_i, hp_not_pre', hp_not_suf, hp_next⟩
    · intro hnext_nil; exact (PageDll.hd_eq_nil_iff hlen hsufDll).mp hnext_nil
    · intro hnext_ne
      obtain ⟨n, suf', hn, hsuf, hnext_eq, hn_prev, _⟩ := PageDll.hd_ne_nil hsufDll hnext_ne
      subst hsuf
      have hn_ne_i : n ≠ i := fun heq => hi_not_suf (heq ▸ List.mem_cons_self)
      have hn_not_pre : n ∉ pre :=
        fun hm => hdisj n hm n (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      have hn_not_suf' : n ∉ suf' := (List.nodup_cons.mp hnd_cons.2).1
      exact ⟨n, suf', hn, rfl, hnext_eq, hn_ne_i, hn_not_pre, hn_not_suf', hn_prev⟩

/-- Reconnect a `PageDll` prefix `pre' ++ [p]` to `suf'` in `pages'` agreeing on `pre'` and
preserving `p.prev_page`. -/
private theorem PageDll.splice_pre {pages pages' : List C0PageMeta} {prev hd : BitVec 32}
    {pre' : List Nat} {p : Nat} {suf suf' : List Nat}
    (h : PageDll pages prev hd (pre' ++ [p] ++ suf))
    (hagree : ∀ a ∈ pre', ∀ (ha : a < pages.length),
      ∃ ha' : a < pages'.length, pages'[a]'ha' = pages[a]'ha)
    (hp' : p < pages'.length)
    (hp_prev : ∀ (hp : p < pages.length), (pages'[p]'hp').prev_page = (pages[p]'hp).prev_page)
    (hsuf' : PageDll pages' (BitVec.ofNat 32 p) (pages'[p]'hp').next_page suf') :
    PageDll pages' prev hd (pre' ++ p :: suf') := by
  induction pre' generalizing prev hd with
  | nil =>
    simp only [List.nil_append, List.cons_append] at h ⊢
    rcases h with ⟨hp0, hhd, hprev0, _⟩
    exact ⟨hp', hhd, by rw [hp_prev hp0]; exact hprev0, hsuf'⟩
  | cons a as ih =>
    simp only [List.cons_append] at h ⊢
    rcases h with ⟨ha, hhd, hprev_a, hrest⟩
    obtain ⟨ha', hget⟩ := hagree a List.mem_cons_self ha
    refine ⟨ha', hhd, ?_, ?_⟩
    · rw [hget]; exact hprev_a
    · rw [hget]
      exact ih hrest (fun x hx => hagree x (List.mem_cons_of_mem _ hx))

/-- Master `PageDll` unlink theorem covering all 4 `(prev, next)` combinations in one step. -/
theorem PageDll.unlink {pages : List C0PageMeta} {hd : BitVec 32} {xs : List Nat}
    (hlen : pages.length ≤ maxPages) (h : PageDll pages nilPage hd xs) (hnodup : xs.Nodup)
    {i : Nat} (hi : i ∈ xs) (pmCleared : C0PageMeta) :
    ∃ (pre suf : List Nat) (hilt : i < pages.length),
      xs = pre ++ i :: suf ∧
      (pre ++ suf).Nodup ∧
      (∀ x, x ∈ pre ++ suf ↔ x ∈ xs ∧ x ≠ i) ∧
      let prev := (pages[i]'hilt).prev_page
      let next := (pages[i]'hilt).next_page
      let pages1 :=
        if prev ≠ nilPage then
          pages.set prev.toNat { pages.getD prev.toNat default with next_page := next }
        else pages
      let hd1 := if prev ≠ nilPage then hd else next
      let pages2 :=
        if next ≠ nilPage then
          pages1.set next.toNat { pages1.getD next.toNat default with prev_page := prev }
        else pages1
      let pages3 := pages2.set i pmCleared
      PageDll pages3 nilPage hd1 (pre ++ suf) ∧
      (hd1 = nilPage ↔ pre ++ suf = []) ∧
      (prev = nilPage ∧ next = nilPage ↔ pre ++ suf = []) ∧
      (∀ (ys : List Nat) (hd' : BitVec 32),
        (∀ y ∈ ys, y ∉ xs) → PageDll pages nilPage hd' ys → PageDll pages3 nilPage hd' ys) := by
  obtain ⟨pre, suf, hilt, hxs, hi_not_pre, hi_not_suf, hnd_ps,
    hprev_nil, hprev_ne, hnext_nil, hnext_ne⟩ :=
    PageDll.unlink_split hlen h hnodup hi
  have hmem_iff : ∀ x, x ∈ pre ++ suf ↔ x ∈ xs ∧ x ≠ i := by
    intro x
    rw [hxs, List.mem_append, List.mem_append, List.mem_cons]
    constructor
    · rintro (hx | hx)
      · exact ⟨Or.inl hx, fun heq => hi_not_pre (heq ▸ hx)⟩
      · exact ⟨Or.inr (Or.inr hx), fun heq => hi_not_suf (heq ▸ hx)⟩
    · rintro ⟨hx | rfl | hx, hne⟩
      · exact Or.inl hx
      · exact absurd rfl hne
      · exact Or.inr hx
  refine ⟨pre, suf, hilt, hxs, hnd_ps, hmem_iff, ?_⟩
  dsimp only
  let prev := (pages[i]'hilt).prev_page
  let next := (pages[i]'hilt).next_page
  let pages1 :=
    if prev ≠ nilPage then
      pages.set prev.toNat { pages.getD prev.toNat default with next_page := next }
    else pages
  let hd1 := if prev ≠ nilPage then hd else next
  let pages2 :=
    if next ≠ nilPage then
      pages1.set next.toNat { pages1.getD next.toNat default with prev_page := prev }
    else pages1
  let pages3 := pages2.set i pmCleared
  change PageDll pages3 nilPage hd1 (pre ++ suf) ∧
    (hd1 = nilPage ↔ pre ++ suf = []) ∧
    (prev = nilPage ∧ next = nilPage ↔ pre ++ suf = []) ∧
    (∀ (ys : List Nat) (hd' : BitVec 32),
      (∀ y ∈ ys, y ∉ xs) → PageDll pages nilPage hd' ys → PageDll pages3 nilPage hd' ys)
  have hdisj_pres : ∀ (ys : List Nat) (hd' : BitVec 32),
      (∀ y ∈ ys, y ∉ xs) → PageDll pages nilPage hd' ys → PageDll pages3 nilPage hd' ys := by
    intro ys hd' hdisj hys
    have hi_not_ys : i ∉ ys := fun hm => hdisj i hm hi
    have h1 : PageDll pages1 nilPage hd' ys := by
      dsimp only [pages1]
      split
      · rename_i hpne
        obtain ⟨pre', p, hp, hpre_eq, hprev_eq, _, _, _, _⟩ := hprev_ne hpne
        have hp_toNat : prev.toNat = p := by
          change (pages[i]'hilt).prev_page.toNat = p
          rw [hprev_eq]; exact ofNat32_toNat_of_le (by omega)
        have hp_mem : p ∈ xs := by rw [hxs, hpre_eq]; simp
        have hp_not_ys : prev.toNat ∉ ys := by rw [hp_toNat]; exact fun hm => hdisj p hm hp_mem
        exact PageDll.set_of_not_mem hys hp_not_ys _
      · exact hys
    have h2 : PageDll pages2 nilPage hd' ys := by
      dsimp only [pages2]
      split
      · rename_i hnne
        obtain ⟨n, suf', hn, hsuf_eq, hnext_eq, _, _, _, _⟩ := hnext_ne hnne
        have hn_toNat : next.toNat = n := by
          change (pages[i]'hilt).next_page.toNat = n
          rw [hnext_eq]; exact ofNat32_toNat_of_le (by omega)
        have hn_mem : n ∈ xs := by rw [hxs, hsuf_eq]; simp
        have hn_not_ys : next.toNat ∉ ys := by rw [hn_toNat]; exact fun hm => hdisj n hm hn_mem
        exact PageDll.set_of_not_mem h1 hn_not_ys _
      · exact h1
    exact PageDll.set_of_not_mem h2 hi_not_ys pmCleared
  have hlen1 : pages1.length = pages.length := by dsimp only [pages1]; split <;> simp
  have hlen2 : pages2.length = pages.length := by dsimp only [pages2]; split <;> simp [hlen1]
  have hlen3 : pages3.length ≤ maxPages := by simp [pages3, hlen2, hlen]
  have hdll3 : PageDll pages3 nilPage hd1 (pre ++ suf) := by
    by_cases hp : prev = nilPage
    · obtain ⟨hpre0, _⟩ := hprev_nil hp
      have hp1_eq : pages1 = pages := by simp [pages1, hp]
      have hd1_eq : hd1 = next := by simp [hd1, hp]
      rw [hpre0, List.nil_append, hd1_eq]
      by_cases hn : next = nilPage
      · have hsuf0 := hnext_nil hn
        rw [hsuf0, hn]; rfl
      · obtain ⟨n, suf', hn_lt, hsuf_eq, hnext_eq, _, _, hn_not_suf', _⟩ := hnext_ne hn
        rw [hsuf_eq]
        have hn_toNat : next.toNat = n := by
          change (pages[i]'hilt).next_page.toNat = n
          rw [hnext_eq]; exact ofNat32_toNat_of_le (by omega)
        have hxs' : xs = i :: n :: suf' := by rw [hxs, hpre0, hsuf_eq]; rfl
        rw [hxs'] at h
        rcases h with ⟨_, _, _, hni⟩
        rcases hni with ⟨_, _, _, hsuf'_dll⟩
        have hp2_eq : pages2 =
            pages.set n { pages.getD n default with prev_page := nilPage } := by
          simp [pages2, hn, hp1_eq, hn_toNat, hp]
        have hn2 : n < pages2.length := by rw [hlen2]; exact hn_lt
        have hget2_n : pages2[n]'hn2 = { pages[n]'hn_lt with prev_page := nilPage } := by
          have := getD_eq_getElem_pm pages2 hn2
          rw [← this, hp2_eq, getD_set_self_pm pages hn_lt, getD_eq_getElem_pm pages hn_lt]
        have hdll2 : PageDll pages2 nilPage next (n :: suf') := by
          refine ⟨hn2, hnext_eq, ?_, ?_⟩
          · rw [hget2_n]
          · rw [hget2_n, hp2_eq]
            exact PageDll.set_of_not_mem hsuf'_dll hn_not_suf' _
        have hi_not_nsuf' : i ∉ n :: suf' := by rwa [← hsuf_eq]
        exact PageDll.set_of_not_mem hdll2 hi_not_nsuf' pmCleared
    · obtain ⟨pre', p, hp_lt, hpre_eq, hprev_eq, hp_ne_i, hp_not_pre', hp_not_suf, _⟩ :=
        hprev_ne hp
      have hp_toNat : prev.toNat = p := by
        change (pages[i]'hilt).prev_page.toNat = p
        rw [hprev_eq]; exact ofNat32_toNat_of_le (by omega)
      have hp1_eq : pages1 =
          pages.set p { pages[p]'hp_lt with next_page := next } := by
        dsimp only [pages1]
        rw [ite_eq_left hp, hp_toNat, getD_eq_getElem_pm pages hp_lt]
      have hd1_eq : hd1 = hd := by simp [hd1, hp]
      rw [hd1_eq, hpre_eq, List.append_assoc, List.singleton_append]
      have hxs_sp : xs = pre' ++ [p] ++ (i :: suf) := by
        rw [hxs, hpre_eq, List.append_assoc]
      have h_sp : PageDll pages nilPage hd (pre' ++ [p] ++ (i :: suf)) := hxs_sp ▸ h
      have hp2_lt : p < pages2.length := by rw [hlen2]; exact hp_lt
      by_cases hn : next = nilPage
      · have hsuf0 := hnext_nil hn
        have hp2_eq : pages2 = pages1 := by simp [pages2, hn]
        have hget2_p : pages2[p]'hp2_lt = { pages[p]'hp_lt with next_page := next } := by
          have := getD_eq_getElem_pm pages2 hp2_lt
          rw [← this, hp2_eq, hp1_eq, getD_set_self_pm pages hp_lt]
        rw [hsuf0]
        have hdll2 : PageDll pages2 nilPage hd (pre' ++ p :: []) := by
          refine PageDll.splice_pre h_sp (fun a ha ha_lt => ?_) hp2_lt (fun _ => ?_) ?_
          · have hne : a ≠ p := fun heq => hp_not_pre' (heq ▸ ha)
            have ha2 : a < pages2.length := by rw [hlen2]; exact ha_lt
            refine ⟨ha2, ?_⟩
            rw [← getD_eq_getElem_pm pages2 ha2, hp2_eq, hp1_eq, getD_set_ne_pm pages hne,
              getD_eq_getElem_pm pages ha_lt]
          · rw [hget2_p]
          · rw [hget2_p]; exact hn
        have hi_not_l : i ∉ pre' ++ p :: [] := by
          intro hm
          apply hi_not_pre
          rw [hpre_eq, List.mem_append, List.mem_singleton]
          simpa using hm
        exact PageDll.set_of_not_mem hdll2 hi_not_l pmCleared
      · obtain ⟨n, suf', hn_lt, hsuf_eq, hnext_eq, _, hn_not_pre, hn_not_suf', _⟩ :=
          hnext_ne hn
        have hn_toNat : next.toNat = n := by
          change (pages[i]'hilt).next_page.toNat = n
          rw [hnext_eq]; exact ofNat32_toNat_of_le (by omega)
        have hp_ne_n : p ≠ n := fun heq => hp_not_suf (by rw [hsuf_eq, heq]; simp)
        have hn_not_pre' : n ∉ pre' := fun hm => hn_not_pre (by rw [hpre_eq]; simp [hm])
        have hxs_full : xs = pre' ++ [p] ++ (i :: n :: suf') := by
          rw [hxs_sp, hsuf_eq]
        have hsp_full := PageDll.append_split (hxs_full ▸ h)
        have hlast_p : (pre' ++ [p]).getLast? = some p := by simp
        rw [hlast_p] at hsp_full
        rcases hsp_full with ⟨_, h_i_dll⟩
        rcases h_i_dll with ⟨_, _, _, h_n_dll⟩
        rcases h_n_dll with ⟨_, _, _, hsuf'_dll⟩
        have hn1 : n < pages1.length := by rw [hlen1]; exact hn_lt
        have hget_n1 : pages1.getD n default = pages[n]'hn_lt := by
          rw [hp1_eq, getD_set_ne_pm pages (Ne.symm hp_ne_n), getD_eq_getElem_pm pages hn_lt]
        have hp2_eq : pages2 =
            pages1.set n { pages[n]'hn_lt with prev_page := prev } := by
          dsimp only [pages2]
          rw [ite_eq_left hn, hn_toNat, hget_n1]
        have hsuf'_p1 : PageDll pages1 (BitVec.ofNat 32 n) (pages[n]'hn_lt).next_page suf' := by
          rw [hp1_eq]
          have hp_not_suf' : p ∉ suf' := fun hm => hp_not_suf (by rw [hsuf_eq]; simp [hm])
          exact PageDll.set_of_not_mem hsuf'_dll hp_not_suf' _
        have hsuf'_p2 : PageDll pages2 (BitVec.ofNat 32 n) (pages[n]'hn_lt).next_page suf' := by
          rw [hp2_eq]
          exact PageDll.set_of_not_mem hsuf'_p1 hn_not_suf' _
        have hn2 : n < pages2.length := by rw [hlen2]; exact hn_lt
        have hget2_n : pages2[n]'hn2 = { pages[n]'hn_lt with prev_page := prev } := by
          rw [← getD_eq_getElem_pm pages2 hn2, hp2_eq, getD_set_self_pm pages1 hn1]
        have h_n_p2 : PageDll pages2 (BitVec.ofNat 32 p) next (n :: suf') := by
          refine ⟨hn2, hnext_eq, ?_, ?_⟩
          · rw [hget2_n]; exact hprev_eq
          · rw [hget2_n]; exact hsuf'_p2
        have hp2_get : pages2[p]'hp2_lt = { pages[p]'hp_lt with next_page := next } := by
          rw [← getD_eq_getElem_pm pages2 hp2_lt, hp2_eq, getD_set_ne_pm pages1 hp_ne_n, hp1_eq,
            getD_set_self_pm pages hp_lt]
        rw [hsuf_eq]
        have hdll2 : PageDll pages2 nilPage hd (pre' ++ p :: n :: suf') := by
          refine PageDll.splice_pre h_sp (fun a ha ha_lt => ?_) hp2_lt (fun _ => ?_) ?_
          · have hpa : a ≠ p := fun heq => hp_not_pre' (heq ▸ ha)
            have hna : a ≠ n := fun heq => hn_not_pre' (heq ▸ ha)
            have ha2 : a < pages2.length := by rw [hlen2]; exact ha_lt
            refine ⟨ha2, ?_⟩
            rw [← getD_eq_getElem_pm pages2 ha2, hp2_eq, getD_set_ne_pm pages1 hna, hp1_eq,
              getD_set_ne_pm pages hpa, getD_eq_getElem_pm pages ha_lt]
          · rw [hp2_get]
          · rw [hp2_get]; exact h_n_p2
        have hi_not_l : i ∉ pre' ++ p :: n :: suf' := by
          intro hm
          rw [List.mem_append, List.mem_cons] at hm
          rcases hm with hm | rfl | hm
          · exact hi_not_pre (by rw [hpre_eq]; simp [hm])
          · exact hp_ne_i rfl
          · exact hi_not_suf (by rw [hsuf_eq]; exact hm)
        exact PageDll.set_of_not_mem hdll2 hi_not_l pmCleared
  have hhd_nil : hd1 = nilPage ↔ pre ++ suf = [] :=
    PageDll.hd_eq_nil_iff hlen3 hdll3
  have hpn_nil : (prev = nilPage ∧ next = nilPage) ↔ pre ++ suf = [] := by
    constructor
    · rintro ⟨hp, hn⟩
      rw [(hprev_nil hp).1, hnext_nil hn]; rfl
    · intro hempty
      have hpre0 : pre = [] := (List.append_eq_nil_iff.mp hempty).1
      have hsuf0 : suf = [] := (List.append_eq_nil_iff.mp hempty).2
      constructor
      · exact Classical.byContradiction fun hpne => by
          obtain ⟨pre', p, _, hpre_eq, _, _, _, _, _⟩ := hprev_ne hpne
          rw [hpre0] at hpre_eq
          exact List.append_ne_nil_of_right_ne_nil pre' (List.cons_ne_nil p []) hpre_eq.symm
      · exact Classical.byContradiction fun hnne => by
          obtain ⟨n, suf', _, hsuf_eq, _, _, _, _, _⟩ := hnext_ne hnne
          rw [hsuf0] at hsuf_eq
          nomatch hsuf_eq
  exact ⟨hdll3, hhd_nil, hpn_nil, hdisj_pres⟩

/-! ## 5. `buddy_nonempty` Bitmask & `c0_ctz64` Lemmas -/

theorem bv64_or_shl_getLsbD (mask : BitVec 64) {ord : Nat} (hord : ord < 64)
    (j : Nat) (hj : j < 64) :
    (mask ||| (1#64 <<< BitVec.ofNat 64 ord)).getLsbD j =
      (mask.getLsbD j || decide (j = ord)) := by
  have hsh : (BitVec.ofNat 64 ord).toNat = ord := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.getLsbD_or, BitVec.shiftLeft_eq', hsh, BitVec.getLsbD_shiftLeft]
  by_cases hjeq : j = ord
  · subst hjeq
    simp [hj, Nat.sub_self]
  · by_cases hlt : j < ord
    · simp [hj, hjeq, hlt]
    · have hgt : 0 < j - ord := by omega
      have h1 : (1#64 : BitVec 64).getLsbD (j - ord) = false := by
        simp [BitVec.getLsbD, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.testBit_lt_two_pow (by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt; omega : 1 < 2 ^ (j - ord))]
      simp [hj, hjeq, hlt, h1]

theorem bv64_and_not_shl_getLsbD (mask : BitVec 64) {ord : Nat} (hord : ord < 64)
    (j : Nat) (hj : j < 64) :
    (mask &&& ~~~(1#64 <<< BitVec.ofNat 64 ord)).getLsbD j =
      (mask.getLsbD j && decide (j ≠ ord)) := by
  have hsh : (BitVec.ofNat 64 ord).toNat = ord := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.shiftLeft_eq', hsh, BitVec.getLsbD_shiftLeft]
  by_cases hjeq : j = ord
  · subst hjeq
    simp [hj, Nat.sub_self]
  · by_cases hlt : j < ord
    · simp [hj, hjeq, hlt]
    · have hgt : 0 < j - ord := by omega
      have h1 : (1#64 : BitVec 64).getLsbD (j - ord) = false := by
        simp [BitVec.getLsbD, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.testBit_lt_two_pow (by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt; omega : 1 < 2 ^ (j - ord))]
      simp [hj, hjeq, hlt, h1]

theorem bv64_shr_eq_zero_iff (mask : BitVec 64) {ord : Nat} (hord : ord < 64) :
    mask >>> BitVec.ofNat 64 ord = 0#64 ↔
      ∀ k, ord ≤ k → k < 64 → mask.getLsbD k = false := by
  have hsh : (BitVec.ofNat 64 ord).toNat = ord := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.ushiftRight_eq', hsh]
  constructor
  · intro hz k hk1 hk2
    have hbit := congrArg (fun x => x.getLsbD (k - ord)) hz
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hbit
    have hadd : ord + (k - ord) = k := by omega
    rwa [hadd] at hbit
  · intro hall
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases hlt : ord + j < 64
    · exact hall (ord + j) (by omega) hlt
    · exact BitVec.getLsbD_of_ge mask _ (by omega)

theorem bv64_ctz_of_shr_ne_zero {mask : BitVec 64} {ord : Nat} (hord : ord < numOrders)
    (hupper : ∀ k, numOrders ≤ k → k < 64 → mask.getLsbD k = false)
    (hne : mask >>> BitVec.ofNat 64 ord ≠ 0#64) :
    let avail := mask >>> BitVec.ofNat 64 ord
    let ctz := avail.reverse.clz.toNat
    ctz < 64 ∧ ord + ctz < numOrders ∧ mask.getLsbD (ord + ctz) = true := by
  dsimp only
  let avail := mask >>> BitVec.ofNat 64 ord
  change avail.reverse.clz.toNat < 64 ∧ ord + avail.reverse.clz.toNat < numOrders ∧
    mask.getLsbD (ord + avail.reverse.clz.toNat) = true
  have hsh : (BitVec.ofNat 64 ord).toNat = ord := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold numOrders at hord; omega)]
  have hctz_lt : avail.reverse.clz.toNat < 64 := by
    have h := (BitVec.ctz_lt_iff_ne_zero (x := avail)).mpr hne
    rw [BitVec.ctz_eq_reverse_clz] at h
    simpa [BitVec.lt_def] using h
  have hbit_avail : avail.getLsbD avail.reverse.clz.toNat = true := by
    have ht := BitVec.getLsbD_true_ctz_of_ne_zero (x := avail) hne
    rwa [BitVec.ctz_eq_reverse_clz] at ht
  have hbit_mask : mask.getLsbD (ord + avail.reverse.clz.toNat) = true := by
    have h1 : (mask >>> ord).getLsbD avail.reverse.clz.toNat = true := by
      have heq : avail = mask >>> ord := by
        change mask >>> BitVec.ofNat 64 ord = mask >>> ord
        rw [BitVec.ushiftRight_eq', hsh]
      exact heq ▸ hbit_avail
    rwa [BitVec.getLsbD_ushiftRight] at h1
  have hlt64 : ord + avail.reverse.clz.toNat < 64 := by
    exact Classical.byContradiction fun hge => by
      have hf := BitVec.getLsbD_of_ge mask (ord + avail.reverse.clz.toNat) (by omega)
      rw [hf] at hbit_mask
      nomatch hbit_mask
  have hlt24 : ord + avail.reverse.clz.toNat < numOrders := by
    exact Classical.byContradiction fun hge => by
      have hf := hupper (ord + avail.reverse.clz.toNat) (by omega) hlt64
      rw [hf] at hbit_mask
      nomatch hbit_mask
  exact ⟨hctz_lt, hlt24, hbit_mask⟩

end

end LeanQbe.T.Std.Alloc.Proofs.Lib
