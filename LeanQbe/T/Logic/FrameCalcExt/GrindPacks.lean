/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public import LeanQbe.T.Trie

/-!
# Scoped `[grind]` `List` & `LeanQbe.T.Trie` Packs (`FrameCalcExt.GrindPacks`)

Zero-`meta` umbrella re-exporting `FrameCalcExt.ListSimp` (`List` & `Array` `[scoped grind]` pack)
together with the `LeanQbe.T.Trie` `[scoped grind =]` / `[scoped grind →]` pack under
`namespace LeanQbe.T.FC.Ext`.

Kept separate from `precompileLibrary = true` `FrameCalcExt.ListSimp` so `Trie` (which lives in
`LeanQbeFastInterpDeps`) does not introduce a native shared-library build cycle into
`LeanQbeFrameCalcExtListSimp`.

Usage:
```lean
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
open scoped LeanQbe.T.FC.Ext
```
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

/-! ### Scoped `[grind]` `LeanQbe.T.Trie` Pack -/

attribute [scoped grind =]
  LeanQbe.T.Trie.find?_insert_self LeanQbe.T.Trie.find?_insert_ne
  LeanQbe.T.Trie.find?_erase_self LeanQbe.T.Trie.find?_erase_ne
  LeanQbe.T.Trie.getD_empty
  LeanQbe.T.Trie.getD_insert LeanQbe.T.Trie.getD_insert_self LeanQbe.T.Trie.getD_insert_ne
  LeanQbe.T.Trie.getD_erase LeanQbe.T.Trie.getD_erase_self LeanQbe.T.Trie.getD_erase_ne

theorem trie_getD_of_find?_eq_some {α : Type} {t : LeanQbe.T.Trie α} {i : Nat}
    {v d : α} (h : t.find? i = some v) :
    t.getD i d = v := by
  rw [LeanQbe.T.Trie.getD_def, h]; rfl

@[scoped grind =] theorem trie_getD_of_find?_eq_none {α : Type} {t : LeanQbe.T.Trie α} {i : Nat}
    {d : α} (h : t.find? i = none) :
    t.getD i d = d := by
  rw [LeanQbe.T.Trie.getD_def, h]; rfl

@[scoped grind →] theorem trie_find?_insert_ne_of_none {α : Type} {t : LeanQbe.T.Trie α}
    {i j : Nat} {v : α} (h : (t.insert i v).find? j = none) :
    j ≠ i ∧ t.find? j = none := by
  rw [LeanQbe.T.Trie.find?_insert] at h
  by_cases hji : j = i
  · simp [hji] at h
  · simp only [hji, ↓reduceIte] at h; exact ⟨hji, h⟩

@[scoped grind →] theorem trie_find?_of_insert_eq_some_ne {α : Type} {t : LeanQbe.T.Trie α}
    {i j : Nat} {v w : α} (h : (t.insert i v).find? j = some w) (hne : j ≠ i) :
    t.find? j = some w := by
  rwa [LeanQbe.T.Trie.find?_insert_ne t v hne] at h

theorem trie_find?_insert_comm {α : Type} (t : LeanQbe.T.Trie α) {i j : Nat} (v w : α)
    (hne : i ≠ j) (k : Nat) :
    ((t.insert i v).insert j w).find? k = ((t.insert j w).insert i v).find? k := by
  by_cases hkj : k = j
  · subst hkj; rw [LeanQbe.T.Trie.find?_insert_self,
      LeanQbe.T.Trie.find?_insert_ne _ _ hne.symm, LeanQbe.T.Trie.find?_insert_self]
  · by_cases hki : k = i
    · subst hki; rw [LeanQbe.T.Trie.find?_insert_ne _ _ hne,
        LeanQbe.T.Trie.find?_insert_self, LeanQbe.T.Trie.find?_insert_self]
    · rw [LeanQbe.T.Trie.find?_insert_ne _ _ hkj, LeanQbe.T.Trie.find?_insert_ne _ _ hki,
        LeanQbe.T.Trie.find?_insert_ne _ _ hki, LeanQbe.T.Trie.find?_insert_ne _ _ hkj]

theorem trie_find?_insert_overwrite {α : Type} (t : LeanQbe.T.Trie α) (i : Nat) (v w : α)
    (k : Nat) :
    ((t.insert i v).insert i w).find? k = (t.insert i w).find? k := by
  by_cases hki : k = i
  · subst hki; rw [LeanQbe.T.Trie.find?_insert_self, LeanQbe.T.Trie.find?_insert_self]
  · rw [LeanQbe.T.Trie.find?_insert_ne _ _ hki, LeanQbe.T.Trie.find?_insert_ne _ _ hki,
      LeanQbe.T.Trie.find?_insert_ne _ _ hki]

theorem trie_getD_eq_of_find?_eq {α : Type} {t₁ t₂ : LeanQbe.T.Trie α} {i : Nat} (d : α)
    (h : t₁.find? i = t₂.find? i) :
    t₁.getD i d = t₂.getD i d := by
  rw [LeanQbe.T.Trie.getD_def, LeanQbe.T.Trie.getD_def, h]

end

end LeanQbe.T.FC.Ext
