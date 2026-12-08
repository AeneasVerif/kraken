/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLink
public import LeanQbe.T.MainCertSegApi

/-!
# Leaf Certificate Helpers for Bitblast LinkedCert Assembly (`Bitblast.Build.CertHelpers`)

Provides pure `chunksHints_append`, `SegChunks` concatenation helpers, and structural `btFuel`
without `meta import Lean` or editing `MainCertCore.lean` so `Kissat/Build/*` keeps 100%
`~/.cache/lake` reuse (`0` `[M3]` violations).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.CertHelpers

open LeanQbe.T

theorem chunksHints_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksHints (cs₁ ++ cs₂) = chunksHints cs₁ ++ chunksHints cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show c.hints ++ chunksHints (cs₁ ++ cs₂) = (c.hints ++ chunksHints cs₁) ++ chunksHints cs₂
    rw [chunksHints_append cs₁ cs₂, List.append_assoc]

theorem chunksHints_allChunks_nil {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} :
    chunksHints (SegChunks.allChunks ([] : List (SegChunks T lt exits nX maxB))) = [] := rfl

theorem chunksHints_allChunks_cons {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} (s : SegChunks T lt exits nX maxB)
    (ss : List (SegChunks T lt exits nX maxB)) :
    chunksHints (SegChunks.allChunks (s :: ss)) =
      chunksHints s.chunks ++ chunksHints (SegChunks.allChunks ss) := by
  change chunksHints (s.chunks ++ SegChunks.allChunks ss) = _
  exact chunksHints_append s.chunks (SegChunks.allChunks ss)

theorem hints_singleton_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxB : Nat}
    {a : List T.Hints} {s : SegChunks T lt exits nX maxB}
    (ha : a = chunksHints s.chunks) :
    a = chunksHints (SegChunks.allChunks [s]) := by
  rw [chunksHints_allChunks_cons, chunksHints_allChunks_nil, List.append_nil, ha]

theorem hints_cons_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxB : Nat}
    {a b : List T.Hints} {s : SegChunks T lt exits nX maxB}
    {ss : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints s.chunks)
    (hb : b = chunksHints (SegChunks.allChunks ss)) :
    a ++ b = chunksHints (SegChunks.allChunks (s :: ss)) := by
  rw [chunksHints_allChunks_cons, ha, hb]

theorem hints_append_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxB : Nat}
    {a b : List T.Hints} {ss₁ ss₂ : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints (SegChunks.allChunks ss₁))
    (hb : b = chunksHints (SegChunks.allChunks ss₂)) :
    a ++ b = chunksHints (SegChunks.allChunks (ss₁ ++ ss₂)) := by
  rw [SegChunks.allChunks_append, chunksHints_append, ha, hb]

/-- Structural fuel-bounded version of oracle `_mkBTGo` for fast kernel conversion checks. -/
@[expose] def btFuel : Nat → Nat → Nat → Nat → Trie Bool → Trie Bool
  | 0, _, _, _, acc => acc
  | k + 1, i, t, f, acc =>
    if t = 0 ∧ f = 0 then acc
    else
      let acc' := if t % 2 == 1 then acc.insert i true
        else if f % 2 == 1 then acc.insert i false else acc
      btFuel k (i + 1) (t / 2) (f / 2) acc'

private theorem btFuel_go (go : Nat → Nat → Nat → Trie Bool → Trie Bool)
    (hgo : ∀ i t f acc, go i t f acc =
      if _h : t = 0 ∧ f = 0 then acc
      else
        let acc' := if t % 2 == 1 then acc.insert i true
          else if f % 2 == 1 then acc.insert i false else acc
        go (i + 1) (t / 2) (f / 2) acc')
    (k i t f : Nat) (acc : Trie Bool) (hk : t + f ≤ k) :
    go i t f acc = btFuel (k + 1) i t f acc := by
  induction k generalizing i t f acc with
  | zero =>
    have ht : t = 0 := by omega
    have hf : f = 0 := by omega
    subst ht hf
    rw [hgo]; simp [btFuel]
  | succ k ih =>
    rw [hgo]
    by_cases h0 : t = 0 ∧ f = 0
    · simp [h0, btFuel]
    · simp only [h0, ↓reduceDIte, ↓reduceIte, btFuel]
      apply ih
      omega

theorem btFuel_mk (go : Nat → Nat → Nat → Trie Bool → Trie Bool)
    (hgo : ∀ i t f acc, go i t f acc =
      if _h : t = 0 ∧ f = 0 then acc
      else
        let acc' := if t % 2 == 1 then acc.insert i true
          else if f % 2 == 1 then acc.insert i false else acc
        go (i + 1) (t / 2) (f / 2) acc') :
    go = fun i t f acc => btFuel (t + f + 1) i t f acc := by
  funext i t f acc
  exact btFuel_go go hgo (t + f) i t f acc (Nat.le_refl _)

private theorem stringsNodup_append_of_disj
    {xs ys : List String}
    (hx : stringsNodup xs = true) (hy : stringsNodup ys = true)
    (hdisj : ∀ y ∈ ys, y ∉ xs) :
    stringsNodup (xs ++ ys) = true := by
  have hnd : (xs ++ ys).Nodup :=
    List.nodup_append.mpr
      ⟨stringsNodup_nodup hx, stringsNodup_nodup hy,
       fun _ hxmem y hymem heq => hdisj y hymem (heq ▸ hxmem)⟩
  have hmap : ((xs ++ ys).map fun (s : String) => s.toList.reverse).Nodup := by
    refine List.Pairwise.map (R := (· ≠ ·)) (fun (s : String) => s.toList.reverse) ?_ hnd
    intro a b hab heq
    have hrev := congrArg List.reverse heq
    simp only [List.reverse_reverse] at hrev
    exact hab (String.ext hrev)
  exact listNodup_iff.mpr hmap

/-- Compose two pre-verified `checkLinkList` proofs incrementally without re-checking
`checkChunksExt` on `c₁`, `fnNameOk`, or quadratic `stringsNodup (c₁ ++ c₂)`. -/
theorem checkLinkList_append_disj
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {nX : Nat}
    {ext₀ ext₂ : List (SigEntry × Nat)}
    (c₁ c₂ : List (CompiledChunk T lt [] nX))
    (h₁ : checkLinkList L ext₀ c₁ = true)
    (h₂ : checkLinkList L ext₂ c₂ = true)
    (hext : checkChunksExt (chunksNextExt ext₀ c₁) c₂ = true)
    (hdisj : ∀ s ∈ (chunksFns c₂).map Fn.name, s ∉ (chunksFns c₁).map Fn.name)
    (hsmall : L.progSmall (chunksCode (c₁ ++ c₂) ++ ([] : List Sym).map T.frame.label) = true) :
    checkLinkList L ext₀ (c₁ ++ c₂) = true := by
  have hp₁ := checkLinkList_parts h₁
  have hp₂ := checkLinkList_parts h₂
  have hchunksExt : checkChunksExt ext₀ (c₁ ++ c₂) = true := by
    rw [checkChunksExt_append]
    simp only [Bool.and_eq_true]
    exact ⟨hp₁.1, hext⟩
  have hfnOk : ((chunksFns (c₁ ++ c₂)).map Fn.name).all fnNameOk = true := by
    rw [chunksFns_append, List.map_append, List.all_append, Bool.and_eq_true]
    exact ⟨hp₁.2.1, hp₂.2.1⟩
  have hexOk : ([] : List Sym).all fnNameOk = true := rfl
  have hnodup : stringsNodup ((chunksFns (c₁ ++ c₂)).map Fn.name ++ []) = true := by
    rw [List.append_nil, chunksFns_append, List.map_append]
    have hnd1 : stringsNodup ((chunksFns c₁).map Fn.name) = true := by
      have h := h₁
      dsimp only [checkLinkList] at h
      simp only [Bool.and_eq_true, List.append_nil] at h
      exact h.1.2
    have hnd2 : stringsNodup ((chunksFns c₂).map Fn.name) = true := by
      have h := h₂
      dsimp only [checkLinkList] at h
      simp only [Bool.and_eq_true, List.append_nil] at h
      exact h.1.2
    exact stringsNodup_append_of_disj hnd1 hnd2 hdisj
  dsimp only [checkLinkList]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨hchunksExt, hfnOk⟩, hexOk⟩, hnodup⟩, hsmall⟩

/-- Combine two `< 2 ^ 63` directive-size bounds into `L.progSmall` on concatenated chunks. -/
theorem progSmall_append_lt63
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {nX : Nat}
    (dirSize : T.Directive → Nat)
    (hps : ∀ p, L.progSmall p = decide ((p.map dirSize).sum < 2 ^ 64))
    (c₁ c₂ : List (CompiledChunk T lt [] nX))
    (h1 : (chunksCode c₁ |>.map dirSize).sum < 2 ^ 63)
    (h2 : (chunksCode c₂ |>.map dirSize).sum < 2 ^ 63) :
    L.progSmall (chunksCode (c₁ ++ c₂) ++ ([] : List Sym).map T.frame.label) = true := by
  rw [hps, List.map_nil, List.append_nil, SegChunks.chunksCode_append, List.map_append,
    List.sum_append, decide_eq_true_eq]
  omega

/-- Prove `∀ s ∈ fs₂.map Fn.name, s ∉ fs₁.map Fn.name` in `O(|fs₁| + |fs₂|)` via a separating
name predicate `p`. -/
theorem disj_of_pred (p : String → Bool) {fs₁ fs₂ : List Fn}
    (h1 : (fs₁.map Fn.name).all (fun s => !p s) = true)
    (h2 : (fs₂.map Fn.name).all p = true) :
    ∀ s ∈ fs₂.map Fn.name, s ∉ fs₁.map Fn.name := by
  intro s hs2 hs1
  have hp2 := List.all_eq_true.mp h2 s hs2
  have hp1 := List.all_eq_true.mp h1 s hs1
  rw [hp2] at hp1
  cases hp1

/-- Prove singleton name disjointness `∀ s ∈ [f₂].map Fn.name, s ∉ fs₁.map Fn.name` in
`O(|fs₁|)`. -/
theorem disj_singleton_of_not_contains {fs₁ : List Fn} {f₂ : Fn}
    (h : !(fs₁.map Fn.name).contains f₂.name = true) :
    ∀ s ∈ ([f₂] : List Fn).map Fn.name, s ∉ fs₁.map Fn.name := by
  intro s hs hmem
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hs
  subst hs
  rw [List.contains_iff_mem.mpr hmem] at h
  cases h

/-- Predicate identifying `bv_*` function symbols for O(n) disjointness checks. -/
@[expose] def isBvName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: _ =>
    b0.toBitVec.toNat == 98 && b1.toBitVec.toNat == 118 && b2.toBitVec.toNat == 95
  | _ => false

end LeanQbe.T.Examples.Bitblast.Build.CertHelpers
