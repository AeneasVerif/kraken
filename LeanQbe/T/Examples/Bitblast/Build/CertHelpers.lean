/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLink
public import LeanQbe.T.MainCertSeg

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

end LeanQbe.T.Examples.Bitblast.Build.CertHelpers
