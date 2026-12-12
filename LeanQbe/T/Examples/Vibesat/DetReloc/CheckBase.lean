/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Vibesat.DetReloc.Cfg

/-!
# Shared Definitions for Sharded Vibesat Relocation Checking (`Vibesat.DetReloc.CheckBase`)

Lightweight base imported by parallel check shards (`CheckHostS0..1`, `CheckNoS3S0..5`) without
pulling in `Kissat.DetReloc.All` or `Vibesat.Src.Full`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.DetReloc

@[expose] public section

/-- Minimal block hints for the `23` Vibesat-only host phase functions. -/
def vibesatHostNewHints : Sym → BlockHints
  | _ => .empty

/-- The three Kissat search-phase functions overridden by Vibesat. -/
def kissatSearch3Names : List Sym :=
  ["kissat_preprocess", "kissat_simplify", "kissat_search"]

def kissat40PhaseTbl : SigTable :=
  kissatPhaseTbl.filter fun p => !kissatSearch3Names.contains p.1

def vibesatHostPhaseTbl : SigTable :=
  vibesatNewPhaseTbl ++ kissat40PhaseTbl

/-- Combined `SigLookup` over a caller-supplied lowered Wasm guest table `guestTbl` and
`vibesatHostPhaseTbl` (`vibesatHostPhaseTbl` takes precedence on host functions and
`vibesat_wasm_xorgauss`). -/
def vibesatFullSigs (guestTbl : SigTable) : SigLookup :=
  fun f => (vibesatHostPhaseTbl.lookup f).or (guestTbl.lookup f)

mutual
def tflatCallsPred (keep : Sym → Bool) {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .callInd _ _ _ k =>
      tflatCallsPred keep k
  | .call f _ _ k _ => keep f && tflatCallsPred keep k
  | .callTable tbl _ _ _ k => tbl.targets.all keep && tflatCallsPred keep k
  | .stackalloc _ _ _ b k => tflatCallsPred keep b && tflatCallsPred keep k
  | .jnz _ t e => tflatCallsPred keep t && tflatCallsPred keep e
  | .jump _ _ | .ret _ | .hlt | .exit _ _ => true
  | .group bodies k => tblocksCallsPred keep bodies && tflatCallsPred keep k

def tblocksCallsPred (keep : Sym → Bool) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatCallsPred keep b && tblocksCallsPred keep bs
end

/-- Fast 10-bit hash over UTF-8 bytes for `O(n)` kernel `Sym` set membership via `Trie`. -/
def symHash (s : Sym) : Nat :=
  s.toByteArray.data.toList.foldl (fun h b => (h * 31 + b.toNat) % 1024) 0

def insertSym (t : Trie (List Sym)) (k : Sym) : Trie (List Sym) :=
  let h := symHash k
  t.insert h (k :: (t.find? h).getD [])

def buildSymTrie (xs : List Sym) : Trie (List Sym) :=
  xs.foldl insertSym .empty

def symTrieContains (t : Trie (List Sym)) (k : Sym) : Bool :=
  ((t.find? (symHash k)).getD []).contains k

end

public section

private theorem foldl_insertSym_mem :
    ∀ (xs : List Sym) (t : Trie (List Sym)) (acc : List Sym),
      (∀ h k, k ∈ (t.find? h).getD [] → k ∈ acc) →
      ∀ h k, k ∈ ((xs.foldl insertSym t).find? h).getD [] → k ∈ xs ∨ k ∈ acc
  | [], t, acc, ht, h, k, hk => .inr (ht h k hk)
  | x :: xs, t, acc, ht, h, k, hk => by
    have ht' : ∀ h' k', k' ∈ ((insertSym t x).find? h').getD [] → k' ∈ x :: acc := by
      intro h' k' hk'
      dsimp only [insertSym] at hk'
      by_cases heq : h' = symHash x
      · subst heq
        rw [Trie.find?_insert_self] at hk'
        simp only [Option.getD_some, List.mem_cons] at hk'
        rcases hk' with rfl | hprev
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ht _ _ hprev)
      · rw [Trie.find?_insert_ne t _ heq] at hk'
        exact List.mem_cons_of_mem x (ht _ _ hk')
    rcases foldl_insertSym_mem xs (insertSym t x) (x :: acc) ht' h k hk with h1 | h2
    · exact .inl (List.mem_cons_of_mem x h1)
    · simp only [List.mem_cons] at h2
      rcases h2 with rfl | hacc
      · exact .inl List.mem_cons_self
      · exact .inr hacc

theorem mem_of_symTrieContains {xs : List Sym} {k : Sym}
    (hc : symTrieContains (buildSymTrie xs) k = true) : k ∈ xs := by
  have hm : k ∈ ((buildSymTrie xs).find? (symHash k)).getD [] := by
    simpa [symTrieContains, List.contains_eq_mem] using hc
  rcases foldl_insertSym_mem xs .empty []
      (fun _ _ hk => by simp [Trie.find?_empty] at hk) (symHash k) k hm with h1 | h2
  · exact h1
  · cases h2

end

end LeanQbe.T.Examples.Vibesat.DetReloc
