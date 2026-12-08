/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertScc

/-!
# Hierarchical Group Linking Kit for Large Wasm Guests (`Arisca.WasmFull.GuestGroupKit`)

Arch-neutral (`0` `Amd64`/`Arm64`/`Kraken` imports, `<= std3`) helpers splitting
`checkChunksExt`, `checkChunksCalls`, `fnNameOk`, and `progSmall` size bounds across
independent parallel group modules `G0..Gk`, avoiding single-file `checkChunksCalls` /
`progSmall` kernel memory spikes during multi-hundred-function Wasm guest assembly.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

open LeanQbe.T

/-- Accumulated `SigEntry` table after `checkChunksCalls` walks `cs`, newest-chunk-first. -/
@[expose] def chunksNextSigs {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (acc : List SigEntry) : List (Chunk T lt exits nX) → List SigEntry
  | [] => acc
  | c :: cs => chunksNextSigs (c.fns.map Fn.sig ++ acc) cs

theorem checkChunksCalls_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (acc : List SigEntry) (cs₁ cs₂ : List (Chunk T lt exits nX)),
      checkChunksCalls exits acc (cs₁ ++ cs₂) =
        (checkChunksCalls exits acc cs₁ && checkChunksCalls exits (chunksNextSigs acc cs₁) cs₂)
  | _, [], _ => rfl
  | acc, c :: cs₁, cs₂ => by
      dsimp only [List.cons_append, checkChunksCalls, chunksNextSigs]
      rw [checkChunksCalls_append (c.fns.map Fn.sig ++ acc) cs₁ cs₂, Bool.and_assoc]

theorem list_all_flatten {α : Type _} (p : α → Bool) :
    ∀ (gs : List (List α)), (∀ g ∈ gs, g.all p = true) → gs.flatten.all p = true
  | [], _ => rfl
  | g :: gs, h => by
      dsimp only [List.flatten_cons]
      rw [List.all_append, Bool.and_eq_true]
      exact ⟨h g (List.mem_cons_self),
        list_all_flatten p gs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem sum_map_flatten_lt {D : Type _} (sz : D → Nat) :
    ∀ (gs : List (List D)),
      (∀ g ∈ gs, (g.map sz).sum < 2 ^ 56) →
      (gs.flatten.map sz).sum ≤ gs.length * 2 ^ 56
  | [], _ => by simp
  | g :: gs, h => by
      dsimp only [List.flatten_cons, List.length_cons]
      rw [List.map_append, List.sum_append]
      have hg : (g.map sz).sum < 2 ^ 56 := h g (List.mem_cons_self)
      have hgs := sum_map_flatten_lt sz gs fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hmul : (gs.length + 1) * 2 ^ 56 = gs.length * 2 ^ 56 + 2 ^ 56 :=
        Nat.add_one_mul gs.length (2 ^ 56)
      omega

theorem decide_sum_lt_pow64_of_groups {D : Type _} (sz : D → Nat)
    (gs : List (List D))
    (hgs : ∀ g ∈ gs, (g.map sz).sum < 2 ^ 56)
    (hlen : gs.length ≤ 16) :
    decide ((gs.flatten.map sz).sum < 2 ^ 64) = true := by
  have hsum := sum_map_flatten_lt sz gs hgs
  have hlt : (gs.flatten.map sz).sum < 2 ^ 64 := by
    have hmul : gs.length * 2 ^ 56 ≤ 16 * 2 ^ 56 := Nat.mul_le_mul_right (2 ^ 56) hlen
    omega
  exact decide_eq_true hlt

theorem chunksFns_map_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (segs : List (SegChunks T lt exits nX 30720)),
      (chunksFns (SegChunks.allChunks segs)).map Fn.name =
        (segs.map fun s => (chunksFns s.chunks).map Fn.name).flatten
  | [] => rfl
  | s :: rest => by
      dsimp only [SegChunks.allChunks, List.map_cons, List.flatten_cons]
      rw [chunksFns_append, List.map_append, chunksFns_map_allChunks rest]
      rfl

theorem chunksCode_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (segs : List (SegChunks T lt exits nX 30720)),
      chunksCode (SegChunks.allChunks segs) = (segs.map fun s => chunksCode s.chunks).flatten
  | [] => rfl
  | s :: rest => by
      dsimp only [SegChunks.allChunks, List.map_cons, List.flatten_cons]
      rw [SegChunks.chunksCode_append, chunksCode_allChunks rest]
      rfl

/-- Independent group certificate bundle for a slice of guest `SegChunks`. -/
structure GuestGroup (T : Target) (lt : LegalTarget) (maxBound : Nat)
    (dirSize : T.Directive → Nat) where
  seg : SegChunks T lt [] 0 maxBound
  extIn : List (SigEntry × Nat)
  extOk : checkChunksExt extIn seg.chunks = true
  sigsIn : List SigEntry
  callsOk : checkChunksCalls [] sigsIn (seg.chunks.map Chunk.acyc) = true
  names : List Sym
  names_eq : (chunksFns seg.chunks).map Fn.name = names
  namesOk : names.all fnNameOk = true
  codeSize_lt : ((chunksCode seg.chunks).map dirSize).sum < 2 ^ 56

@[expose] def chainedExtFrom {T : Target} {lt : LegalTarget} {maxBound : Nat}
    {dirSize : T.Directive → Nat} (acc : List (SigEntry × Nat)) :
    List (GuestGroup T lt maxBound dirSize) → Prop
  | [] => True
  | g :: rest => g.extIn = acc ∧ chainedExtFrom (chunksNextExt acc g.seg.chunks) rest

@[expose] def chainedSigsFrom {T : Target} {lt : LegalTarget} {maxBound : Nat}
    {dirSize : T.Directive → Nat} (acc : List SigEntry) :
    List (GuestGroup T lt maxBound dirSize) → Prop
  | [] => True
  | g :: rest =>
      g.sigsIn = acc ∧
      chainedSigsFrom (chunksNextSigs acc (g.seg.chunks.map Chunk.acyc)) rest

theorem checkChunksExt_groups {T : Target} {lt : LegalTarget} {maxBound : Nat}
    {dirSize : T.Directive → Nat} :
    ∀ (groups : List (GuestGroup T lt maxBound dirSize)) (acc : List (SigEntry × Nat)),
      chainedExtFrom acc groups →
      checkChunksExt acc (SegChunks.allChunks (groups.map (·.seg))) = true
  | [], _, _ => rfl
  | g :: rest, acc, ⟨heq, hrest⟩ => by
      change checkChunksExt acc
        (g.seg.chunks ++ SegChunks.allChunks (rest.map (·.seg))) = true
      rw [checkChunksExt_append]
      simp only [Bool.and_eq_true]
      exact ⟨heq ▸ g.extOk, checkChunksExt_groups rest (chunksNextExt acc g.seg.chunks) hrest⟩

theorem checkChunksCalls_groups {T : Target} {lt : LegalTarget} {maxBound : Nat}
    {dirSize : T.Directive → Nat} :
    ∀ (groups : List (GuestGroup T lt maxBound dirSize)) (acc : List SigEntry),
      chainedSigsFrom acc groups →
      checkChunksCalls [] acc ((SegChunks.allChunks (groups.map (·.seg))).map Chunk.acyc) = true
  | [], _, _ => rfl
  | g :: rest, acc, ⟨heq, hrest⟩ => by
      change checkChunksCalls [] acc
        ((g.seg.chunks ++ SegChunks.allChunks (rest.map (·.seg))).map Chunk.acyc) = true
      rw [List.map_append, checkChunksCalls_append]
      simp only [Bool.and_eq_true]
      exact ⟨heq ▸ g.callsOk,
        checkChunksCalls_groups rest (chunksNextSigs acc (g.seg.chunks.map Chunk.acyc)) hrest⟩

theorem checkLinkList_of_groups {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (dirSize : T.Directive → Nat)
    (hprogSmall : ∀ p, L.progSmall p = decide ((p.map dirSize).sum < 2 ^ 64))
    (groups : List (GuestGroup T lt 30720 dirSize))
    (hchainExt : chainedExtFrom [] groups)
    (hnodup : stringsNodup (groups.map (·.names)).flatten = true)
    (hlen : groups.length ≤ 16) :
    checkLinkList L [] (SegChunks.allChunks (groups.map (·.seg))) = true := by
  dsimp only [checkLinkList]
  have hext := checkChunksExt_groups groups [] hchainExt
  have hfnNamesEq :
      (chunksFns (SegChunks.allChunks (groups.map (·.seg)))).map Fn.name =
        (groups.map (·.names)).flatten := by
    rw [chunksFns_map_allChunks (groups.map (·.seg)), List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    exact g.names_eq
  have hnamesOk :
      ((chunksFns (SegChunks.allChunks (groups.map (·.seg)))).map Fn.name).all
        fnNameOk = true := by
    rw [hfnNamesEq]
    apply list_all_flatten
    intro ns hns
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hns
    exact g.namesOk
  have hnd : stringsNodup
      ((chunksFns (SegChunks.allChunks (groups.map (·.seg)))).map Fn.name ++ []) = true := by
    rw [List.append_nil, hfnNamesEq]
    exact hnodup
  have hps : L.progSmall
      (chunksCode (SegChunks.allChunks (groups.map (·.seg))) ++ [].map T.frame.label) = true := by
    rw [List.map_nil, List.append_nil, hprogSmall, chunksCode_allChunks (groups.map (·.seg)),
      List.map_map]
    apply decide_sum_lt_pow64_of_groups dirSize
    · intro p hp
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
      exact g.codeSize_lt
    · simpa using hlen
  simp only [List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨⟨⟨hext, hnamesOk⟩, hnd⟩, hps⟩

end LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
