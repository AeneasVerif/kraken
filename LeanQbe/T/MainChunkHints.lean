/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi

/-!
# Arch-Parametric `chunksHints` & `SegChunks.allChunks` Alignment Lemmas (`MainChunkHints`)

Target-parametric (`0` arch imports, `0` `meta` imports, `0` `*Lemmas` imports) helper lemmas for
proving `FEmitData.hints = chunksHints Full.fullCert.chunks` and sharded subsystem hint equalities
(`KissatFidelityObj{,S0..S7}`) without duplicating helper proofs or unfolding `Full.allSegChunks`.
-/

set_option autoImplicit false

namespace LeanQbe.T.MainChunkHints

open LeanQbe.T

public theorem chunksHints_append {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksHints (cs₁ ++ cs₂) = chunksHints cs₁ ++ chunksHints cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show c.hints ++ chunksHints (cs₁ ++ cs₂) = (c.hints ++ chunksHints cs₁) ++ chunksHints cs₂
    rw [chunksHints_append cs₁ cs₂, List.append_assoc]

public theorem chunksHints_allChunks_nil {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} :
    chunksHints (SegChunks.allChunks ([] : List (SegChunks T lt exits nX maxB))) = [] := rfl

public theorem chunksHints_allChunks_cons {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} (s : SegChunks T lt exits nX maxB)
    (ss : List (SegChunks T lt exits nX maxB)) :
    chunksHints (SegChunks.allChunks (s :: ss)) =
      chunksHints s.chunks ++ chunksHints (SegChunks.allChunks ss) := by
  change chunksHints (s.chunks ++ SegChunks.allChunks ss) = _
  exact chunksHints_append s.chunks (SegChunks.allChunks ss)

public theorem hints_singleton_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a : List T.Hints} {s : SegChunks T lt exits nX maxB}
    (ha : a = chunksHints s.chunks) :
    a = chunksHints (SegChunks.allChunks [s]) := by
  rw [chunksHints_allChunks_cons, chunksHints_allChunks_nil, List.append_nil, ha]

public theorem hints_cons_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {s : SegChunks T lt exits nX maxB}
    {ss : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints s.chunks)
    (hb : b = chunksHints (SegChunks.allChunks ss)) :
    a ++ b = chunksHints (SegChunks.allChunks (s :: ss)) := by
  rw [chunksHints_allChunks_cons, ha, hb]

public theorem hints_append_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {ss₁ ss₂ : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints (SegChunks.allChunks ss₁))
    (hb : b = chunksHints (SegChunks.allChunks ss₂)) :
    a ++ b = chunksHints (SegChunks.allChunks (ss₁ ++ ss₂)) := by
  rw [SegChunks.allChunks_append, chunksHints_append, ha, hb]

public theorem hints_take_drop_cons (T : Target) {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {l : List T.Hints} (n : Nat)
    {s : SegChunks T lt exits nX maxB} {ss : List (SegChunks T lt exits nX maxB)}
    (ha : l.take n = chunksHints s.chunks)
    (hb : l.drop n = chunksHints (SegChunks.allChunks ss)) :
    l = chunksHints (SegChunks.allChunks (s :: ss)) := by
  rw [← List.take_append_drop n l, hints_cons_eq ha hb]

public theorem hints_drop_cons (T : Target) {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {l : List T.Hints} (off n : Nat)
    {s : SegChunks T lt exits nX maxB} {ss : List (SegChunks T lt exits nX maxB)}
    (ha : (l.drop off).take n = chunksHints s.chunks)
    (hb : l.drop (off + n) = chunksHints (SegChunks.allChunks ss)) :
    l.drop off = chunksHints (SegChunks.allChunks (s :: ss)) := by
  rw [← List.take_append_drop n (l.drop off), List.drop_drop, hints_cons_eq ha hb]

public theorem hints_of_take_eq (T : Target) {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a : List T.Hints} {all : List (SegChunks T lt exits nX maxB)}
    (n : Nat) (htake : all.take n = all)
    (h : a = chunksHints (SegChunks.allChunks (all.take n))) :
    a = chunksHints (SegChunks.allChunks all) := by
  rwa [htake] at h

public theorem hints_take_split (T : Target) {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {all ss₂ : List (SegChunks T lt exits nX maxB)}
    (k m : Nat)
    (hb : b = chunksHints (SegChunks.allChunks ss₂))
    (hseg : (all.drop k).take m = ss₂)
    (ha : a = chunksHints (SegChunks.allChunks (all.take k))) :
    a ++ b = chunksHints (SegChunks.allChunks (all.take (k + m))) := by
  have htake : all.take (k + m) = all.take k ++ (all.drop k).take m := by
    rw [← List.take_append_drop k (all.take (k + m)), List.take_take,
      Nat.min_eq_left (Nat.le_add_right k m), List.drop_take, Nat.add_sub_cancel_left]
  rw [htake, hseg, SegChunks.allChunks_append, chunksHints_append, ha, hb]

public theorem hints_take_split1 (T : Target) {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {all : List (SegChunks T lt exits nX maxB)}
    (k : Nat) {s : SegChunks T lt exits nX maxB}
    (hb : b = chunksHints s.chunks)
    (hseg : (all.drop k).take 1 = [s])
    (ha : a = chunksHints (SegChunks.allChunks (all.take k))) :
    a ++ b = chunksHints (SegChunks.allChunks (all.take (k + 1))) :=
  hints_take_split T k 1 (hints_singleton_eq hb) hseg ha

public theorem hints_take_init (T : Target) {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a : List T.Hints} {all ss : List (SegChunks T lt exits nX maxB)}
    (m : Nat)
    (ha : a = chunksHints (SegChunks.allChunks ss))
    (hseg : all.take m = ss) :
    a = chunksHints (SegChunks.allChunks (all.take m)) := by
  rw [hseg, ha]

public theorem hints_take_init1 (T : Target) {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a : List T.Hints} {all : List (SegChunks T lt exits nX maxB)}
    {s : SegChunks T lt exits nX maxB}
    (ha : a = chunksHints s.chunks)
    (hseg : all.take 1 = [s]) :
    a = chunksHints (SegChunks.allChunks (all.take 1)) :=
  hints_take_init T 1 (hints_singleton_eq ha) hseg

end LeanQbe.T.MainChunkHints
