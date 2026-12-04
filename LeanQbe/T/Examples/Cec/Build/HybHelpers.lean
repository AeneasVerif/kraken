/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLink
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertSlices
public import LeanQbe.T.InlinePlanLemmas
public import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.FlatLemmas

/-!
# Shared Chunk-Slicing Helpers for Zero-Recomp Hybrid `LinkedCert` Assembly

Arch-free (`0` ISA imports) `List`/`CompiledChunk` slicing lemmas used by
`Cec.Build.{Amd64,Arm64}.HybLinked` to deduplicate Kissat's singleton `u64_mul128` chunk at index
`10` against `ALinked.baCert` without recompiling Kissat or ARiSCA.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.HybHelpers

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full

/-- Generic list flattening helper matching `chunksFns` and `chunksHints`. -/
@[expose] def chunksJoin {α β : Type _} (g : α → List β) : List α → List β
  | [] => []
  | c :: cs => g c ++ chunksJoin g cs

theorem chunksFns_eq_chunksJoin {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (cs : List (CompiledChunk T lt exits nX)) :
    chunksFns cs = chunksJoin CompiledChunk.fs cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => dsimp only [chunksFns, chunksJoin]; rw [ih]

theorem chunksHints_eq_chunksJoin {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (cs : List (CompiledChunk T lt exits nX)) :
    chunksHints cs = chunksJoin CompiledChunk.hints cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => dsimp only [chunksHints, chunksJoin]; rw [ih]

theorem take_chunksJoin_eq {α β : Type _} (g : α → List β) :
    ∀ (n : Nat) (cs : List α),
      (cs.take n).all (fun c => (g c).length == 1) = true →
      (chunksJoin g cs).take n = chunksJoin g (cs.take n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, c :: cs, h => by
    dsimp only [List.take, List.all] at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    dsimp only [chunksJoin, List.take]
    rw [List.take_append, h.1, List.take_of_length_le (by omega),
      show n + 1 - 1 = n from rfl, take_chunksJoin_eq g n cs h.2]

theorem drop_chunksJoin_eq {α β : Type _} (g : α → List β) :
    ∀ (n : Nat) (cs : List α),
      (cs.take n).all (fun c => (g c).length == 1) = true →
      (chunksJoin g cs).drop n = chunksJoin g (cs.drop n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, c :: cs, h => by
    dsimp only [List.take, List.all] at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    dsimp only [chunksJoin, List.drop]
    rw [List.drop_append, h.1, List.drop_of_length_le (by omega), List.nil_append,
      show n + 1 - 1 = n from rfl, drop_chunksJoin_eq g n cs h.2]

theorem all_take_le {α : Type _} (p : α → Bool) :
    ∀ {m n : Nat} (xs : List α), m ≤ n →
      (xs.take n).all p = true → (xs.take m).all p = true
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, hmn, _ => by omega
  | _ + 1, _ + 1, [], _, _ => rfl
  | m + 1, n + 1, x :: xs, hmn, h => by
    dsimp only [List.take, List.all] at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, all_take_le p xs (Nat.le_of_succ_le_succ hmn) h.2⟩

theorem take_drop_chunksFns_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {cs : List (CompiledChunk T lt exits nX)} {k : Nat}
    (h : (cs.take (k + 1)).all (fun c => c.fs.length == 1) = true) :
    chunksFns (cs.take k ++ cs.drop (k + 1)) =
      (chunksFns cs).take k ++ (chunksFns cs).drop (k + 1) := by
  rw [chunksFns_append, chunksFns_eq_chunksJoin, chunksFns_eq_chunksJoin, chunksFns_eq_chunksJoin,
    ← take_chunksJoin_eq CompiledChunk.fs k cs
      (all_take_le (fun c => c.fs.length == 1) cs (Nat.le_succ k) h),
    ← drop_chunksJoin_eq CompiledChunk.fs (k + 1) cs h]

theorem take_drop_chunksHints_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {cs : List (CompiledChunk T lt exits nX)} {k : Nat}
    (h : (cs.take (k + 1)).all (fun c => c.hints.length == 1) = true) :
    chunksHints (cs.take k ++ cs.drop (k + 1)) =
      (chunksHints cs).take k ++ (chunksHints cs).drop (k + 1) := by
  rw [chunksHints_append, chunksHints_eq_chunksJoin, chunksHints_eq_chunksJoin,
    chunksHints_eq_chunksJoin,
    ← take_chunksJoin_eq CompiledChunk.hints k cs
      (all_take_le (fun c => c.hints.length == 1) cs (Nat.le_succ k) h),
    ← drop_chunksJoin_eq CompiledChunk.hints (k + 1) cs h]

theorem chunksMaxBound_take_le {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (n : Nat) (cs : List (CompiledChunk T lt exits nX)),
      chunksMaxBound (cs.take n) ≤ chunksMaxBound cs
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, c :: cs => by
    dsimp only [List.take, chunksMaxBound]
    exact Nat.max_le.mpr
      ⟨Nat.le_max_left c.maxBound _,
       Nat.le_trans (chunksMaxBound_take_le n cs) (Nat.le_max_right c.maxBound _)⟩

theorem chunksMaxBound_drop_le {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (n : Nat) (cs : List (CompiledChunk T lt exits nX)),
      chunksMaxBound (cs.drop n) ≤ chunksMaxBound cs
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, c :: cs => by
    dsimp only [List.drop, chunksMaxBound]
    exact Nat.le_trans (chunksMaxBound_drop_le n cs) (Nat.le_max_right c.maxBound _)

theorem chunksMaxBound_dropAt_le {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX B : Nat} (cs : List (CompiledChunk T lt exits nX)) (k : Nat)
    (h : chunksMaxBound cs ≤ B) :
    chunksMaxBound (cs.take k ++ cs.drop (k + 1)) ≤ B := by
  rw [chunksMaxBound_append]
  exact Nat.max_le.mpr
    ⟨Nat.le_trans (chunksMaxBound_take_le k cs) h,
     Nat.le_trans (chunksMaxBound_drop_le (k + 1) cs) h⟩

private theorem list_split_at_getElem {α : Type _} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => exact absurd hi (by simp)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      dsimp only [List.take, List.drop, List.getElem_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (ih i (by simpa using hi))

theorem filter_map_eq_take_drop {α β : Type _} (proj : α → β) (p : β → Bool)
    (xs : List α) (i : Nat) (b : β)
    (hget : (xs.map proj)[i]? = some b)
    (hpb : p b = false)
    (hp1 : ((xs.map proj).take i).all p = true)
    (hp2 : ((xs.map proj).drop (i + 1)).all p = true) :
    xs.filter (fun a => p (proj a)) = xs.take i ++ xs.drop (i + 1) := by
  have hi : i < xs.length := by
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    simpa [List.length_map] using hlt
  have hproj : proj xs[i] = b := by
    rw [List.getElem?_eq_getElem (by simpa [List.length_map] using hi),
      List.getElem_map] at hget
    exact Option.some.inj hget
  have hsplit := list_split_at_getElem xs i hi
  have hf1 : (xs.take i).filter (fun a => p (proj a)) = xs.take i := by
    refine List.filter_eq_self.mpr fun a ha => ?_
    rw [← List.map_take] at hp1
    exact List.all_eq_true.mp hp1 (proj a) (List.mem_map_of_mem ha)
  have hf2 : (xs.drop (i + 1)).filter (fun a => p (proj a)) = xs.drop (i + 1) := by
    refine List.filter_eq_self.mpr fun a ha => ?_
    rw [← List.map_drop] at hp2
    exact List.all_eq_true.mp hp2 (proj a) (List.mem_map_of_mem ha)
  rw [hsplit, List.filter_append, List.filter_cons,
    show p (proj xs[i]) = false by rw [hproj, hpb]]
  simp only [Bool.false_eq_true, ↓reduceIte, hf1, hf2]
  rw [← hsplit]

/-- Deduplicating `"u64_mul128"` by `filter` on `(kissatModule.inlinePlan fullPlan).fns`
matches dropping singleton function index `10`. -/
theorem kissat_inl_filter_u64_mul128 :
    (kissatModule.inlinePlan fullPlan).fns.filter (fun fn => fn.name != "u64_mul128") =
      (kissatModule.inlinePlan fullPlan).fns.take 10 ++
        (kissatModule.inlinePlan fullPlan).fns.drop 11 := by
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  have hnames : (kissatModule.inlinePlan fullPlan).fns.map Fn.name =
      fullSpecs.map SpecEntry.name := by
    have hsigs : (kissatModule.inlinePlan fullPlan).fns.map Fn.sig =
        kissatModule.fns.map Fn.sig := by
      simpa only [Module.sigs, Module.inlinePlan, kissatModule_noExterns, List.map_nil,
        List.append_nil] using hs
    have hfst : (kissatModule.inlinePlan fullPlan).fns.map Fn.name =
        kissatModule.fns.map Fn.name := by
      have h' := congrArg (List.map Prod.fst) hsigs
      simpa only [List.map_map, Function.comp_def, Fn.sig] using h'
    exact hfst.trans fullSpecs_names.symm
  refine filter_map_eq_take_drop Fn.name (· != "u64_mul128") _ 10 "u64_mul128"
    ?_ (by decide) ?_ ?_
  · rw [hnames]; t_kernel_rfl
  · rw [hnames]; t_kernel_rfl
  · rw [hnames]; t_kernel_rfl

theorem chunksNextExt_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (acc : List (SigEntry × Nat)) :
    ∀ cs₁ cs₂ : List (CompiledChunk T lt exits nX),
      chunksNextExt acc (cs₁ ++ cs₂) = chunksNextExt (chunksNextExt acc cs₁) cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
      dsimp only [List.cons_append, chunksNextExt]
      exact chunksNextExt_append (c.compiled.sigBounds.reverse ++ acc) cs₁ cs₂

theorem chunksNextExt_append_acc {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (a b : List (SigEntry × Nat)) :
    ∀ cs : List (CompiledChunk T lt exits nX),
      chunksNextExt (a ++ b) cs = chunksNextExt a cs ++ b
  | [] => rfl
  | c :: cs => by
      dsimp only [chunksNextExt]
      rw [← List.append_assoc]
      exact chunksNextExt_append_acc (c.compiled.sigBounds.reverse ++ a) b cs

private theorem sigBounds_names_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (c : CompiledChunk T lt exits nX) :
    c.compiled.sigBounds.map (fun p => p.1.1) = c.fs.map Fn.name :=
  sigBoundsOf_names lt c.fs c.compiled.bounds

private theorem chunksNextExt_names {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (acc : List (SigEntry × Nat)) (cs : List (CompiledChunk T lt exits nX)),
      (chunksNextExt acc cs).map (fun p => p.1.1) =
        ((chunksFns cs).map Fn.name).reverse ++ acc.map (fun p => p.1.1)
  | acc, [] => rfl
  | acc, c :: cs => by
      dsimp only [chunksNextExt, chunksFns]
      rw [chunksNextExt_names _ cs, List.map_append, List.map_append,
        List.reverse_append, List.map_reverse, sigBounds_names_eq, List.append_assoc]

private theorem lookupBound_append_left {xs ys : List (SigEntry × Nat)} {g : SigEntry} {bg : Nat}
    (h : lookupBound xs g = some bg) : lookupBound (xs ++ ys) g = some bg := by
  dsimp only [lookupBound] at h ⊢
  cases hx : xs.find? (fun p => SigEntry.beq p.1 g) with
  | none => simp [hx] at h
  | some p =>
    simp only [hx, Option.map_some, Option.some.injEq] at h
    rw [List.find?_append, hx]
    simp [h]

private theorem lookupBound_mono_prepend {xs a₁ a₂ : List (SigEntry × Nat)}
    (h : ∀ g bg, lookupBound a₁ g = some bg → lookupBound a₂ g = some bg) :
    ∀ g bg, lookupBound (xs ++ a₁) g = some bg → lookupBound (xs ++ a₂) g = some bg := by
  intro g bg hg
  dsimp only [lookupBound] at hg ⊢
  rw [List.find?_append] at hg ⊢
  cases hx : xs.find? (fun p => SigEntry.beq p.1 g) with
  | none => simp only [hx] at hg ⊢; exact h g bg hg
  | some p => simp only [hx] at hg ⊢; exact hg

private theorem lookupBound_of_mem_nodup :
    ∀ {xs : List (SigEntry × Nat)} {p : SigEntry × Nat},
      (xs.map (fun q => q.1.1)).Nodup → p ∈ xs → lookupBound xs p.1 = some p.2
  | [], _, _, hp => nomatch hp
  | (q, bq) :: qs, p, hnd, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [lookupBound, List.find?]
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [SigEntry.beq_iff_eq.mpr rfl]
    · have hne : q.1 ≠ p.1.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem)
      have hbeq : SigEntry.beq q p.1 = false := by
        cases hb : SigEntry.beq q p.1
        · rfl
        · exact absurd (congrArg Prod.fst (SigEntry.beq_iff_eq.mp hb)) hne
      simp only [hbeq]
      exact lookupBound_of_mem_nodup hnd.2 hmem

private theorem lookupBound_mono_of_all {xs acc : List (SigEntry × Nat)}
    (hall : xs.all (fun p => lookupBound acc p.1 == some p.2) = true) :
    ∀ g bg, lookupBound xs g = some bg → lookupBound acc g = some bg := by
  intro g bg hg
  have hmem := lookupBound_mem hg
  exact beq_iff_eq.mp (List.all_eq_true.mp hall (g, bg) hmem)

private theorem nodup_reverse {α : Type _} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    exact ⟨nodup_reverse h.2, by simp, fun a ha b hb heq => by
      rw [List.mem_reverse] at ha; rw [List.mem_singleton] at hb; subst hb; subst heq; exact h.1 ha⟩

private theorem checkExtCompat_mono_lookupBound {a₁ a₂ ext : List (SigEntry × Nat)}
    (h : checkExtCompat a₁ ext = true) (hnd₁ : (a₁.map (fun p => p.1.1)).Nodup)
    (hmono : ∀ g bg, lookupBound a₁ g = some bg → lookupBound a₂ g = some bg) :
    checkExtCompat a₂ ext = true := by
  dsimp only [checkExtCompat] at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  right; rw [List.all_eq_true]
  intro p hp
  rw [beq_iff_eq]
  rcases h with heq | hall
  · rw [extListBeq_eq heq] at hp
    exact hmono p.1 p.2 (lookupBound_of_mem_nodup hnd₁ hp)
  · exact hmono p.1 p.2 (beq_iff_eq.mp (List.all_eq_true.mp hall p hp))

theorem checkChunksExt_mono {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ {cs : List (CompiledChunk T lt exits nX)} {a₁ a₂ : List (SigEntry × Nat)},
      checkChunksExt a₁ cs = true →
      (a₁.map (fun p => p.1.1)).Nodup →
      ((chunksFns cs).map Fn.name).Nodup →
      (∀ nm ∈ a₁.map (fun p => p.1.1), nm ∉ (chunksFns cs).map Fn.name) →
      (∀ g bg, lookupBound a₁ g = some bg → lookupBound a₂ g = some bg) →
      checkChunksExt a₂ cs = true
  | [], _, _, _, _, _, _, _ => rfl
  | c :: cs, a₁, a₂, hchk, hnd₁, hnd_cs, hdisj, hmono => by
      dsimp only [checkChunksExt] at hchk ⊢
      rw [Bool.and_eq_true] at hchk ⊢
      dsimp only [chunksFns] at hnd_cs hdisj
      rw [List.map_append, List.nodup_append] at hnd_cs
      have hnd_next : ((c.compiled.sigBounds.reverse ++ a₁).map (fun p => p.1.1)).Nodup := by
        rw [List.map_append, List.map_reverse, sigBounds_names_eq, List.nodup_append]
        refine ⟨nodup_reverse hnd_cs.1, hnd₁, fun a ha b hb hab => ?_⟩
        rw [List.mem_reverse] at ha
        exact hdisj b hb (hab ▸ by rw [List.map_append]; exact List.mem_append_left _ ha)
      have hdisj_next : ∀ nm ∈ (c.compiled.sigBounds.reverse ++ a₁).map (fun p => p.1.1),
          nm ∉ (chunksFns cs).map Fn.name := by
        intro nm hnm hcs
        rw [List.map_append, List.map_reverse, sigBounds_names_eq, List.mem_append,
          List.mem_reverse] at hnm
        rcases hnm with hc | ha₁
        · exact hnd_cs.2.2 nm hc nm hcs rfl
        · exact hdisj nm ha₁ (by rw [List.map_append]; exact List.mem_append_right _ hcs)
      refine ⟨checkExtCompat_mono_lookupBound hchk.1 hnd₁ hmono,
        checkChunksExt_mono hchk.2 hnd_next hnd_cs.2.1 hdisj_next
          (lookupBound_mono_prepend hmono)⟩

/-- Monotonicity of `checkChunksExt` from a concrete extern table `extK`. -/
theorem checkChunksExt_mono_of_all
    {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {extK : List (SigEntry × Nat)} {cs : List (CompiledChunk T lt exits nX)}
    {acc : List (SigEntry × Nat)}
    (hchk : checkChunksExt extK cs = true)
    (hndK : (extK.map (fun p => p.1.1)).Nodup)
    (hnd_cs : ((chunksFns cs).map Fn.name).Nodup)
    (hdisj : ∀ nm ∈ extK.map (fun p => p.1.1), nm ∉ (chunksFns cs).map Fn.name)
    (hall : extK.all (fun p => lookupBound acc p.1 == some p.2) = true) :
    checkChunksExt acc cs = true :=
  checkChunksExt_mono hchk hndK hnd_cs hdisj (lookupBound_mono_of_all hall)

/-- Deduplicating singleton chunk `i` from a pre-linked `chunks` preserves `checkChunksExt` when
preceding accumulator `acc₀` already supplies `chunks[i].compiled.sigBounds`. -/
theorem checkChunksExt_dropAt_of_chunks
    {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (chunks : List (CompiledChunk T lt exits nX))
    (i : Nat) (hi : i < chunks.length)
    (hchk : checkChunksExt [] chunks = true)
    (hnd : ((chunksFns chunks).map Fn.name).Nodup)
    (acc₀ : List (SigEntry × Nat))
    (hrep : chunks[i].compiled.sigBounds.all
      (fun p => lookupBound (chunksNextExt [] (chunks.take i) ++ acc₀) p.1 == some p.2) = true) :
    checkChunksExt acc₀ (chunks.take i ++ chunks.drop (i + 1)) = true := by
  have hsplit := list_split_at_getElem chunks i hi
  have hchk' := hchk
  rw [hsplit, checkChunksExt_append, Bool.and_eq_true] at hchk'
  have htake : checkChunksExt [] (chunks.take i) = true := hchk'.1
  have hrest := hchk'.2
  dsimp only [checkChunksExt, chunksNextExt] at hrest
  rw [Bool.and_eq_true] at hrest
  have hdrop : checkChunksExt
      (chunks[i].compiled.sigBounds.reverse ++ chunksNextExt [] (chunks.take i))
      (chunks.drop (i + 1)) = true := hrest.2
  have hnd' := hnd
  rw [hsplit, chunksFns_append, List.map_append, List.nodup_append] at hnd'
  have hnd_take : ((chunksFns (chunks.take i)).map Fn.name).Nodup := hnd'.1
  have hnd_tail := hnd'.2.1
  dsimp only [chunksFns] at hnd_tail
  rw [List.map_append, List.nodup_append] at hnd_tail
  have hnd_i : (chunks[i].fs.map Fn.name).Nodup := hnd_tail.1
  have hnd_drop : ((chunksFns (chunks.drop (i + 1))).map Fn.name).Nodup := hnd_tail.2.1
  have hnd_mid : ((chunksNextExt [] (chunks.take i)).map (fun p => p.1.1)).Nodup := by
    rw [chunksNextExt_names, List.map_nil, List.append_nil]
    exact nodup_reverse hnd_take
  have hnd_orig : (((chunks[i].compiled.sigBounds.reverse ++
      chunksNextExt [] (chunks.take i)).map (fun p => p.1.1))).Nodup := by
    rw [List.map_append, List.map_reverse, sigBounds_names_eq, List.nodup_append]
    refine ⟨nodup_reverse hnd_i, hnd_mid, fun a ha b hb hab => ?_⟩
    rw [List.mem_reverse] at ha
    rw [chunksNextExt_names, List.map_nil, List.append_nil, List.mem_reverse] at hb
    have ha' : a ∈ (chunksFns (chunks[i] :: chunks.drop (i + 1))).map Fn.name := by
      dsimp only [chunksFns]; rw [List.map_append]; exact List.mem_append_left _ ha
    exact hnd'.2.2 b hb a ha' hab.symm
  have hdisj_orig : ∀ nm ∈ (chunks[i].compiled.sigBounds.reverse ++
      chunksNextExt [] (chunks.take i)).map (fun p => p.1.1),
      nm ∉ (chunksFns (chunks.drop (i + 1))).map Fn.name := by
    intro nm hnm hmem
    rw [List.map_append, List.map_reverse, sigBounds_names_eq, List.mem_append,
      List.mem_reverse] at hnm
    rcases hnm with hi_mem | htake_mem
    · exact hnd_tail.2.2 nm hi_mem nm hmem rfl
    · rw [chunksNextExt_names, List.map_nil, List.append_nil, List.mem_reverse] at htake_mem
      have hm' : nm ∈ (chunksFns (chunks[i] :: chunks.drop (i + 1))).map Fn.name := by
        dsimp only [chunksFns]; rw [List.map_append]; exact List.mem_append_right _ hmem
      exact hnd'.2.2 nm htake_mem nm hm' rfl
  have hmono_take : ∀ g bg, lookupBound [] g = some bg → lookupBound acc₀ g = some bg := by
    intro g bg hg; simp [lookupBound] at hg
  have hmono_drop : ∀ g bg,
      lookupBound (chunks[i].compiled.sigBounds.reverse ++ chunksNextExt [] (chunks.take i)) g =
        some bg →
      lookupBound (chunksNextExt acc₀ (chunks.take i)) g = some bg := by
    have heq_acc : chunksNextExt acc₀ (chunks.take i) =
        chunksNextExt [] (chunks.take i) ++ acc₀ := by
      simpa only [List.nil_append] using chunksNextExt_append_acc [] acc₀ (chunks.take i)
    rw [heq_acc]
    intro g bg hg
    dsimp only [lookupBound] at hg
    rw [List.find?_append] at hg
    cases hx : chunks[i].compiled.sigBounds.reverse.find? (fun p => SigEntry.beq p.1 g) with
    | none =>
      simp only [hx] at hg
      exact lookupBound_append_left hg
    | some p =>
      simp only [hx] at hg
      have hp_eq_snd : p.2 = bg := Option.some.inj hg
      have hp_mem : p ∈ chunks[i].compiled.sigBounds.reverse := List.mem_of_find?_eq_some hx
      have hp_beq : SigEntry.beq p.1 g = true :=
        List.find?_some (p := fun q : SigEntry × Nat => SigEntry.beq q.1 g) hx
      have hp_eq : p.1 = g := SigEntry.beq_iff_eq.mp hp_beq
      have hgb : (g, bg) ∈ chunks[i].compiled.sigBounds := by
        rw [← hp_eq, ← hp_eq_snd]
        exact List.mem_reverse.mp hp_mem
      exact beq_iff_eq.mp (List.all_eq_true.mp hrep (g, bg) hgb)
  rw [checkChunksExt_append, Bool.and_eq_true]
  exact ⟨checkChunksExt_mono htake List.nodup_nil hnd_take (fun _ h => nomatch h) hmono_take,
    checkChunksExt_mono hdrop hnd_orig hnd_drop hdisj_orig hmono_drop⟩

end LeanQbe.T.Examples.Cec.Build.HybHelpers
