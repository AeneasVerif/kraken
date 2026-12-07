/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSlices

/-!
# Lightweight Subsystem Certificate Types & Linking API (`MainCertSegApi`)

Lightweight, `MainFlat`-free, `MainInline`-free, `Lean`-meta-free certificate API separating
position-free subsystem chunk bundles (`SegChunks`), 2-level balanced linking groups
(`CheckedSegGroup`), `LinkedCert.{ofSegs, ofCheckedSegGroups}`, and generic `List` slice/drop map
identities from heavy `MainFlat` / `MainCertInlineProof` / `InlinePlanLemmas` proof bodies:

* `map_slice_eq`, `map_drop_eq`: O(1) generic `List` slice/drop map transport identities.
* `SegChunks`: position-free chunk bundle covering `fns : List Fn` with `fns = chunksFns chunks`
  and `chunksMaxBound chunks ≤ maxBound`, plus `{empty, ofCompiled, ofCert, append, ofList,
  castFns, allFns, allChunks}` and structural append/bound/`supportsAll` lemmas.
* `CheckedSegGroup` + `LinkedCert.{ofSegs, ofCheckedSegGroups}`: O(#segs) flat and 2-level
  parallel `checkChunksExt` whole-module `LinkedCert` constructors.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

universe u v

/-! ## 1. Generic `O(1)` List Slice / Drop Map Transport Identities -/

/-- Per-chunk slice equality lifting `l = fl.map g` to `(l.drop s).take k` in O(1). -/
theorem map_slice_eq {α : Type u} {β : Type v} (g : α → β) {l : List β} {fl : List α}
    (h : l = fl.map g) (s k : Nat) :
    (l.drop s).take k = ((fl.drop s).take k).map g := by
  subst h
  rw [List.map_take, List.map_drop]

/-- Last-chunk slice equality lifting `l = fl.map g` to `l.drop s` in O(1). -/
theorem map_drop_eq {α : Type u} {β : Type v} (g : α → β) {l : List β} {fl : List α}
    (h : l = fl.map g) (s : Nat) :
    l.drop s = (fl.drop s).map g := by
  subst h
  rw [List.map_drop]

/-! ## 2. `SegChunks`: Position-Free Subsystem Chunk Bundle -/

/-- Position-free bundle of compiled chunks covering `fns : List Fn` with stack bound
`chunksMaxBound chunks ≤ maxBound`. -/
structure SegChunks (T : Target) (lt : LegalTarget) (exits : List Sym)
    (nX maxBound : Nat) where
  fns : List Fn
  chunks : List (CompiledChunk T lt exits nX)
  fns_eq : fns = chunksFns chunks
  maxBound_le : chunksMaxBound chunks ≤ maxBound

namespace SegChunks

variable {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxBound : Nat}

/-- Empty `SegChunks` covering `[]`. -/
@[expose] def empty : SegChunks T lt exits nX maxBound where
  fns := []
  chunks := []
  fns_eq := rfl
  maxBound_le := chunksMaxBound_nil

/-- Wrap a single `Compiled` certificate into a 1-chunk `SegChunks`. -/
@[expose] noncomputable def ofCompiled {extK : List (SigEntry × Nat)}
    {fs : List Fn} {hints : List T.toIsa.Hints}
    (c : Compiled T lt extK exits nX fs hints maxBound) :
    SegChunks T lt exits nX maxBound where
  fns := fs
  chunks := [⟨extK, fs, hints, maxBound, c⟩]
  fns_eq := (List.append_nil fs).symm
  maxBound_le := chunksMaxBound_cons (Nat.le_refl maxBound) chunksMaxBound_nil

/-- Wrap a per-subsystem `LinkedCert` into a `SegChunks` (optionally rewriting `segMod.fns`). -/
@[expose] noncomputable def ofCert {L : TargetLayout T} {hcl : Rega.LabelClean T.toIsa}
    {segMod : Module} {extK : List (SigEntry × Nat)}
    (cert : LinkedCert T L lt hcl segMod extK exits nX maxBound)
    {fns : List Fn} (hfns : fns = segMod.fns := by rfl) :
    SegChunks T lt exits nX maxBound where
  fns := fns
  chunks := cert.chunks
  fns_eq := hfns.trans cert.fns_eq
  maxBound_le := cert.maxBound_le

/-- Concatenate two `SegChunks` without positional offsets. -/
@[expose] noncomputable def append
    (s₁ s₂ : SegChunks T lt exits nX maxBound) :
    SegChunks T lt exits nX maxBound where
  fns := s₁.fns ++ s₂.fns
  chunks := s₁.chunks ++ s₂.chunks
  fns_eq := by rw [s₁.fns_eq, s₂.fns_eq, chunksFns_append]
  maxBound_le := by
    rw [chunksMaxBound_append]
    exact Nat.max_le.mpr ⟨s₁.maxBound_le, s₂.maxBound_le⟩

/-- Right-associated concatenation of segment function lists (`s.fns ++ ...`). -/
@[expose] def allFns : List (SegChunks T lt exits nX maxBound) → List Fn
  | [] => []
  | s :: rest => s.fns ++ allFns rest

/-- Right-associated concatenation of segment chunk lists (`s.chunks ++ ...`). -/
@[expose] def allChunks :
    List (SegChunks T lt exits nX maxBound) → List (CompiledChunk T lt exits nX)
  | [] => []
  | s :: rest => s.chunks ++ allChunks rest

theorem allFns_append (ss₁ ss₂ : List (SegChunks T lt exits nX maxBound)) :
    allFns (ss₁ ++ ss₂) = allFns ss₁ ++ allFns ss₂ := by
  induction ss₁ with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [List.cons_append, allFns]
      rw [ih, List.append_assoc]

theorem allChunks_append (ss₁ ss₂ : List (SegChunks T lt exits nX maxBound)) :
    allChunks (ss₁ ++ ss₂) = allChunks ss₁ ++ allChunks ss₂ := by
  induction ss₁ with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [List.cons_append, allChunks]
      rw [ih, List.append_assoc]

theorem chunksCode_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (c₁ c₂ : List (CompiledChunk T lt exits nX)) :
    chunksCode (c₁ ++ c₂) = chunksCode c₁ ++ chunksCode c₂ := by
  induction c₁ with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [List.cons_append, chunksCode]
      rw [ih, List.append_assoc]

theorem allFns_eq_chunksFns :
    ∀ (segs : List (SegChunks T lt exits nX maxBound)),
      allFns segs = chunksFns (allChunks segs)
  | [] => rfl
  | s :: rest => by
      dsimp only [allFns, allChunks]
      rw [chunksFns_append, s.fns_eq, allFns_eq_chunksFns rest]

theorem maxBound_allChunks :
    ∀ (segs : List (SegChunks T lt exits nX maxBound)),
      chunksMaxBound (allChunks segs) ≤ maxBound
  | [] => chunksMaxBound_nil
  | s :: rest => by
      dsimp only [allChunks]
      rw [chunksMaxBound_append]
      exact Nat.max_le.mpr ⟨s.maxBound_le, maxBound_allChunks rest⟩

theorem supportsAll_seg (s : SegChunks T lt exits nX maxBound) :
    ∀ f ∈ s.fns, (f.earlyOpt).body.supportsSource lt = true :=
  supportsAll_of_eq s.fns_eq (supportsAll_of_chunks s.chunks)

theorem supportsAll_allFns (segs : List (SegChunks T lt exits nX maxBound)) :
    ∀ f ∈ allFns segs, (f.earlyOpt).body.supportsSource lt = true :=
  supportsAll_of_eq (allFns_eq_chunksFns segs) (supportsAll_of_chunks (allChunks segs))

/-- Combine a list of `SegChunks` (e.g. a subsystem and its isolated heavy `fn_cert!` pieces)
into a single `SegChunks` with `fns := allFns segs`. -/
@[expose] noncomputable def ofList (segs : List (SegChunks T lt exits nX maxBound)) :
    SegChunks T lt exits nX maxBound where
  fns := allFns segs
  chunks := allChunks segs
  fns_eq := allFns_eq_chunksFns segs
  maxBound_le := maxBound_allChunks segs

/-- Transport `SegChunks.fns` along a definitional or proved equality `hfns : fns' = s.fns`. -/
@[expose] noncomputable def castFns (s : SegChunks T lt exits nX maxBound)
    {fns' : List Fn} (hfns : fns' = s.fns) :
    SegChunks T lt exits nX maxBound where
  fns := fns'
  chunks := s.chunks
  fns_eq := hfns.trans s.fns_eq
  maxBound_le := s.maxBound_le

theorem mem_allChunks {s : SegChunks T lt exits nX maxBound}
    {c : CompiledChunk T lt exits nX} (hc : c ∈ s.chunks) :
    ∀ {segs}, s ∈ segs → c ∈ allChunks segs
  | [], hs => nomatch hs
  | _ :: _, hs => (List.mem_cons.mp hs).elim (fun h => List.mem_append_left _ (h ▸ hc))
      (fun h => List.mem_append_right _ (mem_allChunks hc h))

end SegChunks

/-! ## 3. 2-Level Balanced `CheckedSegGroup` Tree & `LinkedCert` Constructors -/

/-- Super-group pairing a `SegChunks` with its independently checked `checkChunksExt` witness
for 2-level parallel linking over subsystems. -/
structure CheckedSegGroup (T : Target) (lt : LegalTarget) (exits : List Sym)
    (nX maxBound : Nat) where
  seg : SegChunks T lt exits nX maxBound
  extIn : List (SigEntry × Nat)
  extOk : checkChunksExt extIn seg.chunks = true

namespace CheckedSegGroup

variable {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxBound : Nat}

/-- Definitional accumulator-threading predicate across `CheckedSegGroup`s. -/
@[expose] def chainedFrom (acc : List (SigEntry × Nat)) :
    List (CheckedSegGroup T lt exits nX maxBound) → Prop
  | [] => True
  | g :: rest =>
      g.extIn = acc ∧
      chainedFrom (chunksNextExt acc g.seg.chunks) rest

theorem checkChunksExt_allChunks :
    ∀ (groups : List (CheckedSegGroup T lt exits nX maxBound))
      (acc : List (SigEntry × Nat)),
      chainedFrom acc groups →
      checkChunksExt acc (SegChunks.allChunks (groups.map (·.seg))) = true
  | [], _, _ => rfl
  | g :: rest, acc, ⟨heq, hrest⟩ => by
      change checkChunksExt acc
        (g.seg.chunks ++ SegChunks.allChunks (rest.map (·.seg))) = true
      rw [checkChunksExt_append]
      simp only [Bool.and_eq_true]
      exact ⟨heq ▸ g.extOk, checkChunksExt_allChunks rest (chunksNextExt acc g.seg.chunks) hrest⟩

end CheckedSegGroup

namespace LinkedCert

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

/-- Assemble a whole-module `LinkedCert` from subsystem `SegChunks` in `O(#segs)` with zero
positional indices. -/
@[expose] noncomputable def ofSegs
    (segs : List (SegChunks T lt exits nX maxBound))
    (hfns : mod.fns = SegChunks.allFns segs)
    (hlink : checkLinkList L ext₀ (SegChunks.allChunks segs) = true) :
    LinkedCert T L lt hcl mod ext₀ exits nX maxBound where
  chunks := SegChunks.allChunks segs
  linkCheck := hlink
  fns_eq := hfns.trans (SegChunks.allFns_eq_chunksFns segs)
  supportsAll := supportsAll_of_eq hfns (SegChunks.supportsAll_allFns segs)
  maxBound_le := SegChunks.maxBound_allChunks segs

/-- Assemble a whole-module `LinkedCert` from a 2-level list of `CheckedSegGroup`s whose
per-group `checkChunksExt` proofs run independently in parallel. -/
@[expose] noncomputable def ofCheckedSegGroups
    (groups : List (CheckedSegGroup T lt exits nX maxBound))
    (hfns : mod.fns = SegChunks.allFns (groups.map (·.seg)))
    (hchain : CheckedSegGroup.chainedFrom ext₀ groups)
    (hmeta : checkLinkMeta L (SegChunks.allChunks (groups.map (·.seg))) = true) :
    LinkedCert T L lt hcl mod ext₀ exits nX maxBound :=
  ofSegs (groups.map (·.seg)) hfns
    (checkLinkList_of_checkChunksExt
      (CheckedSegGroup.checkChunksExt_allChunks groups ext₀ hchain) hmeta)

end LinkedCert

end LeanQbe.T
