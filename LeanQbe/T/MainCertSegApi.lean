/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSlices

/-!
# Lightweight Subsystem Certificate Types & Linking API (`MainCertSegApi`)

Lightweight, `MainFlat`-free, `MainInline`-free, `Lean`-meta-free certificate API providing
position-free subsystem chunk bundles (`SegChunks`), 2-level balanced linking groups
(`CheckedSegGroup`), `LinkedCert.{ofSegs, ofCheckedSegGroups}`, and generic `List` slice/drop map
identities on top of `MainCertSlices`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

public section

namespace LeanQbe.T

universe u v

/-! ## 1. Generic `O(1)` List Slice / Drop Map Transport Identities -/

theorem map_slice_eq {α : Type u} {β : Type v} (g : α → β) {l : List β} {fl : List α}
    (h : l = fl.map g) (s k : Nat) :
    (l.drop s).take k = ((fl.drop s).take k).map g := by
  subst h; rw [List.map_take, List.map_drop]

theorem map_drop_eq {α : Type u} {β : Type v} (g : α → β) {l : List β} {fl : List α}
    (h : l = fl.map g) (s : Nat) : l.drop s = (fl.drop s).map g := by
  subst h; rw [List.map_drop]

/-! ## 2. `SegChunks`: Position-Free Subsystem Chunk Bundle -/

structure SegChunks (T : Target) (lt : LegalTarget) (exits : List Sym)
    (nX maxBound : Nat) where
  fns : List Fn
  chunks : List (CompiledChunk T lt exits nX)
  fns_eq : fns = chunksFns chunks
  maxBound_le : chunksMaxBound chunks ≤ maxBound

namespace SegChunks

variable {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxBound : Nat}

@[expose] def empty : SegChunks T lt exits nX maxBound :=
  ⟨[], [], rfl, chunksMaxBound_nil⟩

@[expose] noncomputable def ofCompiled {extK : List (SigEntry × Nat)}
    {fs : List Fn} {hints : List T.toIsa.Hints}
    (c : Compiled T lt extK exits nX fs hints maxBound) :
    SegChunks T lt exits nX maxBound :=
  ⟨fs, [⟨extK, fs, hints, maxBound, c⟩], (List.append_nil fs).symm,
    chunksMaxBound_cons (Nat.le_refl maxBound) chunksMaxBound_nil⟩

@[expose] noncomputable def ofCert {L : TargetLayout T} {hcl : Rega.LabelClean T.toIsa}
    {segMod : Module} {extK : List (SigEntry × Nat)}
    (cert : LinkedCert T L lt hcl segMod extK exits nX maxBound)
    {fns : List Fn} (hfns : fns = segMod.fns := by rfl) :
    SegChunks T lt exits nX maxBound :=
  ⟨fns, cert.chunks, hfns.trans cert.fns_eq, cert.maxBound_le⟩

@[expose] noncomputable def append (s₁ s₂ : SegChunks T lt exits nX maxBound) :
    SegChunks T lt exits nX maxBound :=
  ⟨s₁.fns ++ s₂.fns, s₁.chunks ++ s₂.chunks,
    by rw [s₁.fns_eq, s₂.fns_eq, chunksFns_append],
    by rw [chunksMaxBound_append]; exact Nat.max_le.mpr ⟨s₁.maxBound_le, s₂.maxBound_le⟩⟩

@[expose] def allFns : List (SegChunks T lt exits nX maxBound) → List Fn
  | [] => []
  | s :: rest => s.fns ++ allFns rest

@[expose] def allChunks :
    List (SegChunks T lt exits nX maxBound) → List (CompiledChunk T lt exits nX)
  | [] => []
  | s :: rest => s.chunks ++ allChunks rest

theorem allFns_append : ∀ (ss₁ ss₂ : List (SegChunks T lt exits nX maxBound)),
    allFns (ss₁ ++ ss₂) = allFns ss₁ ++ allFns ss₂ := by
  intro ss₁
  induction ss₁ with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro ss₂
    dsimp only [List.cons_append, allFns]
    rw [ih ss₂, List.append_assoc]

theorem allChunks_append : ∀ (ss₁ ss₂ : List (SegChunks T lt exits nX maxBound)),
    allChunks (ss₁ ++ ss₂) = allChunks ss₁ ++ allChunks ss₂ := by
  intro ss₁
  induction ss₁ with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro ss₂
    dsimp only [List.cons_append, allChunks]
    rw [ih ss₂, List.append_assoc]

theorem chunksCode_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (c₁ c₂ : List (CompiledChunk T lt exits nX)),
      chunksCode (c₁ ++ c₂) = chunksCode c₁ ++ chunksCode c₂ := by
  intro c₁
  induction c₁ with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro c₂
    dsimp only [List.cons_append, chunksCode]
    rw [ih c₂, List.append_assoc]

theorem allFns_eq_chunksFns :
    ∀ (segs : List (SegChunks T lt exits nX maxBound)),
      allFns segs = chunksFns (allChunks segs) := by
  intro segs
  induction segs with
  | nil => rfl
  | cons s rest ih =>
    dsimp only [allFns, allChunks]
    rw [chunksFns_append, s.fns_eq, ih]

theorem maxBound_allChunks (segs : List (SegChunks T lt exits nX maxBound)) :
    chunksMaxBound (allChunks segs) ≤ maxBound :=
  chunksMaxBound_fold (·.chunks) allChunks rfl (fun _ _ => rfl) (·.maxBound_le) segs

theorem supportsAll_seg (s : SegChunks T lt exits nX maxBound) :
    ∀ f ∈ s.fns, (f.earlyOpt).body.supportsSource lt = true :=
  supportsAll_of_eq s.fns_eq (supportsAll_of_chunks s.chunks)

theorem supportsAll_allFns (segs : List (SegChunks T lt exits nX maxBound)) :
    ∀ f ∈ allFns segs, (f.earlyOpt).body.supportsSource lt = true :=
  supportsAll_of_eq (allFns_eq_chunksFns segs) (supportsAll_of_chunks (allChunks segs))

@[expose] noncomputable def ofList (segs : List (SegChunks T lt exits nX maxBound)) :
    SegChunks T lt exits nX maxBound :=
  ⟨allFns segs, allChunks segs, allFns_eq_chunksFns segs, maxBound_allChunks segs⟩

@[expose] noncomputable def castFns (s : SegChunks T lt exits nX maxBound)
    {fns' : List Fn} (hfns : fns' = s.fns) : SegChunks T lt exits nX maxBound :=
  ⟨fns', s.chunks, hfns.trans s.fns_eq, s.maxBound_le⟩

theorem mem_allChunks {s : SegChunks T lt exits nX maxBound}
    {c : CompiledChunk T lt exits nX} (hc : c ∈ s.chunks) :
    ∀ {segs}, s ∈ segs → c ∈ allChunks segs := by
  intro segs
  induction segs with
  | nil => intro hs; cases hs
  | cons hd tl ih =>
    intro hs
    exact (List.mem_cons.mp hs).elim
      (fun h => List.mem_append_left _ (h ▸ hc))
      (fun h => List.mem_append_right _ (ih h))

end SegChunks

/-! ## 3. 2-Level Balanced `CheckedSegGroup` Tree & `LinkedCert` Constructors -/

structure CheckedSegGroup (T : Target) (lt : LegalTarget) (exits : List Sym)
    (nX maxBound : Nat) where
  seg : SegChunks T lt exits nX maxBound
  extIn : List (SigEntry × Nat)
  extOk : checkChunksExt extIn seg.chunks = true

namespace CheckedSegGroup

variable {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxBound : Nat}

@[expose, reducible] def chainedFrom (acc : List (SigEntry × Nat)) :
    List (CheckedSegGroup T lt exits nX maxBound) → Prop :=
  chainedExtBy (fun g => g.seg.chunks) (fun g => g.extIn) acc

theorem checkChunksExt_allChunks (groups : List (CheckedSegGroup T lt exits nX maxBound))
    (acc : List (SigEntry × Nat)) (h : chainedFrom acc groups) :
    checkChunksExt acc (SegChunks.allChunks (groups.map (·.seg))) = true :=
  checkChunksExt_of_chainedExtBy (fun g => g.seg.chunks) (fun g => g.extIn)
    (fun gs => SegChunks.allChunks (gs.map (·.seg))) rfl (fun _ _ => rfl) (·.extOk) groups acc h

end CheckedSegGroup

namespace LinkedCert

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

@[expose] noncomputable def ofSegs (segs : List (SegChunks T lt exits nX maxBound))
    (hfns : mod.fns = SegChunks.allFns segs)
    (hlink : checkLinkList L ext₀ (SegChunks.allChunks segs) = true) :
    LinkedCert T L lt hcl mod ext₀ exits nX maxBound :=
  ofChunks (SegChunks.allChunks segs) (hfns.trans (SegChunks.allFns_eq_chunksFns segs)) hlink
    (SegChunks.maxBound_allChunks segs)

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
