module

public import LeanQbe.T.MainCertProof

/-!
# Additive Slice-List Certificate Assembler (`MainCertSlices`)

Shared `CompiledChunk`-bundle combinators (`chunksMaxBound_fold`, `chunksNextExt`, `checkLinkMeta`,
`chainedExtBy`, `LinkedCert.ofChunks`) plus positional `ChunkSlice` / `CheckedSliceGroup` and
`LinkedCert.{ofChunkSlices, ofCheckedGroups, toCompiled}`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- Generic `chunksMaxBound` bound over any right-concatenated list of chunk bundles. -/
theorem chunksMaxBound_fold {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxBound : Nat} {α : Type _}
    (getChunks : α → List (CompiledChunk T lt exits nX))
    (concat : List α → List (CompiledChunk T lt exits nX))
    (hconcat_nil : concat [] = [])
    (hconcat_cons : ∀ x rest, concat (x :: rest) = getChunks x ++ concat rest)
    (hle : ∀ x, chunksMaxBound (getChunks x) ≤ maxBound) :
    ∀ (xs : List α), chunksMaxBound (concat xs) ≤ maxBound
  | [] => hconcat_nil ▸ chunksMaxBound_nil
  | x :: rest => by
      rw [hconcat_cons, chunksMaxBound_append]
      exact Nat.max_le.mpr ⟨hle x, chunksMaxBound_fold getChunks concat hconcat_nil hconcat_cons
        hle rest⟩

/-- Contiguous compiled chunk slice covering `(fs.drop start).take count` with pre-checked stack
bound `chunksMaxBound chunks ≤ maxBound`. -/
structure ChunkSlice (T : Target) (lt : LegalTarget) (exits : List Sym)
    (nX maxBound : Nat) (fs : List Fn) where
  start : Nat
  count : Nat
  chunks : List (CompiledChunk T lt exits nX)
  fns_eq : (fs.drop start).take count = chunksFns chunks
  maxBound_le : chunksMaxBound chunks ≤ maxBound

namespace ChunkSlice

variable {T : Target} {lt : LegalTarget} {exits : List Sym}
  {nX maxBound : Nat} {fs : List Fn}

/-- Right-associated concatenation of slice chunks (`sl.chunks ++ ...`). -/
@[expose] def allChunks :
    List (ChunkSlice T lt exits nX maxBound fs) → List (CompiledChunk T lt exits nX)
  | [] => []
  | sl :: rest => sl.chunks ++ allChunks rest

/-- Pure `Nat`-only contiguity validator starting at offset `pos` and ending at `total`. -/
@[expose] def contiguousFrom (pos : Nat) :
    List (ChunkSlice T lt exits nX maxBound fs) → Nat → Bool
  | [], total => pos == total
  | sl :: rest, total => (sl.start == pos) && contiguousFrom (pos + sl.count) rest total

theorem maxBound_allChunks (slices : List (ChunkSlice T lt exits nX maxBound fs)) :
    chunksMaxBound (allChunks slices) ≤ maxBound :=
  chunksMaxBound_fold (·.chunks) allChunks rfl (fun _ _ => rfl) (·.maxBound_le) slices

private theorem contiguousFrom_le :
    ∀ (slices : List (ChunkSlice T lt exits nX maxBound fs)) (pos total : Nat),
      contiguousFrom pos slices total = true → pos ≤ total
  | [], _, _, h => Nat.le_of_eq (beq_iff_eq.mp h)
  | sl :: rest, pos, total, h => by
      simp only [contiguousFrom, Bool.and_eq_true, beq_iff_eq] at h
      exact Nat.le_trans (Nat.le_add_right pos sl.count)
        (contiguousFrom_le rest (pos + sl.count) total h.2)

theorem take_drop_eq_chunksFns :
    ∀ (slices : List (ChunkSlice T lt exits nX maxBound fs)) (pos total : Nat),
      contiguousFrom pos slices total = true →
      (fs.drop pos).take (total - pos) = chunksFns (allChunks slices)
  | [], pos, total, h => by rw [beq_iff_eq.mp h]; simp [allChunks, chunksFns]
  | sl :: rest, pos, total, h => by
      simp only [contiguousFrom, Bool.and_eq_true, beq_iff_eq] at h
      have hle := contiguousFrom_le rest (pos + sl.count) total h.2
      dsimp only [allChunks]
      rw [chunksFns_append, ← sl.fns_eq, ← take_drop_eq_chunksFns rest (pos + sl.count) total h.2,
        h.1, show total - pos = sl.count + (total - (pos + sl.count)) by omega,
        List.take_add, List.drop_drop]

theorem drop_eq_chunksFns (slices : List (ChunkSlice T lt exits nX maxBound fs)) (pos : Nat)
    (h : contiguousFrom pos slices fs.length = true) :
    fs.drop pos = chunksFns (allChunks slices) := by
  have ht := take_drop_eq_chunksFns slices pos fs.length h
  rwa [List.take_of_length_le (by simp)] at ht

theorem fns_eq_allChunks (slices : List (ChunkSlice T lt exits nX maxBound fs))
    (hcontig : contiguousFrom 0 slices fs.length = true) :
    fs = chunksFns (allChunks slices) := by
  simpa only [List.drop_zero] using drop_eq_chunksFns slices 0 hcontig

/-- Combine a contiguous sub-list of `ChunkSlice`s covering `[start, start + count)`. -/
@[expose] noncomputable def ofSlices (start count : Nat)
    (slices : List (ChunkSlice T lt exits nX maxBound fs))
    (hcontig : contiguousFrom start slices (start + count) = true) :
    ChunkSlice T lt exits nX maxBound fs :=
  ⟨start, count, allChunks slices,
    Nat.add_sub_cancel_left start count ▸ take_drop_eq_chunksFns slices start (start + count)
      hcontig,
    maxBound_allChunks slices⟩

/-- Build a `ChunkSlice` from a per-slice `LinkedCert` over `(fs.drop start).take count`. -/
@[expose] noncomputable def ofCert {L : TargetLayout T} {hcl : Rega.LabelClean T.toIsa}
    {sliceMod : Module} {extK : List (SigEntry × Nat)} (start count : Nat)
    (cert : LinkedCert T L lt hcl sliceMod extK exits nX maxBound)
    (hslice : (fs.drop start).take count = sliceMod.fns := by rfl) :
    ChunkSlice T lt exits nX maxBound fs :=
  ⟨start, count, cert.chunks, hslice.trans cert.fns_eq, cert.maxBound_le⟩

/-- Build a trailing `ChunkSlice` from a per-slice `LinkedCert` over `fs.drop start`. -/
@[expose] noncomputable def ofDrop {L : TargetLayout T} {hcl : Rega.LabelClean T.toIsa}
    {sliceMod : Module} {extK : List (SigEntry × Nat)} (start count : Nat) {total : Nat}
    (cert : LinkedCert T L lt hcl sliceMod extK exits nX maxBound)
    (hlen : fs.length = total) (hend : start + count = total := by decide)
    (hslice : fs.drop start = sliceMod.fns := by rfl) :
    ChunkSlice T lt exits nX maxBound fs :=
  ofCert start count cert <| by
    rw [List.take_of_length_le (by rw [List.length_drop, hlen]; omega), hslice]

end ChunkSlice

/-! ## 2-Level Balanced `checkLinkList` Tree Helpers (`N6`) -/

@[expose] def chunksNextExt {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (acc : List (SigEntry × Nat)) :
    List (CompiledChunk T lt exits nX) → List (SigEntry × Nat)
  | [] => acc
  | c :: cs => chunksNextExt (c.compiled.sigBounds.reverse ++ acc) cs

theorem checkChunksExt_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (acc : List (SigEntry × Nat)) (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      checkChunksExt acc (cs₁ ++ cs₂) =
        (checkChunksExt acc cs₁ && checkChunksExt (chunksNextExt acc cs₁) cs₂)
  | _, [], _ => rfl
  | acc, c :: cs₁, cs₂ => by
      dsimp only [List.cons_append, checkChunksExt, chunksNextExt]
      rw [checkChunksExt_append (c.compiled.sigBounds.reverse ++ acc) cs₁ cs₂, Bool.and_assoc]

@[expose] def checkLinkMeta {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (chunks : List (CompiledChunk T lt exits nX)) : Bool :=
  let fnNames := (chunksFns chunks).map Fn.name
  let prog := chunksCode chunks ++ exits.map T.frame.label
  fnNames.all fnNameOk && exits.all fnNameOk && stringsNodup (fnNames ++ exits) && L.progSmall prog

theorem checkLinkList_of_checkChunksExt {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    {chunks : List (CompiledChunk T lt exits nX)}
    (hext : checkChunksExt ext₀ chunks = true) (hmeta : checkLinkMeta L chunks = true) :
    checkLinkList L ext₀ chunks = true := by
  dsimp only [checkLinkList]; dsimp only [checkLinkMeta] at hmeta
  simp only [Bool.and_eq_true] at hmeta ⊢
  exact ⟨⟨⟨⟨hext, hmeta.1.1.1⟩, hmeta.1.1.2⟩, hmeta.1.2⟩, hmeta.2⟩

/-- Generic accumulator-threading predicate shared by `CheckedSliceGroup` and `CheckedSegGroup`. -/
@[expose, reducible] def chainedExtBy {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {α : Type _} (getChunks : α → List (CompiledChunk T lt exits nX))
    (getExt : α → List (SigEntry × Nat)) (acc : List (SigEntry × Nat)) : List α → Prop
  | [] => True
  | g :: rest => getExt g = acc ∧ chainedExtBy getChunks getExt (chunksNextExt acc (getChunks g))
      rest

theorem checkChunksExt_of_chainedExtBy {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {α : Type _} (getChunks : α → List (CompiledChunk T lt exits nX))
    (getExt : α → List (SigEntry × Nat))
    (concat : List α → List (CompiledChunk T lt exits nX))
    (hconcat_nil : concat [] = [])
    (hconcat_cons : ∀ g rest, concat (g :: rest) = getChunks g ++ concat rest)
    (hok : ∀ g, checkChunksExt (getExt g) (getChunks g) = true) :
    ∀ (groups : List α) (acc : List (SigEntry × Nat)),
      chainedExtBy getChunks getExt acc groups → checkChunksExt acc (concat groups) = true
  | [], _, _ => hconcat_nil ▸ rfl
  | g :: rest, acc, ⟨heq, hrest⟩ => by
      rw [hconcat_cons, checkChunksExt_append, Bool.and_eq_true]
      exact ⟨heq ▸ hok g, checkChunksExt_of_chainedExtBy getChunks getExt concat hconcat_nil
        hconcat_cons hok rest (chunksNextExt acc (getChunks g)) hrest⟩

structure CheckedSliceGroup (T : Target) (lt : LegalTarget) (exits : List Sym)
    (nX maxBound : Nat) (fs : List Fn) where
  slice : ChunkSlice T lt exits nX maxBound fs
  extIn : List (SigEntry × Nat)
  extOk : checkChunksExt extIn slice.chunks = true

namespace CheckedSliceGroup

variable {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxBound : Nat} {fs : List Fn}

@[expose, reducible] def chainedFrom (acc : List (SigEntry × Nat)) :
    List (CheckedSliceGroup T lt exits nX maxBound fs) → Prop :=
  chainedExtBy (fun g => g.slice.chunks) (fun g => g.extIn) acc

theorem checkChunksExt_allChunks
    (groups : List (CheckedSliceGroup T lt exits nX maxBound fs))
    (acc : List (SigEntry × Nat)) (h : chainedFrom acc groups) :
    checkChunksExt acc (ChunkSlice.allChunks (groups.map (·.slice))) = true :=
  checkChunksExt_of_chainedExtBy (fun g => g.slice.chunks) (fun g => g.extIn)
    (fun gs => ChunkSlice.allChunks (gs.map (·.slice))) rfl (fun _ _ => rfl) (·.extOk) groups acc h

end CheckedSliceGroup

namespace LinkedCert

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

/-- Shared constructor assembling `LinkedCert` from any pre-checked `CompiledChunk` list. -/
@[expose, reducible] noncomputable def ofChunks
    (chunks : List (CompiledChunk T lt exits nX))
    (hfns : mod.fns = chunksFns chunks)
    (hlink : checkLinkList L ext₀ chunks = true)
    (hmax : chunksMaxBound chunks ≤ maxBound) :
    LinkedCert T L lt hcl mod ext₀ exits nX maxBound :=
  ⟨chunks, hlink, hfns, supportsAll_of_eq hfns (supportsAll_of_chunks chunks), hmax⟩

@[expose] noncomputable def ofChunkSlices
    (slices : List (ChunkSlice T lt exits nX maxBound mod.fns))
    {total : Nat} (hlen : mod.fns.length = total)
    (hcontig : ChunkSlice.contiguousFrom 0 slices total = true)
    (hlink : checkLinkList L ext₀ (ChunkSlice.allChunks slices) = true) :
    LinkedCert T L lt hcl mod ext₀ exits nX maxBound :=
  ofChunks (ChunkSlice.allChunks slices) (ChunkSlice.fns_eq_allChunks slices (hlen ▸ hcontig))
    hlink (ChunkSlice.maxBound_allChunks slices)

@[expose] noncomputable def ofCheckedGroups
    (groups : List (CheckedSliceGroup T lt exits nX maxBound mod.fns))
    {total : Nat} (hlen : mod.fns.length = total)
    (hcontig : ChunkSlice.contiguousFrom 0 (groups.map (·.slice)) total = true)
    (hchain : CheckedSliceGroup.chainedFrom ext₀ groups)
    (hmeta : checkLinkMeta L (ChunkSlice.allChunks (groups.map (·.slice))) = true) :
    LinkedCert T L lt hcl mod ext₀ exits nX maxBound :=
  ofChunkSlices (groups.map (·.slice)) hlen hcontig
    (checkLinkList_of_checkChunksExt
      (CheckedSliceGroup.checkChunksExt_allChunks groups ext₀ hchain) hmeta)

@[expose] noncomputable def toCompiled
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    Compiled T lt ext₀ exits nX mod.fns (chunksHints cert.chunks) maxBound where
  code := cert.compiled.code
  bounds := cert.compiled.bounds
  compileModule_eq := by rw [cert.fns_eq]; exact cert.compiled.compileModule_eq
  compile_eq := by rw [cert.fns_eq]; exact cert.compiled.compile_eq
  bound_mem hnm := cert.compiled.bound_mem (cert.fns_eq ▸ hnm)
  bound_le nm := Nat.le_trans (cert.compiled.bound_le nm) cert.maxBound_le
  host := cert.compiled.host
  prog_host := cert.compiled.prog_host
  labelsUnique := cert.compiled.labelsUnique

end LinkedCert

end LeanQbe.T
