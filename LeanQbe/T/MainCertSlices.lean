module

public import LeanQbe.T.MainCertProof

/-!
# Additive Slice-List Certificate Assembler (`MainCertSlices`)

Shared `CompiledChunk`-bundle combinators (`chunksMaxBound_fold`, `chunksNextExt`, `checkLinkMeta`,
`chainedExtBy`, `LinkedCert.ofChunks`) plus positional `ChunkSlice` / `CheckedSliceGroup` and
`LinkedCert.{ofChunkSlices, ofCheckedGroups, toCompiled}`.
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

/-- Generic `chunksMaxBound` bound over any right-concatenated list of chunk bundles. -/
theorem chunksMaxBound_fold {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxBound : Nat} {α : Type _}
    (getChunks : α → List (CompiledChunk T lt exits nX))
    (concat : List α → List (CompiledChunk T lt exits nX))
    (hconcat_nil : concat [] = [])
    (hconcat_cons : ∀ x rest, concat (x :: rest) = getChunks x ++ concat rest)
    (hle : ∀ x, chunksMaxBound (getChunks x) ≤ maxBound) :
    ∀ (xs : List α), chunksMaxBound (concat xs) ≤ maxBound := by
  intro xs
  induction xs with
  | nil => exact hconcat_nil ▸ chunksMaxBound_nil
  | cons x rest ih =>
    rw [hconcat_cons, chunksMaxBound_append]
    exact Nat.max_le.mpr ⟨hle x, ih⟩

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
@[expose] def allChunks
    (slices : List (ChunkSlice T lt exits nX maxBound fs)) :
    List (CompiledChunk T lt exits nX) :=
  slices.foldr (fun sl acc => sl.chunks ++ acc) []

/-- Pure `Nat`-only contiguity validator starting at offset `pos` and ending at `total`. -/
@[expose] def contiguousFrom (pos : Nat)
    (slices : List (ChunkSlice T lt exits nX maxBound fs)) (total : Nat) : Bool :=
  let r := slices.foldl (fun (st : Bool × Nat) sl =>
    (st.1 && (sl.start == st.2), st.2 + sl.count)) (true, pos)
  r.1 && (r.2 == total)

private theorem contiguousFrom_foldl_false
    (slices : List (ChunkSlice T lt exits nX maxBound fs)) (pos : Nat) :
    (slices.foldl (fun (st : Bool × Nat) sl =>
      (st.1 && (sl.start == st.2), st.2 + sl.count)) (false, pos)).1 = false := by
  induction slices generalizing pos with
  | nil => rfl
  | cons sl rest ih => exact ih (pos + sl.count)

private theorem contiguousFrom_cons_eq (pos total : Nat)
    (sl : ChunkSlice T lt exits nX maxBound fs)
    (rest : List (ChunkSlice T lt exits nX maxBound fs)) :
    contiguousFrom pos (sl :: rest) total =
      ((sl.start == pos) && contiguousFrom (pos + sl.count) rest total) := by
  dsimp only [contiguousFrom, List.foldl_cons, Bool.true_and]
  cases h : (sl.start == pos)
  · rw [Bool.true_and, contiguousFrom_foldl_false]; rfl
  · rfl

theorem maxBound_allChunks (slices : List (ChunkSlice T lt exits nX maxBound fs)) :
    chunksMaxBound (allChunks slices) ≤ maxBound :=
  chunksMaxBound_fold (·.chunks) allChunks rfl (fun _ _ => rfl) (·.maxBound_le) slices

private theorem contiguousFrom_le :
    ∀ (slices : List (ChunkSlice T lt exits nX maxBound fs)) (pos total : Nat),
      contiguousFrom pos slices total = true → pos ≤ total := by
  intro slices
  induction slices with
  | nil =>
    intro pos total h
    dsimp only [contiguousFrom, List.foldl_nil, Bool.true_and] at h
    exact Nat.le_of_eq (beq_iff_eq.mp h)
  | cons sl rest ih =>
    intro pos total h
    rw [contiguousFrom_cons_eq, Bool.and_eq_true] at h
    exact Nat.le_trans (Nat.le_add_right pos sl.count) (ih (pos + sl.count) total h.2)

private theorem sub_split_of_le {pos count total : Nat} (hle : pos + count ≤ total) :
    total - pos = count + (total - (pos + count)) := by
  have h1 : pos + (count + (total - (pos + count))) = total := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hle]
  exact (congrArg (· - pos) h1.symm).trans (Nat.add_sub_cancel_left pos _)

theorem take_drop_eq_chunksFns :
    ∀ (slices : List (ChunkSlice T lt exits nX maxBound fs)) (pos total : Nat),
      contiguousFrom pos slices total = true →
      (fs.drop pos).take (total - pos) = chunksFns (allChunks slices) := by
  intro slices
  induction slices with
  | nil =>
    intro pos total h
    dsimp only [contiguousFrom, List.foldl_nil, Bool.true_and] at h
    rw [beq_iff_eq.mp h, Nat.sub_self, List.take_zero]
    rfl
  | cons sl rest ih =>
    intro pos total h
    rw [contiguousFrom_cons_eq, Bool.and_eq_true, beq_iff_eq] at h
    have hle := contiguousFrom_le rest (pos + sl.count) total h.2
    change (fs.drop pos).take (total - pos) = chunksFns (sl.chunks ++ allChunks rest)
    rw [chunksFns_append, ← sl.fns_eq, ← ih (pos + sl.count) total h.2,
      h.1, sub_split_of_le hle, List.take_add, List.drop_drop]

theorem drop_eq_chunksFns (slices : List (ChunkSlice T lt exits nX maxBound fs)) (pos : Nat)
    (h : contiguousFrom pos slices fs.length = true) :
    fs.drop pos = chunksFns (allChunks slices) := by
  have ht := take_drop_eq_chunksFns slices pos fs.length h
  rwa [List.take_of_length_le (List.length_drop ▸ Nat.le_refl _)] at ht

theorem fns_eq_allChunks (slices : List (ChunkSlice T lt exits nX maxBound fs))
    (hcontig : contiguousFrom 0 slices fs.length = true) :
    fs = chunksFns (allChunks slices) := by
  have h := drop_eq_chunksFns slices 0 hcontig
  rwa [List.drop_zero] at h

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
    have hle : (fs.drop start).length ≤ count := by
      rw [List.length_drop, hlen, ← hend, Nat.add_sub_cancel_left]
      exact Nat.le_refl count
    rw [List.take_of_length_le hle, hslice]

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
        (checkChunksExt acc cs₁ && checkChunksExt (chunksNextExt acc cs₁) cs₂) := by
  intro acc cs₁
  induction cs₁ generalizing acc with
  | nil => intro _; rfl
  | cons c cs₁ ih =>
    intro cs₂
    dsimp only [List.cons_append, checkChunksExt, chunksNextExt]
    rw [ih (c.compiled.sigBounds.reverse ++ acc) cs₂, Bool.and_assoc]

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
  dsimp only [checkLinkList]
  dsimp only [checkLinkMeta] at hmeta
  have h1 := Bool.and_eq_true_iff.mp hmeta
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨hext, h3.1⟩, h3.2⟩, h2.2⟩, h1.2⟩

/-- Generic accumulator-threading predicate shared by `CheckedSliceGroup` and `CheckedSegGroup`. -/
@[expose, reducible] def chainedExtBy {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {α : Type _} (getChunks : α → List (CompiledChunk T lt exits nX))
    (getExt : α → List (SigEntry × Nat)) (acc : List (SigEntry × Nat)) (gs : List α) : Prop :=
  List.rec (fun _ => True)
    (fun g _ ih a => getExt g = a ∧ ih (chunksNextExt a (getChunks g))) gs acc

theorem checkChunksExt_of_chainedExtBy {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {α : Type _} (getChunks : α → List (CompiledChunk T lt exits nX))
    (getExt : α → List (SigEntry × Nat))
    (concat : List α → List (CompiledChunk T lt exits nX))
    (hconcat_nil : concat [] = [])
    (hconcat_cons : ∀ g rest, concat (g :: rest) = getChunks g ++ concat rest)
    (hok : ∀ g, checkChunksExt (getExt g) (getChunks g) = true) :
    ∀ (groups : List α) (acc : List (SigEntry × Nat)),
      chainedExtBy getChunks getExt acc groups → checkChunksExt acc (concat groups) = true := by
  intro groups
  induction groups with
  | nil => intro _ _; exact hconcat_nil ▸ rfl
  | cons g rest ih =>
    intro acc h
    rw [hconcat_cons, checkChunksExt_append, Bool.and_eq_true]
    exact ⟨h.1 ▸ hok g, ih (chunksNextExt acc (getChunks g)) h.2⟩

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

noncomputable def ofCheckedGroups
    (groups : List (CheckedSliceGroup T lt exits nX maxBound mod.fns))
    {total : Nat} (hlen : mod.fns.length = total)
    (hcontig : ChunkSlice.contiguousFrom 0 (groups.map (·.slice)) total = true)
    (hchain : CheckedSliceGroup.chainedFrom ext₀ groups)
    (hmeta : checkLinkMeta L (ChunkSlice.allChunks (groups.map (·.slice))) = true) :
    LinkedCert T L lt hcl mod ext₀ exits nX maxBound :=
  ofChunkSlices (groups.map (·.slice)) hlen hcontig
    (checkLinkList_of_checkChunksExt
      (CheckedSliceGroup.checkChunksExt_allChunks groups ext₀ hchain) hmeta)

noncomputable def toCompiled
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
