module

public import LeanQbe.T.Asm.JitImage
public import LeanQbe.T.Amd64.Asm.Lower
public import LeanQbe.T.Amd64.Asm.LowerSound

/-!
# SysV x86-64 `JitImage` Builder & Soundness Specification

Arch-specific x86-64 constructors (`ofLoweredAmd64`, `ofAmd64`) and constructive `<= std3`
specifications (`ofAmd64_spec`, `ofAmd64_decode_insn`, `ofAmd64_decodeAll`) connecting
`Amd64.Asm.lowerDirectives` + `emitText` directly to `LeanQbe.T.Asm.JitImage`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

open Kraken.X64
open LeanQbe.T.Asm

/-- Extract exported global entry points from lowered x86-64 labels in `.symtab` order. -/
@[expose] public def collectGlobalEntries (labels : List LoweredLabel) : List JitEntry :=
  labels.filterMap fun lbl =>
    if lbl.isGlobal then some { name := lbl.name, offset := lbl.offset } else none

/-- Build a relocation-free `JitImage` from an already-lowered x86-64 `LoweredModule`.
Fails if `lm.relocs ≠ []` or any requested global entry is missing or malformed. -/
@[expose] public def ofLoweredAmd64 (lm : LoweredModule) : Except String JitImage :=
  if !lm.relocs.isEmpty then
    .error s!"JitImage.ofAmd64: module has {lm.relocs.length} unresolved relocation(s)"
  else
    let text := emitText lm
    let entries := collectGlobalEntries lm.labels
    match JitImage.checkEntries lm.globals entries text.size with
    | .error e => .error e
    | .ok () => .ok (JitImage.mkChecked .x86_64 text entries)

/-- Lower x86-64 assembly directives with exported entry symbols `globals` and construct
a relocation-free `JitImage`. Fails if lowering fails, `lm.relocs ≠ []`, or an entry is missing. -/
@[expose] public def ofAmd64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String JitImage :=
  match lowerDirectives globals dirs loopAlign with
  | .error e => .error e
  | .ok lm => ofLoweredAmd64 lm

/-- Alias enabling dot-notation `JitImage.ofAmd64`. -/
public abbrev _root_.LeanQbe.T.Asm.JitImage.ofAmd64 (globals : List String)
    (dirs : List Directive) (loopAlign : Bool := true) : Except String JitImage :=
  LeanQbe.T.Amd64.Asm.ofAmd64 globals dirs loopAlign

/-- Alias enabling dot-notation `JitImage.ofLoweredAmd64`. -/
public abbrev _root_.LeanQbe.T.Asm.JitImage.ofLoweredAmd64 (lm : LoweredModule) :
    Except String JitImage :=
  LeanQbe.T.Amd64.Asm.ofLoweredAmd64 lm

/-- Soundness specification of `ofLoweredAmd64`. -/
public theorem ofLoweredAmd64_spec (lm : LoweredModule) (img : JitImage)
    (h : ofLoweredAmd64 lm = .ok img) :
    lm.relocs = [] ∧
    img.arch = .x86_64 ∧
    img.text = emitText lm ∧
    img.entries = collectGlobalEntries lm.labels ∧
    img.entries ≠ [] ∧
    entriesNamesNodup img.entries = true ∧
    img.verifyDigest = true ∧
    (∀ e ∈ img.entries,
      !e.name.isEmpty = true ∧ e.offset ≤ img.text.size ∧
      img.entry? e.name = some e.offset ∧
      ∃ lbl ∈ lm.labels, lbl.isGlobal = true ∧ lbl.name = e.name ∧ lbl.offset = e.offset) ∧
    (∀ g ∈ lm.globals, ∃ off, img.entry? g = some off ∧ off ≤ img.text.size) := by
  unfold ofLoweredAmd64 at h
  split at h; · cases h
  next hrel =>
    dsimp only at h
    cases hc : JitImage.checkEntries lm.globals (collectGlobalEntries lm.labels)
        (emitText lm).size with
    | error _ => rw [hc] at h; cases h
    | ok u =>
      rw [hc] at h
      simp only [Except.ok.injEq] at h
      subst h
      have hrelNil : lm.relocs = [] := by
        cases hr : lm.relocs with
        | nil => rfl
        | cons _ _ => simp [hr] at hrel
      rcases JitImage.checkEntries_spec lm.globals (collectGlobalEntries lm.labels)
          (emitText lm).size hc with ⟨_, hene, hnd, hall, hcov⟩
      refine ⟨hrelNil, rfl, rfl, rfl, hene, hnd, JitImage.verifyDigest_mkChecked _ _ _, ?_, ?_⟩
      · intro e hem
        have hp := hall e hem
        have hent := JitImage.entry?_of_mem
          (JitImage.mkChecked .x86_64 (emitText lm) (collectGlobalEntries lm.labels)) hnd e hem
        have hlbl : ∃ lbl ∈ lm.labels,
            lbl.isGlobal = true ∧ lbl.name = e.name ∧ lbl.offset = e.offset := by
          rcases List.mem_filterMap.mp hem with ⟨lbl, hlm, hlEq⟩
          by_cases hg : lbl.isGlobal = true
          · simp only [hg, ↓reduceIte, Option.some.injEq] at hlEq
            exact ⟨lbl, hlm, hg, by rw [← hlEq], by rw [← hlEq]⟩
          · simp [hg] at hlEq
        exact ⟨hp.1, hp.2, hent, hlbl⟩
      · intro g hg
        rcases hcov g hg with ⟨e, hem, rfl⟩
        have hp := hall e hem
        have hent := JitImage.entry?_of_mem
          (JitImage.mkChecked .x86_64 (emitText lm) (collectGlobalEntries lm.labels)) hnd e hem
        exact ⟨e.offset, hent, hp.2⟩

private theorem lowerDirectives_globals_eq (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign = .ok lm) :
    lm.globals = globals := by
  unfold lowerDirectives at h; simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at h
  cases hdef : scanDefinedLabels dirs with
  | error _ => rw [hdef] at h; cases h
  | ok definedLabels =>
    rw [hdef] at h; dsimp only at h
    cases hg : buildGlobalSet globals definedLabels with
    | error _ => rw [hg] at h; cases h
    | ok globalSet =>
      rw [hg] at h; dsimp only at h
      cases hbi : buildItemsAux globalSet definedLabels [] dirs with
      | error _ => rw [hbi] at h; cases h
      | ok itemsList =>
        rw [hbi] at h; dsimp only at h
        cases hrel : relaxLoop _ _ _ _ _ with
        | error _ => rw [hrel] at h; cases h
        | ok relRes =>
          rw [hrel] at h; dsimp only at h; split at h
          · cases h
          · cases hli : lowerItemsAux _ _ _ _ 0 [] [] _ with
            | error _ => rw [hli] at h; cases h
            | ok res =>
              rw [hli] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl

/-- End-to-end soundness specification of `ofAmd64`: every accepted `JitImage` is backed by a
well-formed relocation-free `LoweredModule`, exact `emitText` bytes, verified digest, and
in-bounds global entries covering every requested `g ∈ globals`. -/
public theorem ofAmd64_spec (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (img : JitImage)
    (h : ofAmd64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      LoweredModuleWf lm ∧
      lm.relocs = [] ∧
      img.arch = .x86_64 ∧
      img.text = emitText lm ∧
      img.text.size = lm.codeEnd ∧
      img.entries = collectGlobalEntries lm.labels ∧
      img.entries ≠ [] ∧
      img.verifyDigest = true ∧
      (∀ e ∈ img.entries,
        !e.name.isEmpty = true ∧ e.offset ≤ img.text.size ∧
        img.entry? e.name = some e.offset ∧
        ∃ lbl ∈ lm.labels, lbl.isGlobal = true ∧ lbl.name = e.name ∧ lbl.offset = e.offset) ∧
      (∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off ≤ img.text.size) := by
  unfold ofAmd64 at h
  cases hl : lowerDirectives globals dirs loopAlign with
  | error _ => rw [hl] at h; cases h
  | ok lm =>
    rw [hl] at h
    have hwf := lowerDirectives_wf globals dirs loopAlign lm hl
    have hgl := lowerDirectives_globals_eq globals dirs loopAlign lm hl
    rcases ofLoweredAmd64_spec lm img h with
      ⟨hrel, harch, htext, hentries, hene, _, hdig, hentWf, hcov⟩
    refine ⟨lm, rfl, hwf, hrel, harch, htext, ?_, hentries, hene, hdig, hentWf, ?_⟩
    · rw [htext]; exact emitText_size lm hwf
    · rw [← hgl]; exact hcov

/-- Alias enabling `JitImage.ofAmd64_spec`. -/
public theorem _root_.LeanQbe.T.Asm.JitImage.ofAmd64_spec (globals : List String)
    (dirs : List Directive) (loopAlign : Bool) (img : JitImage)
    (h : JitImage.ofAmd64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      LoweredModuleWf lm ∧
      lm.relocs = [] ∧
      img.arch = .x86_64 ∧
      img.text = emitText lm ∧
      img.text.size = lm.codeEnd ∧
      img.entries = collectGlobalEntries lm.labels ∧
      img.entries ≠ [] ∧
      img.verifyDigest = true ∧
      (∀ e ∈ img.entries,
        !e.name.isEmpty = true ∧ e.offset ≤ img.text.size ∧
        img.entry? e.name = some e.offset ∧
        ∃ lbl ∈ lm.labels, lbl.isGlobal = true ∧ lbl.name = e.name ∧ lbl.offset = e.offset) ∧
      (∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off ≤ img.text.size) :=
  LeanQbe.T.Amd64.Asm.ofAmd64_spec globals dirs loopAlign img h

/-- Every instruction in an `ofAmd64` image decodes verbatim from `img.text` via
`Amd64.Asm.decode`. -/
public theorem ofAmd64_decode_insn (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (img : JitImage)
    (h : ofAmd64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      lm.relocs = [] ∧
      img.text = emitText lm ∧
      ∀ li ∈ lm.insns,
        decode (img.text.data.toList.drop li.offset) =
          some (li.resolved,
            img.text.data.toList.drop (li.offset + (encodeResolved li.resolved).length)) := by
  rcases ofAmd64_spec globals dirs loopAlign img h with
    ⟨lm, hl, hwf, hrel, _, htext, _, _, _, _, _, _⟩
  refine ⟨lm, hl, hrel, htext, fun li hmem => ?_⟩
  rw [htext]
  exact emitText_decode_insn lm hwf li hmem

/-- Pure-code `ofAmd64` images satisfy full byte-stream `Amd64.Asm.decodeAll` roundtrip. -/
public theorem ofAmd64_decodeAll (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (img : JitImage)
    (h : ofAmd64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      lm.relocs = [] ∧
      img.text = emitText lm ∧
      (lm.isPureCode = true →
        decodeAll img.text.data.toList = some (lm.insns.map (·.resolved))) := by
  rcases ofAmd64_spec globals dirs loopAlign img h with
    ⟨lm, hl, hwf, hrel, _, htext, _, _, _, _, _, _⟩
  refine ⟨lm, hl, hrel, htext, fun hpure => ?_⟩
  rw [htext]
  exact emitText_decodeAll lm hwf hpure

end LeanQbe.T.Amd64.Asm
