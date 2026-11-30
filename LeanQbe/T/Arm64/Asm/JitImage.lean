module

public import LeanQbe.T.Asm.JitImage
public import LeanQbe.T.Arm64.Asm.Lower
public import LeanQbe.T.Arm64.Asm.LowerSound

/-!
# AAPCS64 AArch64 `JitImage` Builder & Soundness Specification

Arch-specific AArch64 constructors (`ofLoweredArm64`, `ofArm64`) and constructive `<= std3`
specifications (`ofArm64_spec`, `ofArm64_decode_insn`, `ofArm64_pool_sound`) connecting
`Arm64.Asm.lowerDirectives` + `emitText` directly to `LeanQbe.T.Asm.JitImage`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Asm

open Kraken.AArch64
open LeanQbe.T.Asm

/-- Extract exported global entry points from lowered AArch64 labels in `.symtab` order. -/
@[expose] public def collectGlobalEntries (labels : List LoweredLabel) : List JitEntry :=
  labels.filterMap fun lbl =>
    if lbl.isGlobal then some { name := lbl.name, offset := lbl.offset } else none

/-- Build a relocation-free `JitImage` from an already-lowered AArch64 `LoweredModule`.
Fails if `lm.relocs ≠ []` or any requested global entry is missing or malformed. -/
@[expose] public def ofLoweredArm64 (lm : LoweredModule) : Except String JitImage :=
  if !lm.relocs.isEmpty then
    .error s!"JitImage.ofArm64: module has {lm.relocs.length} unresolved relocation(s)"
  else
    let text := emitText lm
    let entries := collectGlobalEntries lm.labels
    match JitImage.checkEntries lm.globals entries text.size with
    | .error e => .error e
    | .ok () => .ok (JitImage.mkChecked .aarch64 text entries)

/-- Lower AArch64 assembly directives with exported entry symbols `globals` and construct
a relocation-free `JitImage`. Fails if lowering fails, `lm.relocs ≠ []`, or an entry is missing. -/
@[expose] public def ofArm64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String JitImage :=
  match lowerDirectives globals dirs loopAlign with
  | .error e => .error e
  | .ok lm => ofLoweredArm64 lm

/-- Alias enabling dot-notation `JitImage.ofArm64`. -/
public abbrev _root_.LeanQbe.T.Asm.JitImage.ofArm64 (globals : List String)
    (dirs : List Directive) (loopAlign : Bool := true) : Except String JitImage :=
  LeanQbe.T.Arm64.Asm.ofArm64 globals dirs loopAlign

/-- Alias enabling dot-notation `JitImage.ofLoweredArm64`. -/
public abbrev _root_.LeanQbe.T.Asm.JitImage.ofLoweredArm64 (lm : LoweredModule) :
    Except String JitImage :=
  LeanQbe.T.Arm64.Asm.ofLoweredArm64 lm

/-- Soundness specification of `ofLoweredArm64`. -/
public theorem ofLoweredArm64_spec (lm : LoweredModule) (img : JitImage)
    (h : ofLoweredArm64 lm = .ok img) :
    lm.relocs = [] ∧
    img.arch = .aarch64 ∧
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
  unfold ofLoweredArm64 at h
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
          (JitImage.mkChecked .aarch64 (emitText lm) (collectGlobalEntries lm.labels)) hnd e hem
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
          (JitImage.mkChecked .aarch64 (emitText lm) (collectGlobalEntries lm.labels)) hnd e hem
        exact ⟨e.offset, hent, hp.2⟩

private theorem lowerDirectives_globals_eq (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign = .ok lm) :
    lm.globals = globals := by
  unfold lowerDirectives at h; simp only [bind, Except.bind] at h
  let loopHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Arm64.detectLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  cases hp1 : runPass1 loopAlign loopHdrs dirs with
  | error _ => rw [hp1] at h; cases h
  | ok st =>
    rw [hp1] at h; dsimp only at h
    cases hg : buildGlobalSet globals st.labelsMap with
    | error _ => rw [hg] at h; cases h
    | ok _ =>
      rw [hg] at h; dsimp only at h; split at h
      · cases h
      · split at h
        · cases h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl

/-- End-to-end soundness specification of `ofArm64`: every accepted `JitImage` is backed by a
well-formed relocation-free `LoweredModule`, exact `emitText` bytes (code + optional pad +
inline literal pool), verified digest, and in-bounds global entries covering every `g ∈ globals`. -/
public theorem ofArm64_spec (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (img : JitImage)
    (h : ofArm64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      LoweredModuleWf lm ∧
      lm.relocs = [] ∧
      img.arch = .aarch64 ∧
      img.text = emitText lm ∧
      img.text.size = lm.poolStart + 8 * lm.poolEntries.length ∧
      img.entries = collectGlobalEntries lm.labels ∧
      img.entries ≠ [] ∧
      img.verifyDigest = true ∧
      (∀ e ∈ img.entries,
        !e.name.isEmpty = true ∧ e.offset ≤ img.text.size ∧
        img.entry? e.name = some e.offset ∧
        ∃ lbl ∈ lm.labels, lbl.isGlobal = true ∧ lbl.name = e.name ∧ lbl.offset = e.offset) ∧
      (∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off ≤ img.text.size) := by
  unfold ofArm64 at h
  cases hl : lowerDirectives globals dirs loopAlign with
  | error _ => rw [hl] at h; cases h
  | ok lm =>
    rw [hl] at h
    have hwf := lowerDirectives_wf globals dirs loopAlign lm hl
    have hgl := lowerDirectives_globals_eq globals dirs loopAlign lm hl
    rcases ofLoweredArm64_spec lm img h with
      ⟨hrel, harch, htext, hentries, hene, _, hdig, hentWf, hcov⟩
    refine ⟨lm, rfl, hwf, hrel, harch, htext, ?_, hentries, hene, hdig, hentWf, ?_⟩
    · rw [htext]; exact emitText_size lm hwf
    · rw [← hgl]; exact hcov

/-- Alias enabling `JitImage.ofArm64_spec`. -/
public theorem _root_.LeanQbe.T.Asm.JitImage.ofArm64_spec (globals : List String)
    (dirs : List Directive) (loopAlign : Bool) (img : JitImage)
    (h : JitImage.ofArm64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      LoweredModuleWf lm ∧
      lm.relocs = [] ∧
      img.arch = .aarch64 ∧
      img.text = emitText lm ∧
      img.text.size = lm.poolStart + 8 * lm.poolEntries.length ∧
      img.entries = collectGlobalEntries lm.labels ∧
      img.entries ≠ [] ∧
      img.verifyDigest = true ∧
      (∀ e ∈ img.entries,
        !e.name.isEmpty = true ∧ e.offset ≤ img.text.size ∧
        img.entry? e.name = some e.offset ∧
        ∃ lbl ∈ lm.labels, lbl.isGlobal = true ∧ lbl.name = e.name ∧ lbl.offset = e.offset) ∧
      (∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off ≤ img.text.size) :=
  LeanQbe.T.Arm64.Asm.ofArm64_spec globals dirs loopAlign img h

/-- Every 32-bit instruction word in an `ofArm64` image decodes verbatim via `Arm64.Asm.decode`. -/
public theorem ofArm64_decode_insn (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (img : JitImage)
    (h : ofArm64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      lm.relocs = [] ∧
      img.text = emitText lm ∧
      ∀ (i : Nat) (hi : i < lm.insns.length),
        decode (Arm64.Asm.readU32LE img.text (4 * i)) = some lm.insns[i].resolved := by
  rcases ofArm64_spec globals dirs loopAlign img h with
    ⟨lm, hl, hwf, hrel, _, htext, _, _, _, _, _, _⟩
  refine ⟨lm, hl, hrel, htext, fun i hi => ?_⟩
  rw [htext]
  exact emitText_decode_insn lm hwf i hi

/-- Every literal-pool load in an `ofArm64` image resolves to an 8-byte aligned pool word in
`img.text` holding `lm.poolEntries[slot]`. -/
public theorem ofArm64_pool_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (img : JitImage)
    (h : ofArm64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      lm.relocs = [] ∧
      img.text = emitText lm ∧
      ∀ (i : Nat) (hi : i < lm.insns.length) (slot : Nat),
        lm.insns[i].poolSlot? = some slot →
        ∃ (imm19 : BitVec 19) (_ : slot < lm.poolEntries.length),
          ((∃ w rt, lm.insns[i].resolved = .ldr w rt (.lit imm19)) ∨
           (∃ rt, lm.insns[i].resolved = .ldrsw rt (.lit imm19))) ∧
          lm.poolStart % 8 = 0 ∧
          (4 * i : Int) + (imm19.signExtend 64).toInt * 4 = (lm.poolStart + 8 * slot : Int) ∧
          Arm64.Asm.readU64LE img.text (lm.poolStart + 8 * slot) = lm.poolEntries[slot] := by
  rcases ofArm64_spec globals dirs loopAlign img h with
    ⟨lm, hl, hwf, hrel, _, htext, _, _, _, _, _, _⟩
  refine ⟨lm, hl, hrel, htext, fun i hi slot hs => ?_⟩
  rw [htext]
  exact emitText_pool_sound lm hwf i hi slot hs

end LeanQbe.T.Arm64.Asm
