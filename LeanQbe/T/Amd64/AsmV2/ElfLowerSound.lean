module

public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.Sound

/-!
# Closed-Module Soundness Bridges for `Amd64/AsmV2.ElfLower` (`<= std3`)

Connects `ElfLower.lowerDirectives` (`loopAlign = false` and `loopAlign = true`, `lm.relocs = []`)
directly to `Amd64/AsmV2.Sound.assembleX64With_refines` (`CodeBlobRefinesProg XedKrakenDecodeRel`
over `292` verbatim Intel XED blocks), keeping `ElfLower` itself free of `InstrSound*` and
`LeanQbe.T.Amd64.Host` proof dependencies.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open LeanQbe.T.Asm

/-- Closed-module (`loopAlign = false`, `lm.relocs = []`) soundness of `lowerDirectives`
grounded directly in `Amd64/AsmV2.Sound.assembleX64With_refines` (`XedKrakenDecodeRel`
over `292` verbatim Intel XED blocks). -/
public theorem lowerDirectives_closed_sound (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs false bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirs baseAddr
      let exe := layout.apply dirs
      (∃ hsmall : exe.sizeBefore dirs.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirs layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirs layout blob := by
  have hs := lowerDirectives_sound globals dirs false bindLocal lm h
  obtain ⟨rc, ha⟩ := hs.1 rfl hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · exact ⟨rc, ha, hu, hrefProg⟩
  · cases hne

/-- Closed-module (`loopAlign = true`, `lm.relocs = []`) soundness of `lowerDirectives`:
exposes `DirsNopPadded dirs dirsAligned` (Option-A `1..9`-byte `.nop` pads) and full
`CodeBlobRefinesProg XedKrakenDecodeRel` refinement for the loop-aligned `.text` bytes. -/
public theorem lowerDirectives_closed_sound_aligned (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs true bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded dirs dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := layout.apply dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob := by
  obtain ⟨rc, dirsAligned, hpad, ha⟩ :=
    lowerDirectives_aligned_assemble globals dirs bindLocal lm h hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · exact ⟨rc, effProg, hpad, ha, hu, hrefProg⟩
  · cases hne

/-- `brIdxAt` is additive in its accumulator argument. -/
public theorem brIdxAt_add :
    ∀ (dirs : List Directive) (i br : Nat), brIdxAt dirs i br = br + brIdxAt dirs i 0
  | [], _, br => by simp [brIdxAt]
  | _ :: _, 0, br => by simp [brIdxAt]
  | d :: rest, i + 1, br => by
    simp only [brIdxAt]
    rw [brIdxAt_add rest i (brIdxStep d br), brIdxAt_add rest i (brIdxStep d 0)]
    cases d with
    | instr ins =>
      dsimp only [brIdxStep]
      split <;> omega
    | _ => simp [brIdxStep]

/-- `ElfLower.countRelBranchesBefore` matches `Sound.brIdxAt` at every directive index `i`. -/
public theorem countRelBranchesBefore_eq_brIdxAt :
    ∀ (dirs : List Directive) (i : Nat), countRelBranchesBefore dirs i = brIdxAt dirs i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | d :: rest, i + 1 => by
    simp only [brIdxAt]
    rw [brIdxAt_add rest i (brIdxStep d 0), ← countRelBranchesBefore_eq_brIdxAt rest i]
    cases d <;> simp [countRelBranchesBefore, brIdxStep]

/-- Pinned-table closed-module (`loopAlign = false`, `lm.relocs = []`) soundness of
`lowerDirectives`: in addition to `CodeBlobRefinesProg XedKrakenDecodeRel`, every trampoline
`[jmp rel32 f; nop 3]` slot in `dirs` has `rc.isShortBranch (brIdxAt dirs i 0) = false` (Pitfall 3).
-/
public theorem lowerDirectives_closed_sound_pinned (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs false bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      (∀ (i : Nat) (hi : i < dirs.length),
        isPinnedTableJmp dirs[i] dirs[i + 1]? = true →
        rc.isShortBranch (brIdxAt dirs i 0) = false) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirs baseAddr
      let exe := layout.apply dirs
      (∃ hsmall : exe.sizeBefore dirs.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirs layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirs layout blob := by
  obtain ⟨rc, ha, hpin⟩ := lowerDirectives_pinned_sound globals dirs bindLocal lm h hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · refine ⟨rc, ha, ?_, hu, hrefProg⟩
    intro i hi hp
    rw [← countRelBranchesBefore_eq_brIdxAt effProg i]
    exact hpin i hi hp
  · cases hne

/-- Pinned-table closed-module (`loopAlign = true`, `lm.relocs = []`) soundness of
`lowerDirectives`: exposes `DirsNopPadded dirs dirsAligned`, `CodeBlobRefinesProg`, and trampoline
slot pinning `rc.isShortBranch (brIdxAt dirs i 0) = false` (Pitfall 3). -/
public theorem lowerDirectives_closed_sound_aligned_pinned (globals : List String)
    (dirs : List Directive) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs true bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded dirs dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      (∀ (i : Nat) (hi : i < dirs.length),
        isPinnedTableJmp dirs[i] dirs[i + 1]? = true →
        rc.isShortBranch (brIdxAt dirs i 0) = false) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := layout.apply dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob := by
  obtain ⟨rc, dirsAligned, hpad, ha, hpin⟩ :=
    lowerDirectives_aligned_pinned_assemble globals dirs bindLocal lm h hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · refine ⟨rc, effProg, hpad, ha, ?_, hu, hrefProg⟩
    intro i hi hp
    rw [← countRelBranchesBefore_eq_brIdxAt dirs i]
    exact hpin i hi hp
  · cases hne

end LeanQbe.T.Amd64.AsmV2
