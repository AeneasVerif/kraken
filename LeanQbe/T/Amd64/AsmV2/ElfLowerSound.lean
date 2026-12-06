module

public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.Sound

/-!
# Closed-Module Soundness Bridges for `Amd64/AsmV2.ElfLower` (`<= std3`)

Connects `ElfLower.lowerDirectives` (`loopAlign = false` and `loopAlign = true`, `lm.relocs = []`)
directly to `Amd64/AsmV2.Sound.assembleX64With_refines` (`CodeBlobRefinesProg XedKrakenDecodeRel`
over `292` verbatim Intel XED blocks), keeping `ElfLower` itself free of `InstrSound*` and
`Kraken.X64.WP.Host` proof dependencies.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open Kraken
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
      let exe := Kraken.Layout.apply layout dirs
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
      let exe := Kraken.Layout.apply layout dirsAligned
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

end LeanQbe.T.Amd64.AsmV2
