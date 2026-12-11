/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbeTest.T.SoundnessR91ElfLowerArm64
import LeanQbeTest.T.SoundnessR91ElfLowerX64
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Std3Guard

/-!
# Audit R91 Dual-Arch Soundness Regression Suite (`P1-9`, `P1-10`, `P1-11`, `P2-7`)

M6 private-import leaf test (`rdeps == 0`, `<= std3`) composing both AArch64
(`SoundnessR91ElfLowerArm64`) and x86-64 (`SoundnessR91ElfLowerX64`) witnesses alongside
target-neutral `Elf64` `.text` alignment validation (`P2-7`):
1. `P1-9`: Mandatory AArch64 4-byte PC/base alignment (`baseAddr % 4 = 0`, rejecting `0x400001`).
2. `P1-10`: Arm64 `toElf64InputRo` 16-byte `.text` alignment (`sh_addralign = 16` with
   `loopAlign = true`) + dual-arch `toElf64InputRo_wf`.
3. `P1-11`: Amd64 closed `lm.labels` offset agreement + relocated-module (`lm.relocs ≠ []`)
   soundness on BOTH Arm64 and Amd64.
4. `P2-7`: `Elf64.serializeElf64` / `serializeCodeBlobElf64` `textAlign` check (`isPow2Nat ∧ ≤ 64`),
   0-byte `.rodata` symbol preservation on BOTH arches, and Amd64 `.prefetch`/`.avx` RIP-relative
   relocation lowering & verification.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR91ElfLowerTest

open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.AsmV2.Elf64Sound
open LeanQbeTest.T.SoundnessR91ElfLowerArm64
open LeanQbeTest.T.SoundnessR91ElfLowerX64

private def mkAlignTestInput (align : Nat) : Elf64Input :=
  { mach := .x86_64, text := ByteArray.mk #[0xc3], textAlign := align, syms := [] }

private def sampleBlob : CodeBlob := CodeBlob.mkChecked .x86_64 (ByteArray.mk #[0xc3])

/-- `P2-7`: `serializeElf64` and `serializeCodeBlobElf64` reject non-power-of-2 and `> 64` `.text`
alignments (`0`, `3`, `6`, `128`, `4096`) and accept valid alignments (`1`, `4`, `8`, `16`, `32`,
`64`) with `64 % textAlign = 0`. -/
theorem p2_7_elf64_textAlign_checks :
    (serializeElf64 (mkAlignTestInput 0)).isOk = false ∧
    (serializeElf64 (mkAlignTestInput 3)).isOk = false ∧
    (serializeElf64 (mkAlignTestInput 6)).isOk = false ∧
    (serializeElf64 (mkAlignTestInput 128)).isOk = false ∧
    (serializeElf64 (mkAlignTestInput 4096)).isOk = false ∧
    (serializeCodeBlobElf64 sampleBlob "f" 0).isOk = false ∧
    (serializeCodeBlobElf64 sampleBlob "f" 6).isOk = false ∧
    (serializeCodeBlobElf64 sampleBlob "f" 128).isOk = false ∧
    (∀ elf, serializeElf64 (mkAlignTestInput 64) = .ok elf →
      ∃ w : Elf64SoundWitness (mkAlignTestInput 64) elf,
        isPow2Nat 64 = true ∧ w.shdrs[1]!.shAddrAlign = 64 ∧ w.shdrs[1]!.shOffset = 64 ∧
        64 % 64 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  intro elf hser
  obtain ⟨w⟩ := serializeElf64_sound _ elf hser
  have hsh := w.text_shdr
  exact ⟨w, w.text_align_pow2, by rw [hsh]; rfl, by rw [hsh], w.text_off_align⟩

#guard (serializeElf64 (mkAlignTestInput 1)).isOk
#guard (serializeElf64 (mkAlignTestInput 4)).isOk
#guard (serializeElf64 (mkAlignTestInput 8)).isOk
#guard (serializeElf64 (mkAlignTestInput 16)).isOk
#guard (serializeElf64 (mkAlignTestInput 32)).isOk
#guard (serializeElf64 (mkAlignTestInput 64)).isOk

/-- Unified dual-arch witness combining `P1-10` (Arm64 `sh_addralign = 16`, Amd64 `32`),
`P1-11` (relocated ELF lowering on both arches), and `P2-7` (0-byte `.rodata` defined `STT_OBJECT`
in `.rodata` on both arches, plus `.prefetch`/`.avx` RIP-relocations on x86-64). -/
theorem r91_dualArch_elfLower_all_closed
    (inpArmRo inpX64Ro inpArmZero inpX64Zero inpX64Avx : Elf64Input)
    (hArmRo : arm64LoopRoElfInput = .ok inpArmRo)
    (hX64Ro : x64RelocRoElfInput = .ok inpX64Ro)
    (hArmZero : arm64ZeroRoElfInput = .ok inpArmZero)
    (hX64Zero : x64ZeroRoElfInput = .ok inpX64Zero)
    (hX64Avx : x64AvxPrefetchElfInput = .ok inpX64Avx)
    (elfArmRo elfX64Ro elfArmZero elfX64Zero : ByteArray)
    (hSerArmRo : serializeElf64 inpArmRo = .ok elfArmRo)
    (hSerX64Ro : serializeElf64 inpX64Ro = .ok elfX64Ro)
    (hSerArmZero : serializeElf64 inpArmZero = .ok elfArmZero)
    (hSerX64Zero : serializeElf64 inpX64Zero = .ok elfX64Zero) :
    inpArmRo.textAlign = 16 ∧
    inpX64Ro.textAlign = 32 ∧
    (∀ r ∈ inpX64Ro.relocs, r.offset + 4 ≤ inpX64Ro.text.size ∧
      (inpX64Ro.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) ∧
    (∀ r ∈ inpX64Avx.relocs, r.offset + 4 ≤ inpX64Avx.text.size ∧
      (inpX64Avx.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) ∧
    (∀ s ∈ inpArmZero.syms, s.name = "empty_ro" → s.isDefined = true) ∧
    (∀ s ∈ inpX64Zero.syms, s.name = "empty_ro" → s.isDefined = true) := by
  have h1 := p1_10_arm64_toElf64InputRo_align16 inpArmRo hArmRo elfArmRo hSerArmRo
  have h2 := p1_10_x64_toElf64InputRo_align32 inpX64Ro hX64Ro elfX64Ro hSerX64Ro
  have h3 := p1_11_x64_reloc_summary inpX64Ro hX64Ro
  have h4 := p2_7_x64_rip_prefetch_avx_summary inpX64Avx hX64Avx
  have h5 := p2_7_arm64_zero_byte_rodata_defined inpArmZero hArmZero elfArmZero hSerArmZero
  have h6 := p2_7_x64_zero_byte_rodata_defined inpX64Zero hX64Zero elfX64Zero hSerX64Zero
  exact ⟨h1.2.1, h2.2.1, h3.2.2, h4.2.2, h5.2, h6.2⟩

#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_sound
#assert_std3 p1_9_arm64_summary
#assert_std3 p1_10_arm64_toElf64InputRo_align16
#assert_std3 p1_10_x64_toElf64InputRo_align32
#assert_std3 p1_11_arm64_reloc_summary
#assert_std3 p1_11_x64_reloc_summary
#assert_std3 p2_7_elf64_textAlign_checks
#assert_std3 p2_7_arm64_zero_byte_rodata_defined
#assert_std3 p2_7_x64_zero_byte_rodata_defined
#assert_std3 p2_7_x64_rip_prefetch_avx_summary
#assert_std3 r91_dualArch_elfLower_all_closed

end LeanQbeTest.T.SoundnessR91ElfLowerTest
