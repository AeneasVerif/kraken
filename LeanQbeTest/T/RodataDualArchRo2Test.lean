/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.RodataDualArchRo2Common
import LeanQbeTest.T.RodataDualArchRo2X64
import LeanQbeTest.T.RodataDualArchRo2Arm64
import LeanQbe.T.Native.RoSpec
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.AsmV2.Elf64Sound
meta import LeanQbeTest.T.RodataDualArchRo2Common
meta import LeanQbeTest.T.RodataDualArchRo2X64
meta import LeanQbeTest.T.RodataDualArchRo2Arm64

/-!
# Dual-Arch `.rodata` Codegen, NX `RoCodeImage` `byteSemRo`, & ELF64 `.rodata` Tests (`RO-2`)

M6 private-import leaf test composing BOTH **x86-64** (`RodataDualArchRo2X64`) and **AArch64**
(`RodataDualArchRo2Arm64`) simultaneously with zero `Kraken.X64`/`Kraken.AArch64` collision:
1. Closed, host-free dual-arch NX `RoCodeImage` `byteSemRo` specifications (`x86-64` Intel XED +
   `AArch64` Arm `ISA_A64_xml` `ADRP + ADD :lo12:`), plus cross-architecture observational
   agreement (`dualArch_rodata_obs_agree`) and totality (`dualArch_rodata_total`).
2. Formal ELF64 `.rodata` serialization soundness (`Elf64Sound.serializeElf64_sound`) on both
   architectures.
3. Live `readelf`, `objdump`, `ld.lld`, and native x86-64 **PIE (`-fPIE -pie`)** +
   **no-PIE (`-fno-pie -no-pie`)** execution harness + `ld.lld -m aarch64linux -shared` link check.
4. `#assert_std3` on every headline theorem (`<= std3`, `0` `sorry`/`unsafe`).
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbeTest.T.RodataDualArchRo2

namespace LeanQbeTest.T.RodataDualArchRo2Test

/-! ## 1. Simultaneous Dual-Arch NX `RoCodeImage` Observational Equivalence & Totality -/

/-- **Cross-Architecture Observational Equivalence (`<= std3`):**
on every domain-valid input `ins`, any x86-64 Intel XED `byteSemRo` run and any AArch64 Arm
`ISA_A64_xml` (`ADRP + ADD :lo12:`) `byteSemRo` run produce bit-for-bit identical `NativeObs`. -/
theorem dualArch_rodata_obs_agree {imgX imgA : RoCodeImage}
    (hXBuilt : X64.x64Built imgX) (hABuilt : Arm64.armBuilt imgA)
    {ins : NativeInputs} (hdom : lookupDom ins = true)
    {obsX obsA : NativeObs}
    (hX : imgX.Returns X64.x64ByteSemRo "lookup_and_mix" lookupAbi ins obsX)
    (hA : imgA.Returns Arm64.armByteSemRo "lookup_and_mix" lookupAbi ins obsA) :
    obsX = obsA := by
  have hpX := RoCodeImage.post_of_returns (X64.x64RoImg_byteSemRo_spec hXBuilt) hdom hX
  have hpA := RoCodeImage.post_of_returns (Arm64.armRoImg_byteSemRo_spec hABuilt) hdom hA
  unfold lookupPost at hpX hpA
  cases h0 : ins[0]? with
  | none => rw [h0] at hpX; exact False.elim hpX
  | some bs =>
    rw [h0] at hpX hpA
    cases bs with
    | nil => exact False.elim hpX
    | cons b _ =>
      rcases obsX with ⟨rcX, outsX⟩
      rcases obsA with ⟨rcA, outsA⟩
      dsimp only at hpX hpA
      rw [hpX.1, hpX.2, hpA.1, hpA.2]

/-- **Simultaneous Dual-Arch Totality (`<= std3`):**
every domain-valid input terminates and returns matching observations on BOTH x86-64 and AArch64. -/
theorem dualArch_rodata_total {imgX imgA : RoCodeImage}
    (hXBuilt : X64.x64Built imgX) (hABuilt : Arm64.armBuilt imgA)
    {ins : NativeInputs} (hdom : lookupDom ins = true) :
    ∃ obs : NativeObs,
      lookupPost ins obs ∧
      imgX.Returns X64.x64ByteSemRo "lookup_and_mix" lookupAbi ins obs ∧
      imgA.Returns Arm64.armByteSemRo "lookup_and_mix" lookupAbi ins obs := by
  obtain ⟨obsX, hX, hpX⟩ := RoCodeImage.total_of_spec (X64.x64RoImg_byteSemRo_spec hXBuilt) hdom
  obtain ⟨obsA, hA, _⟩ := RoCodeImage.total_of_spec (Arm64.armRoImg_byteSemRo_spec hABuilt) hdom
  have heq := dualArch_rodata_obs_agree hXBuilt hABuilt hdom hX hA
  subst heq
  exact ⟨obsX, hpX, hX, hA⟩

/-! ## 2. Live Dual-Arch ELF64 `.o` Verification (`readelf`, `objdump`, `ld.lld`, PIE & no-PIE) -/

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

#eval show IO Unit from do
  let x64Obj := X64.x64ElfBytes
  let armObj := Arm64.armElfBytes
  if x64Obj.isEmpty then
    throw <| IO.userError "x86-64 ELF64 object is empty"
  if armObj.isEmpty then
    throw <| IO.userError "AArch64 ELF64 object is empty"
  IO.FS.withTempDir fun dir => do
    let x64Path := dir / "ro2_x64.o"
    let armPath := dir / "ro2_arm64.o"
    IO.FS.writeBinFile x64Path x64Obj
    IO.FS.writeBinFile armPath armObj

    -- 1. readelf -W -S -s -r on x86-64 .o
    let reX64 ← IO.Process.output
      { cmd := "readelf", args := #["-W", "-S", "-s", "-r", x64Path.toString] }
    if reX64.exitCode != 0 then
      throw <| IO.userError s!"readelf x86-64 failed:\n{reX64.stderr}"
    for needle in [".rodata", "PROGBITS", "OBJECT", "k_mix32", "k_pad_hdr",
        "lookup_and_mix", "R_X86_64_PC32"] do
      if !containsSubstr reX64.stdout needle then
        throw <| IO.userError s!"x86-64 readelf missing '{needle}':\n{reX64.stdout}"

    -- 2. objdump -d -r on x86-64 .o (verify RIP-relative lea)
    let odX64 ← IO.Process.output { cmd := "objdump", args := #["-d", "-r", x64Path.toString] }
    if odX64.exitCode != 0 then
      throw <| IO.userError s!"objdump x86-64 failed:\n{odX64.stderr}"
    if !containsSubstr odX64.stdout "(%rip)" then
      throw <| IO.userError s!"x86-64 objdump missing RIP-relative addressing:\n{odX64.stdout}"

    -- 3. readelf -W -S -s -r on AArch64 .o
    let reArm ← IO.Process.output
      { cmd := "readelf", args := #["-W", "-S", "-s", "-r", armPath.toString] }
    if reArm.exitCode != 0 then
      throw <| IO.userError s!"readelf AArch64 failed:\n{reArm.stderr}"
    for needle in [".rodata", "PROGBITS", "OBJECT", "k_mix32", "k_pad_hdr", "lookup_and_mix",
        "R_AARCH64_ADR_PREL_PG", "R_AARCH64_ADD_ABS_LO12"] do
      if !containsSubstr reArm.stdout needle then
        throw <| IO.userError s!"AArch64 readelf missing '{needle}':\n{reArm.stdout}"

    -- 4. Validate AArch64 .o relocations via ld.lld -m aarch64linux -shared (when installed)
    let lldCheck ← IO.Process.output { cmd := "which", args := #["ld.lld"] }
    let hasLld := lldCheck.exitCode == 0
    if hasLld then
      let armSo := dir / "ro2_arm64.so"
      let lldArm ← IO.Process.output
        { cmd := "ld.lld"
          args := #["-m", "aarch64linux", "-shared", "-o", armSo.toString, armPath.toString] }
      if lldArm.exitCode != 0 then
        throw <| IO.userError s!"ld.lld AArch64 shared link failed:\n{lldArm.stderr}"

    -- 5. Compile & execute x86-64 .o in BOTH PIE (-fPIE -pie) AND no-PIE (-fno-pie -no-pie) modes!
    let e0 := (expectedMix 0).toNat
    let e1 := (expectedMix 1).toNat
    let e2 := (expectedMix 2).toNat
    let e3 := (expectedMix 3).toNat
    let cHarness := s!"
#include <stdint.h>
#include <stddef.h>
extern uint64_t lookup_and_mix(const uint8_t *buf, uint64_t len);
int main(void) \{
  const uint64_t want[4] = \{ {e0}ULL, {e1}ULL, {e2}ULL, {e3}ULL };
  for (uint8_t b = 0; b < 16; ++b) \{
    uint8_t buf[1] = \{ b };
    uint64_t got = lookup_and_mix(buf, 1);
    if (got != want[b & 3U]) return (int)(b + 1);
  }
  return 0;
}
"
    let cPath := dir / "ro2_harness.c"
    IO.FS.writeFile cPath cHarness
    for (label, ccFlags) in [("PIE", #["-fPIE", "-pie"]), ("no-PIE", #["-fno-pie", "-no-pie"])] do
      let binPath := dir / s!"ro2_x64_{label}.bin"
      let mut args := #["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"]
      if hasLld then args := args.push "-fuse-ld=lld"
      args := args ++ ccFlags ++ #[cPath.toString, x64Path.toString, "-o", binPath.toString]
      let mut linked := false
      let mut lastErr := ""
      for cc in ["clang", "gcc"] do
        if !linked then
          let out ← IO.Process.output { cmd := cc, args }
          if out.exitCode == 0 then linked := true
          else lastErr := out.stderr
      if !linked then
        throw <| IO.userError s!"x86-64 {label} link failed:\n{lastErr}"
      let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
      if runOut.exitCode != 0 then
        throw <| IO.userError
          s!"x86-64 {label} execution failed (rc={runOut.exitCode}):\n{runOut.stderr}"

/-! ## 3. `<= std3` Axiom Audit -/

#assert_std3 LeanQbeTest.T.RodataDualArchRo2.lookupAndMix_wf
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.lookupAndMix_wpRo
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.lookupAndMix_spec_of_roImg
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.X64.x64RoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.X64.x64Elf_sound
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.Arm64.armRoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.Arm64.armElf_sound
#assert_std3 LeanQbeTest.T.RodataDualArchRo2Test.dualArch_rodata_obs_agree
#assert_std3 LeanQbeTest.T.RodataDualArchRo2Test.dualArch_rodata_total
#assert_std3 LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_sound

end LeanQbeTest.T.RodataDualArchRo2Test
