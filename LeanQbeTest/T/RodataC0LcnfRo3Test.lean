/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.RodataC0LcnfRo3Common
import LeanQbeTest.T.RodataC0LcnfRo3X64
import LeanQbeTest.T.RodataC0LcnfRo3Arm64
import LeanQbe.T.Frontend.C0
import LeanQbe.T.LeanLCNF.LExprSem
import LeanQbe.T.Native.RoSpec
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.AsmV2.Elf64Sound
meta import LeanQbe.T.Frontend.C0
meta import LeanQbeTest.T.RodataC0LcnfRo3Common
meta import LeanQbeTest.T.RodataC0LcnfRo3X64
meta import LeanQbeTest.T.RodataC0LcnfRo3Arm64

/-!
# C0 `static const` & LeanLCNF Persistent `.rodata` Dual-Arch Verification Suite (`RO-3`)

M6 private-import leaf test composing BOTH **x86-64** (`RodataC0LcnfRo3X64`) and **AArch64**
(`RodataC0LcnfRo3Arm64`) simultaneously with zero `Kraken.X64`/`Kraken.AArch64` collision:
1. **C0 `static const` byte/word `.rodata` lowering** (`c0_decl! (wf := true, rodata := true)`):
   - Large byte & word tables (`K_BYTE_SBOX[32]`, `K_WORD_SHA[20]`), `&tbl[0]`, pointer decay,
     `sizeof(tbl)`, compile-time read-only write rejection, automatic `Module.rodata` emission.
   - Closed dual-arch NX `RoCodeImage` `byteSemRo` specs + cross-architecture observational
     agreement (`dualArch_c0_rodata_obs_agree`) and totality (`dualArch_c0_rodata_total`).
2. **LeanLCNF `Lower1.lowerModuleRo` persistent `m_rc = 0` `.rodata` `String` / `_closed_*`:**
   - Kernel-checked `lowerModuleRo lcnfRo3Mod = .ok lcnfRo3Res`, `globalSlotsUsed = 0`, all 4
     `.rodata` objects 8-byte aligned with `m_rc = 0`, and **0 string startup allocations**
     (`lcnfRo3_zero_string_allocs`: zero calls to `lcnf_str_alloc`, `lcnf_alloc`, or
     `lcnf_mark_persistent`).
   - Closed dual-arch NX `RoCodeImage` `byteSemRo` specs + cross-architecture observational
     agreement (`dualArch_lcnf_rodata_obs_agree`) and totality (`dualArch_lcnf_rodata_total`).
3. **Live Dual-Arch ELF64 `.o` Verification (`readelf`, `objdump`, `ld.lld`, PIE & no-PIE):**
   - Verifies `.rodata` (`PROGBITS`, `OBJECT`, `R_X86_64_PC32`, `R_AARCH64_ADR_PREL_PG`,
     `R_AARCH64_ADD_ABS_LO12`) on BOTH x86-64 and AArch64 `.o` files for BOTH C0 and LeanLCNF.
   - Executes native x86-64 **PIE** and **no-PIE** binaries for BOTH C0 and LeanLCNF (including
     `l_lcnf_ro_rc_probe` running `inc` + `dec` on `PROT_READ` `.rodata`!) and asserts
     **`str_allocs == 0 && total_allocs == 0 && cold_decs == 0`**.
4. **`#assert_std3`** on every headline theorem (`<= std3`, `0` `sorry`/`unsafe`).
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbeTest.T.RodataC0LcnfRo3

namespace LeanQbeTest.T.RodataC0LcnfRo3Test

/-! ## 1. Direct `c0_decl! (wf := true, rodata := true)` Surface Syntax & Negative Tests -/

c0_decl! (wf := true, rodata := true) c0DecayDemo "
static const u64 K_U64_WORDS[18] = {
  1ULL, 2ULL, 3ULL, 5ULL, 8ULL, 13ULL, 21ULL, 34ULL, 55ULL,
  89ULL, 144ULL, 233ULL, 377ULL, 610ULL, 987ULL, 1597ULL, 2584ULL, 4181ULL
};

u64 decay_read(u64 idx) {
  const u64 *p = K_U64_WORDS;
  return p[idx & 15ULL] + K_U64_WORDS[17];
}
"

#guard c0DecayDemo_module.rodata.length == 1
#guard (c0DecayDemo_module.rodata[0]?.map RodataDef.align) == some 8
#guard (c0DecayDemo_module.rodata[0]?.map RodataDef.byteSize) == some 144

private def strContains (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

#guard match compileC0SourceRo [] "
  static const u8 T[32] = {
    1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32
  };
  void bad(void) { T[0] = 9; }" with
  | .error e => strContains e "read-only"
  | .ok _ => false

/-! ## 2. Simultaneous Dual-Arch NX `RoCodeImage` Observational Equivalence & Totality -/

/-- **C0 Dual-Arch Observational Equivalence (`<= std3`):**
on every domain-valid input, x86-64 Intel XED `byteSemRo` and AArch64 Arm `ISA_A64_xml`
`byteSemRo` agree bit-for-bit on `c0_ro_mix`. -/
theorem dualArch_c0_rodata_obs_agree {imgX imgA : RoCodeImage}
    (hXBuilt : X64.c0X64Built imgX) (hABuilt : Arm64.c0ArmBuilt imgA)
    {ins : NativeInputs} (hdom : c0RoDom ins = true)
    {obsX obsA : NativeObs}
    (hX : imgX.Returns X64.x64ByteSemRo "c0_ro_mix" ro3Abi ins obsX)
    (hA : imgA.Returns Arm64.armByteSemRo "c0_ro_mix" ro3Abi ins obsA) :
    obsX = obsA := by
  have hpX := RoCodeImage.post_of_returns (X64.c0_x64RoImg_byteSemRo_spec hXBuilt) hdom hX
  have hpA := RoCodeImage.post_of_returns (Arm64.c0_armRoImg_byteSemRo_spec hABuilt) hdom hA
  unfold c0RoPost at hpX hpA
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

/-- **C0 Dual-Arch Totality (`<= std3`).** -/
theorem dualArch_c0_rodata_total {imgX imgA : RoCodeImage}
    (hXBuilt : X64.c0X64Built imgX) (hABuilt : Arm64.c0ArmBuilt imgA)
    {ins : NativeInputs} (hdom : c0RoDom ins = true) :
    ∃ obs : NativeObs,
      c0RoPost ins obs ∧
      imgX.Returns X64.x64ByteSemRo "c0_ro_mix" ro3Abi ins obs ∧
      imgA.Returns Arm64.armByteSemRo "c0_ro_mix" ro3Abi ins obs := by
  obtain ⟨obsX, hX, hpX⟩ := RoCodeImage.total_of_spec (X64.c0_x64RoImg_byteSemRo_spec hXBuilt) hdom
  obtain ⟨obsA, hA, _⟩ := RoCodeImage.total_of_spec (Arm64.c0_armRoImg_byteSemRo_spec hABuilt) hdom
  have heq := dualArch_c0_rodata_obs_agree hXBuilt hABuilt hdom hX hA
  subst heq
  exact ⟨obsX, hpX, hX, hA⟩

/-- **LeanLCNF Dual-Arch Observational Equivalence (`<= std3`):**
on every domain-valid input, x86-64 Intel XED `byteSemRo` and AArch64 Arm `ISA_A64_xml`
`byteSemRo` agree bit-for-bit on `l_lcnf_ro_probe`. -/
theorem dualArch_lcnf_rodata_obs_agree {imgX imgA : RoCodeImage}
    (hXBuilt : X64.lcnfX64Built imgX) (hABuilt : Arm64.lcnfArmBuilt imgA)
    {ins : NativeInputs} (hdom : lcnfRoDom ins = true)
    {obsX obsA : NativeObs}
    (hX : imgX.Returns X64.x64ByteSemRo "l_lcnf_ro_probe" ro3Abi ins obsX)
    (hA : imgA.Returns Arm64.armByteSemRo "l_lcnf_ro_probe" ro3Abi ins obsA) :
    obsX = obsA := by
  have hpX := RoCodeImage.post_of_returns (X64.lcnf_x64RoImg_byteSemRo_spec hXBuilt) hdom hX
  have hpA := RoCodeImage.post_of_returns (Arm64.lcnf_armRoImg_byteSemRo_spec hABuilt) hdom hA
  unfold lcnfRoPost at hpX hpA
  cases h0 : ins[0]? with
  | none => rw [h0] at hpX; exact False.elim hpX
  | some bs =>
    rw [h0] at hpX hpA
    rcases obsX with ⟨rcX, outsX⟩
    rcases obsA with ⟨rcA, outsA⟩
    dsimp only at hpX hpA
    rw [hpX.1, hpX.2, hpA.1, hpA.2]

/-- **LeanLCNF Dual-Arch Totality (`<= std3`).** -/
theorem dualArch_lcnf_rodata_total {imgX imgA : RoCodeImage}
    (hXBuilt : X64.lcnfX64Built imgX) (hABuilt : Arm64.lcnfArmBuilt imgA)
    {ins : NativeInputs} (hdom : lcnfRoDom ins = true) :
    ∃ obs : NativeObs,
      lcnfRoPost ins obs ∧
      imgX.Returns X64.x64ByteSemRo "l_lcnf_ro_probe" ro3Abi ins obs ∧
      imgA.Returns Arm64.armByteSemRo "l_lcnf_ro_probe" ro3Abi ins obs := by
  obtain ⟨obsX, hX, hpX⟩ :=
    RoCodeImage.total_of_spec (X64.lcnf_x64RoImg_byteSemRo_spec hXBuilt) hdom
  obtain ⟨obsA, hA, _⟩ :=
    RoCodeImage.total_of_spec (Arm64.lcnf_armRoImg_byteSemRo_spec hABuilt) hdom
  have heq := dualArch_lcnf_rodata_obs_agree hXBuilt hABuilt hdom hX hA
  subst heq
  exact ⟨obsX, hpX, hX, hA⟩

/-! ## 3. Live Dual-Arch ELF64 `.o` Verification (`readelf`, `objdump`, `ld.lld`, PIE & no-PIE) -/

#eval show IO Unit from do
  let c0X64 := X64.c0X64ElfBytes
  let c0Arm := Arm64.c0ArmElfBytes
  let lcnfX64 := X64.lcnfX64ElfBytes
  let lcnfArm := Arm64.lcnfArmElfBytes
  let lcnfRcX64 := X64.lcnfRcX64ElfBytes
  let lcnfRcArm := Arm64.lcnfRcArmElfBytes
  if c0X64.isEmpty || c0Arm.isEmpty || lcnfX64.isEmpty || lcnfArm.isEmpty ||
      lcnfRcX64.isEmpty || lcnfRcArm.isEmpty then
    throw <| IO.userError "one or more RO-3 ELF64 objects are empty"
  IO.FS.withTempDir fun dir => do
    let c0X64Path := dir / "ro3_c0_x64.o"
    let c0ArmPath := dir / "ro3_c0_arm64.o"
    let lcnfX64Path := dir / "ro3_lcnf_x64.o"
    let lcnfArmPath := dir / "ro3_lcnf_arm64.o"
    let lcnfRcX64Path := dir / "ro3_lcnf_rc_x64.o"
    let lcnfRcArmPath := dir / "ro3_lcnf_rc_arm64.o"
    IO.FS.writeBinFile c0X64Path c0X64
    IO.FS.writeBinFile c0ArmPath c0Arm
    IO.FS.writeBinFile lcnfX64Path lcnfX64
    IO.FS.writeBinFile lcnfArmPath lcnfArm
    IO.FS.writeBinFile lcnfRcX64Path lcnfRcX64
    IO.FS.writeBinFile lcnfRcArmPath lcnfRcArm

    let checkReadelf (label : String) (path : System.FilePath) (needles : List String) :
        IO Unit := do
      let out ← IO.Process.output
        { cmd := "readelf", args := #["-W", "-S", "-s", "-r", path.toString] }
      if out.exitCode != 0 then
        throw <| IO.userError s!"readelf {label} failed:\n{out.stderr}"
      for n in needles do
        if !strContains out.stdout n then
          throw <| IO.userError s!"readelf {label} missing '{n}':\n{out.stdout}"

    checkReadelf "C0 x86-64" c0X64Path
      [".rodata", "PROGBITS", "OBJECT", "K_BYTE_SBOX", "K_WORD_SHA", "c0_ro_mix", "R_X86_64_PC32"]
    checkReadelf "C0 AArch64" c0ArmPath
      [".rodata", "PROGBITS", "OBJECT", "K_BYTE_SBOX", "K_WORD_SHA", "c0_ro_mix",
       "R_AARCH64_ADR_PREL_PG", "R_AARCH64_ADD_ABS_LO12"]
    checkReadelf "LeanLCNF x86-64" lcnfX64Path
      [".rodata", "PROGBITS", "OBJECT", "lcnf_ro_str_0", "lcnf_ro_str_1",
       "lcnf_ro_closed_l__closed_box64", "lcnf_ro_closed_l__closed_pair",
       "l_lcnf_ro_probe", "R_X86_64_PC32"]
    checkReadelf "LeanLCNF AArch64" lcnfArmPath
      [".rodata", "PROGBITS", "OBJECT", "lcnf_ro_str_0", "lcnf_ro_str_1",
       "lcnf_ro_closed_l__closed_box64", "lcnf_ro_closed_l__closed_pair",
       "l_lcnf_ro_probe", "R_AARCH64_ADR_PREL_PG", "R_AARCH64_ADD_ABS_LO12"]
    checkReadelf "LeanLCNF RC x86-64" lcnfRcX64Path
      [".rodata", "PROGBITS", "OBJECT", "l_lcnf_ro_rc_probe", "R_X86_64_PC32"]
    checkReadelf "LeanLCNF RC AArch64" lcnfRcArmPath
      [".rodata", "PROGBITS", "OBJECT", "l_lcnf_ro_rc_probe",
       "R_AARCH64_ADR_PREL_PG", "R_AARCH64_ADD_ABS_LO12"]

    for (label, path) in [("C0 x86-64", c0X64Path), ("LeanLCNF x86-64", lcnfX64Path),
        ("LeanLCNF RC x86-64", lcnfRcX64Path)] do
      let od ← IO.Process.output { cmd := "objdump", args := #["-d", "-r", path.toString] }
      if od.exitCode != 0 then
        throw <| IO.userError s!"objdump {label} failed:\n{od.stderr}"
      if !strContains od.stdout "(%rip)" then
        throw <| IO.userError s!"objdump {label} missing RIP-relative addressing:\n{od.stdout}"

    let lldCheck ← IO.Process.output { cmd := "which", args := #["ld.lld"] }
    let hasLld := lldCheck.exitCode == 0
    if hasLld then
      let c0So := dir / "ro3_c0_arm64.so"
      let l1 ← IO.Process.output
        { cmd := "ld.lld"
          args := #["-m", "aarch64linux", "-shared", "-o", c0So.toString, c0ArmPath.toString] }
      if l1.exitCode != 0 then
        throw <| IO.userError s!"ld.lld C0 AArch64 link failed:\n{l1.stderr}"
      let lcnfSo := dir / "ro3_lcnf_arm64.so"
      let l2 ← IO.Process.output
        { cmd := "ld.lld"
          args := #["-m", "aarch64linux", "-shared", "--allow-shlib-undefined",
                    "-o", lcnfSo.toString, lcnfArmPath.toString, lcnfRcArmPath.toString] }
      if l2.exitCode != 0 then
        throw <| IO.userError s!"ld.lld LeanLCNF AArch64 link failed:\n{l2.stderr}"

    -- Native x86-64 PIE & no-PIE harness testing BOTH C0 .rodata AND LeanLCNF persistent .rodata
    -- (including `inc` + `dec` on hardware `PROT_READ` .rodata with 0 string startup allocs!)
    let c0Want := String.intercalate ", "
      ((List.range 32).map fun i => s!"{(expectedC0Mix (UInt8.ofNat i)).toNat}ULL")
    let l0 := (expectedLcnfProbe 0#64).toNat
    let l1 := (expectedLcnfProbe 7#64).toNat
    let l2 := (expectedLcnfProbe 42#64).toNat
    let cHarness := s!"
#include <stdint.h>
#include <stddef.h>

static uint64_t g_str_allocs = 0;
static uint64_t g_total_allocs = 0;
static uint64_t g_cold_decs = 0;

uint64_t lcnf_str_alloc(uint64_t rt, uint64_t sz, uint64_t len) \{
  (void)rt; (void)sz; (void)len;
  g_str_allocs++;
  return 0;
}
uint64_t lcnf_alloc(uint64_t rt, uint64_t sz) \{
  (void)rt; (void)sz;
  g_total_allocs++;
  return 0;
}
void lcnf_dec_ref_cold(uint64_t rt, uint64_t o) \{
  (void)rt; (void)o;
  g_cold_decs++;
}

extern uint64_t c0_ro_mix(const uint8_t *buf, uint64_t len);
extern uint64_t l_lcnf_ro_probe(uint64_t rt, uint64_t x);
extern uint64_t l_lcnf_ro_rc_probe(uint64_t rt, uint64_t x);

int main(void) \{
  const uint64_t want_c0[32] = \{ {c0Want} };
  for (uint32_t b = 0; b < 64; ++b) \{
    uint8_t buf[1] = \{ (uint8_t)b };
    uint64_t got = c0_ro_mix(buf, 1);
    if (got != want_c0[b & 31U]) return (int)(b + 1);
  }
  const uint64_t xs[3] = \{ 0ULL, 7ULL, 42ULL };
  const uint64_t want_lcnf[3] = \{ {l0}ULL, {l1}ULL, {l2}ULL };
  for (int i = 0; i < 3; ++i) \{
    uint64_t g1 = l_lcnf_ro_probe(0ULL, xs[i]);
    if (g1 != want_lcnf[i]) return 100 + i;
    uint64_t g2 = l_lcnf_ro_rc_probe(0ULL, xs[i]);
    if (g2 != want_lcnf[i]) return 200 + i;
  }
  if (g_str_allocs != 0 || g_total_allocs != 0 || g_cold_decs != 0) return 250;
  return 0;
}
"
    let cPath := dir / "ro3_harness.c"
    IO.FS.writeFile cPath cHarness
    for (label, ccFlags) in [("PIE", #["-fPIE", "-pie"]), ("no-PIE", #["-fno-pie", "-no-pie"])] do
      let binPath := dir / s!"ro3_x64_{label}.bin"
      let mut args := #["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"]
      if hasLld then args := args.push "-fuse-ld=lld"
      args := args ++ ccFlags ++
        #[cPath.toString, c0X64Path.toString, lcnfX64Path.toString, lcnfRcX64Path.toString,
          "-o", binPath.toString]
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

/-! ## 4. `<= std3` Axiom Audit -/

#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3Test.decay_read_wf
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.c0_ro_mix_wf
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.c0_ro_mix_wpRo
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.c0_ro_mix_spec_of_roImg
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.lcnfRo3_lower_ok
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.lcnfRo3_zero_globals
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.lcnfRoDefs_all_persistent_m_rc_zero
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.lcnfRo3_zero_string_allocs
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.lcnfRoProbe_wf
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.lcnfRoRcProbe_wf
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.lcnfRoProbe_wpRo
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.lcnfRoProbe_spec_of_roImg
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.c0_x64RoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.c0_x64Elf_sound
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.lcnf_x64RoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.lcnf_x64Elf_sound
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.c0_armRoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.c0_armElf_sound
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.lcnf_armRoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.Arm64.lcnf_armElf_sound
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3Test.dualArch_c0_rodata_obs_agree
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3Test.dualArch_c0_rodata_total
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3Test.dualArch_lcnf_rodata_obs_agree
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3Test.dualArch_lcnf_rodata_total
#assert_std3 LeanQbe.T.Frontend.C0.lExprToTFlat_func_soundRo

end LeanQbeTest.T.RodataC0LcnfRo3Test
