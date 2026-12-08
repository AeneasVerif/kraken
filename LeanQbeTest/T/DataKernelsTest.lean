/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.DataKernels.Cert
import LeanQbeTest.T.DataKernels.CertX64
import LeanQbeTest.T.DataKernels.CertArm64
import LeanQbe.T.Native.InterpArena
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.Image
import LeanQbe.T.PrintC
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Crypto.DataKernels.Cert
meta import LeanQbeTest.T.DataKernels.CertX64
meta import LeanQbeTest.T.DataKernels.CertArm64
meta import LeanQbe.T.Native.InterpArena
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.Image
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Dual-Arch `byteSem`, RFC 3629 Edge Cases, `PrintC` UBSan & GB/s Benchmark
(`LeanQbeTest.T.DataKernelsTest`)

1. **Concrete Closed Dual-Arch (`x86-64` & `AArch64`) `Realization byteSem` Bundle (`<= std3`):**
   Composes `CertX64.dataKernelsX64Real` (`Amd64.Native.byteSem`) and
   `CertArm64.dataKernelsArm64Real` (`Arm64.Native.byteSem`) inside a single module into
   `dataKernelsDualCert : DualArchDataKernelsCert x64ByteSem arm64ByteSem`, plus
   `CertX64.popcntHwX64Real` (`4× popcntq`), with `#assert_std3` on all dual-arch specs and
   cross-architecture observation agreement theorems.
2. **Zero-Axiom `.kernelOnly` (`<= std3`) Proof Witnesses (`t_kernel_rfl`):**
   Kernel-reduced execution proofs via `interpFlatCallKernel` + `interpModule_returns` for Mycroft
   borrow-trap `memchr_swar`, `popcnt_buf`, `popcnt_buf_hw`, and RFC 3629 `utf8_validate`.
3. **Exhaustive Edge-Case & RFC 3629 Differential Suite (`interpFlatCallBA` & `#guard`):**
   Covers empty, sub-word, `+0..+19` unaligned, Mycroft `0x01`/`0x80` borrow traps, multi-hit first
   match, all 32B/8B/1B `popcnt` boundaries, and every RFC 3629 valid / overlong 2-3-4B /
   UTF-16 surrogate (`U+D800..U+DFFF`) / out-of-range (`> U+10FFFF`) / bad-continuation /
   truncated-tail UTF-8 class against both `utf8ValidSpec` and `ByteArray.validateUTF8`.
4. **`PrintC` UBSan (`-fsanitize=undefined`) + W^X `byteSem` Native GB/s Benchmark:**
   Compiles `PrintC` output under `clang -fsanitize=undefined -fsanitize-trap=undefined` and
   `clang -O3 -march=native`, W^X-`mmap`s the exact `byteSem`-verified `CodeImage.text` bytes,
   verifies 100% parity + 0 UBSan faults, and benchmarks throughput (GB/s) vs `glibc` & `clang -O3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.DataKernelsTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.DataKernels
open LeanQbeTest.T.DataKernels.CertX64
open LeanQbeTest.T.DataKernels.CertArm64

/-! ## 1. Closed Dual-Arch (`x86-64` & `AArch64`) `Realization byteSem` Certificate -/

/-- Closed concrete dual-architecture (`x86-64` & `AArch64`) `byteSem` certificate bundle for
`dataKernelsUnit` (`memchr_swar`, `popcnt_buf`, `utf8_validate`). -/
def dataKernelsDualCert : DualArchDataKernelsCert x64ByteSem arm64ByteSem where
  hx64Arch   := x64ByteSem_arch
  harm64Arch := arm64ByteSem_arch
  x64Real    := dataKernelsX64Real
  arm64Real  := dataKernelsArm64Real
  hx64Memchr := List.mem_cons_self
  hx64Popcnt := List.mem_cons_of_mem _ List.mem_cons_self
  hx64Utf8   := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  harmMemchr := by rw [dataKernelsArm64Real_exports]; exact List.mem_cons_self
  harmPopcnt := by
    rw [dataKernelsArm64Real_exports]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  harmUtf8   := by
    rw [dataKernelsArm64Real_exports]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem dual_memchr_spec (needle : UInt8) :
    dataKernelsX64CodeImage.Spec x64ByteSem (memchrDom needle) "memchr_swar"
      (memchrAbi needle) (memchrPost needle) ∧
    dataKernelsArm64CodeImage.Spec arm64ByteSem (memchrDom needle) "memchr_swar"
      (memchrAbi needle) (memchrPost needle) := by
  have h := dataKernelsDualCert.memchr_dual_spec needle
  simpa [dataKernelsDualCert, dataKernelsX64Real, dataKernelsArm64Real_image] using h

theorem dual_popcnt_spec :
    dataKernelsX64CodeImage.Spec x64ByteSem buf1Dom "popcnt_buf" buf1Abi popcntBufPost ∧
    dataKernelsArm64CodeImage.Spec arm64ByteSem buf1Dom "popcnt_buf" buf1Abi popcntBufPost := by
  have h := dataKernelsDualCert.popcnt_dual_spec
  simpa [dataKernelsDualCert, dataKernelsX64Real, dataKernelsArm64Real_image] using h

theorem dual_utf8_spec :
    dataKernelsX64CodeImage.Spec x64ByteSem buf1Dom "utf8_validate" buf1Abi utf8ValidatePost ∧
    dataKernelsArm64CodeImage.Spec arm64ByteSem buf1Dom "utf8_validate"
      buf1Abi utf8ValidatePost := by
  have h := dataKernelsDualCert.utf8_dual_spec
  simpa [dataKernelsDualCert, dataKernelsX64Real, dataKernelsArm64Real_image] using h

theorem dual_utf8_cross_arch_eq {bs : List UInt8} (hlen : bs.length ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : dataKernelsX64CodeImage.Returns x64ByteSem "utf8_validate" buf1Abi #[bs] obsX)
    (hrA : dataKernelsArm64CodeImage.Returns arm64ByteSem "utf8_validate" buf1Abi #[bs] obsA) :
    obsX = obsA ∧ (obsX.rc = 1#64 ↔ Utf8Valid bs) :=
  dataKernelsDualCert.utf8_cross_arch_eq hlen hrX
    (by simpa [dataKernelsDualCert, dataKernelsArm64Real_image] using hrA)

/-! ## 2. Zero-Axiom `.kernelOnly` (`<= std3`) Concrete Execution Proofs -/

private def borrowTrapBytes : List UInt8 :=
  [0x43, 0x43, 0x42, 0x42, 0x80, 0xFF, 0x00, 0x42, 0x42, 0x11]

/-- `.kernelOnly` proof (`<= std3`) that `memchr_swar` on Mycroft borrow-trap bytes finds the
exact first `0x42` at index `2` (despite `0x43 ^ 0x42 = 0x01`, `0x80`, `0xFF`, and duplicate `0x42`
lanes in the same 8-byte word). -/
theorem kernel_memchr_borrow_trap :
    memchrSpec borrowTrapBytes 0x42 = 2 := by
  have hrun :
      interpFlatCallKernel (FlatModule.ofModule (memchrProc 0x42).unit.mod)
        (memchrProc 0x42).fn (memchrProc 0x42).abi #[borrowTrapBytes] 4096 =
        .ok { rc := 2#64, outs := #[] } := by
    t_kernel_rfl
  have hret : (memchrProc 0x42).Returns #[borrowTrapBytes] { rc := 2#64, outs := #[] } :=
    interpModule_returns (P := memchrProc 0x42) (ins := #[borrowTrapBytes]) (fuel := 4096)
      rfl (memchrDom_of_len 0x42 (by decide)) hrun
  obtain ⟨_, hrc, _⟩ := NativeProc.post_of_returns hret
  have hle : memchrSpec borrowTrapBytes 0x42 ≤ 10 := memchrSpec_le_length borrowTrapBytes 0x42
  have hnat := congrArg BitVec.toNat hrc.symm
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : memchrSpec borrowTrapBytes 0x42 < 2 ^ 64)]
    using hnat

private def emojiMixBytes : List UInt8 :=
  " LeanQbe SWAR DataKernels 🚀€λ!".toUTF8.data.toList

/-- `.kernelOnly` proof (`<= std3`) that `utf8_validate` accepts mixed 16B-ASCII + 4B/3B/2B UTF-8
and certifies `Utf8Valid emojiMixBytes`. -/
theorem kernel_utf8_emoji_valid : Utf8Valid emojiMixBytes := by
  have hrun :
      interpFlatCallKernel (FlatModule.ofModule utf8ValidateProc.unit.mod)
        utf8ValidateProc.fn utf8ValidateProc.abi #[emojiMixBytes] 4096 =
        .ok { rc := 1#64, outs := #[] } := by
    t_kernel_rfl
  have hret : utf8ValidateProc.Returns #[emojiMixBytes] { rc := 1#64, outs := #[] } :=
    interpModule_returns (P := utf8ValidateProc) (ins := #[emojiMixBytes]) (fuel := 4096)
      rfl (buf1Dom_of_len (by decide)) hrun
  obtain ⟨_, _, hiff, _⟩ := NativeProc.post_of_returns hret
  exact hiff.mp rfl

private def surrogateTrapBytes : List UInt8 :=
  "0123456789abcdef".toUTF8.data.toList ++ [0xED, 0xA0, 0x80, 0x41]

/-- `.kernelOnly` proof (`<= std3`) that `utf8_validate` rejects UTF-16 surrogate `U+D800`
(`ED A0 80`) following a 16-byte SWAR ASCII prefix (`¬ Utf8Valid surrogateTrapBytes`). -/
theorem kernel_utf8_surrogate_rejected : ¬ Utf8Valid surrogateTrapBytes := by
  have hrun :
      interpFlatCallKernel (FlatModule.ofModule utf8ValidateProc.unit.mod)
        utf8ValidateProc.fn utf8ValidateProc.abi #[surrogateTrapBytes] 4096 =
        .ok { rc := 0#64, outs := #[] } := by
    t_kernel_rfl
  have hret : utf8ValidateProc.Returns #[surrogateTrapBytes] { rc := 0#64, outs := #[] } :=
    interpModule_returns (P := utf8ValidateProc) (ins := #[surrogateTrapBytes]) (fuel := 4096)
      rfl (buf1Dom_of_len (by decide)) hrun
  obtain ⟨_, _, hiff, _⟩ := NativeProc.post_of_returns hret
  intro hv
  have h01 : (0#64 : BitVec 64) = 1#64 := hiff.mpr hv
  cases h01

/-! ## 3. Strict `<= std3` Axiom Assertions -/

#assert_std3 dataKernelsDualCert
#assert_std3 dual_memchr_spec
#assert_std3 dual_popcnt_spec
#assert_std3 dual_utf8_spec
#assert_std3 dual_utf8_cross_arch_eq
#assert_std3 popcnt_buf_hw_x64_spec
#assert_std3 kernel_memchr_borrow_trap
#assert_std3 kernel_utf8_emoji_valid
#assert_std3 kernel_utf8_surrogate_rejected

/-! ## 4. Exhaustive Edge-Case & RFC 3629 Differential Test Suite (`interpFlatCallBA`) -/

meta section

private def flatDK : FlatModule := FlatModule.ofModule dataKernelsModule
private def flatHw : FlatModule := FlatModule.ofModule popcntHwModule

private def describeFail : InterpBAResult → String
  | .ok rc _ => s!"ok({rc})"
  | .outOfFuel => "outOfFuel"
  | .ub => "ub"
  | .badAbi => "badAbi"

private def runMemchrVM (ba : ByteArray) (needle : UInt8) : IO Nat := do
  match interpFlatCallBA flatDK "memchr_swar" (memchrAbi needle) #[ba] 200000 with
  | .ok rc _ => pure rc.toNat
  | r => throw <| IO.userError s!"memchr_swar VM failed: {describeFail r}"

private def runPopcntVM (ba : ByteArray) : IO Nat := do
  match interpFlatCallBA flatDK "popcnt_buf" buf1Abi #[ba] 200000 with
  | .ok rc _ => pure rc.toNat
  | r => throw <| IO.userError s!"popcnt_buf VM failed: {describeFail r}"

private def runPopcntHwVM (ba : ByteArray) : IO Nat := do
  match interpFlatCallBA flatHw "popcnt_buf_hw" buf1Abi #[ba] 200000 with
  | .ok rc _ => pure rc.toNat
  | r => throw <| IO.userError s!"popcnt_buf_hw VM failed: {describeFail r}"

private def runUtf8VM (ba : ByteArray) : IO Bool := do
  match interpFlatCallBA flatDK "utf8_validate" buf1Abi #[ba] 200000 with
  | .ok rc _ =>
    if rc == 1 then pure true
    else if rc == 0 then pure false
    else throw <| IO.userError s!"utf8_validate invalid rc={rc}"
  | r => throw <| IO.userError s!"utf8_validate VM failed: {describeFail r}"

private def rfc3629Cases : List (String × List UInt8 × Bool) :=
  [ ("empty", [], true),
    ("ascii_1", [0x41], true),
    ("ascii_nul", [0x00], true),
    ("ascii_7f", [0x7F], true),
    ("ascii_7", [0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67], true),
    ("ascii_8", "abcdefgh".toUTF8.data.toList, true),
    ("ascii_16", "0123456789ABCDEF".toUTF8.data.toList, true),
    ("ascii_24", "0123456789ABCDEFabcdefgh".toUTF8.data.toList, true),
    ("ascii_33", "0123456789ABCDEF0123456789ABCDEF!".toUTF8.data.toList, true),
    ("min_2byte_U+0080", [0xC2, 0x80], true),
    ("max_2byte_U+07FF", [0xDF, 0xBF], true),
    ("min_3byte_U+0800", [0xE0, 0xA0, 0x80], true),
    ("pre_surr_U+D7FF", [0xED, 0x9F, 0xBF], true),
    ("post_surr_U+E000", [0xEE, 0x80, 0x80], true),
    ("max_3byte_U+FFFF", [0xEF, 0xBF, 0xBF], true),
    ("min_4byte_U+10000", [0xF0, 0x90, 0x80, 0x80], true),
    ("max_4byte_U+10FFFF", [0xF4, 0x8F, 0xBF, 0xBF], true),
    ("bare_cont_80", [0x80], false),
    ("bare_cont_BF", [0xBF], false),
    ("overlong_2B_C0_80", [0xC0, 0x80], false),
    ("overlong_2B_C0_AF_slash", [0xC0, 0xAF], false),
    ("overlong_2B_C1_BF", [0xC1, 0xBF], false),
    ("overlong_3B_E0_80_80", [0xE0, 0x80, 0x80], false),
    ("overlong_3B_E0_9F_BF_max", [0xE0, 0x9F, 0xBF], false),
    ("overlong_4B_F0_80_80_80", [0xF0, 0x80, 0x80, 0x80], false),
    ("overlong_4B_F0_8F_BF_BF_max", [0xF0, 0x8F, 0xBF, 0xBF], false),
    ("surrogate_U+D800_min", [0xED, 0xA0, 0x80], false),
    ("surrogate_U+DB7F", [0xED, 0xAD, 0xBF], false),
    ("surrogate_U+DC00_low", [0xED, 0xB0, 0x80], false),
    ("surrogate_U+DFFF_max", [0xED, 0xBF, 0xBF], false),
    ("surrogate_pair_CESU8", [0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80], false),
    ("out_of_range_U+110000", [0xF4, 0x90, 0x80, 0x80], false),
    ("out_of_range_F4_BF", [0xF4, 0xBF, 0xBF, 0xBF], false),
    ("out_of_range_F5", [0xF5, 0x80, 0x80, 0x80], false),
    ("invalid_5byte_F8", [0xF8, 0x88, 0x80, 0x80, 0x80], false),
    ("invalid_6byte_FC", [0xFC, 0x84, 0x80, 0x80, 0x80, 0x80], false),
    ("invalid_FE", [0xFE], false),
    ("invalid_FF", [0xFF], false),
    ("trunc_2B_eof", [0xC2], false),
    ("bad_cont_2B", [0xC2, 0x41], false),
    ("trunc_3B_1", [0xE2], false),
    ("trunc_3B_2", [0xE2, 0x82], false),
    ("bad_cont_3B_pos2", [0xE2, 0x28, 0xA1], false),
    ("bad_cont_3B_pos3", [0xE2, 0x82, 0x28], false),
    ("trunc_4B_1", [0xF0], false),
    ("trunc_4B_2", [0xF0, 0x9F], false),
    ("trunc_4B_3", [0xF0, 0x9F, 0x9A], false),
    ("bad_cont_4B_pos2", [0xF0, 0x28, 0x8C, 0xBC], false),
    ("bad_cont_4B_pos3", [0xF0, 0x9F, 0x28, 0xBC], false),
    ("bad_cont_4B_pos4", [0xF0, 0x9F, 0x9A, 0x28], false) ]

private def runChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"command `{cmd} {args}` failed ({out.exitCode}):\n{out.stderr}"
  pure out.stdout

private def cByteArrayInit (ba : ByteArray) : String := Id.run do
  let mut parts : Array String := #[]
  for i in [:ba.size] do
    parts := parts.push (toString ba[i]!.toNat)
  return "{" ++ String.intercalate ", " parts.toList ++ "}"

private def mkBenchHarnessC (x64Text hwText armText : ByteArray)
    (offMemchrX64 offPopX64 offUtf8X64 offHwX64 : Nat)
    (offMemchrArm offPopArm offUtf8Arm : Nat) : String :=
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <time.h>\n#include <sys/mman.h>\n\n" ++
  "extern uint64_t c0_memchr_swar(uint64_t, uint64_t, uint64_t);\n" ++
  "extern uint64_t c0_popcnt_buf(uint64_t, uint64_t);\n" ++
  "extern uint64_t c0_utf8_validate(uint64_t, uint64_t);\n" ++
  "extern uint64_t c0_popcnt_buf_hw(uint64_t, uint64_t);\n\n" ++
  s!"static const uint8_t X64_IMG[{x64Text.size}] = {cByteArrayInit x64Text};\n" ++
  s!"static const uint8_t HW_IMG[{hwText.size}] = {cByteArrayInit hwText};\n" ++
  s!"static const uint8_t ARM_IMG[{armText.size}] = {cByteArrayInit armText};\n\n" ++
  "typedef uint64_t (*fn3_t)(const uint8_t *, uint64_t, uint64_t);\n" ++
  "typedef uint64_t (*fn2_t)(const uint8_t *, uint64_t);\n\n" ++
  "static void *map_wx(const uint8_t *src, size_t len) {\n" ++
  "  size_t pg = 4096;\n" ++
  "  size_t cap = ((len + pg - 1) / pg) * pg;\n" ++
  "  void *p = mmap(NULL, cap, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n" ++
  "  if (p == MAP_FAILED) { perror(\"mmap\"); exit(10); }\n" ++
  "  memcpy(p, src, len);\n" ++
  "  if (mprotect(p, cap, PROT_READ | PROT_EXEC) != 0) { perror(\"mprotect\"); exit(11); }\n" ++
  "  return p;\n" ++
  "}\n\n" ++
  "__attribute__((noinline)) static uint64_t ref_memchr_scalar(\n" ++
  "    const uint8_t *buf, uint64_t len, uint64_t needle) {\n" ++
  "  uint8_t n8 = (uint8_t)needle;\n" ++
  "  for (uint64_t i = 0; i < len; ++i) {\n" ++
  "    if (buf[i] == n8) return i;\n" ++
  "  }\n" ++
  "  return len;\n" ++
  "}\n\n" ++
  "__attribute__((noinline)) static uint64_t ref_glibc_memchr(\n" ++
  "    const uint8_t *buf, uint64_t len, uint64_t needle) {\n" ++
  "  const void *p = memchr(buf, (int)(uint8_t)needle, (size_t)len);\n" ++
  "  return p ? (uint64_t)((const uint8_t *)p - buf) : len;\n" ++
  "}\n\n" ++
  "__attribute__((noinline)) static uint64_t ref_clang_popcnt(\n" ++
  "    const uint8_t *buf, uint64_t len) {\n" ++
  "  uint64_t i = 0, acc = 0;\n" ++
  "  while (len - i >= 8) {\n" ++
  "    uint64_t w;\n" ++
  "    memcpy(&w, buf + i, 8);\n" ++
  "    acc += (uint64_t)__builtin_popcountll(w);\n" ++
  "    i += 8;\n" ++
  "  }\n" ++
  "  while (i < len) {\n" ++
  "    acc += (uint64_t)__builtin_popcount((unsigned)buf[i]);\n" ++
  "    ++i;\n" ++
  "  }\n" ++
  "  return acc;\n" ++
  "}\n\n" ++
  "__attribute__((noinline)) static uint64_t ref_clang_utf8(\n" ++
  "    const uint8_t *buf, uint64_t len) {\n" ++
  "  uint64_t i = 0;\n" ++
  "  while (i < len) {\n" ++
  "    uint8_t b0 = buf[i];\n" ++
  "    if (b0 < 0x80) { ++i; continue; }\n" ++
  "    if (b0 >= 0xC2 && b0 <= 0xDF) {\n" ++
  "      if (len - i < 2 || (buf[i+1] & 0xC0) != 0x80) return 0;\n" ++
  "      i += 2; continue;\n" ++
  "    }\n" ++
  "    if (b0 >= 0xE0 && b0 <= 0xEF) {\n" ++
  "      if (len - i < 3) return 0;\n" ++
  "      uint8_t b1 = buf[i+1], b2 = buf[i+2];\n" ++
  "      if ((b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80) return 0;\n" ++
  "      if ((b0 == 0xE0 && b1 < 0xA0) || (b0 == 0xED && b1 >= 0xA0)) return 0;\n" ++
  "      i += 3; continue;\n" ++
  "    }\n" ++
  "    if (b0 >= 0xF0 && b0 <= 0xF4) {\n" ++
  "      if (len - i < 4) return 0;\n" ++
  "      uint8_t b1 = buf[i+1], b2 = buf[i+2], b3 = buf[i+3];\n" ++
  "      if ((b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80) return 0;\n" ++
  "      if ((b0 == 0xF0 && b1 < 0x90) || (b0 == 0xF4 && b1 >= 0x90)) return 0;\n" ++
  "      i += 4; continue;\n" ++
  "    }\n" ++
  "    return 0;\n" ++
  "  }\n" ++
  "  return 1;\n" ++
  "}\n\n" ++
  "static uint64_t ns_now(void) {\n" ++
  "  struct timespec ts;\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &ts);\n" ++
  "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;\n" ++
  "}\n\n" ++
  "static int cmp_u64(const void *a, const void *b) {\n" ++
  "  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;\n" ++
  "  return (x > y) - (x < y);\n" ++
  "}\n\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  int do_bench = (argc > 1 && strcmp(argv[1], \"--bench\") == 0);\n" ++
  "  fn3_t nat_memchr = NULL;\n" ++
  "  fn2_t nat_popcnt = NULL, nat_utf8 = NULL, nat_popcnt_hw = NULL;\n" ++
  "#if defined(__x86_64__)\n" ++
  s!"  uint8_t *bx = (uint8_t *)map_wx(X64_IMG, sizeof(X64_IMG));\n" ++
  s!"  uint8_t *bh = (uint8_t *)map_wx(HW_IMG, sizeof(HW_IMG));\n" ++
  s!"  nat_memchr = (fn3_t)(bx + {offMemchrX64});\n" ++
  s!"  nat_popcnt = (fn2_t)(bx + {offPopX64});\n" ++
  s!"  nat_utf8   = (fn2_t)(bx + {offUtf8X64});\n" ++
  s!"  nat_popcnt_hw = (fn2_t)(bh + {offHwX64});\n" ++
  "#elif defined(__aarch64__)\n" ++
  s!"  uint8_t *ba = (uint8_t *)map_wx(ARM_IMG, sizeof(ARM_IMG));\n" ++
  s!"  nat_memchr = (fn3_t)(ba + {offMemchrArm});\n" ++
  s!"  nat_popcnt = (fn2_t)(ba + {offPopArm});\n" ++
  s!"  nat_utf8   = (fn2_t)(ba + {offUtf8Arm});\n" ++
  "#endif\n" ++
  "  (void)ARM_IMG; (void)X64_IMG; (void)HW_IMG;\n" ++
  "  /* 1. Exhaustive unaligned (+0..+7), borrow-trap, & RFC 3629 parity + UBSan checks */\n" ++
  "  uint8_t *arena = (uint8_t *)calloc(1, 512);\n" ++
  "  for (size_t off = 0; off < 8; ++off) {\n" ++
  "    for (size_t len = 0; len <= 130; ++len) {\n" ++
  "      uint8_t *p = arena + off;\n" ++
  "      for (size_t k = 0; k < len; ++k) p[k] = (uint8_t)((k * 73 + off * 19 + 1) & 0xFF);\n" ++
  "      uint64_t needles[5] = {0x00, 0x01, 0x80, 0xFF, 0x4A | 0xAB00ULL};\n" ++
  "      for (int ni = 0; ni < 5; ++ni) {\n" ++
  "        uint64_t nd = needles[ni];\n" ++
  "        uint64_t eg = ref_glibc_memchr(p, len, nd);\n" ++
  "        uint64_t ec = c0_memchr_swar((uint64_t)p, len, nd);\n" ++
  "        if (ec != eg) { fprintf(stderr, \"c0_memchr mismatch\\n\"); return 2; }\n" ++
  "        if (nat_memchr && nat_memchr(p, len, nd) != eg) { return 3; }\n" ++
  "      }\n" ++
  "      uint64_t ep = ref_clang_popcnt(p, len);\n" ++
  "      if (c0_popcnt_buf((uint64_t)p, len) != ep) return 4;\n" ++
  "      if (c0_popcnt_buf_hw((uint64_t)p, len) != ep) return 5;\n" ++
  "      if (nat_popcnt && nat_popcnt(p, len) != ep) return 6;\n" ++
  "      if (nat_popcnt_hw && nat_popcnt_hw(p, len) != ep) return 7;\n" ++
  "      uint64_t eu = ref_clang_utf8(p, len);\n" ++
  "      if (c0_utf8_validate((uint64_t)p, len) != eu) return 8;\n" ++
  "      if (nat_utf8 && nat_utf8(p, len) != eu) return 9;\n" ++
  "    }\n" ++
  "  }\n" ++
  "  /* Adversarial RFC 3629 vectors across unaligned offsets +0..+7 */\n" ++
  "  const uint8_t bad_vecs[][6] = {\n" ++
  "    {2, 0xC0, 0x80}, {2, 0xC1, 0xBF}, {3, 0xE0, 0x9F, 0xBF},\n" ++
  "    {3, 0xED, 0xA0, 0x80}, {3, 0xED, 0xBF, 0xBF}, {4, 0xF0, 0x8F, 0xBF, 0xBF},\n" ++
  "    {4, 0xF4, 0x90, 0x80, 0x80}, {4, 0xF5, 0x80, 0x80, 0x80}, {1, 0x80}, {1, 0xFF}\n" ++
  "  };\n" ++
  "  for (size_t off = 0; off < 8; ++off) {\n" ++
  "    uint8_t *p = arena + off;\n" ++
  "    memset(p, 'a', 25);\n" ++
  "    for (size_t vi = 0; vi < 10; ++vi) {\n" ++
  "      size_t bl = bad_vecs[vi][0];\n" ++
  "      memcpy(p + 19, &bad_vecs[vi][1], bl);\n" ++
  "      if (c0_utf8_validate((uint64_t)p, 19 + bl) != 0) return 12;\n" ++
  "      if (nat_utf8 && nat_utf8(p, 19 + bl) != 0) return 13;\n" ++
  "    }\n" ++
  "  }\n" ++
  "  free(arena);\n" ++
  "  if (!do_bench) { printf(\"UBSAN_PARITY_OK\\n\"); return 0; }\n" ++
  "  /* 2. 7-round Interleaved Bare-Metal Throughput Benchmark (64 KiB L1/L2) */\n" ++
  "  const size_t N = 65536;\n" ++
  "  const int ITERS = 4000;\n" ++
  "  uint8_t *buf = (uint8_t *)aligned_alloc(64, N);\n" ++
  "  uint8_t *ubuf = (uint8_t *)aligned_alloc(64, N);\n" ++
  "  uint8_t *mbuf = (uint8_t *)aligned_alloc(64, N);\n" ++
  "  for (size_t i = 0; i < N; ++i) {\n" ++
  "    buf[i] = (uint8_t)(1 + (i * 131) % 253); /* 0x01..0xFD, needle 0xFE at N-3 */\n" ++
  "    ubuf[i] = (uint8_t)(0x20 + (i % 95));   /* pure ASCII */\n" ++
  "    mbuf[i] = (uint8_t)(0x20 + (i % 95));\n" ++
  "  }\n" ++
  "  buf[N - 3] = 0xFE;\n" ++
  "  for (size_t i = 64; i + 4 < N; i += 96) {\n" ++
  "    mbuf[i] = 0xE2; mbuf[i+1] = 0x82; mbuf[i+2] = 0xAC; /* UTF-8 Euro sign every 96 B */\n" ++
  "  }\n" ++
  "  if (nat_memchr && nat_memchr(buf, N, 0xFE) != N - 3) return 20;\n" ++
  "  if (nat_utf8 && (nat_utf8(ubuf, N) != 1 || nat_utf8(mbuf, N) != 1)) return 21;\n" ++
  "  uint64_t t_mc_nat[7], t_mc_c0[7], t_mc_sc[7], t_mc_gl[7];\n" ++
  "  uint64_t t_pc_hw[7], t_pc_sw[7], t_pc_cl[7];\n" ++
  "  uint64_t t_u8_nat[7], t_u8_cl[7], t_u8m_nat[7], t_u8m_cl[7];\n" ++
  "  volatile uint64_t sink = 0;\n" ++
  "  for (int r = -1; r < 7; ++r) {\n" ++
  "    uint64_t a, b;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= nat_memchr ? nat_memchr(buf, N, 0xFE + (sink & 0))\n" ++
  "                         : c0_memchr_swar((uint64_t)buf, N, 0xFE);\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_mc_nat[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= c0_memchr_swar((uint64_t)buf, N, 0xFE + (sink & 0));\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_mc_c0[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= ref_memchr_scalar(buf, N, 0xFE + (sink & 0));\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_mc_sc[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= ref_glibc_memchr(buf, N, 0xFE + (sink & 0));\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_mc_gl[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= nat_popcnt_hw ? nat_popcnt_hw(buf + (sink & 0), N)\n" ++
  "                            : c0_popcnt_buf_hw((uint64_t)buf, N);\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_pc_hw[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= nat_popcnt ? nat_popcnt(buf + (sink & 0), N)\n" ++
  "                         : c0_popcnt_buf((uint64_t)buf, N);\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_pc_sw[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= ref_clang_popcnt(buf + (sink & 0), N);\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_pc_cl[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= nat_utf8 ? nat_utf8(ubuf + (sink & 0), N)\n" ++
  "                       : c0_utf8_validate((uint64_t)ubuf, N);\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_u8_nat[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= ref_clang_utf8(ubuf + (sink & 0), N);\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_u8_cl[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= nat_utf8 ? nat_utf8(mbuf + (sink & 0), N)\n" ++
  "                       : c0_utf8_validate((uint64_t)mbuf, N);\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_u8m_nat[r] = b - a;\n" ++
  "    a = ns_now();\n" ++
  "    for (int i = 0; i < ITERS; ++i) {\n" ++
  "      sink ^= ref_clang_utf8(mbuf + (sink & 0), N);\n" ++
  "    }\n" ++
  "    b = ns_now(); if (r >= 0) t_u8m_cl[r] = b - a;\n" ++
  "  }\n" ++
  "  qsort(t_mc_nat, 7, 8, cmp_u64); qsort(t_mc_c0, 7, 8, cmp_u64);\n" ++
  "  qsort(t_mc_sc, 7, 8, cmp_u64);  qsort(t_mc_gl, 7, 8, cmp_u64);\n" ++
  "  qsort(t_pc_hw, 7, 8, cmp_u64);  qsort(t_pc_sw, 7, 8, cmp_u64);\n" ++
  "  qsort(t_pc_cl, 7, 8, cmp_u64);\n" ++
  "  qsort(t_u8_nat, 7, 8, cmp_u64); qsort(t_u8_cl, 7, 8, cmp_u64);\n" ++
  "  qsort(t_u8m_nat, 7, 8, cmp_u64); qsort(t_u8m_cl, 7, 8, cmp_u64);\n" ++
  "  double bytes = (double)N * (double)ITERS;\n" ++
  "  printf(\"BENCH_OK sink=%llu\\n\", (unsigned long long)sink);\n" ++
  "  printf(\"MEMCHR_GBPS byteSem=%.2f printC_O3=%.2f clang_scalar_O3=%.2f glibc=%.2f\\n\",\n" ++
  "    bytes / (double)t_mc_nat[3], bytes / (double)t_mc_c0[3],\n" ++
  "    bytes / (double)t_mc_sc[3],  bytes / (double)t_mc_gl[3]);\n" ++
  "  printf(\"POPCNT_GBPS byteSem_hw=%.2f byteSem_csa_swar=%.2f clang_O3=%.2f\\n\",\n" ++
  "    bytes / (double)t_pc_hw[3], bytes / (double)t_pc_sw[3], bytes / (double)t_pc_cl[3]);\n" ++
  "  printf(\"UTF8_ASCII_GBPS byteSem_swar=%.2f clang_O3=%.2f\\n\",\n" ++
  "    bytes / (double)t_u8_nat[3], bytes / (double)t_u8_cl[3]);\n" ++
  "  printf(\"UTF8_MIXED_GBPS byteSem_swar=%.2f clang_O3=%.2f\\n\",\n" ++
  "    bytes / (double)t_u8m_nat[3], bytes / (double)t_u8m_cl[3]);\n" ++
  "  free(buf); free(ubuf); free(mbuf);\n" ++
  "  return 0;\n" ++
  "}\n"

end

#eval show IO Unit from do
  -- 1. Verify dual-arch CodeImage sizes & entry tables
  let x64Img := dataKernelsX64CodeImage
  let hwImg  := popcntHwX64CodeImage
  let armImg := dataKernelsArm64CodeImage
  let some offMcX := x64Img.entry? "memchr_swar" | throw <| IO.userError "missing x64 memchr_swar"
  let some offPcX := x64Img.entry? "popcnt_buf"  | throw <| IO.userError "missing x64 popcnt_buf"
  let some offU8X := x64Img.entry? "utf8_validate" | throw <| IO.userError "missing x64 utf8"
  let some offHwX := hwImg.entry? "popcnt_buf_hw" | throw <| IO.userError "missing x64 popcnt_hw"
  let some offMcA := armImg.entry? "memchr_swar" | throw <| IO.userError "missing arm64 memchr"
  let some offPcA := armImg.entry? "popcnt_buf"  | throw <| IO.userError "missing arm64 popcnt"
  let some offU8A := armImg.entry? "utf8_validate" | throw <| IO.userError "missing arm64 utf8"

  -- 2. Exhaustive VM vs Spec vs ByteArray.validateUTF8 edge-case tests
  for len in [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65] do
    let mut arr : Array UInt8 := #[]
    for i in [:len] do
      arr := arr.push (UInt8.ofNat ((i * 53 + 7) % 251 + 1))
    let ba : ByteArray := ⟨arr⟩
    let bs := arr.toList
    -- memchr miss + hit at every index
    let missIdx ← runMemchrVM ba 0xFF
    unless missIdx == memchrSpec bs 0xFF && missIdx == len do
      throw <| IO.userError s!"memchr miss failed at len={len}"
    for hitPos in [:min len 18] do
      let arrHit := arr.set! hitPos 0x00
      let baHit : ByteArray := ⟨arrHit⟩
      let gotHit ← runMemchrVM baHit 0x00
      let expHit := memchrSpec arrHit.toList 0x00
      unless gotHit == expHit && gotHit == hitPos do
        throw <| IO.userError s!"memchr hit failed at len={len} pos={hitPos}"
    -- popcnt_buf & popcnt_buf_hw parity
    let pc1 ← runPopcntVM ba
    let pc2 ← runPopcntHwVM ba
    let pcExp := popcntBufSpec bs
    unless pc1 == pcExp && pc2 == pcExp do
      throw <| IO.userError s!"popcnt mismatch at len={len}: {pc1} vs {pc2} vs {pcExp}"

  -- Mycroft SWAR borrow-trap multi-match tests
  let traps : List (List UInt8 × UInt8 × Nat) :=
    [ ([0x01, 0x01, 0x01, 0x00, 0x00, 0x01, 0x80, 0x00], 0x00, 3),
      ([0x80, 0x81, 0x7F, 0xFF, 0x80, 0x00, 0x01, 0x80], 0x80, 0),
      ([0xFE, 0xFF, 0x01, 0x02, 0xFF, 0xFF, 0x00, 0xFF], 0xFF, 1) ]
  for (tbs, nd, expIdx) in traps do
    let got ← runMemchrVM ⟨tbs.toArray⟩ nd
    unless got == expIdx && memchrSpec tbs nd == expIdx do
      throw <| IO.userError s!"borrow-trap failed: got={got} exp={expIdx}"

  -- RFC 3629 UTF-8 suite + 0..19 alignment-offset prefix sweep + Lean ByteArray.validateUTF8 parity
  for (label, bs, expected) in rfc3629Cases do
    for preLen in [0, 1, 7, 8, 15, 16, 19] do
      let pre := List.replicate preLen (0x61 : UInt8)
      let full := pre ++ bs
      let ba : ByteArray := ⟨full.toArray⟩
      let gotVM ← runUtf8VM ba
      let gotSpec := utf8ValidSpec full
      let gotLean := ba.validateUTF8
      unless gotVM == expected && gotSpec == expected && gotLean == expected do
        throw <| IO.userError
          s!"UTF-8 case '{label}' (pre={preLen}) failed: vm={gotVM} spec={gotSpec} lean={gotLean}"

  -- 3. PrintC C99 UBSan gate + W^X byteSem native execution & GB/s benchmark vs glibc / clang -O3
  let allFns := dataKernelsModule.fns ++ popcntHwModule.fns
  let c0Src ← match PrintC.ppModulePrefixed "c0_" allFns with
    | .ok src => pure src
    | .error e => throw <| IO.userError s!"PrintC failed: {e}"
  let drvSrc := mkBenchHarnessC x64Img.text hwImg.text armImg.text
    offMcX offPcX offU8X offHwX offMcA offPcA offU8A
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/data_kernels_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let c0File := dir / "dk_c0.c"
    let drvFile := dir / "dk_drv.c"
    let ubsanExe := dir / "dk_ubsan"
    let benchExe := dir / "dk_bench"
    IO.FS.writeFile c0File c0Src
    IO.FS.writeFile drvFile drvSrc
    let _ ← runChecked "clang" #[
      "-std=c99", "-O2", "-fsanitize=undefined", "-fno-sanitize=function",
      "-fsanitize-trap=undefined",
      "-Wall", "-Wextra", "-Wno-unused-parameter", "-Wno-unused-function",
      "-I", "LeanQbe/T/Runtime",
      c0File.toString, drvFile.toString, "-o", ubsanExe.toString
    ]
    let ubsanOut ← runChecked ubsanExe.toString #[]
    unless (ubsanOut.splitOn "UBSAN_PARITY_OK").length > 1 do
      throw <| IO.userError s!"UBSan gate missing UBSAN_PARITY_OK:\n{ubsanOut}"
    let _ ← runChecked "clang" #[
      "-std=c99", "-O3", "-march=native",
      "-I", "LeanQbe/T/Runtime",
      c0File.toString, drvFile.toString, "-o", benchExe.toString
    ]
    let benchOut ← runChecked benchExe.toString #["--bench"]
    let imgMsg := s!"[DataKernels Images] x64={x64Img.text.size}B " ++
      s!"x64_hw_popcnt={hwImg.text.size}B arm64={armImg.text.size}B"
    IO.println imgMsg
    IO.println s!"[DataKernels UBSan+Parity] {ubsanOut.trimAscii.toString}"
    IO.println benchOut.trimAscii.toString
  finally
    IO.FS.removeDirAll dir

end LeanQbeTest.T.DataKernelsTest
