module

import LeanQbe.T.Examples.FiatCrypto.Dettman.Dettman
import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Math
import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52
import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Spec
import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Native
import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Math
import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44
import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Spec
import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Native
import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52
import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52
import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44
import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52
meta import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52
meta import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44
meta import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44
meta import LeanQbe.T.Native.Std3Guard

/-!
# Dual-Arch `byteSem`, DOIT, `2^16+` Parity & Cycles/Op Benchmark for Secp256k1 5×52 & Poly1305 3×44

Leaf test module (all-private imports per M6, `<= std3`):
1. Composes closed x86-64 and AArch64 `byteSem` realizations simultaneously with zero `_root_.Host`
   collision into `fe52DualCert : DualArchFe52Cert` and `fe44DualCert : DualArchFe44Cert`, proving
   dual-arch `CodeImage.Spec`, byte-for-byte cross-arch agreement (`obsX = obsA`), `abiClean`,
   syntactic DOIT/`FEAT_DIT`, and branchless straight-line guarantees.
2. Kernel-checked IR structural counts (`umulw` & `0` branches) and `#assert_std3` across every
   headline theorem.
3. W^X-`mmap`s the exact `byteSem`-verified x86-64 `CodeImage.text` bytes of both `Fe52` and `Fe44`,
   verifies SysV ABI preservation, runs `2^16` (`65,536+`) PRNG + edge + all-4-aliasing limb-exact
   differential parity tests + `*_limbs` wrapper accept/reject tests, and benchmarks pinned
   serialized `rdtsc` CryptOpt-style 31-batch cycles/op against `clang -O3 -march=native`
   `fiat_secp256k1_dettman_mul`/`_square` and `fiat_poly1305_carry_mul`/`_square`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.Secp256k1Poly1305NativeTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.FiatCrypto.Dettman
open LeanQbe.T.Examples.FiatCrypto.Secp256k1
open LeanQbe.T.Examples.FiatCrypto.Poly1305

private abbrev X64Fe52   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.x64ByteSem
private abbrev Arm64Fe52 := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.arm64ByteSem
private abbrev X64Fe44   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.x64ByteSem
private abbrev Arm64Fe44 := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.arm64ByteSem

/-! ## 1. Closed Dual-Arch (`x86-64` & `AArch64`) `byteSem` Certificate Bundles -/

private def fe52DualCert : DualArchFe52Cert X64Fe52 Arm64Fe52 where
  hx64Arch   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.x64ByteSem_arch
  harm64Arch := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.arm64ByteSem_arch
  x64Real    := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real
  arm64Real  := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real
  hx64Mul    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  hx64Sqr    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  hx64Add    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  hx64Sub    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  hx64Carry  := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  harmMul    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  harmSqr    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  harmAdd    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  harmSub    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide
  harmCarry  := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real_exports]; decide

private def fe44DualCert : DualArchFe44Cert X64Fe44 Arm64Fe44 where
  hx64Arch   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.x64ByteSem_arch
  harm64Arch := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.arm64ByteSem_arch
  x64Real    := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real
  arm64Real  := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real
  hx64Mul    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  hx64Sqr    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  hx64Add    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  hx64Sub    := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  hx64Carry  := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  harmMul    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  harmSqr    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  harmAdd    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  harmSub    := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide
  harmCarry  := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real_exports]; decide

private theorem fe52_dual_mul_spec :
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52CodeImage.Spec X64Fe52 fe52Dom
      "fe52_mul_limbs" fe52Abi fe52MulPost ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52CodeImage.Spec Arm64Fe52 fe52Dom
      "fe52_mul_limbs" fe52Abi fe52MulPost := by
  have h := fe52DualCert.mul_dual_spec
  simpa [fe52DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real_image,
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real_image] using h

private theorem fe52_dual_sqr_spec :
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52CodeImage.Spec X64Fe52 fe52UnaryDom
      "fe52_sqr_limbs" fe52UnaryAbi fe52SqrPost ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52CodeImage.Spec Arm64Fe52 fe52UnaryDom
      "fe52_sqr_limbs" fe52UnaryAbi fe52SqrPost := by
  have h := fe52DualCert.sqr_dual_spec
  simpa [fe52DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real_image,
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real_image] using h

private theorem fe44_dual_mul_spec :
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44CodeImage.Spec X64Fe44 fe44Dom
      "fe44_mul_limbs" fe44Abi fe44MulPost ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44CodeImage.Spec Arm64Fe44 fe44Dom
      "fe44_mul_limbs" fe44Abi fe44MulPost := by
  have h := fe44DualCert.mul_dual_spec
  simpa [fe44DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real_image,
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real_image] using h

private theorem fe44_dual_sqr_spec :
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44CodeImage.Spec X64Fe44 fe44UnaryDom
      "fe44_sqr_limbs" fe44UnaryAbi fe44SqrPost ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44CodeImage.Spec Arm64Fe44 fe44UnaryDom
      "fe44_sqr_limbs" fe44UnaryAbi fe44SqrPost := by
  have h := fe44DualCert.sqr_dual_spec
  simpa [fe44DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real_image,
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real_image] using h

private theorem fe52_dual_mul_cross_arch_eq {ins : Array (List UInt8)}
    (hdom : fe52Dom ins = true) (hsz : 1 < ins.size) {obsX obsA : NativeObs}
    (hrX : LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52CodeImage.Returns
      X64Fe52 "fe52_mul_limbs" fe52Abi ins obsX)
    (hrA : LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52CodeImage.Returns
      Arm64Fe52 "fe52_mul_limbs" fe52Abi ins obsA) :
    obsX = obsA :=
  fe52DualCert.mul_cross_arch_eq hdom hsz
    (by simpa [fe52DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52Real_image]
      using hrX)
    (by simpa [fe52DualCert, LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Real_image]
      using hrA)

private theorem fe44_dual_mul_cross_arch_eq {ins : Array (List UInt8)}
    (hdom : fe44Dom ins = true) (hsz : 1 < ins.size) {obsX obsA : NativeObs}
    (hrX : LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44CodeImage.Returns
      X64Fe44 "fe44_mul_limbs" fe44Abi ins obsX)
    (hrA : LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44CodeImage.Returns
      Arm64Fe44 "fe44_mul_limbs" fe44Abi ins obsA) :
    obsX = obsA :=
  fe44DualCert.mul_cross_arch_eq hdom hsz
    (by simpa [fe44DualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44Real_image]
      using hrX)
    (by simpa [fe44DualCert, LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Real_image]
      using hrA)

private theorem fe52_fe44_dual_arch_doit_and_branchless :
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52X64AbiClean = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52X64DoitSafe = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52X64CoreBranchless = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Arm64AbiClean = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Arm64DoitSafe = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52Arm64CoreBranchless = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44X64AbiClean = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44X64DoitSafe = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44X64CoreBranchless = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Arm64AbiClean = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Arm64DoitSafe = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44Arm64CoreBranchless = true :=
  ⟨LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52_x64_abiClean,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52_x64_doit_syntactic,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52_x64_core_branchless,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52_arm64_abiClean,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52_arm64_doit_syntactic,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52_arm64_core_branchless,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44_x64_abiClean,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44_x64_doit_syntactic,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44_x64_core_branchless,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44_arm64_abiClean,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44_arm64_doit_syntactic,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44_arm64_core_branchless⟩

/-! ## 2. Static IR Structural Checks (`umulw` Counts & `0` Branches) -/

private def isUmulwCode {sig rs : List Ty} : OpCode sig rs → Nat
  | .umulw _ => 1
  | _ => 0

private def countUmulw : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ op k => isUmulwCode op.code + countUmulw k
  | _, .load _ _ k => countUmulw k
  | _, .store _ _ k => countUmulw k
  | _, .call _ _ _ k => countUmulw k
  | _, .jnz _ t e => countUmulw t + countUmulw e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group _ k => countUmulw k

private def countJnz : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ _ k => countJnz k
  | _, .load _ _ k => countJnz k
  | _, .store _ _ k => countJnz k
  | _, .call _ _ _ k => countJnz k
  | _, .jnz _ t e => 1 + countJnz t + countJnz e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group _ k => countJnz k

/-- Static IR verification: `fe52_mul` has `31` `umulw`s (matching `fiat_secp256k1_dettman_mul`'s
`31 mulx`), `fe52_sqr` has `21`, `fe44_mul` has `9`, `fe44_sqr` has `6`, all `0` branches! -/
private theorem fe52_fe44_ir_counts :
    countUmulw (reifyFunc fe52Mul) = 31 ∧ countJnz (reifyFunc fe52Mul) = 0 ∧
    countUmulw (reifyFunc fe52Sqr) = 21 ∧ countJnz (reifyFunc fe52Sqr) = 0 ∧
    countUmulw (reifyFunc fe52Carry) = 0 ∧ countJnz (reifyFunc fe52Carry) = 0 ∧
    countUmulw (reifyFunc fe44Mul) = 9 ∧ countJnz (reifyFunc fe44Mul) = 0 ∧
    countUmulw (reifyFunc fe44Sqr) = 6 ∧ countJnz (reifyFunc fe44Sqr) = 0 ∧
    countUmulw (reifyFunc fe44Carry) = 0 ∧ countJnz (reifyFunc fe44Carry) = 0 :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
   by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl,
   by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 3. Strict `<= std3` Axiom Assertions -/

-- Secp256k1 5×52 arch-free WP, ModuleOk, CT, & NativeProc
#assert_std3 fe52MulExprs_fit64
#assert_std3 fe52SqrExprs_fit64
#assert_std3 fe52AddExprs_fit64
#assert_std3 fe52SubExprs_fit64
#assert_std3 fe52CarryExprs_fit64
#assert_std3 fe52_mul_correct
#assert_std3 fe52_mulSched_correct
#assert_std3 fe52_sqr_correct
#assert_std3 fe52_add_correct
#assert_std3 fe52_sub_correct
#assert_std3 fe52_carry_correct
#assert_std3 fe52_moduleOk
#assert_std3 fe52_mul_isCT
#assert_std3 fe52_sqr_isCT
#assert_std3 fe52_add_isCT
#assert_std3 fe52_sub_isCT
#assert_std3 fe52_carry_isCT
#assert_std3 fe52_mul_ct_noninterference
#assert_std3 fe52_sqr_ct_noninterference
#assert_std3 fe52Mul_fnIsDoitSafe
#assert_std3 fe52Sqr_fnIsDoitSafe
#assert_std3 fe52Add_fnIsDoitSafe
#assert_std3 fe52Sub_fnIsDoitSafe
#assert_std3 fe52Carry_fnIsDoitSafe
#assert_std3 fe52NativeMod_ok
#assert_std3 fe52Unit
#assert_std3 fe52MulProc
#assert_std3 fe52SqrProc
#assert_std3 fe52AddProc
#assert_std3 fe52SubProc
#assert_std3 fe52CarryProc

-- Poly1305 3×44 arch-free WP, ModuleOk, CT, & NativeProc
#assert_std3 fe44MulExprs_fit64
#assert_std3 fe44SqrExprs_fit64
#assert_std3 fe44AddExprs_fit64
#assert_std3 fe44SubExprs_fit64
#assert_std3 fe44CarryExprs_fit64
#assert_std3 fe44_mul_correct
#assert_std3 fe44_mulSched_correct
#assert_std3 fe44_sqr_correct
#assert_std3 fe44_add_correct
#assert_std3 fe44_sub_correct
#assert_std3 fe44_carry_correct
#assert_std3 fe44_moduleOk
#assert_std3 fe44_mul_isCT
#assert_std3 fe44_sqr_isCT
#assert_std3 fe44_add_isCT
#assert_std3 fe44_sub_isCT
#assert_std3 fe44_carry_isCT
#assert_std3 fe44_mul_ct_noninterference
#assert_std3 fe44_sqr_ct_noninterference
#assert_std3 fe44Mul_fnIsDoitSafe
#assert_std3 fe44Sqr_fnIsDoitSafe
#assert_std3 fe44Add_fnIsDoitSafe
#assert_std3 fe44Sub_fnIsDoitSafe
#assert_std3 fe44Carry_fnIsDoitSafe
#assert_std3 fe44NativeMod_ok
#assert_std3 fe44Unit
#assert_std3 fe44MulProc
#assert_std3 fe44SqrProc
#assert_std3 fe44AddProc
#assert_std3 fe44SubProc
#assert_std3 fe44CarryProc

-- Dual-arch x86-64 & AArch64 byteSem, DOIT, cross-arch agreement, & IR counts
#assert_std3 fe52DualCert
#assert_std3 fe44DualCert
#assert_std3 fe52_dual_mul_spec
#assert_std3 fe52_dual_sqr_spec
#assert_std3 fe44_dual_mul_spec
#assert_std3 fe44_dual_sqr_spec
#assert_std3 fe52_dual_mul_cross_arch_eq
#assert_std3 fe44_dual_mul_cross_arch_eq
#assert_std3 fe52_fe44_dual_arch_doit_and_branchless
#assert_std3 fe52_fe44_ir_counts

/-! ## 4. W^X `byteSem` Native `2^16+` Parity, Aliasing & Pinned `rdtsc` Benchmark -/

meta section

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def bytesToHexArrayC (name : String) (ba : ByteArray) : String := Id.run do
  let mut parts : Array String := #[s!"static const uint8_t {name}[{ba.size}] = \{\n"]
  let mut i := 0
  while i < ba.size do
    let mut line := "  "
    let stop := min (i + 16) ba.size
    for j in [i:stop] do
      let b := ba.get! j
      let hi := hexDigit (b.toNat / 16)
      let lo := hexDigit (b.toNat % 16)
      line := line ++ s!"0x{hi}{lo},"
    parts := parts.push (line ++ "\n")
    i := stop
  parts := parts.push "};\n"
  String.join parts.toList

private def mkHarnessC (fe52Text fe44Text : ByteArray)
    (off52Mul off52Sqr off52Add off52Sub off52Carry off52MulL : Nat)
    (off44Mul off44Sqr off44Add off44Sub off44Carry off44MulL : Nat) : String :=
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <sys/mman.h>\n#include \"measure.h\"\n\n" ++
  "typedef unsigned __int128 u128;\n" ++
  "typedef uint64_t (*limbs_bin_fn)(uint64_t*, const uint64_t*, uint64_t,\n" ++
  "  const uint64_t*, uint64_t);\n\n" ++
  bytesToHexArrayC "FE52_X64_TEXT" fe52Text ++ "\n" ++
  bytesToHexArrayC "FE44_X64_TEXT" fe44Text ++ "\n" ++
  "static void* mmap_rx(const uint8_t* src, size_t len) {\n" ++
  "  size_t sz = (len + 4095) & ~(size_t)4095;\n" ++
  "  void* p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n" ++
  "  if (p == MAP_FAILED) { perror(\"mmap\"); exit(1); }\n" ++
  "  memcpy(p, src, len);\n" ++
  "  if (mprotect(p, sz, PROT_READ | PROT_EXEC) != 0) { perror(\"mprotect\"); exit(1); }\n" ++
  "  return p;\n}\n\n" ++
  "/* Reference fiat-c secp256k1_dettman_64.c + bitcoin-core field_5x52 */\n" ++
  "static inline void ref_fe52_reduce_core(\n" ++
  "    uint64_t out[5], u128 d0, u128 d1, u128 d2, u128 d3, u128 d4,\n" ++
  "    u128 d5, u128 d6, u128 d7, u128 d8) {\n" ++
  "  u128 x1 = d8; uint64_t x2 = (uint64_t)(x1 >> 64), x3 = (uint64_t)x1;\n" ++
  "  u128 x4 = d3 + (u128)x3 * 0x1000003d10ULL;\n" ++
  "  uint64_t x5 = (uint64_t)(x4 >> 52), x6 = (uint64_t)x4 & 0xfffffffffffffULL;\n" ++
  "  u128 x7 = (u128)x5 + d4 + (u128)x2 * 0x1000003d10000ULL;\n" ++
  "  uint64_t x8 = (uint64_t)(x7 >> 52), x9 = (uint64_t)x7 & 0xfffffffffffffULL;\n" ++
  "  u128 x10 = (u128)x8 + d5;\n" ++
  "  uint64_t x11 = (uint64_t)(x10 >> 52), x12 = (uint64_t)x10 & 0xfffffffffffffULL;\n" ++
  "  uint64_t x13 = x9 >> 48, x14 = x9 & 0xffffffffffffULL;\n" ++
  "  u128 x15 = d0 + (u128)(x13 + x12 * 16ULL) * 0x1000003d1ULL;\n" ++
  "  uint64_t x16 = (uint64_t)(x15 >> 52), x17 = (uint64_t)x15 & 0xfffffffffffffULL;\n" ++
  "  u128 x18 = (u128)x11 + d6;\n" ++
  "  uint64_t x19 = (uint64_t)(x18 >> 52), x20 = (uint64_t)x18 & 0xfffffffffffffULL;\n" ++
  "  u128 x21 = (u128)x16 + d1 + (u128)x20 * 0x1000003d10ULL;\n" ++
  "  uint64_t x22 = (uint64_t)(x21 >> 52), x23 = (uint64_t)x21 & 0xfffffffffffffULL;\n" ++
  "  u128 x24 = (u128)x19 + d7;\n" ++
  "  uint64_t x25 = (uint64_t)(x24 >> 64), x26 = (uint64_t)x24;\n" ++
  "  u128 x27 = (u128)x22 + d2 + (u128)x26 * 0x1000003d10ULL;\n" ++
  "  uint64_t x28 = (uint64_t)(x27 >> 52), x29 = (uint64_t)x27 & 0xfffffffffffffULL;\n" ++
  "  u128 x30 = (u128)(x28 + x6) + (u128)x25 * 0x1000003d10000ULL;\n" ++
  "  uint64_t x31 = (uint64_t)(x30 >> 52), x32 = (uint64_t)x30 & 0xfffffffffffffULL;\n" ++
  "  out[0] = x17; out[1] = x23; out[2] = x29; out[3] = x32; out[4] = x31 + x14;\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe52_mul(\n" ++
  "    uint64_t out[5], const uint64_t a[5], const uint64_t b[5]) {\n" ++
  "  ref_fe52_reduce_core(out, (u128)a[0]*b[0],\n" ++
  "    (u128)a[0]*b[1]+(u128)a[1]*b[0],\n" ++
  "    (u128)a[0]*b[2]+(u128)a[1]*b[1]+(u128)a[2]*b[0],\n" ++
  "    (u128)a[0]*b[3]+(u128)a[1]*b[2]+(u128)a[2]*b[1]+(u128)a[3]*b[0],\n" ++
  "    (u128)a[0]*b[4]+(u128)a[1]*b[3]+(u128)a[2]*b[2]+(u128)a[3]*b[1]+(u128)a[4]*b[0],\n" ++
  "    (u128)a[1]*b[4]+(u128)a[2]*b[3]+(u128)a[3]*b[2]+(u128)a[4]*b[1],\n" ++
  "    (u128)a[2]*b[4]+(u128)a[3]*b[3]+(u128)a[4]*b[2],\n" ++
  "    (u128)a[3]*b[4]+(u128)a[4]*b[3], (u128)a[4]*b[4]);\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe52_sqr(uint64_t out[5], const uint64_t a[5]) {\n" ++
  "  uint64_t x1=a[3]*2, x2=a[2]*2, x3=a[1]*2, x4=a[0]*2;\n" ++
  "  ref_fe52_reduce_core(out, (u128)a[0]*a[0], (u128)x4*a[1],\n" ++
  "    (u128)x4*a[2]+(u128)a[1]*a[1], (u128)x4*a[3]+(u128)x3*a[2],\n" ++
  "    (u128)x4*a[4]+(u128)x3*a[3]+(u128)a[2]*a[2], (u128)x3*a[4]+(u128)x2*a[3],\n" ++
  "    (u128)x2*a[4]+(u128)a[3]*a[3], (u128)x1*a[4], (u128)a[4]*a[4]);\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe52_add(\n" ++
  "    uint64_t out[5], const uint64_t a[5], const uint64_t b[5]) {\n" ++
  "  for (int i = 0; i < 5; i++) out[i] = a[i] + b[i];\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe52_sub(\n" ++
  "    uint64_t out[5], const uint64_t a[5], const uint64_t b[5]) {\n" ++
  "  static const uint64_t bal[5] = {\n" ++
  "    0x3ffffbfffff0bcULL, 0x3ffffffffffffcULL, 0x3ffffffffffffcULL,\n" ++
  "    0x3ffffffffffffcULL, 0x3fffffffffffcULL };\n" ++
  "  for (int i = 0; i < 5; i++) out[i] = bal[i] + a[i] - b[i];\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe52_carry(\n" ++
  "    uint64_t out[5], const uint64_t a[5]) {\n" ++
  "  uint64_t x = a[4] >> 48, t4 = a[4] & 0xffffffffffffULL;\n" ++
  "  uint64_t t0 = a[0] + x * 0x1000003d1ULL, r0 = t0 & 0xfffffffffffffULL;\n" ++
  "  uint64_t t1 = a[1] + (t0 >> 52), r1 = t1 & 0xfffffffffffffULL;\n" ++
  "  uint64_t t2 = a[2] + (t1 >> 52), r2 = t2 & 0xfffffffffffffULL;\n" ++
  "  uint64_t t3 = a[3] + (t2 >> 52), r3 = t3 & 0xfffffffffffffULL;\n" ++
  "  out[0]=r0; out[1]=r1; out[2]=r2; out[3]=r3; out[4]=t4+(t3>>52);\n}\n\n" ++
  "/* Reference fiat-c poly1305_64.c */\n" ++
  "static inline void ref_fe44_core(uint64_t out[3], u128 d0, u128 d1, u128 d2) {\n" ++
  "  uint64_t x11=(uint64_t)(d0>>44), x12=(uint64_t)d0&0xfffffffffffULL;\n" ++
  "  u128 x15=(u128)x11+d1;\n" ++
  "  uint64_t x16=(uint64_t)(x15>>43), x17=(uint64_t)x15&0x7ffffffffffULL;\n" ++
  "  u128 x18=(u128)x16+d2;\n" ++
  "  uint64_t x19=(uint64_t)(x18>>43), x20=(uint64_t)x18&0x7ffffffffffULL;\n" ++
  "  uint64_t x22=x12+x19*5ULL;\n" ++
  "  uint64_t x23=x22>>44, x24=x22&0xfffffffffffULL;\n" ++
  "  uint64_t x25=x23+x17;\n" ++
  "  uint64_t x26=x25>>43, x27=x25&0x7ffffffffffULL;\n" ++
  "  out[0]=x24; out[1]=x27; out[2]=x26+x20;\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe44_mul(\n" ++
  "    uint64_t out[3], const uint64_t a[3], const uint64_t b[3]) {\n" ++
  "  u128 x1=(u128)a[2]*(b[2]*5ULL), x2=(u128)a[2]*(b[1]*10ULL), x3=(u128)a[1]*(b[2]*10ULL);\n" ++
  "  u128 x4=(u128)a[2]*b[0], x5=(u128)a[1]*(b[1]*2ULL), x6=(u128)a[1]*b[0];\n" ++
  "  u128 x7=(u128)a[0]*b[2], x8=(u128)a[0]*b[1], x9=(u128)a[0]*b[0];\n" ++
  "  ref_fe44_core(out, x9+(x3+x2), x8+(x6+x1), x7+(x5+x4));\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe44_sqr(uint64_t out[3], const uint64_t a[3]) {\n" ++
  "  uint64_t x1=a[2]*5ULL, x2=x1*2ULL, x3=a[2]*2ULL, x4=a[1]*2ULL;\n" ++
  "  ref_fe44_core(out, (u128)a[0]*a[0]+(u128)a[1]*(x2*2ULL),\n" ++
  "    (u128)a[0]*x4+(u128)a[2]*x1, (u128)a[0]*x3+(u128)a[1]*x4);\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe44_add(\n" ++
  "    uint64_t out[3], const uint64_t a[3], const uint64_t b[3]) {\n" ++
  "  for (int i = 0; i < 3; i++) out[i] = a[i] + b[i];\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe44_sub(\n" ++
  "    uint64_t out[3], const uint64_t a[3], const uint64_t b[3]) {\n" ++
  "  static const uint64_t bal[3] = { 0x1ffffffffff6ULL, 0xffffffffffeULL, 0xffffffffffeULL };\n" ++
  "  for (int i = 0; i < 3; i++) out[i] = bal[i] + a[i] - b[i];\n}\n\n" ++
  "__attribute__((noinline)) static void ref_fe44_carry(\n" ++
  "    uint64_t out[3], const uint64_t a[3]) {\n" ++
  "  ref_fe44_core(out, a[0], a[1], a[2]);\n}\n\n" ++
  "static uint64_t sm64(uint64_t* s) {\n" ++
  "  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);\n" ++
  "  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;\n" ++
  "  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;\n" ++
  "  return z ^ (z >> 31);\n}\n\n" ++
  "static void bench_pair(const fiat_timer_t* t, const char* label, int arity,\n" ++
  "    fiat_bin_fn lq_bin, fiat_un_fn lq_un, fiat_bin_fn fc_bin, fiat_un_fn fc_un,\n" ++
  "    size_t nlimbs, const uint64_t* ia, const uint64_t* ib, volatile uint64_t* sink) {\n" ++
  "  fiat_cand_t cs[2]; memset(cs, 0, sizeof(cs));\n" ++
  "  cs[0].name = \"leanqbe\"; cs[0].arity = arity;\n" ++
  "  cs[0].fn_bin = lq_bin; cs[0].fn_un = lq_un;\n" ++
  "  cs[0].n_limbs = nlimbs; cs[0].init_a = ia; cs[0].init_b = ib;\n" ++
  "  cs[1].name = \"fiat-c\"; cs[1].arity = arity;\n" ++
  "  cs[1].fn_bin = fc_bin; cs[1].fn_un = fc_un;\n" ++
  "  cs[1].n_limbs = nlimbs; cs[1].init_a = ia; cs[1].init_b = ib;\n" ++
  "  size_t bs[2];\n" ++
  "  bs[0] = fiat_calibrate_bs(t, &cs[0], FIAT_MODE_TPUT, 10000, 8, 10000, sink);\n" ++
  "  bs[1] = fiat_calibrate_bs(t, &cs[1], FIAT_MODE_TPUT, 10000, 8, 10000, sink);\n" ++
  "  fiat_stats_t st[2];\n" ++
  "  fiat_measure_cryptopt(t, cs, 2, bs, 31, FIAT_MODE_TPUT, 0xfeedfaceULL, st, sink);\n" ++
  "  double k = (t->tsc_per_core_cycle > 0.0) ? t->tsc_per_core_cycle : 1.0;\n" ++
  "  printf(\"BENCH %s lq_tsc=%.2f lq_core=%.2f fc_tsc=%.2f fc_core=%.2f ratio=%.3fx\\n\",\n" ++
  "    label, st[0].median_cycles, st[0].median_cycles / k,\n" ++
  "    st[1].median_cycles, st[1].median_cycles / k,\n" ++
  "    st[0].median_cycles / st[1].median_cycles);\n}\n\n" ++
  "int main(void) {\n" ++
  "  uint8_t* p52 = (uint8_t*)mmap_rx(FE52_X64_TEXT, sizeof(FE52_X64_TEXT));\n" ++
  "  uint8_t* p44 = (uint8_t*)mmap_rx(FE44_X64_TEXT, sizeof(FE44_X64_TEXT));\n" ++
  s!"  fiat_bin_fn lq52_mul   = (fiat_bin_fn)(p52 + {off52Mul});\n" ++
  s!"  fiat_un_fn  lq52_sqr   = (fiat_un_fn)(p52 + {off52Sqr});\n" ++
  s!"  fiat_bin_fn lq52_add   = (fiat_bin_fn)(p52 + {off52Add});\n" ++
  s!"  fiat_bin_fn lq52_sub   = (fiat_bin_fn)(p52 + {off52Sub});\n" ++
  s!"  fiat_un_fn  lq52_carry = (fiat_un_fn)(p52 + {off52Carry});\n" ++
  s!"  limbs_bin_fn lq52_mulL = (limbs_bin_fn)(p52 + {off52MulL});\n" ++
  s!"  fiat_bin_fn lq44_mul   = (fiat_bin_fn)(p44 + {off44Mul});\n" ++
  s!"  fiat_un_fn  lq44_sqr   = (fiat_un_fn)(p44 + {off44Sqr});\n" ++
  s!"  fiat_bin_fn lq44_add   = (fiat_bin_fn)(p44 + {off44Add});\n" ++
  s!"  fiat_bin_fn lq44_sub   = (fiat_bin_fn)(p44 + {off44Sub});\n" ++
  s!"  fiat_un_fn  lq44_carry = (fiat_un_fn)(p44 + {off44Carry});\n" ++
  s!"  limbs_bin_fn lq44_mulL = (limbs_bin_fn)(p44 + {off44MulL});\n" ++
  "  /* 1. SysV x86-64 callee-saved ABI probes on all 10 kernels */\n" ++
  "  uint64_t a5[5] = {1,2,3,4,5}, b5[5] = {6,7,8,9,10}, o5[5];\n" ++
  "  uint64_t a3[3] = {1,2,3}, b3[3] = {4,5,6}, o3[3];\n" ++
  "  if (fiat_abi_probe_bin(lq52_mul, o5, a5, b5) || fiat_abi_probe_un(lq52_sqr, o5, a5) ||\n" ++
  "      fiat_abi_probe_bin(lq52_add, o5, a5, b5) ||\n" ++
  "      fiat_abi_probe_bin(lq52_sub, o5, a5, b5) ||\n" ++
  "      fiat_abi_probe_un(lq52_carry, o5, a5) || fiat_abi_probe_bin(lq44_mul, o3, a3, b3) ||\n" ++
  "      fiat_abi_probe_un(lq44_sqr, o3, a3) || fiat_abi_probe_bin(lq44_add, o3, a3, b3) ||\n" ++
  "      fiat_abi_probe_bin(lq44_sub, o3, a3, b3) || fiat_abi_probe_un(lq44_carry, o3, a3)) {\n" ++
  "    fprintf(stderr, \"ABI_PROBE_FAIL\\n\"); return 2;\n  }\n" ++
  "  /* 2. 65536 (2^16) PRNG + edge + all-4-aliasing limb-exact parity tests */\n" ++
  "  uint64_t rng = 0x5ec92561305ULL;\n" ++
  "  const uint64_t L5_03 = 0xfffffffffffff0ULL, L5_4 = 0xffffffffffff0ULL;\n" ++
  "  const uint64_t T5_03 = 0x1ffffffffffffeULL, T5_4 = 0x1fffffffffffeULL;\n" ++
  "  const uint64_t L4_0 = 0x300000000000ULL, L4_12 = 0x180000000000ULL;\n" ++
  "  const uint64_t T4_0 = 0x100000000000ULL, T4_12 = 0x80000000000ULL;\n" ++
  "  for (int it = 0; it < 65536; it++) {\n" ++
  "    uint64_t la[5], lb[5], ta[5], tb[5], g[5], r[5], al[5], bl[5];\n" ++
  "    for (int i = 0; i < 4; i++) {\n" ++
  "      la[i] = (it==0)?0 : (it==1)?L5_03 : (sm64(&rng) % (L5_03+1));\n" ++
  "      lb[i] = (it==0)?0 : (it==1)?L5_03 : (sm64(&rng) % (L5_03+1));\n" ++
  "      ta[i] = (it==0)?0 : (it==1)?T5_03 : (sm64(&rng) % (T5_03+1));\n" ++
  "      tb[i] = (it==0)?0 : (it==1)?T5_03 : (sm64(&rng) % (T5_03+1));\n" ++
  "    }\n" ++
  "    la[4] = (it==0)?0 : (it==1)?L5_4 : (sm64(&rng) % (L5_4+1));\n" ++
  "    lb[4] = (it==0)?0 : (it==1)?L5_4 : (sm64(&rng) % (L5_4+1));\n" ++
  "    ta[4] = (it==0)?0 : (it==1)?T5_4 : (sm64(&rng) % (T5_4+1));\n" ++
  "    tb[4] = (it==0)?0 : (it==1)?T5_4 : (sm64(&rng) % (T5_4+1));\n" ++
  "    lq52_mul(g, la, lb); ref_fe52_mul(r, la, lb);\n" ++
  "    if (memcmp(g, r, 40)) { fprintf(stderr, \"FE52_MUL_MISMATCH %d\\n\", it); return 3; }\n" ++
  "    if (it < 256) {\n" ++
  "      memcpy(al, la, 40); lq52_mul(al, al, lb);\n" ++
  "      if (memcmp(al, r, 40)) return 4;\n" ++
  "      memcpy(bl, lb, 40); lq52_mul(bl, la, bl);\n" ++
  "      if (memcmp(bl, r, 40)) return 5;\n" ++
  "      memcpy(al, la, 40); lq52_mul(al, al, al); ref_fe52_mul(r, la, la);\n" ++
  "      if (memcmp(al, r, 40)) return 6;\n" ++
  "    }\n" ++
  "    lq52_sqr(g, la); ref_fe52_sqr(r, la);\n" ++
  "    if (memcmp(g, r, 40)) { fprintf(stderr, \"FE52_SQR_MISMATCH %d\\n\", it); return 7; }\n" ++
  "    lq52_add(g, ta, tb); ref_fe52_add(r, ta, tb);\n" ++
  "    if (memcmp(g, r, 40)) { fprintf(stderr, \"FE52_ADD_MISMATCH %d\\n\", it); return 8; }\n" ++
  "    lq52_sub(g, ta, tb); ref_fe52_sub(r, ta, tb);\n" ++
  "    if (memcmp(g, r, 40)) { fprintf(stderr, \"FE52_SUB_MISMATCH %d\\n\", it); return 9; }\n" ++
  "    lq52_carry(g, la); ref_fe52_carry(r, la);\n" ++
  "    if (memcmp(g, r, 40)) { fprintf(stderr, \"FE52_CARRY %d\\n\", it); return 10; }\n" ++
  "    uint64_t l4a[3], l4b[3], t4a[3], t4b[3], g4[3], r4[3], a4l[3], b4l[3];\n" ++
  "    l4a[0] = (it==0)?0 : (it==1)?L4_0 : (sm64(&rng) % (L4_0+1));\n" ++
  "    l4b[0] = (it==0)?0 : (it==1)?L4_0 : (sm64(&rng) % (L4_0+1));\n" ++
  "    t4a[0] = (it==0)?0 : (it==1)?T4_0 : (sm64(&rng) % (T4_0+1));\n" ++
  "    t4b[0] = (it==0)?0 : (it==1)?T4_0 : (sm64(&rng) % (T4_0+1));\n" ++
  "    for (int i = 1; i < 3; i++) {\n" ++
  "      l4a[i] = (it==0)?0 : (it==1)?L4_12 : (sm64(&rng) % (L4_12+1));\n" ++
  "      l4b[i] = (it==0)?0 : (it==1)?L4_12 : (sm64(&rng) % (L4_12+1));\n" ++
  "      t4a[i] = (it==0)?0 : (it==1)?T4_12 : (sm64(&rng) % (T4_12+1));\n" ++
  "      t4b[i] = (it==0)?0 : (it==1)?T4_12 : (sm64(&rng) % (T4_12+1));\n" ++
  "    }\n" ++
  "    lq44_mul(g4, l4a, l4b); ref_fe44_mul(r4, l4a, l4b);\n" ++
  "    if (memcmp(g4, r4, 24)) { fprintf(stderr, \"FE44_MUL %d\\n\", it); return 11; }\n" ++
  "    if (it < 256) {\n" ++
  "      memcpy(a4l, l4a, 24); lq44_mul(a4l, a4l, l4b);\n" ++
  "      if (memcmp(a4l, r4, 24)) return 12;\n" ++
  "      memcpy(b4l, l4b, 24); lq44_mul(b4l, l4a, b4l);\n" ++
  "      if (memcmp(b4l, r4, 24)) return 13;\n" ++
  "      memcpy(a4l, l4a, 24); lq44_mul(a4l, a4l, a4l); ref_fe44_mul(r4, l4a, l4a);\n" ++
  "      if (memcmp(a4l, r4, 24)) return 14;\n" ++
  "    }\n" ++
  "    lq44_sqr(g4, l4a); ref_fe44_sqr(r4, l4a);\n" ++
  "    if (memcmp(g4, r4, 24)) { fprintf(stderr, \"FE44_SQR %d\\n\", it); return 15; }\n" ++
  "    lq44_add(g4, t4a, t4b); ref_fe44_add(r4, t4a, t4b);\n" ++
  "    if (memcmp(g4, r4, 24)) { fprintf(stderr, \"FE44_ADD %d\\n\", it); return 16; }\n" ++
  "    lq44_sub(g4, t4a, t4b); ref_fe44_sub(r4, t4a, t4b);\n" ++
  "    if (memcmp(g4, r4, 24)) { fprintf(stderr, \"FE44_SUB %d\\n\", it); return 17; }\n" ++
  "    lq44_carry(g4, l4a); ref_fe44_carry(r4, l4a);\n" ++
  "    if (memcmp(g4, r4, 24)) { fprintf(stderr, \"FE44_CARRY %d\\n\", it); return 18; }\n" ++
  "  }\n" ++
  "  /* 3. Wrapper *_limbs accept/reject checks */\n" ++
  "  uint64_t bad5[5] = {0,0,0,0, L5_4+1}, bad3[3] = {L4_0+1,0,0};\n" ++
  "  if (lq52_mulL(o5, a5, 40, b5, 40) != 1 || lq52_mulL(o5, a5, 39, b5, 40) != 0 ||\n" ++
  "      lq52_mulL(o5, bad5, 40, b5, 40) != 0 || lq44_mulL(o3, a3, 24, b3, 24) != 1 ||\n" ++
  "      lq44_mulL(o3, a3, 23, b3, 24) != 0 || lq44_mulL(o3, bad3, 24, b3, 24) != 0) {\n" ++
  "    fprintf(stderr, \"WRAPPER_CHECK_FAIL\\n\"); return 19;\n  }\n" ++
  "  printf(\"PARITY_65536_OK abi=OK aliasing=OK wrappers=OK\\n\");\n" ++
  "  /* 4. Pinned serialized rdtsc 31-batch CryptOpt benchmark */\n" ++
  "  (void)fiat_pin_cpu(0);\n" ++
  "  fiat_warmup_cpu(50.0);\n" ++
  "  fiat_timer_t timer; fiat_timer_init(&timer);\n" ++
  "  volatile uint64_t sink = 0;\n" ++
  "  uint64_t s5a[5] = {0x123456789abcdULL, 0xfedcba9876543ULL, 0x1122334455667ULL,\n" ++
  "    0x8899aabbccddeULL, 0x123456789abcULL};\n" ++
  "  uint64_t s5b[5] = {0x9abcdef012345ULL, 0x6789abcdef012ULL, 0x3456789abcdefULL,\n" ++
  "    0x0123456789abcULL, 0xfedcba987654ULL};\n" ++
  "  uint64_t s3a[3] = {0x123456789abULL, 0x3456789abcdULL, 0x56789abcdefULL};\n" ++
  "  uint64_t s3b[3] = {0x9abcdef0123ULL, 0x23456789abcULL, 0x456789abcdeULL};\n" ++
  "  bench_pair(&timer, \"secp256k1_fe52:mul\", FIAT_ARITY_BINARY, lq52_mul, NULL,\n" ++
  "    ref_fe52_mul, NULL, 5, s5a, s5b, &sink);\n" ++
  "  bench_pair(&timer, \"secp256k1_fe52:sqr\", FIAT_ARITY_UNARY, NULL, lq52_sqr,\n" ++
  "    NULL, ref_fe52_sqr, 5, s5a, s5b, &sink);\n" ++
  "  bench_pair(&timer, \"secp256k1_fe52:add\", FIAT_ARITY_BINARY, lq52_add, NULL,\n" ++
  "    ref_fe52_add, NULL, 5, s5a, s5b, &sink);\n" ++
  "  bench_pair(&timer, \"secp256k1_fe52:sub\", FIAT_ARITY_BINARY, lq52_sub, NULL,\n" ++
  "    ref_fe52_sub, NULL, 5, s5a, s5b, &sink);\n" ++
  "  bench_pair(&timer, \"secp256k1_fe52:carry\", FIAT_ARITY_UNARY, NULL, lq52_carry,\n" ++
  "    NULL, ref_fe52_carry, 5, s5a, s5b, &sink);\n" ++
  "  bench_pair(&timer, \"poly1305_fe44:mul\", FIAT_ARITY_BINARY, lq44_mul, NULL,\n" ++
  "    ref_fe44_mul, NULL, 3, s3a, s3b, &sink);\n" ++
  "  bench_pair(&timer, \"poly1305_fe44:sqr\", FIAT_ARITY_UNARY, NULL, lq44_sqr,\n" ++
  "    NULL, ref_fe44_sqr, 3, s3a, s3b, &sink);\n" ++
  "  bench_pair(&timer, \"poly1305_fe44:add\", FIAT_ARITY_BINARY, lq44_add, NULL,\n" ++
  "    ref_fe44_add, NULL, 3, s3a, s3b, &sink);\n" ++
  "  bench_pair(&timer, \"poly1305_fe44:sub\", FIAT_ARITY_BINARY, lq44_sub, NULL,\n" ++
  "    ref_fe44_sub, NULL, 3, s3a, s3b, &sink);\n" ++
  "  bench_pair(&timer, \"poly1305_fe44:carry\", FIAT_ARITY_UNARY, NULL, lq44_carry,\n" ++
  "    NULL, ref_fe44_carry, 3, s3a, s3b, &sink);\n" ++
  "  printf(\"BENCH_DONE sink=%llu tsc_per_core=%.4f\\n\",\n" ++
  "    (unsigned long long)sink, timer.tsc_per_core_cycle);\n" ++
  "  fiat_timer_close(&timer);\n" ++
  "  return 0;\n}\n"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed ({out.exitCode}):\n{out.stderr}\n{out.stdout}"
  pure out.stdout

private def pickCC : IO String := do
  let envCc ← IO.getEnv "CC"
  let cands := match envCc with
    | some c => #[c, "clang", "cc", "gcc"]
    | none => #["clang", "cc", "gcc"]
  for c in cands do
    let r ← try
      let o ← IO.Process.output { cmd := c, args := #["--version"] }
      pure (o.exitCode == 0)
    catch _ => pure false
    if r then return c
  throw <| IO.userError "no C compiler found"

end

#eval show IO Unit from do
  let x64_52 := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe52.fe52CodeImage
  let arm_52 := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe52.fe52CodeImage
  let x64_44 := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeFe44.fe44CodeImage
  let arm_44 := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeFe44.fe44CodeImage
  let some o52Mul   := x64_52.entry? "fe52_mul"       | throw <| IO.userError "missing fe52_mul"
  let some o52Sqr   := x64_52.entry? "fe52_sqr"       | throw <| IO.userError "missing fe52_sqr"
  let some o52Add   := x64_52.entry? "fe52_add"       | throw <| IO.userError "missing fe52_add"
  let some o52Sub   := x64_52.entry? "fe52_sub"       | throw <| IO.userError "missing fe52_sub"
  let some o52Carry := x64_52.entry? "fe52_carry"     | throw <| IO.userError "missing fe52_carry"
  let some o52MulL  := x64_52.entry? "fe52_mul_limbs" | throw <| IO.userError "missing fe52_mulL"
  let some o44Mul   := x64_44.entry? "fe44_mul"       | throw <| IO.userError "missing fe44_mul"
  let some o44Sqr   := x64_44.entry? "fe44_sqr"       | throw <| IO.userError "missing fe44_sqr"
  let some o44Add   := x64_44.entry? "fe44_add"       | throw <| IO.userError "missing fe44_add"
  let some o44Sub   := x64_44.entry? "fe44_sub"       | throw <| IO.userError "missing fe44_sub"
  let some o44Carry := x64_44.entry? "fe44_carry"     | throw <| IO.userError "missing fe44_carry"
  let some o44MulL  := x64_44.entry? "fe44_mul_limbs" | throw <| IO.userError "missing fe44_mulL"
  for sym in ["fe52_mul", "fe52_sqr", "fe52_add", "fe52_sub", "fe52_carry",
      "fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs", "fe52_carry_limbs"] do
    unless (arm_52.entry? sym).isSome do
      throw <| IO.userError s!"missing arm64 {sym}"
  for sym in ["fe44_mul", "fe44_sqr", "fe44_add", "fe44_sub", "fe44_carry",
      "fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs", "fe44_carry_limbs"] do
    unless (arm_44.entry? sym).isSome do
      throw <| IO.userError s!"missing arm64 {sym}"
  IO.println <| s!"[Dual-Arch Images] fe52: x64={x64_52.text.size}B " ++
    s!"arm64={arm_52.text.size}B | fe44: x64={x64_44.text.size}B arm64={arm_44.text.size}B"
  let cc ← pickCC
  let src := mkHarnessC x64_52.text x64_44.text
    o52Mul o52Sqr o52Add o52Sub o52Carry o52MulL
    o44Mul o44Sqr o44Add o44Sub o44Carry o44MulL
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/fc1b_wire_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "harness.c"
    let exe := dir / "harness"
    IO.FS.writeFile cFile src
    let _ ← runCmdChecked cc #[
      "-std=c11", "-O3", "-march=native", "-I", "bench/fiat",
      cFile.toString, "-lm", "-o", exe.toString
    ]
    let out ← runCmdChecked exe.toString #[]
    unless (out.splitOn "PARITY_65536_OK").length > 1 do
      throw <| IO.userError s!"parity failed:\n{out}"
    IO.println out.trimAscii.toString
  finally
    IO.FS.removeDirAll dir

end LeanQbeTest.T.FiatCrypto.Secp256k1Poly1305NativeTest
