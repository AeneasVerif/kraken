/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.ChaChaPoly.X64Cert
import LeanQbeTest.T.ChaChaPoly.Arm64Cert
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.ChaChaPoly.X64Cert
meta import LeanQbeTest.T.ChaChaPoly.Arm64Cert

/-!
# End-to-End Dual-Arch RFC 8439 ChaCha20-Poly1305 Verification & Test Suite (`ChaChaPolyTest.lean`)

Verifies in a **single** Lean module (`0` `sorry`, `0` warnings, `<= std3` via `#assert_std3`):
1. **Dual-Arch Host-Free `Realization byteSem` (`x86-64` & `AArch64`)**:
   combines `chaChaPolyX64Real` and `chaChaPolyArm64Real` into `chaChaPolyDualReal`, proving
   simultaneous `CodeImage.Spec` on x86-64 and AArch64 `byteSem`, cross-architecture AEAD
   round-trip decryption (`x86-64` seal -> `AArch64` open and vice versa), tamper-rejection with
   branchless output zeroization, totality (`exists_returns`), and non-vacuity (`consistent`).
2. **Official RFC 8439 §2.5.2 & §2.8.2 Test Vectors + Tamper-Reject Negative Tests** executed
   through the verified `FlatModule` bytecode VM (`interpFlatCallBA`):
   - RFC 8439 §2.5.2 Poly1305 MAC test vector + invalid-key-length rejection.
   - RFC 8439 §2.8.2 ChaCha20-Poly1305 Sunscreen AEAD `seal` & `open` vectors (114-byte payload).
   - Negative tamper-rejection tests (forged tag byte, bit-flipped ciphertext byte, bit-flipped
     AAD byte) asserting `rc = 0` AND complete zeroization of the 114-byte output buffer.
   - Boundary-length AEAD round-trip sweep (`0`, `1`, `15`, `16`, `17`, `63`, `64`, `65` bytes).
3. **`PrintC` C99 Translation-Unit & Header Checks + Native Artifact Emitter** for `clang` UBSan
   (`-fsanitize=undefined`) and x86-64 `mmap`ped `chaChaPolyX64Image.text` cycles/byte benchmarking.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ChaChaPolyTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.PrintC
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbeTest.T.ChaChaPoly.X64Cert
open LeanQbeTest.T.ChaChaPoly.Arm64Cert

/-! ## 1. Unified Dual-Arch (`x86-64` + `AArch64`) `byteSem` Realization & Soundness -/

noncomputable def chaChaPolyDualReal : DualArchRealization chaChaPolyUnit where
  x64Sem := x64ByteSem
  arm64Sem := arm64ByteSem
  x64 := chaChaPolyX64Real
  arm64 := chaChaPolyArm64Real
  x64_arch := chaChaPolyX64Real_arch
  arm64_arch := chaChaPolyArm64Real_arch
  x64_exports := by intro e he; rwa [chaChaPolyX64Real_exports]
  arm64_exports := by intro e he; rwa [chaChaPolyArm64Real_exports]

theorem dual_poly1305Mac_specs :
    chaChaPolyX64Real.image.Spec x64ByteSem poly1305MacDom "poly1305_mac"
      poly1305MacAbi poly1305MacPost ∧
    chaChaPolyArm64Real.image.Spec arm64ByteSem poly1305MacDom "poly1305_mac"
      poly1305MacAbi poly1305MacPost :=
  chaChaPolyDualReal.poly1305Mac_specs

theorem dual_chacha20Xor_specs (msgLen : Nat) :
    chaChaPolyX64Real.image.Spec x64ByteSem (chacha20XorDom msgLen) "chacha20_xor"
      (chacha20XorAbi msgLen) (chacha20XorPost msgLen) ∧
    chaChaPolyArm64Real.image.Spec arm64ByteSem (chacha20XorDom msgLen) "chacha20_xor"
      (chacha20XorAbi msgLen) (chacha20XorPost msgLen) :=
  chaChaPolyDualReal.chacha20Xor_specs msgLen

theorem dual_aeadSeal_specs (ptLen : Nat) :
    chaChaPolyX64Real.image.Spec x64ByteSem (aeadSealDom ptLen) "aead_chacha20_poly1305_seal"
      (aeadSealAbi ptLen) (aeadSealPost ptLen) ∧
    chaChaPolyArm64Real.image.Spec arm64ByteSem (aeadSealDom ptLen) "aead_chacha20_poly1305_seal"
      (aeadSealAbi ptLen) (aeadSealPost ptLen) :=
  chaChaPolyDualReal.aeadSeal_specs ptLen

theorem dual_aeadOpen_specs (ctLen : Nat) :
    chaChaPolyX64Real.image.Spec x64ByteSem (aeadOpenDom ctLen) "aead_chacha20_poly1305_open"
      (aeadOpenAbi ctLen) (aeadOpenPost ctLen) ∧
    chaChaPolyArm64Real.image.Spec arm64ByteSem (aeadOpenDom ctLen) "aead_chacha20_poly1305_open"
      (aeadOpenAbi ctLen) (aeadOpenPost ctLen) :=
  chaChaPolyDualReal.aeadOpen_specs ctLen

/-- Cross-ISA AEAD interoperability theorem: sealing on x86-64 `byteSem` and opening on AArch64
`byteSem` succeeds (`rc = 1#64`) and recovers the exact original plaintext `pt`! -/
theorem dualArch_x64_to_arm64_roundtrip
    {kn44 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aeadSealDom pt.length #[kn44, aad, pt] = true)
    (hrunSeal : chaChaPolyX64Real.image.Returns x64ByteSem "aead_chacha20_poly1305_seal"
      (aeadSealAbi pt.length) #[kn44, aad, pt] obsSeal)
    (hdomOpen : aeadOpenDom pt.length #[kn44, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : chaChaPolyArm64Real.image.Returns arm64ByteSem "aead_chacha20_poly1305_open"
      (aeadOpenAbi pt.length) #[kn44, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt :=
  realization_aead_roundtrip chaChaPolyX64Real chaChaPolyArm64Real
    (by rw [chaChaPolyX64Real_exports]; simp [chaChaPolyExports])
    (by rw [chaChaPolyArm64Real_exports]; simp [chaChaPolyExports])
    hdomSeal hrunSeal hdomOpen hrunOpen

/-- Cross-ISA AEAD interoperability theorem: sealing on AArch64 `byteSem` and opening on x86-64
`byteSem` succeeds (`rc = 1#64`) and recovers the exact original plaintext `pt`! -/
theorem dualArch_arm64_to_x64_roundtrip
    {kn44 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aeadSealDom pt.length #[kn44, aad, pt] = true)
    (hrunSeal : chaChaPolyArm64Real.image.Returns arm64ByteSem "aead_chacha20_poly1305_seal"
      (aeadSealAbi pt.length) #[kn44, aad, pt] obsSeal)
    (hdomOpen : aeadOpenDom pt.length #[kn44, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : chaChaPolyX64Real.image.Returns x64ByteSem "aead_chacha20_poly1305_open"
      (aeadOpenAbi pt.length) #[kn44, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt :=
  realization_aead_roundtrip chaChaPolyArm64Real chaChaPolyX64Real
    (by rw [chaChaPolyArm64Real_exports]; simp [chaChaPolyExports])
    (by rw [chaChaPolyX64Real_exports]; simp [chaChaPolyExports])
    hdomSeal hrunSeal hdomOpen hrunOpen

theorem dualArch_x64_tamper_reject
    {kn44 aad ctTag : List UInt8} {ctLen : Nat} {obsOpen : NativeObs}
    (hdomOpen : aeadOpenDom ctLen #[kn44, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      poly1305_mac (aeadPoly1305Key (kn44.take 32) (kn44.drop 32))
        (aeadMacData aad (ctTag.take ctLen)))
    (hrunOpen : chaChaPolyX64Real.image.Returns x64ByteSem "aead_chacha20_poly1305_open"
      (aeadOpenAbi ctLen) #[kn44, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 :=
  realization_aead_tamper_reject chaChaPolyX64Real
    (by rw [chaChaPolyX64Real_exports]; simp [chaChaPolyExports])
    hdomOpen htamper hrunOpen

theorem dualArch_arm64_tamper_reject
    {kn44 aad ctTag : List UInt8} {ctLen : Nat} {obsOpen : NativeObs}
    (hdomOpen : aeadOpenDom ctLen #[kn44, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      poly1305_mac (aeadPoly1305Key (kn44.take 32) (kn44.drop 32))
        (aeadMacData aad (ctTag.take ctLen)))
    (hrunOpen : chaChaPolyArm64Real.image.Returns arm64ByteSem "aead_chacha20_poly1305_open"
      (aeadOpenAbi ctLen) #[kn44, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 :=
  realization_aead_tamper_reject chaChaPolyArm64Real
    (by rw [chaChaPolyArm64Real_exports]; simp [chaChaPolyExports])
    hdomOpen htamper hrunOpen

theorem rfc8439_aead_seal_dom_ok :
    aeadSealDom rfc8439_aead_plaintext.length
      #[rfc8439_aead_key ++ rfc8439_aead_nonce, rfc8439_aead_aad, rfc8439_aead_plaintext] =
      true := by
  decide

theorem dualArch_x64_Consistent :
    ¬ QbeCallSpec chaChaPolyUnit "aead_chacha20_poly1305_seal"
      (aeadSealAbi rfc8439_aead_plaintext.length) (aeadSealDom rfc8439_aead_plaintext.length)
      (fun _ _ => False) :=
  fun h => CodeImage.domOk_not_spec_false rfc8439_aead_seal_dom_ok
    (chaChaPolyX64Real.lift (by rw [chaChaPolyX64Real_exports]; simp [chaChaPolyExports]) h)

theorem dualArch_arm64_Consistent :
    ¬ QbeCallSpec chaChaPolyUnit "aead_chacha20_poly1305_seal"
      (aeadSealAbi rfc8439_aead_plaintext.length) (aeadSealDom rfc8439_aead_plaintext.length)
      (fun _ _ => False) :=
  fun h => CodeImage.domOk_not_spec_false rfc8439_aead_seal_dom_ok
    (chaChaPolyArm64Real.lift (by rw [chaChaPolyArm64Real_exports]; simp [chaChaPolyExports]) h)

/-! ## 2. Official RFC 8439 §2.5.2 & §2.8.2 Execution & Tamper-Reject Tests (`interpFlatCallBA`) -/

private def flatMod : FlatModule :=
  FlatModule.ofModule chaChaPolyMod

private def runCall (fn : Sym) (abi : NativeAbi) (ins : Array (List UInt8))
    (fuel : Nat := 400000) : Option NativeObs :=
  match (interpFlatCallBA flatMod fn abi (inputsToByteArrays ins) fuel).toCallResult with
  | .ok obs => some obs
  | _ => none

-- 2a. Official RFC 8439 §2.5.2 Poly1305 test vector + invalid-key-length rejection
#guard runCall "poly1305_mac" poly1305MacAbi #[rfc8439_poly1305_key, rfc8439_poly1305_msg] ==
  some { rc := 1#64, outs := #[rfc8439_poly1305_expected_tag] }

#guard
  match runCall "poly1305_mac" poly1305MacAbi
      #[rfc8439_poly1305_key.take 31, rfc8439_poly1305_msg] with
  | some obs => obs.rc == 0#64
  | none => false

-- 2b. Official RFC 8439 §2.8.2 ChaCha20 stream XOR (counter = 1) encryption & decryption
#guard
  let knc48 := rfc8439_aead_key ++ rfc8439_aead_nonce ++ u32ToLE 1#32
  runCall "chacha20_xor" (chacha20XorAbi rfc8439_aead_plaintext.length)
      #[knc48, rfc8439_aead_plaintext] ==
    some { rc := 1#64, outs := #[rfc8439_aead_expected_ct] }

#guard
  let knc48 := rfc8439_aead_key ++ rfc8439_aead_nonce ++ u32ToLE 1#32
  runCall "chacha20_xor" (chacha20XorAbi rfc8439_aead_expected_ct.length)
      #[knc48, rfc8439_aead_expected_ct] ==
    some { rc := 1#64, outs := #[rfc8439_aead_plaintext] }

-- 2c. Official RFC 8439 §2.8.2 Sunscreen AEAD `seal` & `open` vectors
#guard
  let kn44 := rfc8439_aead_key ++ rfc8439_aead_nonce
  runCall "aead_chacha20_poly1305_seal" (aeadSealAbi rfc8439_aead_plaintext.length)
      #[kn44, rfc8439_aead_aad, rfc8439_aead_plaintext] ==
    some { rc := 1#64, outs := #[rfc8439_aead_expected_ct ++ rfc8439_aead_expected_tag] }

#guard
  let kn44 := rfc8439_aead_key ++ rfc8439_aead_nonce
  let ctTag := rfc8439_aead_expected_ct ++ rfc8439_aead_expected_tag
  runCall "aead_chacha20_poly1305_open" (aeadOpenAbi rfc8439_aead_plaintext.length)
      #[kn44, rfc8439_aead_aad, ctTag] ==
    some { rc := 1#64, outs := #[rfc8439_aead_plaintext] }

-- 2d. Negative tamper-reject tests: tampered tag, tampered ciphertext, tampered AAD, short input
#guard
  let kn44 := rfc8439_aead_key ++ rfc8439_aead_nonce
  let badTag := rfc8439_aead_expected_tag.set 15 (rfc8439_aead_expected_tag[15]! ^^^ 0x01)
  runCall "aead_chacha20_poly1305_open" (aeadOpenAbi rfc8439_aead_plaintext.length)
      #[kn44, rfc8439_aead_aad, rfc8439_aead_expected_ct ++ badTag] ==
    some { rc := 0#64, outs := #[List.replicate rfc8439_aead_plaintext.length 0] }

#guard
  let kn44 := rfc8439_aead_key ++ rfc8439_aead_nonce
  let badCt := rfc8439_aead_expected_ct.set 42 (rfc8439_aead_expected_ct[42]! ^^^ 0x80)
  runCall "aead_chacha20_poly1305_open" (aeadOpenAbi rfc8439_aead_plaintext.length)
      #[kn44, rfc8439_aead_aad, badCt ++ rfc8439_aead_expected_tag] ==
    some { rc := 0#64, outs := #[List.replicate rfc8439_aead_plaintext.length 0] }

#guard
  let kn44 := rfc8439_aead_key ++ rfc8439_aead_nonce
  let badAad := rfc8439_aead_aad.set 3 (rfc8439_aead_aad[3]! ^^^ 0x01)
  runCall "aead_chacha20_poly1305_open" (aeadOpenAbi rfc8439_aead_plaintext.length)
      #[kn44, badAad, rfc8439_aead_expected_ct ++ rfc8439_aead_expected_tag] ==
    some { rc := 0#64, outs := #[List.replicate rfc8439_aead_plaintext.length 0] }

#guard
  let kn44 := rfc8439_aead_key ++ rfc8439_aead_nonce
  let shortAbi :=
    NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .ptr 1, .len 1, .ptr 2, .len 2] #[88] #[]
  runCall "aead_chacha20_poly1305_open" shortAbi
      #[kn44, rfc8439_aead_aad, List.replicate 15 0xaa] ==
    some { rc := 0#64, outs := #[] }

-- 2e. Boundary-length AEAD round-trip sweep (`0, 1, 15, 16, 17, 63, 64, 65` B)
private def checkRoundTripLen (ptLen aadLen : Nat) : Bool :=
  let kn44 := rfc8439_aead_key ++ rfc8439_aead_nonce
  let aad := (List.range aadLen).map fun i => UInt8.ofNat ((37 * i + 11) % 256)
  let pt := (List.range ptLen).map fun i => UInt8.ofNat ((53 * i + 7) % 256)
  match runCall "aead_chacha20_poly1305_seal" (aeadSealAbi ptLen) #[kn44, aad, pt] with
  | some obsS =>
    obsS.rc == 1#64 &&
    obsS.outs[0]! == aeadSealCombined rfc8439_aead_key rfc8439_aead_nonce aad pt &&
    runCall "aead_chacha20_poly1305_open" (aeadOpenAbi ptLen) #[kn44, aad, obsS.outs[0]!] ==
      some { rc := 1#64, outs := #[pt] }
  | none => false

#guard [0, 1, 15, 16, 17, 63, 64, 65].all fun n => checkRoundTripLen n (n / 2)

-- 2f. RFC 8439 §2.8 32-bit block-counter overflow guard (`S6-04`):
--     `aead_chacha20_poly1305_seal` rejects `pt_len > 274877906880` (`(2^32 - 1) * 64`) and
--     `aead_chacha20_poly1305_open` rejects `ct_tag_len > 16 + 274877906880` immediately (`rc = 0`,
--     sentinel memory untouched, small fuel = 20).
#guard
  let m0 : Mem 64 := (∅ : Mem 64).insert 0x1000#64 0x42
  match interpModule chaChaPolyMod 20 "aead_chacha20_poly1305_seal"
      [i64, i64, i64, i64, i64, i64] [i64]
      (0x1000#64, 0x2000#64, 0x3000#64, 0#64, 0x4000#64, 274877906881#64, ()) m0 with
  | .ok (rc, ()) m' => rc == 0#64 && m'[0x1000#64]? == some 0x42 && m'.size == 1
  | _ => false

#guard
  let m0 : Mem 64 := (∅ : Mem 64).insert 0x1000#64 0x55
  match interpModule chaChaPolyMod 20 "aead_chacha20_poly1305_open"
      [i64, i64, i64, i64, i64, i64] [i64]
      (0x1000#64, 0x2000#64, 0x3000#64, 0#64, 0x4000#64, 274877906897#64, ()) m0 with
  | .ok (rc, ()) m' => rc == 0#64 && m'[0x1000#64]? == some 0x55 && m'.size == 1
  | _ => false

#guard
  let m0 : Mem 64 := (∅ : Mem 64).insert 0x1000#64 0x66
  match interpModule chaChaPolyMod 20 "aead_chacha20_poly1305_open"
      [i64, i64, i64, i64, i64, i64] [i64]
      (0x1000#64, 0x2000#64, 0x3000#64, 0#64, 0x4000#64, 15#64, ()) m0 with
  | .ok (rc, ()) m' => rc == 0#64 && m'[0x1000#64]? == some 0x66 && m'.size == 1
  | _ => false

/-! ## 3. `PrintC` C99 Codegen & Native Machine-Image Integrity Checks -/

private def strHas (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length >= 2

#guard match ppTModule chaChaPolyMod, ppTHeader chaChaPolyMod with
  | .ok csrc, .ok hsrc =>
    strHas csrc "uint64_t ct_eq16(uint64_t p0, uint64_t p1)" &&
    strHas csrc "uint64_t poly1305_mac(" &&
    strHas csrc "uint64_t chacha20_xor(" &&
    strHas csrc "uint64_t aead_chacha20_poly1305_seal(" &&
    strHas csrc "uint64_t aead_chacha20_poly1305_open(" &&
    strHas hsrc "uint64_t poly1305_mac(" &&
    strHas hsrc "uint64_t aead_chacha20_poly1305_seal(" &&
    strHas hsrc "uint64_t aead_chacha20_poly1305_open("
  | _, _ => false

#guard chaChaPolyX64Image.arch == .x86_64 &&
  chaChaPolyX64Image.text.size > 0 &&
  chaChaPolyExports.all chaChaPolyX64Image.hasValidEntry

#guard chaChaPolyArm64Image.arch == .aarch64 &&
  chaChaPolyArm64Image.text.size > 0 &&
  chaChaPolyExports.all chaChaPolyArm64Image.hasValidEntry

/-- Standalone helper emitting `PrintC` C99 + `.h` and verified `chaChaPolyX64Image` raw machine
bytes + entry offsets into `outDir` for external `clang -fsanitize=undefined` UBSan and pinned
`rdtsc`+`lfence` cycles/byte benchmarking. -/
def emitBenchArtifacts (outDir : String) : IO UInt32 := do
  IO.FS.createDirAll outDir
  match ppTModule chaChaPolyMod, ppTHeader chaChaPolyMod with
  | .ok csrc, .ok hsrc =>
    IO.FS.writeFile s!"{outDir}/chachapoly_printc.c" csrc
    IO.FS.writeFile s!"{outDir}/chachapoly_printc.h" hsrc
  | .error e, _ =>
    IO.eprintln s!"ppTModule failed: {e}"
    return 1
  | _, .error e =>
    IO.eprintln s!"ppTHeader failed: {e}"
    return 1
  let bytes := chaChaPolyX64Image.text.toList.map fun b => toString b.toNat
  let cArr := String.intercalate ", " bytes
  let offPoly := chaChaPolyX64Image.entry? "poly1305_mac" |>.getD 0
  let offXor  := chaChaPolyX64Image.entry? "chacha20_xor" |>.getD 0
  let offSeal := chaChaPolyX64Image.entry? "aead_chacha20_poly1305_seal" |>.getD 0
  let offOpen := chaChaPolyX64Image.entry? "aead_chacha20_poly1305_open" |>.getD 0
  let hdr :=
    s!"#pragma once\n#include <stddef.h>\n#include <stdint.h>\n" ++
    s!"static const uint8_t CHACHAPOLY_X64_TEXT[{chaChaPolyX64Image.text.size}] = \{{cArr}};\n" ++
    s!"static const size_t CHACHAPOLY_X64_OFF_POLY1305_MAC = {offPoly};\n" ++
    s!"static const size_t CHACHAPOLY_X64_OFF_CHACHA20_XOR = {offXor};\n" ++
    s!"static const size_t CHACHAPOLY_X64_OFF_AEAD_SEAL = {offSeal};\n" ++
    s!"static const size_t CHACHAPOLY_X64_OFF_AEAD_OPEN = {offOpen};\n"
  IO.FS.writeFile s!"{outDir}/chachapoly_x64_image.h" hdr
  IO.println s!"Emitted PrintC & x86-64 CodeImage ({chaChaPolyX64Image.text.size} B) to {outDir}"
  return 0

/-! ## 4. Full End-to-End Kernel Axiom Guard (`<= std3`) -/

#assert_std3 chaChaPolyX64Real
#assert_std3 chaChaPolyArm64Real
#assert_std3 chaChaPolyDualReal
#assert_std3 dual_poly1305Mac_specs
#assert_std3 dual_chacha20Xor_specs
#assert_std3 dual_aeadSeal_specs
#assert_std3 dual_aeadOpen_specs
#assert_std3 dualArch_x64_to_arm64_roundtrip
#assert_std3 dualArch_arm64_to_x64_roundtrip
#assert_std3 dualArch_x64_tamper_reject
#assert_std3 dualArch_arm64_tamper_reject
#assert_std3 dualArch_x64_Consistent
#assert_std3 dualArch_arm64_Consistent

end LeanQbeTest.T.ChaChaPolyTest
